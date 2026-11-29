#lang racket/base
;;; lang.rkt —— 插件 EDSL 的模块语言. 插件文件写作  #lang s-exp "lang.rkt".
;;;
;;; 这个语言只导出 define-plugin. 插件模块拿不到 Racket 的 if, set!, require, 函数应用,
;;; 所以宿主层面检查操作结果的代码写不出来: 语言限制代替了 Haskell/OCaml 中的参数性.
;;; 键是否声明在展开期检查, 错误指向源码位置.
;;;
;;; 宿主端口: (define-plugin p #:host dsh ...) 时, ../hosts/dsh.json 中列出的键是宿主端口 (与运行时
;;; runtime/dsh.js 用同一张表). 端口只能写在 #:inject 或 #:optional 中; 不能 provide; 只有标了 read 的
;;; 端口能 read (得到宿主服务本身); put 的值必须写成 record 字面量, 字段要符合端口的某一种形状.
;;; 没有 #:host 的插件, 同名的键仍是普通的 EDSL 键.
;;;
;;; 宿主的作用域 (交集生命期, docs/EDSL.md 10.9): (on ev (x) #:scope s e body ...) 的反应子 fiber 依赖作用域 s
;;; 的实例 e (e 可以用 x), 实例与插件任一方结束即撤销. 作用域 s 在端口表的 scopes 中声明, 它的端口只能在
;;; 这样的反应里 put (形状检查同上), 别处一律报错.

(require (for-syntax racket/base racket/list racket/string syntax/parse json racket/runtime-path)
         racket/stxparam "sym.rkt")

;; (list inject optional provide ports scopes), 前三项是符号列表, ports 与 scopes 是端口表的两部分
;; (无宿主时为空表); 在 define-plugin 外为 #f
(define-syntax-parameter declared #f)
(define-syntax-parameter reacting? #f)
;; 带作用域的反应里: 该作用域的端口表 (符号 -> jsexpr); 别处为 #f
(define-syntax-parameter in-scope #f)

(begin-for-syntax
  (define-runtime-path hosts-dir "../hosts")
  ;; 宿主名 -> 端口表 (符号 -> jsexpr)
  (define (load-host who h)
    (define f (build-path hosts-dir (format "~a.json" (syntax-e h))))
    (unless (file-exists? f) (raise-syntax-error who (format "没有宿主 ~a 的端口表" (syntax-e h)) h))
    (call-with-input-file f read-json))
  (define (port-spec k)
    (define d (syntax-parameter-value #'declared))
    (hash-ref (cadddr d) (syntax-e k) #f))
  ;; 当前反应的作用域端口
  (define (scope-port-spec k)
    (define sc (syntax-parameter-value #'in-scope))
    (and sc (hash-ref sc (syntax-e k) #f)))
  ;; k 是不是宿主某个作用域的端口 (用在作用域外时报错)
  (define (scope-port-elsewhere k)
    (define d (syntax-parameter-value #'declared))
    (for/first ([(name sc) (in-hash (list-ref d 4))]
                #:when (hash-ref (hash-ref sc 'ports) (syntax-e k) #f))
      name))
  (define (port-read! who k)
    (define spec (port-spec k))
    (when (and spec (not (hash-ref spec 'read #f)))
      (raise-syntax-error who (format "端口 ~a 不能 read" (syntax-e k)) k)))
  (define (port-put! k e [spec (port-spec k)])
    (when spec
      (define shapes (hash-ref spec 'put #f))
      (unless shapes (raise-syntax-error 'put (format "端口 ~a 不能 put" (syntax-e k)) k))
      (syntax-parse e
        #:datum-literals (record)
        [(record [f:id _] ...)
         (define fs (map symbol->string (syntax->datum #'(f ...))))
         (unless (for/or ([sh shapes])
                   (define req (hash-ref sh 'required)) (define opt (hash-ref sh 'optional))
                   (and (for/and ([r req]) (member r fs))
                        (for/and ([f fs]) (or (member f req) (member f opt)))))
           (raise-syntax-error
            'put
            (format "端口 ~a 的 put 字段 (~a) 不符合任何一种形状: ~a" (syntax-e k) (string-join fs " ")
                    (string-join (for/list ([sh shapes])
                                   (format "(~a~a)" (string-join (hash-ref sh 'required) " ")
                                           (string-append* (for/list ([o (hash-ref sh 'optional)]) (format " [~a]" o)))))
                                 " 或 "))
            e))]
        [_ (raise-syntax-error 'put (format "端口 ~a 的 put 值要写成 record 字面量" (syntax-e k)) e)]))))

(provide (rename-out [module-begin #%module-begin]) define-plugin)

(define-for-syntax (check-key! who k kinds)
  (define d (syntax-parameter-value #'declared))
  (define names (append* (for/list ([kind kinds])
                           (case kind [(inject) (car d)] [(optional) (cadr d)] [(provide) (caddr d)]))))
  (unless (memq (syntax-e k) names)
    (raise-syntax-error who (format "键 ~a 没有在 ~a 中声明" (syntax-e k)
                                    (string-join (for/list ([x kinds]) (format "#:~a" x)) " 或 "))
                        k)))

(define-syntax (module-begin stx)
  (syntax-parse stx
    #:datum-literals (define-plugin)
    [(_ (~and form (define-plugin name:id . _)) ...)
     #'(#%module-begin form ... (define plugins (list name ...)) (provide plugins name ...))]))

(define-syntax (define-plugin stx)
  (syntax-parse stx
    [(_ name:id
        (~alt (~optional (~seq #:host h:id))
              (~optional (~seq #:inject (i:id ...)))
              (~optional (~seq #:optional (o:id ...)))
              (~optional (~seq #:provide (p:id ...))))
        ...
        body ...)
     (define table (if (attribute h) (load-host 'define-plugin #'h) (hasheq)))
     (define ports (hash-ref table 'ports (hasheq)))
     (define scopes (hash-ref table 'scopes (hasheq)))
     (for ([k (or (attribute p) '())] #:when (hash-ref ports (syntax-e k) #f))
       (raise-syntax-error 'define-plugin (format "端口 ~a 由宿主提供, 不能写进 #:provide" (syntax-e k)) k))
     (with-syntax ([(i ...) (or (attribute i) '())]
                   [(o ...) (or (attribute o) '())]
                   [(p ...) (or (attribute p) '())]
                   [host (and (attribute h) (symbol->string (syntax-e #'h)))]
                   [ports ports]
                   [scopes scopes])
       #'(define name
           (plugin (symbol->string 'name)
                   host
                   (list (symbol->string 'i) ...)
                   (list (symbol->string 'o) ...)
                   (list (symbol->string 'p) ...)
                   (λ ()
                     (syntax-parameterize ([declared (list '(i ...) '(o ...) '(p ...) 'ports 'scopes)])
                       (stmts body ...))))))]))

;; 语句序列 -> 程序
(define-syntax (stmts stx)
  (syntax-parse stx
    #:datum-literals (<- read read? put provide spawn on resource when if fail)
    [(_) #'(done/r)]
    [(_ (x:id <- read k:id) rest ...)
     (check-key! 'read #'k '(inject provide))
     (port-read! 'read #'k)
     #'(read/r (symbol->string 'k) (λ (x) (stmts rest ...)))]
    [(_ (x:id <- read? k:id) rest ...)
     (check-key! 'read? #'k '(optional))
     (port-read! 'read? #'k)
     #'(read?/r (symbol->string 'k) (λ (x) (stmts rest ...)))]
    [(_ (put k:id e) rest ...)
     #:when (scope-port-spec #'k)
     (port-put! #'k #'e (scope-port-spec #'k))
     #'(put/r (symbol->string 'k) (expr e) (stmts rest ...))]
    [(_ (put k:id e) rest ...)
     (define sc (scope-port-elsewhere #'k))
     (when sc
       (raise-syntax-error 'put (format "端口 ~a 只能在 #:scope ~a 的反应里 put" (syntax-e #'k) sc) #'k))
     (check-key! 'put #'k '(inject provide))
     (port-put! #'k #'e)
     #'(put/r (symbol->string 'k) (expr e) (stmts rest ...))]
    [(_ (provide k:id e) rest ...)
     (when (syntax-parameter-value #'reacting?)
       (raise-syntax-error 'provide "反应中不能提供键" #'k))
     (when (port-spec #'k)
       (raise-syntax-error 'provide (format "端口 ~a 由宿主提供, 不能 provide" (syntax-e #'k)) #'k))
     (check-key! 'provide #'k '(provide))
     #'(provide/r (symbol->string 'k) (expr e) (stmts rest ...))]
    [(_ (spawn c:id) rest ...)
     #'(spawn/r c (stmts rest ...))]
    [(_ (on ev:str (x:id) #:scope s:id e body ...) rest ...)
     (define d (syntax-parameter-value #'declared))
     (define sc (hash-ref (list-ref d 4) (syntax-e #'s) #f))
     (unless sc (raise-syntax-error 'on (format "宿主没有作用域 ~a (要 #:host 且端口表的 scopes 中有它)" (syntax-e #'s)) #'s))
     (with-syntax ([sports (hash-ref sc 'ports)]
                   [(pn ...) (sort (map symbol->string (hash-keys (hash-ref sc 'ports))) string<?)])
       #'(on/r 'ev (λ (x) (syntax-parameterize ([reacting? #t] [in-scope 'sports]) (stmts body ...)))
               (stmts rest ...)
               (list (symbol->string 's) (λ (x) (expr e)) (list pn ...))))]
    [(_ (on ev:str (x:id) body ...) rest ...)
     #'(on/r 'ev (λ (x) (syntax-parameterize ([reacting? #t] [in-scope #f]) (stmts body ...)))
             (stmts rest ...)
             #f)]
    [(_ (x:id <- resource path:str e ...) rest ...)
     #'(resource/r 'path (list (expr e) ...) (λ (x) (stmts rest ...)))]
    [(_ (resource path:str e ...) rest ...)
     #'(resource/r 'path (list (expr e) ...) (λ (_) (stmts rest ...)))]
    [(_ (fail m:str)) #'(fail/r 'm)]
    [(_ (when c s ...)) #'(if/r (expr c) (stmts s ...) (done/r))]
    [(_ (when c s ...) rest ...+) #'(seq/r (stmts (when c s ...)) (stmts rest ...))]
    [(_ (if c (s ...) (t ...))) #'(if/r (expr c) (stmts s ...) (stmts t ...))]
    [(_ (if c (s ...) (t ...)) rest ...+) #'(seq/r (stmts (if c (s ...) (t ...))) (stmts rest ...))]))

;; 表达式 -> repr. 变量只能是 <- 或 on 绑定的 repr.
(define-syntax (expr stx)
  (syntax-parse stx
    #:datum-literals (field record present? js eq? not list)
    [(_ v:str) #'(lit/r 'v)]
    [(_ v:exact-integer) #'(lit/r 'v)]
    [(_ v:boolean) #'(lit/r 'v)]
    [(_ x:id) #'x]
    [(_ (field e f:id)) #'(field/r (expr e) (symbol->string 'f))]
    [(_ (record [k:id e] ...)) #'(record/r (list (cons (symbol->string 'k) (expr e)) ...))]
    [(_ (list e ...)) #'(list/r (list (expr e) ...))]
    [(_ (present? e)) #'(present/r (expr e))]
    [(_ (js path:str e ...)) #'(js/r 'path (list (expr e) ...))]
    [(_ (eq? a b)) #'(eq/r (expr a) (expr b))]
    [(_ (not a)) #'(not/r (expr a))]))
