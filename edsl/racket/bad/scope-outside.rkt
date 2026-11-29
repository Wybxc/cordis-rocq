#lang s-exp "../lang.rkt"
;; 在带作用域的反应之外 put 作用域端口: 展开期报错 (限制要落到某个 agent 上, 这里没有 agent)
(define-plugin loose
  #:host dsh
  (put restrict (record [deny (list "x")])))
