#lang s-exp "../lang.rkt"
;; 作用域端口的形状不对 (restrict 要 deny 或 allow): 展开期报错
(define-plugin empty-gate
  #:host dsh
  (on "agent/created" (ev) #:scope agent (field ev agent)
    (put restrict (record))))
