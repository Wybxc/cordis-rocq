#lang s-exp "../lang.rkt"
;; 宿主没有的作用域: 展开期报错
(define-plugin nowhere
  #:host dsh
  (on "session/created" (ev) #:scope session (field ev session)
    (put restrict (record [deny (list "x")]))))
