#lang s-exp "../lang.rkt"
;; put 的字段不符合端口的任何一种形状 (拼错了 handler): 展开期报错
(define-plugin typo
  #:host dsh
  #:inject (webServer)
  (put webServer (record [path "/x"] [handle (js "p.js")])))
