#lang s-exp "../lang.rkt"
;; 读一个不能 read 的端口 (webServer 只能 put): 展开期报错
(define-plugin peek
  #:host dsh
  #:inject (webServer)
  (ws <- read webServer)
  (put webServer (record [path "/x"] [handler (js "p.js" ws)])))
