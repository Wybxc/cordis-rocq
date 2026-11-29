#lang s-exp "../lang.rkt"
;; 读一个不能 read 的端口 (events 只能 put): 展开期报错
(define-plugin peek
  #:host dsh
  #:inject (events)
  (ev <- read events)
  (put events (record [event "x"] [handler (js "p.js" ev)])))
