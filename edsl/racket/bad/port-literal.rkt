#lang s-exp "../lang.rkt"
;; put 到端口的值不是 record 字面量, 形状查不了: 展开期报错
(define-plugin opaque
  #:host dsh
  #:inject (webServer config)
  (cfg <- read config)
  (put webServer cfg))
