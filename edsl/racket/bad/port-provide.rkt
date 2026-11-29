#lang s-exp "../lang.rkt"
;; 提供一个宿主端口: 展开期报错 (端口由宿主提供)
(define-plugin fake-tools
  #:host dsh
  #:provide (tools)
  (provide tools (record [kind "tools"])))
