"use strict";
// 资源载荷:释放会失败(如子进程已经不听 SIGTERM)。只用于测试泄漏的记录。
let live = 0;
module.exports = {
  acquire(label) { live++; return { label }; },
  release(h) { throw new Error(`cannot release ${h.label}`); },
  live: () => live,
};
