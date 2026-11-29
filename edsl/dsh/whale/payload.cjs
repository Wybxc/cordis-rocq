"use strict";
// whale 的载荷:从资源(engine.cjs 记下的业务闭包)取出处理器。I.lazy 参数里的资源句柄在构造时
// 已换成资源本身(rt.js 的 handle);资源释放后句柄作废,构造即抛错。
const factories = {
  route: (rec, p) => rec.routes.get(p),
  tap: (rec) => rec.taps[0],
  listener: (rec, ev) => {
    const fns = rec.listeners.get(ev);
    return (...args) => { for (const f of fns) f(...args); };
  },
};
module.exports = (kind, ...args) => factories[kind](...args);
