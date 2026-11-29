"use strict";
// windows-mcp 的载荷:从资源(engine.cjs 记下的业务闭包)取出处理器。I.lazy 参数里的资源句柄在构造时
// 已换成资源本身。监听器返回原处理器的返回值:agent/pre-step 是 waterfall,监听器要把 next() 的结果交回去。
const factories = {
  route: (rec, p) => rec.routes.get(p),
  execute: (rec, name) => rec.tools.get(name).execute,
  render: (rec, name) => rec.tools.get(name).output.render,
  guard: (rec) => rec.guards[0],
  listener: (rootRec, ev) => {
    const [f] = rootRec.listeners.get(ev);
    // 经过这个监听器的 agent 记下来:插件卸载时撤掉它们的限制(见 engine.cjs 的 root.release)
    return (payload, ...rest) => {
      if (payload && typeof payload === "object" && payload.agent) rootRec.seen.add(payload.agent);
      return f(payload, ...rest);
    };
  },
};
module.exports = (kind, ...args) => factories[kind](...args);
