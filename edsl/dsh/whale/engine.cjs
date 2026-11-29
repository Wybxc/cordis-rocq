"use strict";
// whale 的资源:业务逻辑原样取自发布包 dsh-whale-widget@0.4.2 (MIT, MeteorNOX),不复制、不改动。
//
// 原插件的 apply 本身就是生命周期代码:它在 root 上登记 index-inject 监听器,再 root.inject 三个服务,
// 在回调里登记 4 个监听器、26 条路由、一个 tapIndex,最后用一个 ctx.effect 统一撤销。这里把它放在一个
// 只记录的假 ctx 上运行:登记一律只记下来(返回空的 disposer),真正的登记由 EDSL 程序(../../racket/dsh.rkt,
// 生成到 out/racket/dsh.js)经端口逐项完成。记录下来的只是业务闭包与它们共享的状态,生命周期全归 EDSL。
// 三个资源各有一个入口文件(dns.cjs、root.cjs、core.cjs),程序按路径引用。
//
//   dns    原插件在模块顶层把 dns 解析序改成 ipv4first,卸载后不恢复(checker B 类)。这里作为资源:
//          acquire 记下原值再设置,release 恢复。它在 root 之前获取,所以模块顶层那一次设置也被它覆盖。
//   root   import 原插件,在假 root 上运行 apply:记下 root 上的监听器(index-inject 行)。
//   core   自己再在假 root 上运行一次 apply,取 root.inject 的回调,再用宿主服务在假 ctx 上运行回调:记下路由、
//          监听器、tapIndex 与 ctx.effect 的清理(清理里有原插件自己的计时器)。spawn 不能带参数,所以内层
//          不从外层拿 root 的记录,而是自己跑一遍 root 部分(那部分只做登记,记下即可)。
//          记下的路由、事件必须与程序声明的逐项相同,否则获取失败,以免原插件换了版本而程序还按旧的清单登记。
//          release 运行记下的清理。

const path = require("path");
const dnsMod = require("dns");

const original = () => process.env.WHALE_ORIG
  ?? path.join(process.env.PLUGINS_ROOT ?? "/mnt/d/dsh-plugins", "dsh-whale-widget", "0.4.2", "package", "lib", "index.js");

const noop = () => {};
const add = (m, k, v) => { if (!m.has(k)) m.set(k, []); m.get(k).push(v); };
const effect = (cleanups) => (f) => {
  const d = f();
  if (typeof d === "function") cleanups.push(d);
  return noop;
};
function runCleanups(cleanups) {
  for (const d of [...cleanups].reverse()) d();
}
function same(what, got, want) {
  if (got.length !== want.length || got.some((x, i) => x !== want[i]))
    throw new Error(`whale ${what} differ from the program: got ${got.join(" ")}`);
}

const dns = {
  acquire(order) {
    const prev = dnsMod.getDefaultResultOrder();
    dnsMod.setDefaultResultOrder(order);
    return prev;
  },
  release(prev) { dnsMod.setDefaultResultOrder(prev); },
};

// 在假 root 上运行原插件的 apply
function runRoot() {
  const mod = require(original());
  const plugin = mod.default ?? mod;
  const rec = { listeners: new Map(), cleanups: [], injects: [] };
  plugin.apply({
    on(ev, fn) { add(rec.listeners, ev, fn); return noop; },
    effect: effect(rec.cleanups),
    inject(deps, cb) { rec.injects.push({ deps, cb }); return noop; },
  });
  if (rec.injects.length !== 1) throw new Error(`whale: expected one root.inject, got ${rec.injects.length}`);
  return rec;
}

const root = {
  acquire(events) {
    const rec = runRoot();
    same("root events", [...rec.listeners.keys()], events);
    return rec;
  },
  release(rec) { runCleanups(rec.cleanups); },
};

const core = {
  acquire(services, paths, events) {
    const rootRec = runRoot();
    const rec = { routes: new Map(), taps: [], listeners: new Map(), cleanups: rootRec.cleanups };
    const ctx = {
      ...services,
      get: (name) => services[name] ?? undefined,
      webServer: {
        register(route) {
          if (route.kind !== "exact") throw new Error(`whale: unexpected route kind ${route.kind}`);
          if (rec.routes.has(route.path)) throw new Error(`whale: duplicate route ${route.path}`);
          rec.routes.set(route.path, route.handler);
          return noop;
        },
        tapIndex(fn) { rec.taps.push(fn); return noop; },
      },
      on(ev, fn) { add(rec.listeners, ev, fn); return noop; },
      effect: effect(rec.cleanups),
    };
    rootRec.injects[0].cb(ctx);
    same("routes", [...rec.routes.keys()], paths);
    same("events", [...rec.listeners.keys()], events);
    if (rec.taps.length !== 1) throw new Error(`whale: expected one tapIndex, got ${rec.taps.length}`);
    return rec;
  },
  release(rec) { runCleanups(rec.cleanups); },
};

module.exports = { dns, root, core };
