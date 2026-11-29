"use strict";
// dsh-windows-mcp 的资源:业务逻辑原样取自发布包 dsh-windows-mcp@0.2.11 (MIT, dsh-windows-mcp contributors),
// 不复制、不改动。生命周期写在 ../../racket/dsh.rkt(OCaml 版 ../../ocaml/dsh_plugins.ml),见 docs/EDSL.md 10.10。
//
// 原插件的 apply 在 root 上做四件事:登记 agent/created、agent/disposed、agent/pre-step、tools/change 四个
// 监听器(按 agent 限制工具的"门"),再调用四次 ctx.inject:三次 ['tools'](诊断工具、调度守卫、展开工具),
// 一次 ['webServer'](6 条路由)。它的业务状态大多在模块顶层(各会话的授权、设置、reapplyToolGate),所以
// apply 只能跑一次:
//
//   root    在只记录的假 root 上运行 apply:记下 root 上的监听器与四个 inject 回调,回调先不调用。
//           释放时对见过的每个 agent 调用原插件的 agent/disposed 监听器(撤掉它挂的限制),再运行清理。
//   part    用宿主服务调用某一组 inject 回调(deps 相同的那几个),假 ctx 记下它们的登记:tools.register、
//           tools.guard、webServer.register 都只记下来;查询(tools.schemas 等)交给真实的服务。与 Cordis
//           的 inject 一样,服务换了实例、子 fiber 重载时回调再跑一遍。记下的与程序声明的清单逐项相同,
//           否则获取失败。
//   agent   一个 agent 的门:获取时调用原插件的 agent/created 监听器(计算 deny 集合,在 agent 的作用域上
//           restrict),释放时调用 agent/disposed 监听器(撤掉)。它在带作用域的反应里获取,所以 agent 结束
//           或插件卸载都会释放。deny 集合随授权、展开与工具表变化(原插件在 tools/change、agent/pre-step 时
//           重算),是状态相关的,写不成一次静态的 put,所以作为资源。

const path = require("path");

const original = () => process.env.WMCP_ORIG
  ?? path.join(process.env.PLUGINS_ROOT ?? "/mnt/d/dsh-plugins", "dsh-windows-mcp", "0.2.11", "package", "lib", "index.js");

const noop = () => {};
const add = (m, k, v) => { if (!m.has(k)) m.set(k, []); m.get(k).push(v); };
const effect = (cleanups) => (f) => {
  const d = f();
  if (typeof d === "function") cleanups.push(d);
  return noop;
};
function runCleanups(cleanups) {
  for (const d of [...cleanups].reverse()) { try { d(); } catch (_) {} }
}
function same(what, got, want) {
  if (got.length !== want.length || got.some((x, i) => x !== want[i]))
    throw new Error(`windows-mcp ${what} differ from the program: got ${got.join(" ")}`);
}
// 真实服务的代理:登记类方法换成记录,其余(查询)交给真实服务
function recording(real, overrides) {
  return new Proxy(overrides, {
    get(target, prop) {
      if (prop in target) return target[prop];
      if (real === null || real === undefined) return undefined;
      const v = real[prop];
      return typeof v === "function" ? v.bind(real) : v;
    },
  });
}

const root = {
  acquire(services, events) {
    const mod = require(original());
    const plugin = mod.apply ? mod : mod.default;
    const rec = { listeners: new Map(), injects: [], cleanups: [], seen: new Set(), services };
    const get = (name) => services[name] ?? undefined;
    plugin.apply({
      get,
      on(ev, fn) { add(rec.listeners, ev, fn); return noop; },
      effect: effect(rec.cleanups),
      inject(deps, cb) { rec.injects.push({ deps, cb }); return noop; },
    });
    same("root events", [...rec.listeners.keys()], events);
    return rec;
  },
  release(rec) {
    // 对见过的 agent 撤掉限制(经带作用域的反应获取的,反应撤销时已经撤过,再调一次无妨)
    const disposed = rec.listeners.get("agent/disposed") ?? [];
    for (const agent of rec.seen) for (const f of disposed) { try { f({ agent }); } catch (_) {} }
    rec.seen.clear();
    runCleanups(rec.cleanups);
  },
};

const part = {
  // deps:这一组回调的依赖(如 "tools");tools/routes:程序声明的工具名与路由
  acquire(rootRec, services, deps, tools, routes) {
    const rec = { tools: new Map(), guards: [], routes: new Map(), cleanups: [] };
    const fakeTools = recording(services.tools, {
      register(def) {
        if (rec.tools.has(def.name)) throw new Error(`windows-mcp: duplicate tool ${def.name}`);
        rec.tools.set(def.name, def);
        return noop;
      },
      guard(fn) { rec.guards.push(fn); return noop; },
    });
    const fakeWeb = recording(services.webServer, {
      register(route) {
        if (route.kind !== "exact") throw new Error(`windows-mcp: unexpected route kind ${route.kind}`);
        if (rec.routes.has(route.path)) throw new Error(`windows-mcp: duplicate route ${route.path}`);
        rec.routes.set(route.path, route.handler);
        return noop;
      },
    });
    const view = (name) => (name === "tools" ? (services.tools ? fakeTools : undefined)
      : name === "webServer" ? (services.webServer ? fakeWeb : undefined)
      : rootRec.services[name] ?? services[name] ?? undefined);
    const scoped = {
      get tools() { return view("tools"); },
      get webServer() { return view("webServer"); },
      get: view,
      on: noop,
      effect: effect(rec.cleanups),
    };
    for (const { deps: d, cb } of rootRec.injects) if (d.join(",") === deps) cb(scoped);
    same("tools", [...rec.tools.keys()], tools);
    same("routes", [...rec.routes.keys()], routes);
    if (deps === "tools" && rec.guards.length !== 1) throw new Error(`windows-mcp: expected one guard, got ${rec.guards.length}`);
    return rec;
  },
  release(rec) { runCleanups(rec.cleanups); },
};

const agent = {
  acquire(rootRec, agentObj) {
    rootRec.seen.add(agentObj);
    for (const f of rootRec.listeners.get("agent/created") ?? []) f({ agent: agentObj });
    return { rootRec, agent: agentObj };
  },
  release({ rootRec, agent: agentObj }) {
    for (const f of rootRec.listeners.get("agent/disposed") ?? []) f({ agent: agentObj });
    rootRec.seen.delete(agentObj);
  },
};

module.exports = { root, part, agent };
