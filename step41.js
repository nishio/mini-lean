// Step 4.1 uses closed constructor types and nondependent function arrows.
(() => {
  const sort = level => ({kind: "sort", level});
  const name = id => ({kind: "name", id});
  const arrow = (from, to) => ({kind: "arrow", from, to});
  const app = (fn, arg) => ({kind: "app", fn, arg});

  function print(term, context = 0) {
    if (term.kind === "sort") return "Type " + term.level;
    if (term.kind === "name") return term.id;
    const isArrow = term.kind === "arrow";
    const precedence = isArrow ? 1 : 2;
    const text = isArrow
      ? print(term.from, 2) + " → " + print(term.to)
      : print(term.fn, 2) + " " + print(term.arg, 3);
    return precedence < context ? "(" + text + ")" : text;
  }

  function spine(type) {
    const args = [];
    while (type.kind === "arrow") {
      args.push(type.from);
      type = type.to;
    }
    return {args, result: type};
  }

  function mentions(term, id) {
    if (term.kind === "name") return term.id === id;
    if (term.kind === "arrow") return mentions(term.from, id) || mentions(term.to, id);
    if (term.kind === "app") return mentions(term.fn, id) || mentions(term.arg, id);
    return false;
  }

  function infer(term, env) {
    if (term.kind === "sort") return sort(term.level + 1n);
    if (term.kind === "name") {
      if (!env.has(term.id)) throw Error(term.id + " はまだ登録されていません。");
      return env.get(term.id);
    }
    if (term.kind === "arrow") {
      const a = infer(term.from, env), b = infer(term.to, env);
      if (a.kind !== "sort" || b.kind !== "sort") throw Error("矢印の両側には型を書きます。");
      return sort(a.level > b.level ? a.level : b.level);
    }
    const fnType = infer(term.fn, env);
    if (fnType.kind !== "arrow") throw Error(print(term.fn) + " は引数を取りません。");
    const actual = infer(term.arg, env);
    if (print(actual) !== print(fnType.from)) {
      throw Error(print(term.fn) + " の引数には " + print(fnType.from) + " が必要です。" +
        print(term.arg) + " の型は " + print(actual) + " です。");
    }
    return fnType.to;
  }

  const identifier = /^[\p{L}_][\p{L}\p{N}_']*$/u;
  function run(source) {
    const tokens = (source.replace(/--[^\n]*/g, " ").match(/#check|->|[\p{L}_][\p{L}\p{N}_']*|[0-9]+|[^\s]/gu) || []);
    let pos = 0, env = new Map();
    const trace = [];
    const peek = () => tokens[pos];
    function take(expected) {
      if (peek() !== expected) throw Error("「" + expected + "」が必要です。");
      pos++;
    }
    const isName = t => !!t && identifier.test(t) && !["inductive", "where", "Type"].includes(t);
    function readName() {
      if (!isName(peek())) throw Error("型または構成子の名前が必要です。");
      return tokens[pos++];
    }
    function level() {
      if (!/^\d+$/.test(peek() || "")) return 0n;
      return BigInt(tokens[pos++]);
    }
    function atom() {
      if (peek() === "(") { pos++; const t = expr(); take(")"); return t; }
      if (peek() === "Type") { pos++; return sort(level()); }
      return name(readName());
    }
    function expr() {
      let term = atom();
      while (peek() === "(" || peek() === "Type" || isName(peek())) term = app(term, atom());
      if (peek() === "→" || peek() === "->") { pos++; return arrow(term, expr()); }
      return term;
    }
    function declaration() {
      take("inductive");
      const id = readName();
      let u = 0n;
      if (peek() === ":") { pos++; take("Type"); u = level(); }
      if (peek() === "where") pos++;
      const pending = new Map(env);
      if (pending.has(id)) throw Error(id + " は既に登録されています。");
      pending.set(id, sort(u));
      trace.push(id + " : Type " + u + " を仮に置く。これで構成子の宣言の中から " + id + " を参照できます。");
      const constructors = new Map();
      while (peek() === "|") {
        pos++;
        const ctor = readName();
        if (pending.has(ctor) || constructors.has(ctor)) throw Error(ctor + " は既に使われています。");
        take(":");
        const type = expr(), {args, result} = spine(type);
        if (result.kind !== "name" || result.id !== id) throw Error(ctor + " が作るのは " + print(result) + " です。ここでは " + id + " を作る必要があります。");
        const universe = infer(type, pending);
        if (universe.level !== u) throw Error(ctor + " の型 " + print(type) + " は " + print(universe) + " に属し、Type " + u + " に収まりません。");
        for (const arg of args) {
          const s = spine(arg);
          if (mentions(arg, id) && (s.result.kind !== "name" || s.result.id !== id || s.args.some(a => mentions(a, id)))) {
            throw Error(ctor + " の引数 " + print(arg) + " で " + id + " が負の位置に現れます。");
          }
        }
        constructors.set(ctor, type);
        trace.push(ctor + " : " + print(type) + "　" +
          (args.length ? args.map(a => print(a)).join(" と ") + " を受け取り、" : "引数を取らず、") + id + " を作ります。");
      }
      if (peek() && !["#check", "inductive"].includes(peek())) throw Error("宣言中の「" + peek() + "」を読み取れません。");
      for (const [key, value] of constructors) pending.set(key, value);
      env = pending;
      trace.push(constructors.size ? [id, ...constructors.keys()].join("、") + " を登録しました。" : id + " を登録しました。構成子は0個です。");
    }
    try {
      if (!tokens.length) throw Error("inductive または #check を入力してください。");
      while (peek()) {
        if (peek() === "inductive") { declaration(); continue; }
        take("#check");
        const term = expr();
        trace.push(print(term) + " : " + print(infer(term, env)));
      }
      return {ok: true, trace, env};
    } catch (e) {
      return {ok: false, trace, env, error: e.message};
    }
  }
  if (typeof module !== "undefined" && module.exports) module.exports = {run};
  else globalThis.step41 = {run};
})();
