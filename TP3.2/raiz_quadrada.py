# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.25.0"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo
    import z3
    import math
    import time
    import threading


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # TP3 · Exercício 2: raiz quadrada inteira

    ## Problema

    ```python
    INPUT  n
    assume 0 <= n < B
    r, s, t = 0, 1, 1
    while s <= n:
        r, t = r + 1, t + 2
        s = s + t
    OUTPUT r
    assert r^2 <= n < (r+1)^2
    ```

    As variáveis são inteiros sem sinal de $w$ bits ($w$ par). O estado de erro é o
    *overflow* na soma $s + t$. Verificam-se duas propriedades: a **correção parcial**
    (a pós-condição vale em `stop`) e a **segurança** (`error` é inacessível).

    ## Abordagem e correspondência com os requisitos

    | Requisito | Onde está |
    |---|---|
    | R1 · CFA, guardas $\mathsf{sw}_{\ell,\ell'}$, $\mathsf{T}_\ell$, `wp(l, Q)` | classe `CFA` (métodos `sw`, `u`, `T`, `wp`) |
    | R2 · CHCs e Spacer | `chcs_pre(cfa)`, `chcs_pos(cfa)`, `spacer(chcs, timeout)` |
    | R3 · limite de segurança | `B_max(w)`, `bmc(cfa)`, `valida_traco(cfa, traco)` |
    | R4 · terminação | `rho(cfa, X)`, `chcs_ranking(cfa)` |
    | Testes | `executa(n, w)`, `valida_modelo(chcs, modelo)`, `valida_traco` |
    | Bónus · variante com sinal | tipo `"BitVecSinal"` do `CFA`, `B_max_sinal(w)` |
    """)
    return


@app.cell
def _():
    mo.md(r"""
    ## Alínea 1: CFA

    **Locais:** `system` (inicial, linhas 1–3), `loop` (linha 4), `body` (entre as linhas 5 e 6),
    `stop` e `error` (terminais). O corpo do ciclo é um único local, `body`, colocado **depois**
    de `r, t := r+1, t+2`. Assim, `s := s + t` usa o valor de `t` já atualizado, como no programa.

    O `assert` é a pós-condição do programa no local `stop`. Se o `assume` falhar, não há transição
    possível a partir de `system`: a execução é descartada e não vai para `error`.

    **Codificação do *overflow*.**
    * Em `BitVec` usa-se `BVAddNoOverflow(s, t, False)`, que deteta exatamente a soma sem sinal
      que não cabe em $w$ bits.
    * As outras somas não dão a volta antes de o teste detetar o erro. Enquanto não há *overflow*,
      $t = 2r+1$ e $r \le 2^{w/2}$, logo $t + 2 \le 2^{w/2+1} + 3 < 2^w$ (para $w \ge 4$).
    * Na pós-condição, $r^2$ e $(r+1)^2$ calculam-se com extensão para $2w+2$ bits (`ZeroExt`), por isso nunca dão a volta.
    * Em `Int`, o *overflow* é a condição $s + t > 2^w - 1$ e o `assume` inclui $n \le 2^w - 1$.

    **Transformador *weakest pre-condition*.** Para $Q = (Q_\ell)_\ell$, uma família de predicados indexada pelos locais:

    $$\mathsf{wp}_\ell(Q) = \bigwedge_{\ell \to \ell'} \big(\mathsf{sw}_{\ell,\ell'}(X) \to Q_{\ell'}[u_{\ell,\ell'}(X)/X]\big),
    \qquad \mathsf{wp}_{\mathit{stop}}(Q) = \mathsf{post}, \qquad \mathsf{wp}_{\mathit{error}}(Q) = \bot.$$
    """)
    return


@app.class_definition
# Estrutura de dados do CFA, parametrizada por w, B e tipo:
# "BitVec" (sem sinal), "Int" ou "BitVecSinal" (complemento para dois, extensão bónus).
class CFA:
    LOCAIS = ["system", "loop", "body", "stop", "error"]
    INICIAL = "system"
    TERMINAIS = ("stop", "error")
    GUARDAS_TXT = {
        ("system", "loop"): ("n < B", "r, s, t := 0, 1, 1"),
        ("loop", "body"): ("s ≤ n", "r, t := r+1, t+2"),
        ("loop", "stop"): ("s > n", "—"),
        ("body", "loop"): ("¬ovf(s, t)", "s := s + t"),
        ("body", "error"): ("ovf(s, t)", "—"),
    }

    def __init__(self, w, B, tipo="BitVec"):
        assert w % 2 == 0 and tipo in ("BitVec", "Int", "BitVecSinal")
        self.w, self.B, self.tipo = w, B, tipo
        self.bv = tipo != "Int"
        self.sinal = tipo == "BitVecSinal"
        self.X = self.variaveis("")       # X
        self.Xp = self.variaveis("'")     # X'
        c = self.c
        self.ramos = {   # (ℓ, ℓ') -> (guarda sw, atualização u)
            ("system", "loop"): (self.pre, lambda n, r, s, t: (n, c(0), c(1), c(1))),
            ("loop", "body"): (lambda n, r, s, t: self.le(s, n),
                               lambda n, r, s, t: (n, r + 1, s, t + 2)),
            ("loop", "stop"): (lambda n, r, s, t: self.gt(s, n),
                               lambda n, r, s, t: (n, r, s, t)),
            ("body", "loop"): (lambda n, r, s, t: z3.Not(self.ovf(s, t)),
                               lambda n, r, s, t: (n, r, s + t, t)),
            ("body", "error"): (lambda n, r, s, t: self.ovf(s, t),
                                lambda n, r, s, t: (n, r, s, t)),
        }

    # --- operações dependentes do tipo ---
    def variaveis(self, sufixo):
        nomes = [v + sufixo for v in "nrst"]
        return [z3.BitVec(x, self.w) if self.bv else z3.Int(x) for x in nomes]

    def c(self, v):
        return z3.BitVecVal(v, self.w) if self.bv else z3.IntVal(v)

    def le(self, a, b):
        return z3.ULE(a, b) if (self.bv and not self.sinal) else a <= b

    def gt(self, a, b):
        return z3.UGT(a, b) if (self.bv and not self.sinal) else a > b

    def ovf(self, s, t):
        if self.bv:  # o último argumento indica se a soma é com sinal
            return z3.Not(z3.BVAddNoOverflow(s, t, self.sinal))
        return s + t > 2**self.w - 1

    def pre(self, n, r, s, t):
        if self.sinal:  # com sinal, 0 <= n já não é trivial
            if self.B >= 2 ** (self.w - 1):
                return n >= 0
            return z3.And(n >= 0, n < self.c(self.B))
        if self.bv:  # 0 <= n é trivial; se B >= 2^w o assume é sempre verdadeiro
            return z3.BoolVal(True) if self.B >= 2**self.w else z3.ULT(n, self.c(self.B))
        return z3.And(0 <= n, n < self.B, n <= 2**self.w - 1)

    def post(self, n, r):
        if self.sinal:  # extensão com sinal e comparações com sinal
            rr, nn = z3.SignExt(self.w + 2, r), z3.SignExt(self.w + 2, n)
            return z3.And(rr * rr <= nn, nn < (rr + 1) * (rr + 1))
        if self.bv:
            rr, nn = z3.ZeroExt(self.w + 2, r), z3.ZeroExt(self.w + 2, n)
            return z3.And(z3.ULE(rr * rr, nn), z3.ULT(nn, (rr + 1) * (rr + 1)))
        return z3.And(r * r <= n, n < (r + 1) * (r + 1))

    # --- elementos do CFA pedidos em R1 ---
    def sw(self, l, l2):
        return self.ramos[(l, l2)][0]

    def u(self, l, l2):
        return self.ramos[(l, l2)][1]

    def sucessores(self, l):
        return [l2 for (l1, l2) in self.ramos if l1 == l]

    def T(self, l):
        """Relação de transição T_ℓ(X, X')."""
        X, Xp = self.X, self.Xp
        return z3.Or([z3.And(self.sw(l, l2)(*X),
                             *[xp == e for xp, e in zip(Xp, self.u(l, l2)(*X))])
                      for l2 in self.sucessores(l)])  # Or([]) = False nos terminais

    def wp(self, l, Q):
        """wp_ℓ(Q), sendo Q um dicionário local -> predicado sobre X."""
        if l == "stop":
            return self.post(self.X[0], self.X[1])
        if l == "error":
            return z3.BoolVal(False)
        X = self.X
        return z3.And([z3.Implies(self.sw(l, l2)(*X),
                                  z3.substitute(Q[l2], *list(zip(X, self.u(l, l2)(*X)))))
                       for l2 in self.sucessores(l)])


@app.cell
def _():
    # O CFA em forma de tabela.
    mo.ui.table(
        [{"ramo": f"{l} → {l2}", "guarda sw": g, "atualização": a}
         for (l, l2), (g, a) in CFA.GUARDAS_TXT.items()],
        selection=None,
    )
    return


@app.cell
def _():
    mo.md(r"""
    ## Alínea 2: sistemas de CHCs

    Os dois sistemas são **gerados automaticamente a partir do CFA**, percorrendo os ramos.

    **Orientado às pós-condições** (`chcs_pos`). $Q_\ell$ representa os estados atingíveis em $\ell$.

    $$
    \top \to Q_{system}(X) \qquad
    Q_\ell(X) \wedge \mathsf{sw}_{\ell,\ell'}(X) \to Q_{\ell'}(u_{\ell,\ell'}(X)) \qquad
    Q_{stop}(X) \wedge \neg\mathsf{post}(X) \to \bot \qquad
    Q_{error}(X) \to \bot
    $$

    **Orientado às pré-condições** (`chcs_pre`). $P_\ell$ representa os estados em $\ell$ a partir
    dos quais a especificação pode ser violada. O seu complemento $\neg P_\ell$ é uma pré-condição
    suficiente: $\neg P_\ell \Rightarrow \mathsf{wp}_\ell$.

    $$
    \neg\mathsf{post}(X) \to P_{stop}(X) \qquad
    \top \to P_{error}(X) \qquad
    \mathsf{sw}_{\ell,\ell'}(X) \wedge P_{\ell'}(u_{\ell,\ell'}(X)) \to P_\ell(X) \qquad
    P_{system}(X) \to \bot
    $$

    Escreve-se $P_\ell$ como o *complemento* da pré-condição porque o $\mathsf{wp}$ põe
    $Q_{\ell'}$ dentro de implicações. Escrito diretamente em função das pré-condições, o sistema
    não fica na forma de Horn.

    Em ambos: **`sat` ⇒ seguro e correto** (o modelo dá uma asserção por local) e
    **`unsat` ⇒ inseguro**. Neste caso, `spacer` devolve um contra-exemplo obtido por BMC.
    """)
    return


@app.cell
def _():
    # Geração dos dois sistemas de CHCs a partir do CFA.
    # Cada sistema é um dicionário com o CFA, as variáveis de predicado e uma função
    # gera(P) que produz as cláusulas para uma interpretação P: local -> (args -> BoolRef).
    # Assim, as mesmas cláusulas servem para o Spacer (P = predicados por interpretar)
    # e para validar um modelo (P = asserções devolvidas pelo Spacer).
    def _predicados(cfa, prefixo):
        sorts = [x.sort() for x in cfa.X]
        tag = f"{cfa.tipo}{cfa.w}_{cfa.B}"
        return {l: z3.Function(f"{prefixo}_{l}_{tag}", *sorts, z3.BoolSort())
                for l in CFA.LOCAIS}

    def chcs_pos(cfa):
        def gera(Q):
            X = cfa.X
            n, r, _s, _t = X
            cl = [Q("system")(*X)]
            for (l, l2) in cfa.ramos:
                cl.append(z3.Implies(z3.And(Q(l)(*X), cfa.sw(l, l2)(*X)),
                                     Q(l2)(*cfa.u(l, l2)(*X))))
            cl.append(z3.Implies(z3.And(Q("stop")(*X), z3.Not(cfa.post(n, r))), z3.BoolVal(False)))
            cl.append(z3.Implies(Q("error")(*X), z3.BoolVal(False)))
            return cl

        return {"nome": "pós", "cfa": cfa, "preds": _predicados(cfa, "Q"), "gera": gera}

    def chcs_pre(cfa):
        def gera(P):
            X = cfa.X
            n, r, _s, _t = X
            cl = [z3.Implies(z3.Not(cfa.post(n, r)), P("stop")(*X)), P("error")(*X)]
            for (l, l2) in cfa.ramos:
                cl.append(z3.Implies(z3.And(cfa.sw(l, l2)(*X), P(l2)(*cfa.u(l, l2)(*X))),
                                     P(l)(*X)))
            cl.append(z3.Implies(P("system")(*X), z3.BoolVal(False)))
            return cl

        return {"nome": "pré", "cfa": cfa, "preds": _predicados(cfa, "P"), "gera": gera}

    return chcs_pos, chcs_pre


@app.cell
def _(bmc):
    # Resolução com o Spacer e validação dos modelos.
    def valido(f, timeout_ms=60_000):
        """True se f é válida, False se tem contra-exemplo, None se desconhecido."""
        s = z3.Solver()
        s.set("timeout", timeout_ms)
        s.add(z3.Not(f))
        r = s.check()
        return True if r == z3.unsat else (False if r == z3.sat else None)

    def spacer(chcs, timeout=10):
        """Resolve o sistema com o Spacer (timeout em segundos).
        Devolve um dicionário com "res" em {"sat", "unsat", "unknown"} e:
        "modelo" (uma asserção por local) se sat; "contraexemplo" (traço BMC) se unsat.

        Usa a API Fixedpoint do Z3 com o motor Spacer. As cláusulas com cabeça ⊥ passam a
        ter cabeça Err() e pergunta-se se Err é derivável:
        Err não derivável ⇔ o sistema de CHCs tem modelo (sat)."""
        cfa, preds = chcs["cfa"], chcs["preds"]
        X = cfa.X
        fp = z3.Fixedpoint()
        fp.set(engine="spacer")
        # Desligar as transformações que eliminam predicados, para obter um invariante
        # para cada local.
        for _p in ("xform.slice", "xform.inline_linear", "xform.inline_eager"):
            try:
                fp.set(_p, False)
            except z3.Z3Exception:
                pass
        Err = z3.Function(f"Err_{chcs['nome']}_{cfa.tipo}{cfa.w}_{cfa.B}", z3.BoolSort())
        for P in preds.values():
            fp.register_relation(P)
        fp.register_relation(Err)
        fp.declare_var(*X)
        for cl in chcs["gera"](lambda l: preds[l]):
            if z3.is_app_of(cl, z3.Z3_OP_IMPLIES):
                corpo, cabeca = cl.arg(0), cl.arg(1)
                fp.add_rule(Err() if z3.is_false(cabeca) else cabeca, corpo)
            else:
                fp.add_rule(cl)  # facto
        # O Spacer nem sempre respeita timeouts; o temporizador interrompe o Z3.
        alarme = threading.Timer(timeout, z3.main_ctx().interrupt)
        t0 = time.perf_counter()
        alarme.start()
        try:
            r = fp.query(Err())
        except z3.Z3Exception as e:
            r, razao = z3.unknown, e.value
            if isinstance(razao, bytes):
                razao = razao.decode()
        else:
            razao = fp.reason_unknown() if r == z3.unknown else ""
            if isinstance(razao, bytes):
                razao = razao.decode()
        finally:
            alarme.cancel()
        dt = time.perf_counter() - t0
        if r == z3.unsat:  # Err não derivável: o sistema tem modelo
            capas = {l: fp.get_cover_delta(-1, P) for l, P in preds.items()}
            # Na capa, Var(i) representa um argumento do predicado; escolhe-se a ordem
            # dos argumentos que torna todas as cláusulas válidas.
            modelo = {l: z3.substitute_vars(e, *X) for l, e in capas.items()}
            if not valida_modelo(chcs, modelo):
                alt = {l: z3.substitute_vars(e, *reversed(X)) for l, e in capas.items()}
                if valida_modelo(chcs, alt):
                    modelo = alt
            return {"res": "sat", "modelo": modelo, "tempo": dt}
        if r == z3.sat:  # Err derivável: o sistema não tem modelo
            traco = bmc(cfa) if cfa.w <= 10 else None  # "quando possível"
            return {"res": "unsat", "contraexemplo": traco, "tempo": dt}
        return {"res": "unknown", "razao": razao, "tempo": dt}

    def valida_modelo(chcs, modelo):
        """Substitui cada incógnita pela asserção do modelo e verifica que
        todas as cláusulas ficam fórmulas válidas."""
        X = chcs["cfa"].X

        def interp(l):
            return lambda *args: z3.substitute(modelo[l], *list(zip(X, args)))

        return all(valido(cl) is True for cl in chcs["gera"](interp))

    return spacer, valida_modelo


@app.cell
def _():
    # Valores de w e timeout usados nas alíneas 2, 3, 4 e na variante com sinal.
    ws_ui = mo.ui.multiselect(options=["4", "6", "8", "10", "12"], value=["4"],
                              label="valores de w")
    timeout_ui = mo.ui.number(start=1, stop=600, value=10, label="timeout do Spacer (s)")
    mo.vstack([ws_ui, timeout_ui])
    return timeout_ui, ws_ui


@app.cell
def _(B_max, chcs_pos, chcs_pre, spacer, timeout_ui, valida_modelo, ws_ui):
    # Alínea 2: os dois sistemas, em BitVec e Int, com B = B_max(w).
    _casos = [(w, tipo, gerador)
              for w in sorted(int(x) for x in ws_ui.value)
              for tipo in ("BitVec", "Int")
              for gerador in (chcs_pos, chcs_pre)]
    _linhas = []
    for (_w, _tipo, _gerador) in mo.status.progress_bar(_casos, title="Spacer"):
        _chcs = _gerador(CFA(_w, B_max(_w), _tipo))
        _r = spacer(_chcs, timeout_ui.value)
        _linhas.append({
            "w": _w, "tipo": _tipo, "sistema": _chcs["nome"], "B": B_max(_w),
            "resultado": _r["res"] + (f" ({_r['razao']})" if _r["res"] == "unknown" else ""),
            "modelo validado?": valida_modelo(_chcs, _r["modelo"]) if _r["res"] == "sat" else "—",
            "tempo (s)": round(_r["tempo"], 3),
        })
    mo.ui.table(_linhas, selection=None)
    return


@app.cell
def _():
    mo.md(r"""
    ### Limites encontrados

    A tabela acima é recalculada a cada execução. Os tempos variam ligeiramente e, em `Int`, o
    próprio resultado pode variar, porque o Spacer usa heurísticas internas. As conclusões
    seguintes mantêm-se de uma execução para outra:

    * **`BitVec`.** Para $w$ pequeno, os dois sistemas resolvem-se e os modelos são validados.
      O domínio é finito e o Spacer trabalha com a representação em bits, pelo que o custo
      cresce rapidamente com $w$. Para $w$ maior, ou com um *timeout* curto, também em
      `BitVec` o Spacer pode dar `unknown`.
    * **Pré vs. pós.** Em `BitVec`, o sistema orientado às pré-condições foi, nas nossas
      experiências, sempre bastante mais rápido. Com $w$ a crescer, o sistema pós chega a esgotar
      o *timeout* enquanto o pré ainda responde. Por isso a alínea 3 tenta primeiro o sistema pré.
    * **`Int`.** O Spacer é pouco fiável: dá frequentemente `unknown` por esgotar o *timeout*, e
      o mesmo sistema pode umas vezes resolver-se e outras não. A causa é a pós-condição
      **não linear** ($r^2 \le n < (r+1)^2$) e o invariante de que precisa ($s = (r+1)^2$),
      porque o Spacer está preparado sobretudo para aritmética linear.
    * **Consequência.** As provas das alíneas 3 e 4 usam `BitVec`, onde as respostas são
      estáveis. O Spacer nunca dá uma resposta errada: quando responde `sat`, o modelo é
      validado; quando responde `unsat`, há um traço de erro validado. O que varia é apenas
      se consegue responder dentro do *timeout*.
    """)
    return


@app.cell
def _():
    mo.md(r"""
    ## Alínea 3: limite de segurança

    $$\texttt{B\_max}(w) = \left(2^{w/2}-1\right)^2$$

    **Justificação.** Seja $h = w/2$, logo $2^w = (2^h)^2$.

    * Depois de $k$ iterações, $r = k$, $t = 2k+1$ e $s = (k+1)^2$ (por indução).
    * A iteração $k+1$ executa-se quando $(k+1)^2 \le n$, e a soma nela vale $(k+2)^2$. Há
      *overflow* sse $(k+2)^2 \ge 2^w$, ou seja, sse $k+2 \ge 2^h$.
    * A última iteração tem $k+1 = \lfloor\sqrt n\rfloor$. Logo há *overflow* sse
      $\lfloor\sqrt n\rfloor \ge 2^h - 1$, ou seja, sse $n \ge (2^h-1)^2$.
    * Sem *overflow*, o ciclo termina com $r = \lfloor\sqrt n\rfloor$ e a pós-condição verifica-se.

    Assim, com $B = \texttt{B\_max}(w)$ o local `error` é inacessível. Com $B+1$, a entrada
    $n = \texttt{B\_max}(w)$ leva a `error`.

    **Provas para cada $w$:**
    * **Segurança com $B$:** o sistema de CHCs tem modelo, e o modelo é validado. Tenta-se
      primeiro o sistema pré, que nas experiências da alínea 2 foi o mais rápido em `BitVec`,
      e, se este não responder, o sistema pós (função `resolve`).
    * **Insegurança com $B+1$:** o sistema não tem modelo, e há um traço concreto até `error`,
      obtido por BMC e validado contra o CFA.
    """)
    return


@app.cell
def _():
    # Fórmula deduzida na alínea 3 e execução direta do programa (oráculo dos testes).
    def B_max(w):
        assert w % 2 == 0, "w tem de ser par"
        return (2 ** (w // 2) - 1) ** 2

    def executa(n, w):
        """Devolve ("ok", r) ou ("overflow", r)."""
        mask = (1 << w) - 1
        r, s, t = 0, 1, 1
        while s <= n:
            r, t = (r + 1) & mask, (t + 2) & mask
            if s + t > mask:
                return "overflow", r
            s = s + t
        return "ok", r

    return B_max, executa


@app.cell
def _(B_max, executa):
    # Teste exaustivo: todos os 0 <= n < 2^w, para w = 2, 4, ..., 12.
    _linhas = []
    for _w in range(2, 13, 2):
        _res = [executa(_n, _w) for _n in range(2**_w)]
        _ok_isqrt = all(r == math.isqrt(n) for n, (e, r) in enumerate(_res) if e == "ok")
        _menor = next(n for n, (e, _) in enumerate(_res) if e == "overflow")
        _linhas.append({"w": _w, "resultado = isqrt(n) sem overflow?": _ok_isqrt,
                        "menor n com overflow": _menor, "B_max(w)": B_max(_w),
                        "consistente?": _menor == B_max(_w)})
    mo.ui.table(_linhas, selection=None)
    return


@app.cell
def _():
    # BMC sobre o CFA e validação de traços.
    def bmc(cfa, K=None):
        """Procura um traço de K passos, a partir de system, que termine em error."""
        if K is None:
            K = 2 * 2 ** (cfa.w // 2) + 4  # 1 passo inicial + 2 por iteração + margem
        idx = {l: i for i, l in enumerate(CFA.LOCAIS)}
        pc = [z3.Int(f"pc_{i}") for i in range(K + 1)]
        V = [cfa.variaveis(f"_{i}") for i in range(K + 1)]
        s = z3.Solver()
        s.add(pc[0] == idx[CFA.INICIAL])
        for i in range(K):
            X, Y = V[i], V[i + 1]
            opcoes = [z3.And(pc[i] == idx[l], cfa.sw(l, l2)(*X), pc[i + 1] == idx[l2],
                             *[y == e for y, e in zip(Y, cfa.u(l, l2)(*X))])
                      for (l, l2) in cfa.ramos]
            opcoes += [z3.And(pc[i] == idx[l], pc[i + 1] == idx[l],
                              *[y == x for y, x in zip(Y, X)]) for l in CFA.TERMINAIS]
            s.add(z3.Or(opcoes))
        s.add(pc[K] == idx["error"])
        if s.check() != z3.sat:
            return None
        m = s.model()
        ev = lambda v: m.eval(v, model_completion=True).as_long()
        traco = []
        for i in range(K + 1):
            traco.append({"local": CFA.LOCAIS[ev(pc[i])],
                          **{nome: ev(v) for nome, v in zip("nrst", V[i])}})
            if traco[-1]["local"] == "error":
                break
        return traco

    def valida_traco(cfa, traco):
        """Verifica que o traço começa em system, respeita guardas e atualizações
        do CFA em cada passo e termina em error."""
        if not traco or traco[0]["local"] != CFA.INICIAL or traco[-1]["local"] != "error":
            return False
        for a, b in zip(traco, traco[1:]):
            if (a["local"], b["local"]) not in cfa.ramos:
                return False
            Xa = [cfa.c(a[v]) for v in "nrst"]
            Xb = [cfa.c(b[v]) for v in "nrst"]
            if not z3.is_true(z3.simplify(cfa.sw(a["local"], b["local"])(*Xa))):
                return False
            if not all(z3.is_true(z3.simplify(e == y))
                       for e, y in zip(cfa.u(a["local"], b["local"])(*Xa), Xb)):
                return False
        return True

    return bmc, valida_traco


@app.cell
def _(chcs_pos, chcs_pre, spacer):
    # Resolve o sistema de um CFA tentando primeiro o sistema pré (nas experiências da
    # alínea 2 foi o mais rápido em BitVec) e, se este não responder, o sistema pós.
    def resolve(cfa, timeout):
        for gerador in (chcs_pre, chcs_pos):
            chcs = gerador(cfa)
            r = spacer(chcs, timeout)
            if r["res"] != "unknown":
                break
        return chcs, r

    return (resolve,)


@app.cell
def _(B_max, bmc, resolve, timeout_ui, valida_modelo, valida_traco, ws_ui):
    # Alínea 3: segurança com B_max(w) e insegurança com B_max(w)+1 (BitVec).
    _linhas = []
    for _w in mo.status.progress_bar(sorted(int(x) for x in ws_ui.value), title="Alínea 3"):
        _chcs, _r = resolve(CFA(_w, B_max(_w)), timeout_ui.value)
        _cfa_ins = CFA(_w, B_max(_w) + 1)
        _chcs2, _r2 = resolve(_cfa_ins, timeout_ui.value)
        _traco = _r2.get("contraexemplo") or bmc(_cfa_ins)
        _linhas.append({
            "w": _w, "B": B_max(_w),
            "B: Spacer": f"{_r['res']} (sistema {_chcs['nome']})",
            "B: modelo validado?": valida_modelo(_chcs, _r["modelo"]) if _r["res"] == "sat" else "—",
            "B+1: Spacer": f"{_r2['res']} (sistema {_chcs2['nome']})",
            "B+1: traço válido até error?": valida_traco(_cfa_ins, _traco),
            "B+1: n do traço": _traco[0]["n"] if _traco else "—",
        })
    mo.ui.table(_linhas, selection=None)
    return


@app.cell
def _():
    mo.md(r"""
    ## Alínea 4: terminação

    **Função de *ranking*:** $\rho(X) = n - s$, no local `loop`. Em `BitVec` calcula-se com
    extensão para $w+2$ bits e comparação com sinal, para que $n - s$ não dê a volta.

    Verifica-se, para todo o estado acessível de `loop` em que a guarda $s \le n$ é verdadeira:
    * $\rho(X) \ge 0$;
    * $\rho(X'') < \rho(X)$, sendo $X''$ o estado depois de uma iteração completa
      (`loop → body → loop`).

    A verificação faz-se com CHCs. Às cláusulas de acessibilidade do CFA (as de `chcs_pos`) juntam-se
    as duas condições acima como cláusulas com cabeça $\bot$. O Spacer encontra o invariante de
    `loop` necessário, por exemplo $t \ge 1$. Usa-se $B = 2^w$, isto é, **qualquer** entrada
    $n \in [0, 2^w-1]$.

    **Porque é que isto garante a terminação.** O único ciclo do CFA é `loop → body → loop`.
    Uma execução infinita teria de passar infinitas vezes por esse ciclo. Pelas duas condições,
    $\rho$ seria então uma sucessão infinita estritamente decrescente de inteiros $\ge 0$, o que é
    impossível. As iterações em que há *overflow* vão para `error`, que é terminal: também acabam.
    """)
    return


@app.cell
def _():
    # Função de ranking e sistema de CHCs para a terminação.
    def rho(cfa, X):
        n, _r, s, _t = X
        if cfa.sinal:
            return z3.SignExt(2, n) - z3.SignExt(2, s)
        if cfa.bv:
            return z3.ZeroExt(2, n) - z3.ZeroExt(2, s)  # comparações com sinal em w+2 bits
        return n - s

    def chcs_ranking(cfa):
        def gera(Q):
            X = cfa.X
            cl = [Q("system")(*X)]
            for (l, l2) in cfa.ramos:  # acessibilidade (como em chcs_pos)
                cl.append(z3.Implies(z3.And(Q(l)(*X), cfa.sw(l, l2)(*X)),
                                     Q(l2)(*cfa.u(l, l2)(*X))))
            g1 = cfa.sw("loop", "body")(*X)
            X1 = cfa.u("loop", "body")(*X)
            g2 = cfa.sw("body", "loop")(*X1)
            X2 = cfa.u("body", "loop")(*X1)
            zero = z3.BitVecVal(0, cfa.w + 2) if cfa.bv else z3.IntVal(0)
            cl.append(z3.Implies(z3.And(Q("loop")(*X), g1, rho(cfa, X) < zero),
                                 z3.BoolVal(False)))
            cl.append(z3.Implies(z3.And(Q("loop")(*X), g1, g2, rho(cfa, X2) >= rho(cfa, X)),
                                 z3.BoolVal(False)))
            return cl

        sorts = [x.sort() for x in cfa.X]
        tag = f"{cfa.tipo}{cfa.w}"
        preds = {l: z3.Function(f"R_{l}_{tag}", *sorts, z3.BoolSort()) for l in CFA.LOCAIS}
        return {"nome": "ranking", "cfa": cfa, "preds": preds, "gera": gera}

    return (chcs_ranking,)


@app.cell
def _(chcs_ranking, spacer, timeout_ui, valida_modelo, ws_ui):
    # Alínea 4: verificação da função de ranking com o Spacer (B = 2^w: qualquer n).
    _linhas = []
    _casos = [(w, tipo) for w in sorted(int(x) for x in ws_ui.value) for tipo in ("BitVec", "Int")]
    for (_w, _tipo) in mo.status.progress_bar(_casos, title="Alínea 4"):
        _chcs = chcs_ranking(CFA(_w, 2**_w, _tipo))
        _r = spacer(_chcs, timeout_ui.value)
        _linhas.append({
            "w": _w, "tipo": _tipo, "resultado": _r["res"],
            "modelo validado?": valida_modelo(_chcs, _r["modelo"]) if _r["res"] == "sat" else "—",
            "invariante de loop": str(_r["modelo"]["loop"]) if _r["res"] == "sat" else "—",
            "tempo (s)": round(_r["tempo"], 3),
        })
    mo.ui.table(_linhas, selection=None)
    return


@app.cell
def _():
    mo.md(r"""
    ## Extensão opcional: variante com sinal

    Com inteiros **com sinal** de $w$ bits (complemento para dois), os valores estão em
    $[-2^{w-1},\, 2^{w-1}-1]$. O programa e o raciocínio da alínea 3 são os mesmos; muda apenas
    o limite do *overflow*, que passa de $2^w$ para $2^{w-1}$.

    Há *overflow* sse $(\lfloor\sqrt n\rfloor + 1)^2 \ge 2^{w-1}$. Como $w$ é par, $2^{w-1}$
    **não é um quadrado perfeito**, por isso já não se pode escrever $2^{w-1} = (2^h)^2$. Seja
    $m$ o maior inteiro com $m^2 < 2^{w-1}$, isto é, $m = \lfloor\sqrt{2^{w-1}-1}\rfloor$.
    Então há *overflow* sse $n \ge m^2$, logo

    $$\texttt{B\_max\_sinal}(w) = \left\lfloor\sqrt{2^{w-1}-1}\right\rfloor^2.$$

    É aproximadamente metade de $\texttt{B\_max}(w)$, porque se perde um bit de magnitude
    ($\sqrt{2^{w-1}} = \sqrt{2^w}/\sqrt 2$).

    **O que muda no código.** Só o tipo `"BitVecSinal"` do `CFA`: comparações com sinal,
    `BVAddNoOverflow(s, t, True)`, o `assume` passa a incluir $0 \le n$ (deixa de ser trivial)
    e a pós-condição usa `SignExt`. Os sistemas de CHCs, o Spacer, o BMC e as validações são
    reutilizados sem alterações.
    """)
    return


@app.cell
def _(B_max):
    # Bónus: fórmula para inteiros com sinal e teste exaustivo.
    def B_max_sinal(w):
        assert w % 2 == 0, "w tem de ser par"
        return math.isqrt(2 ** (w - 1) - 1) ** 2

    def executa_sinal(n, w):
        """Execução direta com inteiros com sinal: overflow quando s + t > 2^(w-1) - 1."""
        maximo = 2 ** (w - 1) - 1
        r, s, t = 0, 1, 1
        while s <= n:
            r, t = r + 1, t + 2
            if s + t > maximo:
                return "overflow", r
            s = s + t
        return "ok", r

    _linhas = []
    for _w in range(2, 13, 2):
        _res = [executa_sinal(_n, _w) for _n in range(2 ** (_w - 1))]  # todos os n >= 0
        _menor = next(n for n, (e, _) in enumerate(_res) if e == "overflow")
        _linhas.append({
            "w": _w,
            "resultado = isqrt(n) sem overflow?":
                all(r == math.isqrt(n) for n, (e, r) in enumerate(_res) if e == "ok"),
            "menor n com overflow": _menor,
            "B_max_sinal(w)": B_max_sinal(_w),
            "consistente?": _menor == B_max_sinal(_w),
            "B_max(w) sem sinal": B_max(_w),
        })
    mo.ui.table(_linhas, selection=None)
    return (B_max_sinal,)


@app.cell
def _(
    B_max_sinal,
    bmc,
    resolve,
    timeout_ui,
    valida_modelo,
    valida_traco,
    ws_ui,
):
    # Bónus: segurança com B_max_sinal(w) e insegurança com B_max_sinal(w)+1.
    _linhas = []
    for _w in mo.status.progress_bar(sorted(int(x) for x in ws_ui.value), title="Com sinal"):
        _B = B_max_sinal(_w)
        _chcs, _r = resolve(CFA(_w, _B, "BitVecSinal"), timeout_ui.value)
        _cfa_ins = CFA(_w, _B + 1, "BitVecSinal")
        _chcs2, _r2 = resolve(_cfa_ins, timeout_ui.value)
        _traco = _r2.get("contraexemplo") or bmc(_cfa_ins)
        _linhas.append({
            "w": _w, "B": _B,
            "B: Spacer": f"{_r['res']} (sistema {_chcs['nome']})",
            "B: modelo validado?": valida_modelo(_chcs, _r["modelo"]) if _r["res"] == "sat" else "—",
            "B+1: Spacer": f"{_r2['res']} (sistema {_chcs2['nome']})",
            "B+1: traço válido até error?": valida_traco(_cfa_ins, _traco) if _traco else "—",
            "B+1: n do traço": _traco[0]["n"] if _traco else "—",
        })
    mo.ui.table(_linhas, selection=None)
    return


@app.cell
def _():
    mo.md(r"""
    ## Uso de LLM

    Neste trabalho utilizámos um LLM (Claude, da Anthropic) como apoio.

    **Utilização mais extensa**, nas partes mais difíceis do trabalho:
    * **Resolução com o Spacer** (função `spacer`): uso da API `Fixedpoint` do Z3 (cláusulas
      com cabeça $\bot$ convertidas em regras com cabeça `Err()`), desativação das opções
      `xform.*` para obter um invariante por local, interrupção por *timeout* com
      `threading.Timer` e extração do modelo com `get_cover_delta` e `substitute_vars`.
    * **Sistema de CHCs orientado às pré-condições** (`chcs_pre`): formulação através do
      complemento $P_\ell$ da pré-condição, para que o sistema fique na forma de Horn.
    * **Codificação do *overflow* e das larguras de bits**: `BVAddNoOverflow`, extensões
      `ZeroExt`/`SignExt` na pós-condição e escolha entre comparações com e sem sinal.
    * **Terminação** (`rho`, `chcs_ranking`): função de *ranking* em $w+2$ bits e codificação
      das condições de *ranking* como CHCs, compondo a iteração `loop → body → loop`.

    **Utilização pontual**, em certas partes do restante código: estrutura da classe `CFA`,
    validação de modelos (`valida_modelo`), BMC e validação de traços (`bmc`, `valida_traco`),
    dedução de `B_max` e `B_max_sinal`, testes exaustivos e células de apresentação.
    """)
    return


if __name__ == "__main__":
    app.run()
