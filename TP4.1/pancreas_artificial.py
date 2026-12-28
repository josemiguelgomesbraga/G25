# /// script
# requires-python = ">=3.14"
# dependencies = [
#     "marimo>=0.24.2",
#     "pysmt",
#     "z3-solver",
# ]
# ///

import marimo

__generated_with = "0.25.2"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo
    import time
    from fractions import Fraction
    from pysmt.shortcuts import (
        Symbol, Real, Int, And, Or, Not, Implies, Equals,
        LE, LT, GE, GT, Plus, Minus, Times, Ite, Solver,
    )
    from pysmt.typing import REAL, INT

    # Os modos são inteiros 0..3.
    BASAL, BOLUS, SUSP, ALARME = 0, 1, 2, 3
    NOMES = {BASAL: "BASAL", BOLUS: "BOLUS", SUSP: "SUSP", ALARME: "ALARME"}

    def R(x):
        """Constante real exata. Recebe Fraction, int ou str, nunca float."""
        return Real(Fraction(x))

    def tick(b):
        return "✔" if b else "✘"


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # TP4 · Exercício 1: Pâncreas artificial

    **Grupo 25**

    > Parte do código foi escrita em diálogo com um assistente LLM (Claude), e foi revista e testada pelo grupo.

    ## Problema

    Uma bomba de insulina é controlada por um sensor de glicose que é lido de $\Delta = 10$ em $\Delta = 10$ minutos.
    O controlador decide com base na **glicose prevista** $G_p = G - \frac{a}{b} I$ e tem quatro modos
    (BASAL, BOLUS, SUSP e ALARME). A entrada de glicose $r \in [0, r_{max}]$ é não determinista.
    Modela-se o sistema como um **autómato híbrido**, codifica-se como **FOTS** em pySMT
    e verifica-se com BMC, $k$-indução e um invariante indutivo.

    ## Abordagem e correspondência com os requisitos

    | Requisito | Onde está |
    |---|---|
    | R1 · FOTS $\langle X, I, T \rangle$ (alíneas 1 e 2) | `cria_modelo(P)`, que devolve um objeto `FOTS` com os métodos `X(i)`, `I(X)` e `T(X, Xp)` |
    | R2 · BMC (alínea 3) | `bmc(modelo, prop, K)` |
    | R3 · $k$-indução e invariante (alínea 4) | `k_inducao(modelo, prop, k)`, `e_invariante(modelo, inv, prop)` e `invariante(P)` |
    | R4 · vivacidade limitada (alínea 5) | `vivacidade(modelo, inicio)` |
    | R5 · contraexemplo (alínea 6) | célula da alínea 6 |
    | Testes | `valida_traco(P, traco)` e as células de teste de cada alínea |
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 1: o autómato híbrido

    **Variáveis.** $G$ (glicose), $I$ (insulina ativa), $t$ (relógio do modo) e $r$ (entrada de glicose).

    **Fluxos.** Em todos os modos $\dot G = r - aI$, $\dot I = u - bI$ e $\dot t = 1$. O que muda de modo
    para modo é a taxa de infusão $u$: $u_b$ em BASAL, $u_B$ em BOLUS e $0$ em SUSP.

    **Transições urgentes e invariantes.** As transições discretas são urgentes, por isso o **invariante de cada
    modo é a negação das guardas de saída**. O tempo só avança quando nenhuma guarda está ativa.
    Por exemplo, em BASAL o invariante é $G_p \ge L_s \wedge G \le 180$. Em todos os modos acresce $50 \le G \le 300$,
    pois fora desse intervalo a guarda do ALARME está ativa.

    **Resets.** $t := 0$ ao entrar em SUSP (vindo de BASAL ou de BOLUS) e ao entrar em BOLUS. As restantes transições
    não alteram $t$. O modo ALARME é absorvente.
    """)
    return


@app.cell(hide_code=True)
def _():
    _svg = """<svg viewBox="0 0 900 660" xmlns="http://www.w3.org/2000/svg" font-family="sans-serif" font-size="13" style="max-width:900px;width:100%">
<defs>
<marker id="seta" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" fill="currentColor"/></marker>
</defs>
<g fill="none" stroke="currentColor" stroke-width="1.5">
<rect x="40" y="60" width="300" height="170" rx="12"/>
<rect x="560" y="60" width="300" height="170" rx="12"/>
<rect x="300" y="350" width="300" height="140" rx="12"/>
<rect x="300" y="560" width="300" height="70" rx="12" stroke-width="3"/>
</g>
<g fill="currentColor">
<text x="190" y="84" text-anchor="middle" font-size="16" font-weight="bold">BASAL</text>
<text x="55" y="110">dG/dt = r − a·I</text>
<text x="55" y="130">dI/dt = u_b − b·I   (u_b = 1)</text>
<text x="55" y="150">dt/dt = 1</text>
<text x="55" y="178" font-weight="bold">inv:</text>
<text x="55" y="198">G_p ≥ L_s  ∧  G ≤ 180</text>
<text x="55" y="218">∧  50 ≤ G ≤ 300</text>

<text x="710" y="84" text-anchor="middle" font-size="16" font-weight="bold">BOLUS</text>
<text x="575" y="110">dG/dt = r − a·I</text>
<text x="575" y="130">dI/dt = u_B − b·I   (u_B = 3)</text>
<text x="575" y="150">dt/dt = 1</text>
<text x="575" y="178" font-weight="bold">inv:</text>
<text x="575" y="198">G_p ≥ L_s  ∧  t &lt; T_B  ∧  G &gt; 140</text>
<text x="575" y="218">∧  50 ≤ G ≤ 300</text>

<text x="450" y="374" text-anchor="middle" font-size="16" font-weight="bold">SUSP</text>
<text x="315" y="400">dG/dt = r − a·I</text>
<text x="315" y="420">dI/dt = 0 − b·I   (u = 0)</text>
<text x="315" y="440">dt/dt = 1</text>
<text x="315" y="466" font-weight="bold">inv:</text>
<text x="360" y="466">(G ≤ 100  ∨  t &lt; T_S)  ∧  50 ≤ G ≤ 300</text>

<text x="450" y="590" text-anchor="middle" font-size="16" font-weight="bold">ALARME</text>
<text x="450" y="612" text-anchor="middle">modo absorvente (o estado não muda)</text>
</g>
<g fill="none" stroke="currentColor" stroke-width="1.8" marker-end="url(#seta)">
<path d="M340,112 L560,112"/>
<path d="M560,184 L340,184"/>
<path d="M170,230 L170,420 L300,420"/>
<path d="M730,230 L730,420 L600,420"/>
<path d="M330,350 L330,230"/>
<path d="M450,490 L450,560"/>
<path d="M90,25 L90,60"/>
</g>
<g fill="none" stroke="currentColor" stroke-width="1.5" stroke-dasharray="6 4" marker-end="url(#seta)">
<path d="M70,230 L70,595 L300,595"/>
<path d="M830,230 L830,595 L600,595"/>
</g>
<g fill="currentColor" font-size="12">
<text x="450" y="100" text-anchor="middle">G &gt; 180 ∧ G_p ≥ L_s</text>
<text x="450" y="124" text-anchor="middle">reset: t := 0</text>
<text x="450" y="176" text-anchor="middle">t ≥ T_B  ∨  G ≤ 140</text>
<text x="450" y="200" text-anchor="middle">(sem reset)</text>
<text x="178" y="290">G_p &lt; L_s</text>
<text x="178" y="308">reset: t := 0</text>
<text x="738" y="290">G_p &lt; L_s</text>
<text x="738" y="308">reset: t := 0</text>
<text x="338" y="285">G &gt; 100 ∧ t ≥ T_S</text>
<text x="338" y="303">(sem reset)</text>
<text x="458" y="530">G &lt; 50 ∨ G &gt; 300</text>
<text x="78" y="560">G &lt; 50 ∨ G &gt; 300</text>
<text x="822" y="560" text-anchor="end">G &lt; 50 ∨ G &gt; 300</text>
<text x="100" y="42">início: BASAL, t = 0, G ∈ [100,180], I ∈ [0,20]</text>
</g>
</svg>
"""
    mo.Html(_svg)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    O diagrama mostra os quatro modos com fluxos e invariantes, as guardas e os resets nas setas, e o estado inicial.
    As setas a tracejado indicam que o ALARME é alcançável a partir de qualquer modo.

    **Lema (evolução da glicose prevista).** Num passo temporizado,

    $$G_p' = G_p + \Delta\left(r - \tfrac{a}{b}\,u\right).$$

    De facto,
    $G_p' = G + \Delta(r - aI) - \tfrac{a}{b}\big(I + \Delta(u - bI)\big) = G - \tfrac{a}{b}I + \Delta r - \Delta a I - \tfrac{a}{b}\Delta u + \Delta a I$,
    e os termos em $\Delta a I$ cancelam-se. Com $\frac{a}{b} = 0{,}4$ e $\Delta = 10$, a variação de $G_p$ por passo é:

    | modo | $u$ | variação $G_p' - G_p$ |
    |---|---|---|
    | BASAL | $1$ | entre $-4$ e $+8$ |
    | BOLUS | $3$ | entre $-12$ e $0$ |
    | SUSP | $0$ | entre $0$ e $+12$ |

    Este lema é a chave do invariante da alínea 4.
    """)
    return


@app.cell
def _():
    # Parâmetros exatos (racionais), como pedido nas notas técnicas.
    P0 = {
        "D": Fraction(10),        # Δ, período de amostragem (min)
        "a": Fraction("0.02"),
        "b": Fraction("0.05"),    # por minuto
        "ub": Fraction(1),        # infusão basal u_b (U/min)
        "uB": Fraction(3),        # infusão de bolus u_B (U/min)
        "rmax": Fraction("1.2"),  # r_max (mg/dL/min)
        "Ls": Fraction(90),       # limiar de suspensão L_s (mg/dL)
        "TB": Fraction(30),       # duração do bolus T_B (min)
        "TS": Fraction(30),       # duração mínima da suspensão T_S (min)
    }
    mo.ui.table(
        [{"parâmetro": k, "valor": f"{float(v):g}"} for k, v in P0.items()],
        selection=None,
    )
    return (P0,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Os parâmetros são guardados como `Fraction`, e as constantes passam a `Real(Fraction(...))`. Assim o *solver* recebe
    racionais exatos (por exemplo $\frac{1}{50}$) e não a expansão binária de um `float`.
    Para mudar um parâmetro (alínea 6) basta alterar este dicionário e chamar `cria_modelo` de novo.
    """)
    return


@app.cell
def _():
    class FOTS:
        """FOTS ⟨X, I, T⟩ do pâncreas artificial.

        Um estado X = (m, G, I, t, r): modo (Int, 0..3), glicose, insulina ativa e
        relógio do modo (Real), e a entrada de glicose r que o próximo passo
        temporizado vai usar (Real, em [0, r_max]).
        """

        def __init__(self, P):
            self.P = dict(P)
            self.Q = self.P["a"] / self.P["b"]  # a/b

        # --- variáveis de estado ---------------------------------------
        def X(self, i):
            """i-ésima cópia das variáveis de estado."""
            return {
                "m": Symbol(f"m_{i}", INT),
                "G": Symbol(f"G_{i}", REAL),
                "I": Symbol(f"I_{i}", REAL),
                "t": Symbol(f"t_{i}", REAL),
                "r": Symbol(f"r_{i}", REAL),
            }

        def modo(self, X, k):
            return Equals(X["m"], Int(k))

        def Gp(self, X):
            """Glicose prevista G_p = G - (a/b) I."""
            return Minus(X["G"], Times(R(self.Q), X["I"]))

        def dom(self, X):
            """Domínio: modo em 0..3 e r em [0, r_max]."""
            return And(GE(X["m"], Int(0)), LE(X["m"], Int(3)),
                       GE(X["r"], R(0)), LE(X["r"], R(self.P["rmax"])))

        # --- guardas das transições discretas --------------------------
        def guardas(self, X):
            """Nome da transição -> guarda (já inclui o modo de origem)."""
            P = self.P
            G, t, gp = X["G"], X["t"], self.Gp(X)
            return {
                "BASAL→SUSP": And(self.modo(X, BASAL), LT(gp, R(P["Ls"]))),
                "BASAL→BOLUS": And(self.modo(X, BASAL), GT(G, R(180)), GE(gp, R(P["Ls"]))),
                "BOLUS→SUSP": And(self.modo(X, BOLUS), LT(gp, R(P["Ls"]))),
                "BOLUS→BASAL": And(self.modo(X, BOLUS), Or(GE(t, R(P["TB"])), LE(G, R(140)))),
                "SUSP→BASAL": And(self.modo(X, SUSP), GT(G, R(100)), GE(t, R(P["TS"]))),
                "→ALARME": And(Not(self.modo(X, ALARME)), Or(LT(G, R(50)), GT(G, R(300)))),
            }

        def ativa(self, X):
            """Alguma guarda discreta está ativa: o tempo não pode avançar."""
            return Or(*self.guardas(X).values())

        # --- transições -------------------------------------------------
        def nao_temporizadas(self, X, Xp):
            """Transições não temporizadas (mudança de modo), por nome."""
            g = self.guardas(X)
            mant = [Equals(Xp[c], X[c]) for c in ("G", "I", "r")]
            reset = Equals(Xp["t"], R(0))
            igual_t = Equals(Xp["t"], X["t"])

            def muda(nome, destino, t_novo):
                return And(g[nome], self.modo(Xp, destino), t_novo, *mant)

            return {
                "BASAL→SUSP": muda("BASAL→SUSP", SUSP, reset),
                "BASAL→BOLUS": muda("BASAL→BOLUS", BOLUS, reset),
                "BOLUS→SUSP": muda("BOLUS→SUSP", SUSP, reset),
                "BOLUS→BASAL": muda("BOLUS→BASAL", BASAL, igual_t),
                "SUSP→BASAL": muda("SUSP→BASAL", BASAL, igual_t),
                "→ALARME": muda("→ALARME", ALARME, igual_t),
                "ALARME absorvente": And(self.modo(X, ALARME), self.modo(Xp, ALARME), igual_t, *mant),
            }

        def temporizada(self, X, Xp):
            """Um passo de Euler de duração Δ. Só é possível sem guardas ativas (urgência)."""
            P = self.P
            u = Ite(self.modo(X, BASAL), R(P["ub"]),
                    Ite(self.modo(X, BOLUS), R(P["uB"]), R(0)))
            dG = Times(R(P["D"]), Minus(X["r"], Times(R(P["a"]), X["I"])))
            dI = Times(R(P["D"]), Minus(u, Times(R(P["b"]), X["I"])))
            return And(
                Not(self.modo(X, ALARME)),
                Not(self.ativa(X)),
                Equals(Xp["m"], X["m"]),
                Equals(Xp["G"], Plus(X["G"], dG)),
                Equals(Xp["I"], Plus(X["I"], dI)),
                Equals(Xp["t"], Plus(X["t"], R(P["D"]))),
            )

        # --- predicado inicial e relação de transição --------------------
        def I(self, X):
            """Estado inicial: BASAL, t = 0, G em [100, 180] e I em [0, 20]."""
            return And(self.dom(X), self.modo(X, BASAL), Equals(X["t"], R(0)),
                       GE(X["G"], R(100)), LE(X["G"], R(180)),
                       GE(X["I"], R(0)), LE(X["I"], R(20)))

        def T(self, X, Xp):
            """T(X, X'): disjunção das transições não temporizadas e da temporizada."""
            return And(self.dom(X), self.dom(Xp),
                       Or(*self.nao_temporizadas(X, Xp).values(), self.temporizada(X, Xp)))

    def cria_modelo(P):
        """R1: recebe o dicionário de parâmetros e devolve o FOTS ⟨X, I, T⟩."""
        return FOTS(P)

    return FOTS, cria_modelo


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 2: codificação como FOTS em pySMT

    **Estado.** $X = (m, G, I, t, r)$, com o modo $m \in \{0,1,2,3\}$ codificado como inteiro (BASAL, BOLUS, SUSP, ALARME)
    e as restantes variáveis reais. A entrada $r$ do estado é a que o passo temporizado seguinte vai usar. Como
    $r \in [0, r_{max}]$ faz parte do domínio de cada estado, cada passo temporizado escolhe um novo $r$ qualquer
    nesse intervalo, e isso dá o não determinismo pedido.

    **Relação de transição.** $T(X, X')$ é uma disjunção de:
    * **transições não temporizadas** (uma por aresta do autómato): a guarda vale em $X$, o modo muda,
      $t$ é reposto a $0$ quando o autómato o pede e $G, I, r$ ficam iguais;
    * **a transição temporizada**: um passo de Euler, $G' = G + \Delta(r - aI)$, $I' = I + \Delta(u - bI)$ e $t' = t + \Delta$,
      com $u$ escolhido pelo modo.

    **Urgência.** A transição temporizada exige $\neg\,\mathsf{ativa}(X)$, isto é, nenhuma guarda discreta está ativa
    no estado de partida. Assim, enquanto uma guarda estiver ativa só as transições discretas são possíveis.

    O modo ALARME é absorvente: o único passo possível mantém o estado. Isto evita estados sem sucessor.
    """)
    return


@app.cell
def _(P0, cria_modelo):
    # Exemplo: o modelo com os parâmetros por omissão e as suas guardas.
    M0 = cria_modelo(P0)
    _X = M0.X(0)
    mo.vstack([
        mo.md("**Predicado inicial** $I(X_0)$:"),
        mo.md(f"```\n{M0.I(_X).serialize()}\n```"),
        mo.md("**Guardas** das transições discretas, em $X_0$:"),
        mo.ui.table(
            [{"transição": n, "guarda": g.serialize()} for n, g in M0.guardas(_X).items()],
            selection=None,
        ),
    ])
    return (M0,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    O objeto `M0` é o FOTS com os parâmetros do enunciado: `M0.X(i)` cria a $i$-ésima cópia das variáveis,
    `M0.I(X)` é o predicado inicial e `M0.T(X, Xp)` é a relação de transição. As guardas acima são as do autómato
    (por exemplo $G_p < L_s$ escreve-se como $G - \frac{2}{5} I < 90$).
    """)
    return


@app.cell
def _():
    # Semântica concreta (Fractions), escrita à parte do SMT: serve para validar traços.
    def gp_num(P, e):
        return e["G"] - P["a"] / P["b"] * e["I"]

    def discretas_num(P, e):
        """Sucessores do estado concreto e (dict) por transições não temporizadas."""
        m, G, t = e["m"], e["G"], e["t"]
        gp = gp_num(P, e)
        if m == ALARME:
            return [dict(e)]
        out = []
        if G < 50 or G > 300:
            out.append({**e, "m": ALARME})
        if m == BASAL:
            if gp < P["Ls"]:
                out.append({**e, "m": SUSP, "t": Fraction(0)})
            if G > 180 and gp >= P["Ls"]:
                out.append({**e, "m": BOLUS, "t": Fraction(0)})
        elif m == BOLUS:
            if gp < P["Ls"]:
                out.append({**e, "m": SUSP, "t": Fraction(0)})
            if t >= P["TB"] or G <= 140:
                out.append({**e, "m": BASAL})
        elif m == SUSP:
            if G > 100 and t >= P["TS"]:
                out.append({**e, "m": BASAL})
        return out

    def temporizada_num(P, e, r_novo):
        """Passo de Euler a partir de e (sem verificar a urgência)."""
        u = {BASAL: P["ub"], BOLUS: P["uB"]}.get(e["m"], Fraction(0))
        return {
            "m": e["m"],
            "G": e["G"] + P["D"] * (e["r"] - P["a"] * e["I"]),
            "I": e["I"] + P["D"] * (u - P["b"] * e["I"]),
            "t": e["t"] + P["D"],
            "r": r_novo,
        }

    def valida_traco(P, traco, inicial=True):
        """Devolve (ok, mensagem). Verifica que o traço é um traço do FOTS:
        (1) começa num estado inicial (se inicial=True); (2) todos os estados estão no domínio;
        (3) cada passo é uma transição não temporizada ou temporizada;
        (4) nenhuma transição temporizada parte de um estado com guarda ativa."""
        if not traco:
            return False, "traço vazio"
        e0 = traco[0]
        if inicial and not (e0["m"] == BASAL and e0["t"] == 0
                            and 100 <= e0["G"] <= 180 and 0 <= e0["I"] <= 20):
            return False, "o primeiro estado não é inicial"
        for i, e in enumerate(traco):
            if not (e["m"] in NOMES and 0 <= e["r"] <= P["rmax"]):
                return False, f"o estado {i} está fora do domínio"
        for i, (a, b) in enumerate(zip(traco, traco[1:])):
            if b in discretas_num(P, a):
                continue
            if a["m"] != ALARME and b == temporizada_num(P, a, b["r"]):
                if discretas_num(P, a):
                    return False, f"passo {i}: transição temporizada com guarda ativa"
                continue
            return False, f"passo {i}: não satisfaz T"
        return True, "ok"

    def mostra(P, traco):
        """Traço em forma de tabela: modo, G, I, t, r e G_p em cada passo."""
        return [
            {
                "passo": i,
                "modo": NOMES[e["m"]],
                "G": round(float(e["G"]), 3),
                "I": round(float(e["I"]), 3),
                "t": float(e["t"]),
                "r": round(float(e["r"]), 3),
                "G_p": round(float(gp_num(P, e)), 3),
            }
            for i, e in enumerate(traco)
        ]

    return discretas_num, gp_num, mostra, temporizada_num, valida_traco


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Estas funções reescrevem a semântica do autómato em Python puro, com `Fraction` e sem SMT.
    `valida_traco` verifica que um traço devolvido pelo *solver* é mesmo um traço do FOTS: começa num estado inicial,
    cada passo é uma transição permitida e **nenhuma transição temporizada parte de um estado com guarda ativa**.
    Como é uma segunda implementação, independente da codificação em pySMT, serve para detetar erros na codificação.
    `mostra` apresenta um traço como tabela, com o modo, $G$, $I$, $t$, $r$ e $G_p$ em cada passo.
    """)
    return


@app.cell
def _():
    def leitura(s, X):
        """Valores do estado X no modelo do solver s (m: int; G, I, t, r: Fraction)."""
        valores = {c: s.get_value(v).constant_value() for c, v in X.items()}
        # normaliza: modo como int e os reais como Fraction (o pySMT pode usar outro tipo racional)
        return {c: (int(x) if c == "m" else Fraction(str(x))) for c, x in valores.items()}

    def modelo_de(formulas, Xs):
        """Se a conjunção das fórmulas é satisfazível, devolve o valor de cada estado de Xs; senão None."""
        with Solver(name="z3") as s:
            for f in formulas:
                s.add_assertion(f)
            if s.solve():
                return [leitura(s, X) for X in Xs]
        return None

    def bmc(modelo, prop, K, tempos=None):
        """R2. Primeiro k <= K para o qual existe um traço de k transições que viola prop.
        Devolve (k, traço) ou None. É incremental (push/pop): em cada k acrescenta-se T(X_{k-1}, X_k).
        Se tempos for uma lista, nela se acrescenta o tempo gasto em cada k."""
        Xs = [modelo.X(0)]
        with Solver(name="z3") as s:
            s.add_assertion(modelo.I(Xs[0]))
            for k in range(K + 1):
                t0 = time.perf_counter()
                if k > 0:
                    Xs.append(modelo.X(k))
                    s.add_assertion(modelo.T(Xs[k - 1], Xs[k]))
                s.push()
                s.add_assertion(Not(prop(Xs[k])))
                achou = s.solve()
                traco = [leitura(s, X) for X in Xs] if achou else None
                s.pop()
                if tempos is not None:
                    tempos.append(time.perf_counter() - t0)
                if achou:
                    return k, traco
        return None

    return bmc, leitura, modelo_de


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 3: BMC

    `bmc(modelo, prop, K)` verifica, para $k = 0, 1, \dots, K$, se existe um traço de $k$ transições que parte de um
    estado inicial e viola `prop` no último estado, isto é, se $I(X_0) \wedge T(X_0,X_1) \wedge \dots \wedge T(X_{k-1},X_k) \wedge \neg\,\mathsf{prop}(X_k)$
    é satisfazível. Devolve o primeiro $k$ e o traço, ou `None`.
    É **incremental**: a fórmula cresce com um $T$ por iteração e a negação da propriedade entra e sai com `push`/`pop`.
    Se `bmc` devolve um traço, este é apresentado com `mostra`.

    As duas propriedades da alínea 3 são $G \ge 70$ (sem hipoglicemia) e $m \ne \text{ALARME}$.
    """)
    return


@app.cell
def _():
    def prop_G70(X):
        return GE(X["G"], R(70))

    def prop_sem_alarme(X):
        return Not(Equals(X["m"], Int(ALARME)))

    def prop_seguro(X):
        return And(prop_G70(X), prop_sem_alarme(X))

    return prop_G70, prop_sem_alarme, prop_seguro


@app.cell
def _(
    M0,
    P0,
    bmc,
    mostra,
    temporizada_num,
    valida_traco,
):
    # Testes do BMC e do validador, com propriedades FALSAS (para o BMC devolver traços).
    _falsas = [
        ("nunca BOLUS", lambda X: Not(Equals(X["m"], Int(BOLUS)))),
        ("nunca SUSP", lambda X: Not(Equals(X["m"], Int(SUSP)))),
        ("G ≤ 190", lambda X: LE(X["G"], R(190))),
    ]
    _linhas = []
    _traco_bolus = None
    for _nome, _p in _falsas:
        _res = bmc(M0, _p, 20)
        if _res is None:
            _linhas.append({"propriedade": _nome, "k": "—", "traço válido?": "—"})
            continue
        _k, _tr = _res
        _ok, _msg = valida_traco(P0, _tr)
        _linhas.append({"propriedade": _nome, "k": _k, "traço válido?": tick(_ok) + " " + _msg})
        if _nome == "nunca BOLUS":
            _traco_bolus = _tr

    # Testes negativos: o validador tem de rejeitar traços adulterados.
    _neg = []
    if _traco_bolus is not None:
        _tr = _traco_bolus
        _ult = dict(_tr[-1])
        _ult["G"] = _ult["G"] + 1
        _neg.append(("alterar G no último estado", valida_traco(P0, _tr[:-1] + [_ult])))
        _a = _tr[-2]  # BASAL com G > 180: a guarda para BOLUS está ativa
        _mut = _tr[:-1] + [temporizada_num(P0, _a, _a["r"])]
        _neg.append(("passo temporizado com guarda ativa", valida_traco(P0, _mut)))
        _ini = dict(_tr[0])
        _ini["G"] = 200
        _neg.append(("estado inicial fora de [100, 180]", valida_traco(P0, [_ini] + _tr[1:])))

    mo.vstack([
        mo.md("**Traços devolvidos pelo BMC (propriedades falsas) e a sua validação:**"),
        mo.ui.table(_linhas, selection=None, page_size=30),
        mo.md("**Traços adulterados (têm de ser rejeitados):**"),
        mo.ui.table(
            [{"adulteração": n, "rejeitado?": tick(not r[0]), "motivo": r[1]} for n, r in _neg],
            selection=None,
        ),
        mo.md("**Exemplo: traço mais curto até um estado BOLUS**"),
        mo.ui.table(mostra(P0, _traco_bolus) if _traco_bolus else [], selection=None, page_size=30),
    ])
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Como a propriedade verdadeira nunca produz traços, o BMC e o validador testam-se com propriedades **falsas**
    ("nunca BOLUS", "nunca SUSP", $G \le 190$): o BMC devolve um traço mínimo e `valida_traco` confirma que é um traço do FOTS
    (estado inicial, passos permitidos, urgência). Os testes negativos mostram que o validador também **rejeita** traços
    adulterados, em particular um passo temporizado partindo de um estado com guarda ativa.
    """)
    return


@app.cell
def _(M0, bmc, prop_G70, prop_sem_alarme):
    # Alínea 3: BMC até 20 transições para as duas propriedades.
    _K = 20
    _linhas = []
    _tempos = []
    for _nome, _p in (("G ≥ 70", prop_G70), ("m ≠ ALARME", prop_sem_alarme)):
        _ts = [] if _nome == "G ≥ 70" else None
        _t0 = time.perf_counter()
        _res = bmc(M0, _p, _K, tempos=_ts)
        _dt = time.perf_counter() - _t0
        if _ts is not None:
            _tempos = _ts
        _linhas.append({
            "propriedade": _nome,
            "K": _K,
            "violação": "nenhuma" if _res is None else f"k = {_res[0]}",
            "tempo (s)": round(_dt, 2),
        })

    # Escalabilidade: tempo de cada k (e acumulado) na verificação de G ≥ 70.
    _acum = 0.0
    _por_k = []
    for _k, _x in enumerate(_tempos):
        _acum += _x
        if _k % 4 == 0 or _k == len(_tempos) - 1:
            _por_k.append({"k": _k, "tempo deste k (s)": round(_x, 2), "acumulado (s)": round(_acum, 2)})

    mo.vstack([
        mo.md("**Resultado do BMC (até 20 transições):**"),
        mo.ui.table(_linhas, selection=None, page_size=30),
        mo.md("**Custo por profundidade** (verificação de $G \\ge 70$):"),
        mo.ui.table(_por_k, selection=None, page_size=30),
    ])
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Em todos os traços com até 20 transições, o BMC não encontra violações: **não há hipoglicemia ($G \ge 70$)
    e o ALARME é inalcançável** nesse horizonte. A tabela de custos mostra que o tempo por profundidade cresce com $k$ (cada passo
    acrescenta uma disjunção de transições à fórmula), o que limita o BMC a horizontes curtos. Além disso, o BMC só
    garante a segurança **até $k = 20$**, e não para todos os passos. É isso que motiva a prova indutiva da alínea 4.
    """)
    return


@app.cell
def _(bmc, modelo_de):
    def k_inducao(modelo, prop, k):
        """R3. Verifica prop por k-indução.
        Caso base: nenhum traço com até k-1 transições viola prop (BMC).
        Passo: prop em X_0..X_{k-1}, k-1 transições encadeadas e a violação em X_k é insatisfazível.
        Se o passo falha, devolve o contraexemplo de indução (k+1 estados, não necessariamente alcançáveis)."""
        base = bmc(modelo, prop, k - 1)
        Xs = [modelo.X(f"s{i}") for i in range(k + 1)]
        formulas = []
        for i in range(k):
            formulas += [prop(Xs[i]), modelo.T(Xs[i], Xs[i + 1])]
        formulas.append(Not(prop(Xs[k])))
        passo = modelo_de(formulas, Xs)
        return {
            "k": k,
            "base_ok": base is None,
            "base_cex": base,
            "passo_ok": passo is None,
            "passo_cex": passo,
        }

    def e_invariante(modelo, inv, prop):
        """R3. Verifica as três condições: I → inv, inv ∧ T → inv' e inv → prop.
        Cada condição é verdadeira sse a sua negação é insatisfazível; senão devolve o contraexemplo."""
        X, Xp = modelo.X("a"), modelo.X("b")
        c1 = modelo_de([modelo.I(X), Not(inv(X))], [X])
        c2 = modelo_de([inv(X), modelo.T(X, Xp), Not(inv(Xp))], [X, Xp])
        c3 = modelo_de([inv(X), modelo.dom(X), Not(prop(X))], [X])
        return {
            "inicial": c1 is None,
            "indutivo": c2 is None,
            "implica": c3 is None,
            "valido": c1 is None and c2 is None and c3 is None,
            "cex": {"inicial": c1, "indutivo": c2, "implica": c3},
        }

    def invariante(P):
        """Invariante indutivo, calculado a partir dos parâmetros P (ver a análise de G_p abaixo)."""
        Q = P["a"] / P["b"]
        Imax = max(P["ub"], P["uB"]) / P["b"]
        glow = P["Ls"] - P["D"] * Q * P["uB"]
        ghi = max(Fraction(180) + P["D"] * (P["rmax"] - Q * P["ub"]), Fraction(180))
        cap = P["Ls"] + P["rmax"] * (P["TS"] + P["D"])

        def inv(X):
            gp = Minus(X["G"], Times(R(Q), X["I"]))
            return And(
                GE(X["m"], Int(0)), LE(X["m"], Int(2)),               # nunca ALARME
                GE(X["r"], R(0)), LE(X["r"], R(P["rmax"])),
                GE(X["t"], R(0)),
                GE(X["I"], R(0)), LE(X["I"], R(Imax)),
                GE(gp, R(glow)), LE(gp, R(ghi)),
                Implies(Equals(X["m"], Int(SUSP)),
                        And(LE(gp, Plus(R(P["Ls"]), Times(R(P["rmax"]), X["t"]))),
                            LE(gp, R(cap)))),
            )

        return inv

    return e_invariante, invariante, k_inducao


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 4: $k$-indução e invariante indutivo

    * `k_inducao(modelo, prop, k)` verifica o **caso base** (nenhum traço com até $k-1$ transições viola `prop`, por BMC)
      e o **passo indutivo** ($\mathsf{prop}$ em $k$ estados consecutivos, ligados por $T$, não permite violar $\mathsf{prop}$ no seguinte).
      Se o passo falha, devolve o contraexemplo de indução.
    * `e_invariante(modelo, inv, prop)` verifica as três condições $I \to \mathit{inv}$, $\mathit{inv} \wedge T \to \mathit{inv}'$ e
      $\mathit{inv} \to \mathsf{prop}$, e devolve contraexemplos se alguma falhar.
    * `invariante(P)` constrói o invariante indutivo descrito mais abaixo, a partir dos parâmetros.
    """)
    return


@app.cell
def _(M0, P0, k_inducao, mostra, prop_G70):
    # Tentativa de provar G ≥ 70 por k-indução, para k = 1..5.
    _linhas = []
    _cex = {}
    for _k in range(1, 6):
        _t0 = time.perf_counter()
        _r = k_inducao(M0, prop_G70, _k)
        _linhas.append({
            "k": _k,
            "caso base": tick(_r["base_ok"]),
            "passo indutivo": "✔ provado" if _r["passo_ok"] else "✘ contraexemplo",
            "tempo (s)": round(time.perf_counter() - _t0, 2),
        })
        _cex[_k] = _r["passo_cex"]

    _partes = [
        mo.md("**k-indução para $G \\ge 70$:**"),
        mo.ui.table(_linhas, selection=None, page_size=30),
    ]
    for _k in (1, 3):
        if _cex.get(_k):
            _partes += [
                mo.md(f"**Contraexemplo do passo indutivo para k = {_k}** (os primeiros {_k} estados têm $G \\ge 70$, o último não):"),
                mo.ui.table(mostra(P0, _cex[_k]), selection=None, page_size=30),
            ]
    mo.vstack(_partes)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    O **caso base** passa sempre, porque o BMC mostra que $G \ge 70$ vale nos estados alcançáveis. O **passo indutivo falha para todo $k$**.
    O contraexemplo parte de estados que cumprem $G \ge 70$ mas **não são alcançáveis**: por exemplo, um estado com muita
    insulina ativa $I$ (muito acima do máximo que se atinge, $I \le 60$), em que o passo seguinte faz $G$ descer abaixo de $70$. A $k$-indução
    só conhece a propriedade $G \ge 70$ e não sabe que $I$ é limitado. Aumentar $k$ não resolve, porque se encontram sempre
    predecessores artificiais com $I$ ainda maior (em SUSP, $I$ decai e, olhando para trás, cresce sem limite).
    É preciso um **invariante mais forte** que exclua esses estados.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### O invariante indutivo

    Usa-se o lema $G_p' = G_p + \Delta(r - \frac{a}{b}u)$ para limitar $G_p$ em cada modo. Seja $I_{max} = \max(u_b, u_B)/b = 60$.
    O invariante é a conjunção de:

    1. $m \ne \text{ALARME}$, $0 \le r \le r_{max}$ e $t \ge 0$;
    2. $0 \le I \le I_{max}$, porque $I' = (1 - \Delta b)I + \Delta u$ é uma combinação convexa de $I$ e $u/b$ (com $\Delta b = 0{,}5$);
    3. **limite inferior** $G_p \ge L_s - \Delta\frac{a}{b}u_B = 78$. Um passo BASAL ou BOLUS só se dá com $G_p \ge L_s$ (senão a guarda
       para SUSP está ativa) e $G_p$ desce no máximo $\Delta\frac{a}{b}u$ por passo, enquanto em SUSP $G_p$ não desce;
    4. **limite superior** $G_p \le 188$. Um passo BASAL só se dá com $G \le 180$ (senão a guarda para BOLUS está ativa), logo
       $G_p' \le 180 + \Delta(r_{max} - \frac{a}{b}u_b) = 188$. Em BOLUS $G_p$ não sobe, porque $r_{max} = \frac{a}{b}u_B$;
    5. **em SUSP**, $G_p \le L_s + r_{max}\cdot\min(t,\, T_S + \Delta)$. Entra-se em SUSP com $G_p < L_s$ e $t = 0$, e cada passo
       sobe $G_p$ no máximo $\Delta r_{max}$. Quando $t \ge T_S$ só há passo com $G \le 100$.

    **Consequências.** Como $I \ge 0$, vale $G \ge G_p \ge 78 \ge 70$. Como $I \le 60$, vale $G \le 188 + \frac{a}{b}\cdot 60 = 212 < 300$ e $G \ge 78 > 50$.
    Logo nenhuma guarda do ALARME está ativa e $m \ne \text{ALARME}$ se mantém. O invariante implica as duas propriedades da alínea 3.
    """)
    return


@app.cell
def _(M0, e_invariante, invariante, P0, prop_G70, prop_seguro, prop_sem_alarme):
    # O invariante passa nas três condições para as duas propriedades.
    _inv = invariante(P0)
    _linhas = []
    for _nome, _p in (("G ≥ 70", prop_G70), ("m ≠ ALARME", prop_sem_alarme), ("ambas", prop_seguro)):
        _t0 = time.perf_counter()
        _r = e_invariante(M0, _inv, _p)
        _linhas.append({
            "propriedade": _nome,
            "I → inv": tick(_r["inicial"]),
            "inv ∧ T → inv'": tick(_r["indutivo"]),
            "inv → prop": tick(_r["implica"]),
            "invariante válido?": tick(_r["valido"]),
            "tempo (s)": round(time.perf_counter() - _t0, 2),
        })
    mo.vstack([
        mo.md("**`e_invariante` com $L_s = 90$:**"),
        mo.ui.table(_linhas, selection=None, page_size=30),
    ])
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Com $L_s = 90$ as três condições são verdadeiras para as duas propriedades. Prova-se assim, **para qualquer número de passos**, que
    não há hipoglicemia e que o ALARME é inalcançável. O tempo de verificação do invariante não depende de um horizonte $K$,
    ao contrário do BMC.
    """)
    return


@app.cell
def _(leitura):
    def vivacidade(modelo, inicio, limiar=180, Kmax=60):
        """R4. Traço mais longo (em transições) que parte de 'inicio' e tem G > limiar em todos os estados.
        Procura k = 1, 2, ... e acrescenta G > limiar em cada estado. Se não há traço de k transições, também não há
        com mais (um traço longo tem como prefixo um traço mais curto). Devolve o traço e se atingiu Kmax."""
        Xs = [modelo.X(0)]
        with Solver(name="z3") as s:
            s.add_assertion(modelo.dom(Xs[0]))
            s.add_assertion(inicio(Xs[0]))
            s.add_assertion(GT(Xs[0]["G"], R(limiar)))
            if not s.solve():
                return None
            melhor = [leitura(s, Xs[0])]
            for k in range(1, Kmax + 1):
                Xs.append(modelo.X(k))
                s.add_assertion(modelo.T(Xs[k - 1], Xs[k]))
                s.add_assertion(GT(Xs[k]["G"], R(limiar)))
                if not s.solve():
                    return {"traco": melhor, "limitado": False}
                melhor = [leitura(s, X) for X in Xs]
        return {"traco": melhor, "limitado": True}

    def pior_caso_simulado(P, e0, r, discretas, temporizada, limiar=180, Kmax=200):
        """Verificação independente: simulação exata com r constante (G cresce com r, por isso r = r_max
        é o pior caso). Explora todas as escolhas discretas e devolve o traço mais longo com G > limiar."""
        def melhor(e, prof):
            if e["m"] == ALARME or prof >= Kmax:
                return [e]
            suc = discretas(P, e) or [temporizada(P, e, r)]
            cand = [s for s in suc if s["G"] > limiar]
            if not cand:
                return [e]
            return [e] + max((melhor(s, prof + 1) for s in cand), key=len)
        return melhor(e0, 0)

    return pior_caso_simulado, vivacidade


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 5: vivacidade limitada

    `vivacidade(modelo, inicio)` procura, para $k = 1, 2, \dots$, um traço de $k$ transições a partir de `inicio` em que **$G > 180$
    em todos os estados**. Se não há traço com $k$ transições, também não há com mais (um traço longo contém como prefixo um traço mais curto).
    O último $k$ satisfazível dá o traço mais longo. Como cada transição temporizada dura $\Delta$, o tempo em que $G > 180$ no pior caso é
    (número de transições temporizadas) $\times\,\Delta$.

    Após a refeição o doente está em BOLUS com $G = 210$, $I = 0$, $t = 0$ e $r \le 0{,}5$. Constrói-se um novo modelo com $r_{max} = 0{,}5$.
    Para verificar o resultado, `pior_caso_simulado` repete a conta com uma simulação exata em Python com $r = 0{,}5$ constante
    (a glicose cresce com $r$, logo este é o pior caso).
    """)
    return


@app.cell
def _(
    P0,
    cria_modelo,
    discretas_num,
    mostra,
    pior_caso_simulado,
    temporizada_num,
    valida_traco,
    vivacidade,
):
    # Alínea 5: pior caso depois de uma refeição.
    P5 = {**P0, "rmax": Fraction("0.5")}
    M5 = cria_modelo(P5)

    def _inicio(X):
        return And(Equals(X["m"], Int(BOLUS)), Equals(X["G"], R(210)),
                   Equals(X["I"], R(0)), Equals(X["t"], R(0)))

    _res = vivacidade(M5, _inicio)
    traco5 = _res["traco"]
    n_trans5 = len(traco5) - 1
    n_temp5 = sum(1 for _a, _b in zip(traco5, traco5[1:]) if _b["t"] == _a["t"] + P5["D"])
    tempo5 = n_temp5 * P5["D"]
    _ok, _msg = valida_traco(P5, traco5, inicial=False)

    _e0 = {"m": BOLUS, "G": Fraction(210), "I": Fraction(0), "t": Fraction(0), "r": Fraction("0.5")}
    _sim = pior_caso_simulado(P5, _e0, Fraction("0.5"), discretas_num, temporizada_num)
    _n_sim = len(_sim) - 1
    _n_temp_sim = sum(1 for _a, _b in zip(_sim, _sim[1:]) if _b["t"] == _a["t"] + P5["D"])

    mo.vstack([
        mo.ui.table([
            {"método": "SMT (vivacidade)", "transições": n_trans5, "temporizadas": n_temp5,
             "tempo com G > 180 (min)": float(tempo5), "traço válido?": tick(_ok)},
            {"método": "simulação exata (r = 0,5)", "transições": _n_sim, "temporizadas": _n_temp_sim,
             "tempo com G > 180 (min)": float(_n_temp_sim * P5["D"]), "traço válido?": "—"},
        ], selection=None, page_size=30),
        mo.md("**Traço mais longo com $G > 180$ (SMT):**"),
        mo.ui.table(mostra(P5, traco5), selection=None, page_size=30),
    ])
    return P5, M5, n_temp5, n_trans5, tempo5, traco5


@app.cell(hide_code=True)
def _(P5, n_temp5, n_trans5, tempo5, traco5):
    mo.md(f"""
    No pior caso, o traço mais longo com $G \\gt 180$ tem **{n_trans5} transições** ({len(traco5)} estados), das quais **{n_temp5} são temporizadas**.
    Logo, depois da refeição, a glicose mantém-se acima de 180 mg/dL durante **{float(tempo5):g} minutos**, e ao passo temporizado
    seguinte (aos {float(tempo5 + P5['D']):g} min) já fica em $G \\le 180$. O resultado coincide com a simulação exata.

    O padrão é o esperado. O doente está em BOLUS ($u_B = 3$) durante $T_B = 30$ min (3 passos). Ao fim de $T_B$ sai para BASAL,
    mas como $G \\gt 180$ volta logo para BOLUS (duas transições não temporizadas, sem passar tempo) e repete-se até a insulina acumulada
    fazer $G$ cair abaixo de 180. Com $r = 0.5 \\lt \\frac{{a}}{{b}}u_B = 1.2$, $G_p$ desce sempre em BOLUS.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 6: $L_s = 72$

    Repete-se a verificação com $L_s = 72$: BMC para $G \ge 70$, e o invariante da alínea 4 (calculado a partir dos novos parâmetros)
    com `e_invariante`.
    """)
    return


@app.cell
def _(
    P0,
    bmc,
    cria_modelo,
    e_invariante,
    invariante,
    mostra,
    prop_G70,
    valida_traco,
):
    P6 = {**P0, "Ls": Fraction(72)}
    M6 = cria_modelo(P6)

    _t0 = time.perf_counter()
    _res = bmc(M6, prop_G70, 20)
    _t_bmc = time.perf_counter() - _t0
    _ei = e_invariante(M6, invariante(P6), prop_G70)

    _partes = []
    if _res is not None:
        _k, _tr = _res
        _ok, _msg = valida_traco(P6, _tr)
        _partes += [
            mo.md(f"**Contraexemplo do BMC** ($k = {_k}$ transições; traço válido: {tick(_ok)} {_msg}):"),
            mo.ui.table(mostra(P6, _tr), selection=None, page_size=30),
        ]
    else:
        _partes.append(mo.md("O BMC não encontrou violação até K = 20."))
    _partes.insert(0, mo.ui.table([{
        "BMC (K = 20)": "violação" if _res else "nenhuma",
        "tempo BMC (s)": round(_t_bmc, 2),
        "I → inv": tick(_ei["inicial"]),
        "inv ∧ T → inv'": tick(_ei["indutivo"]),
        "inv → G ≥ 70": tick(_ei["implica"]),
        "invariante prova G ≥ 70?": tick(_ei["valido"]),
    }], selection=None, page_size=30))
    if _ei["cex"]["implica"]:
        _partes += [
            mo.md("**Estado do invariante com $G < 70$** (a condição $\\mathit{inv} \\to G \\ge 70$ falha):"),
            mo.ui.table(mostra(P6, _ei["cex"]["implica"]), selection=None, page_size=30),
        ]
    mo.vstack(_partes)
    return P6, M6


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Com $L_s = 72$ o invariante deixa de provar $G \ge 70$, e o BMC encontra uma violação.
    O contraexemplo tem sempre a mesma forma:

    1. Sem refeições ($r$ pequeno), a insulina basal faz a glicose prevista $G_p$ **descer cerca de $\Delta\frac{a}{b}u_b = 4$ por leitura**.
    2. A suspensão só é acionada quando $G_p < L_s = 72$. Como $G_p$ desce aos saltos de 4, pode chegar a SUSP já com $G_p$ perto de $68$.
    3. Em SUSP deixa de haver infusão, mas a **insulina já presente continua a atuar** e $G$ continua a descer até $G_p$
       (com $I \to 0$ vale $G \to G_p$). Como $G_p < 70$, a glicose acaba abaixo de $70$: **hipoglicemia**.

    A suspensão chega **tarde demais**: o limiar $L_s = 72$ deixa uma margem de apenas 2 mg/dL sobre o limite 70, enquanto um passo pode fazer
    $G_p$ descer mais do que isso.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Relação de segurança entre $L_s$, $\Delta$, $a$, $b$ e $u_B$

    Pelo lema, num passo temporizado $G_p' = G_p + \Delta(r - \frac{a}{b}u) \ge G_p - \Delta\frac{a}{b}u_B$, porque $r \ge 0$ e $u \le u_B$.
    O controlador só deixa passar o tempo em BASAL ou BOLUS quando $G_p \ge L_s$, e em SUSP $G_p$ não desce. Portanto, sempre
    $$G_p \ge L_s - \Delta\,\frac{a}{b}\,u_B.$$
    Como $I \ge 0$, $G \ge G_p$. Para garantir $G \ge 70$ basta

    $$\boxed{\,L_s \;\ge\; 70 + \frac{\Delta\, a\, u_B}{b}\,}$$

    Com os parâmetros do enunciado, $\Delta a u_B / b = 12$, logo $L_s \ge 82$. Com $L_s = 90$ há uma margem de 8. Com $L_s = 72$ a condição falha.
    Esta condição é **suficiente**, e por isso um pouco conservadora: usa o pior caso $u_B$, enquanto em BASAL a descida por passo é só $\Delta\frac{a}{b}u_b$.
    A célula seguinte verifica com o *solver* que $L_s = 82$ passa nas três condições do invariante.
    """)
    return


@app.cell
def _(P0, cria_modelo, e_invariante, invariante, prop_seguro):
    _Ls_min = 70 + P0["D"] * P0["a"] * P0["uB"] / P0["b"]
    _linhas = []
    for _Ls in (_Ls_min, _Ls_min - 1):
        _P = {**P0, "Ls": _Ls}
        _r = e_invariante(cria_modelo(_P), invariante(_P), prop_seguro)
        _linhas.append({
            "L_s": f"{float(_Ls):g}",
            "I → inv": tick(_r["inicial"]),
            "inv ∧ T → inv'": tick(_r["indutivo"]),
            "inv → (G ≥ 70 ∧ sem ALARME)": tick(_r["implica"]),
            "prova a segurança?": tick(_r["valido"]),
        })
    mo.vstack([
        mo.md(f"Limite da relação: $L_s \\ge$ **{float(_Ls_min):g}**."),
        mo.ui.table(_linhas, selection=None, page_size=30),
    ])
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Com $L_s = 82$ (o valor da relação) o invariante prova a segurança. Com $L_s = 81$ a prova automática falha, porque o limite inferior
    $L_s - \Delta\frac{a}{b}u_B = 69$ já não implica $G \ge 70$. Isso não significa que $L_s = 81$ seja inseguro, porque a relação é suficiente e não necessária.
    O botão abaixo explora com o BMC valores de $L_s$ entre $72$ e $82$.
    """)
    return


@app.cell
def _():
    botao_ls = mo.ui.run_button(label="Explorar valores de L_s com o BMC")
    botao_ls
    return (botao_ls,)


@app.cell
def _(P0, botao_ls, bmc, cria_modelo, prop_G70):
    mo.stop(not botao_ls.value, mo.md("*Carrega no botão para correr (demora alguns minutos).*"))
    _linhas = []
    for _Ls in (72, 74, 76, 78, 82):
        _M = cria_modelo({**P0, "Ls": Fraction(_Ls)})
        _t0 = time.perf_counter()
        _r = bmc(_M, prop_G70, 20)
        _linhas.append({
            "L_s": _Ls,
            "BMC (K = 20)": "sem violação" if _r is None else f"violação com k = {_r[0]}",
            "tempo (s)": round(time.perf_counter() - _t0, 1),
        })
    mo.ui.table(_linhas, selection=None, page_size=30)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Escalabilidade e limites

    * **BMC.** O custo cresce com o número de transições $k$ (tabela da alínea 3): cada passo acrescenta uma disjunção de oito transições e o
      *solver* explora combinações de modos. Com 20 transições o tempo ainda é aceitável, mas com horizontes bem maiores torna-se proibitivo.
      Além disso, o BMC só dá garantias até ao horizonte $K$.
    * **Prova indutiva.** A verificação do invariante envolve só três fórmulas pequenas, e o tempo **não depende do horizonte**: prova a segurança
      para qualquer número de passos. O custo está em **encontrar** o invariante, o que se faz à mão com a análise de $G_p$.
    * **Constantes exatas.** Os parâmetros são racionais exatos (`Fraction`). Com `float`, o *solver* receberia a expansão binária e o BMC ficaria muito mais lento.
    * **Mudar parâmetros.** `cria_modelo(P)` e `invariante(P)` são parametrizados, por isso a alínea 6 só precisa de um novo dicionário.
      O invariante é válido para os parâmetros desta família, e para outros valores a verificação automática dá o veredicto.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Uso de LLM

    Neste trabalho utilizámos um LLM (Claude, da Anthropic) como apoio.

    **Utilização mais extensa:**
    * **Codificação do FOTS** (`FOTS`, `cria_modelo`): estrutura das transições temporizadas e não temporizadas e codificação da urgência.
    * **Invariante indutivo** (`invariante`): a análise da evolução de $G_p$ por modo e a escolha dos limites.
    * **Relação de segurança** da alínea 6.

    **Utilização pontual:** BMC e $k$-indução (`bmc`, `k_inducao`, `e_invariante`), vivacidade limitada, validação de traços
    (`valida_traco`) e simulação independente, diagrama do autómato e células de apresentação.
    """)
    return


if __name__ == "__main__":
    app.run()
