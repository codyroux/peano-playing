"""Fixed Horn lemmas `L = ∀t₀…t_{k-1}. P₀[ρ₀] ⊃ … ⊃ P_{p-1}[ρ_{p-1}] ⊃ P_p[ρ_p]`
whose leaves are renamed occurrences of fixed codes (see `cong_inst`).

`horn(fname, lname, params, k, leaves, doc)` returns Lean text for
* `def fname (params… L : PT) : F` — the facts: `L = ∀^k B`, the shape of `B`,
  `RenFm 0 g P W` per leaf with the renaming list `g`, `LC 0 L`, `Deriv 0 L`;
* `theorem lname` — instantiation at closed `t₀ … t_{k-1}`: from the premise
  instances (substitution by explicit lists, flat chains) derive the
  conclusion's instance.

`leaves = [(param, [g₀, …]), …]`: leaf `P` with renaming `bv j ↦ bv g_j`.
Under the `k` binders, `t_i` is `bv (k-1-i)`; the instance list of a leaf is
`[t_{k-1-g₀}, t_{k-1-g₁}, …]`.
"""
from sproof import theorem


def horn(fname, lname, params, k, leaves, doc, ldoc):
    p = len(leaves) - 1
    W = [f"W{i}" for i in range(p + 1)]
    Rn = ["B"] + [f"R{i}" for i in range(1, p)]          # B, R1, …, R_{p-1}
    G = [[f"g{i}_{j}" for j in range(len(g))] for i, (_, g) in enumerate(leaves)]
    ex_names = Rn + W + [x for gs in G for x in gs]
    facts = [f"SAllN (pn {k}) (pv B) L"]
    for i in range(p):
        nxt = Rn[i + 1] if i + 1 < p else W[p]
        facts.append(f"fIsF {Rn[i]} (impP (pv {W[i]}) (pv {nxt}))")
    for i, (P, g) in enumerate(leaves):
        facts.append(f"RenFm (pn 0) (pv {G[i][0]}) {P} (pv {W[i]})")
        for j, gj in enumerate(g):
            tl = f"(pv {G[i][j + 1]})" if j + 1 < len(g) else "(pn 0)"
            facts.append(f"fIsF {G[i][j]} (cnsP (pn {gj}) {tl})")
    facts += ["LocClosedFm (pn 0) L", "Deriv (pn 0) L"]
    body = " ∧ₕ\n    ".join(facts)
    d = (f"/-- {doc} -/\ndef {fname} ({' '.join(params)} L : PT) : F :=\n"
         f"  ∃ₕ {' '.join(ex_names)},\n    {body}\n")

    # ---------------- the instance lemma
    ts = [f"t{i}" for i in range(k)]
    sf = lambda j: ts[k - 1 - j]                          # σf[j]
    T = [[f"l{i}_{j}" for j in range(len(g))] for i, (_, g) in enumerate(leaves)]
    wv = [f"w{i}" for i in range(p)]
    binders = ["G", "L"] + params + ts
    for i in range(p):
        binders += T[i] + [wv[i]]
    prem = [f"SClTm (pv {t})" for t in ts]
    for i in range(p):
        g = leaves[i][1]
        for j, gj in enumerate(g):
            tl = f"(pv {T[i][j + 1]})" if j + 1 < len(g) else "(pn 0)"
            prem.append(f"fIsF {T[i][j]} (cnsP (pv {sf(gj)}) {tl})")
        prem.append(f"SubFm (pn 0) (pv {T[i][0]}) (pv {leaves[i][0]}) (pv {wv[i]})")
    prem += [f"Deriv (pv G) (pv {w})" for w in wv]
    prem.append(f"{fname} {' '.join('(pv ' + x + ')' for x in params)} (pv L)")
    gc = leaves[p][1]
    TC = [f"c_{j}" for j in range(len(gc))]
    concl = []
    for j, gj in enumerate(gc):
        tl = f"(pv {TC[j + 1]})" if j + 1 < len(gc) else "(pn 0)"
        concl.append(f"fIsF {TC[j]} (cnsP (pv {sf(gj)}) {tl})")
    concl += [f"SubFm (pn 0) (pv {TC[0]}) (pv {leaves[p][0]}) (pv wc)", "Deriv (pv G) (pv wc)"]
    stmt = (" →ₕ\n    ".join(prem) + " →ₕ\n    ∃ₕ " + " ".join(TC) + " wc, " + " ∧ₕ ".join(concl))

    st = [("open", ex_names)]
    S = [f"S{j}" for j in range(k)]                        # σf tails: S0 = σf
    Q = [f"Q{j}" for j in range(k)]                        # ts tails: Q0 = ts
    for j in range(k - 1, -1, -1):
        st += [("use", "cns_tot", [sf(j), S[j + 1] if j + 1 < k else 0]), ("open", [S[j]])]
    for j in range(k - 1, -1, -1):
        st += [("use", "cns_tot", [ts[j], Q[j + 1] if j + 1 < k else 0]), ("open", [Q[j]])]
    st.append(("use", "ISU_raZ", [S[0]]))
    for j in range(k - 1, -1, -1):
        # SRev Q_j S_{k-j} S_0  from  SRev Q_{j+1} S_{k-j-1} S_0
        st.append(("use", "ISU_raS", [ts[j], Q[j + 1] if j + 1 < k else 0,
                                      S[k - j] if k - j < k else 0, S[0], Q[j], S[k - j - 1]]))
    st.append(("have", "ISU_lenZ"))
    for j in range(k - 1, -1, -1):
        st.append(("use", "ISU_lenS", [ts[j], Q[j + 1] if j + 1 < k else 0, k - j - 1, Q[j]]))
    st.append(("have", "ISU_clNil"))
    for j in range(k - 1, -1, -1):
        st.append(("use", "ISU_clCons", [ts[j], Q[j + 1] if j + 1 < k else 0, Q[j]]))
    st += [("use", "weak0", ["G", "L"]),
           ("use", "deriv_inst", ["G", "L", "B", k, Q[0], S[0]]), ("open", ["psi0"])]
    psi = ["psi0"]
    wx = []
    for i in range(p):
        nxt = Rn[i + 1] if i + 1 < p else W[p]
        a, b = f"wx{i}", (f"psi{i + 1}" if i + 1 < p else f"wx{p}")
        st += [("use", "sfs_imp", [0, S[0], Rn[i], psi[i], W[i], nxt]), ("open", [a, b])]
        wx.append(a)
        psi.append(b)
    wx.append(psi[p])
    # entries of σf: SNth S_i (j - i) σf[j]
    for j in range(k):
        st.append(("use", "ISU_nthZ", [sf(j), S[j + 1] if j + 1 < k else 0, S[j]]))
        for i in range(j - 1, -1, -1):
            st.append(("use", "ISU_nthS", [sf(i), S[i + 1], j - i - 1, sf(j), S[i]]))
    st.append(("use", "ISU_cpZ", [S[0]]))

    def comp(i, Tl):
        g = leaves[i][1]
        out = []
        for j in range(len(g) - 1, -1, -1):
            out.append(("use", "ISU_cpS", [S[0], g[j], G[i][j + 1] if j + 1 < len(g) else 0, sf(g[j]),
                                           Tl[j + 1] if j + 1 < len(g) else 0, G[i][j], Tl[j]]))
        return out
    for i in range(p):
        st += comp(i, T[i])
        st += [("use", "rf_sf", [G[i][0], S[0], T[i][0], leaves[i][0], 0, W[i], wx[i]]),
               ("use", "sf_fun", [0, T[i][0], leaves[i][0], wx[i], wv[i]]),
               ("use", "deriv_tr", ["G", wv[i], wx[i]]),
               ("use", "I_impE", ["G", wx[i], psi[i + 1], psi[i]])]
    for j in range(len(gc) - 1, -1, -1):
        st += [("use", "cns_tot", [sf(gc[j]), TC[j + 1] if j + 1 < len(gc) else 0]), ("open", [TC[j]])]
    st += comp(p, TC)
    st += [("use", "rf_sf", [G[p][0], S[0], TC[0], leaves[p][0], 0, W[p], wx[p]]),
           ("ex", TC + [wx[p]]),
           ("lean", "repeat' apply Proves.andI\nall_goals ha_hyp")]
    t = theorem(lname, ldoc, binders, stmt, st).replace("s_simp; ha_intros", "r_simp; ha_intros", 1)
    return d, t
