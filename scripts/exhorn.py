"""Fixed lemmas with an existential conclusion (see horn.py):
`L = ∀t₀…t_{k-1}. P₀ ⊃ … ⊃ P_{p-1} ⊃ ∃z. Q₀ ∧ … ∧ Q_{q-1}`.

Premise leaves `leaves` are renamed relative to `σf = [t_{k-1}, …, t₀]`; conclusion
leaves `cleaves` relative to `z :: σf` (index `0` is `z`). The instance lemma has
the `∃E` built in: its last premise is the continuation
`∀ xz G' h v₀… lists…, ClosedTm xz → G' = h :: G → (list facts, SubFm Q_j = v_j,
Deriv G' v_j)… → Deriv G' goal`, and it concludes `Deriv G goal`.
"""
from sproof import theorem


def exhorn(fname, lname, params, k, leaves, cleaves, doc, ldoc):
    p, q = len(leaves), len(cleaves)
    W = [f"W{i}" for i in range(p)]
    Rn = ["B"] + [f"R{i}" for i in range(1, p)]
    V = [f"V{j}" for j in range(q)] if q > 1 else ["C"]
    Cn = ["C"] + [f"C{j}" for j in range(1, q - 1)]
    G = [[f"g{i}_{j}" for j in range(len(g))] for i, (_, g) in enumerate(leaves)]
    H = [[f"h{i}_{j}" for j in range(len(g))] for i, (_, g) in enumerate(cleaves)]
    EX = "B" if p == 0 else "Ex"
    ex_names = Rn + W + (["C"] if p == 0 else ["Ex", "C"]) + [c for c in Cn if c != "C"] + ([v for v in V if v != "C"]) \
        + [x for gs in G for x in gs] + [x for hs in H for x in hs]
    facts = [f"SAllN (pn {k}) (pv B) L"]
    for i in range(p):
        nxt = Rn[i + 1] if i + 1 < p else "Ex"
        facts.append(f"fIsF {Rn[i]} (impP (pv {W[i]}) (pv {nxt}))")
    facts.append(f"fIsF {EX} (exP (pv C))")
    for j in range(q - 1):
        nxt = Cn[j + 1] if j + 1 < q - 1 else V[q - 1]
        facts.append(f"fIsF {Cn[j]} (andP (pv {V[j]}) (pv {nxt}))")
    for i, (P, g) in enumerate(leaves):
        facts.append(f"RenFm (pn 0) (pv {G[i][0]}) {P} (pv {W[i]})")
        for j, gj in enumerate(g):
            tl = f"(pv {G[i][j + 1]})" if j + 1 < len(g) else "(pn 0)"
            facts.append(f"fIsF {G[i][j]} (cnsP (pn {gj}) {tl})")
    for i, (Q, h) in enumerate(cleaves):
        facts.append(f"RenFm (pn 0) (pv {H[i][0]}) {Q} (pv {V[i]})")
        for j, hj in enumerate(h):
            tl = f"(pv {H[i][j + 1]})" if j + 1 < len(h) else "(pn 0)"
            facts.append(f"fIsF {H[i][j]} (cnsP (pn {hj}) {tl})")
    facts += ["LocClosedFm (pn 0) L", "Deriv (pn 0) L"]
    body = " ∧ₕ\n    ".join(facts)
    d = (f"/-- {doc} -/\ndef {fname} ({' '.join(params)} L : PT) : F :=\n"
         f"  ∃ₕ {' '.join(ex_names)},\n    {body}\n")

    ts = [f"t{i}" for i in range(k)]
    sf = lambda j: ts[k - 1 - j]
    zl = lambda j: "xz" if j == 0 else sf(j - 1)
    T = [[f"l{i}_{j}" for j in range(len(g))] for i, (_, g) in enumerate(leaves)]
    wv = [f"w{i}" for i in range(p)]
    binders = ["G", "goal", "L"] + params + ts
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
    U = [[f"u{i}_{j}" for j in range(len(h))] for i, (_, h) in enumerate(cleaves)]
    vb = [f"v{j}" for j in range(q)]
    hob = ["xz", "G'", "h"] + vb + [x for us in U for x in us]
    hop = ["ClosedTm (pv xz)", "fIsF G' (cnsP (pv h) (pv G))"]
    for i, (Q, h) in enumerate(cleaves):
        for j, hj in enumerate(h):
            tl = f"(pv {U[i][j + 1]})" if j + 1 < len(h) else "(pn 0)"
            hop.append(f"fIsF {U[i][j]} (cnsP (pv {zl(hj)}) {tl})")
        hop.append(f"SubFm (pn 0) (pv {U[i][0]}) (pv {Q}) (pv {vb[i]})")
        hop.append(f"Deriv (pv G') (pv {vb[i]})")
    prem.append(f"(∀ₕ {' '.join(hob)}, " + " →ₕ ".join(hop) + " →ₕ Deriv (pv G') (pv goal))")
    stmt = " →ₕ\n    ".join(prem) + " →ₕ\n    Deriv (pv G) (pv goal)"

    st = [("lean", "refine Proves.cut (#h 1) ?_"), ("open", ex_names)]
    S = [f"S{j}" for j in range(k)]
    Qn = [f"Q{j}" for j in range(k)]
    for j in range(k - 1, -1, -1):
        st += [("use", "cns_tot", [sf(j), S[j + 1] if j + 1 < k else 0]), ("open", [S[j]])]
    for j in range(k - 1, -1, -1):
        st += [("use", "cns_tot", [ts[j], Qn[j + 1] if j + 1 < k else 0]), ("open", [Qn[j]])]
    st.append(("use", "ISU_raZ", [S[0]]))
    for j in range(k - 1, -1, -1):
        st.append(("use", "ISU_raS", [ts[j], Qn[j + 1] if j + 1 < k else 0,
                                      S[k - j] if k - j < k else 0, S[0], Qn[j], S[k - j - 1]]))
    st.append(("have", "ISU_lenZ"))
    for j in range(k - 1, -1, -1):
        st.append(("use", "ISU_lenS", [ts[j], Qn[j + 1] if j + 1 < k else 0, k - j - 1, Qn[j]]))
    st.append(("have", "ISU_clNil"))
    for j in range(k - 1, -1, -1):
        st.append(("use", "ISU_clCons", [ts[j], Qn[j + 1] if j + 1 < k else 0, Qn[j]]))
    for j in range(k - 1, -1, -1):
        st.append(("use", "ISU_clCons", [sf(j), S[j + 1] if j + 1 < k else 0, S[j]]))
    st += [("use", "weak0", ["G", "L"]),
           ("use", "deriv_inst_l", ["G", "L", "B", k, Qn[0], S[0]]), ("open", ["psi0"])]
    psi = ["psi0"]
    wx = []
    for i in range(p):
        nxt = Rn[i + 1] if i + 1 < p else "Ex"
        a, b = f"wx{i}", (f"psi{i + 1}" if i + 1 < p else "psiE")
        st += [("use", "sfs_imp", [0, S[0], Rn[i], psi[i], W[i], nxt]), ("open", [a, b]),
               ("use", "lcf_inv_imp", [0, psi[i], a, b]), ("split",)]
        wx.append(a)
        psi.append(b)
    psiE = "psiE" if p > 0 else "psi0"
    for j in range(k):
        st.append(("use", "ISU_nthZ", [sf(j), S[j + 1] if j + 1 < k else 0, S[j]]))
        for i in range(j - 1, -1, -1):
            st.append(("use", "ISU_nthS", [sf(i), S[i + 1], j - i - 1, sf(j), S[i]]))
    st.append(("use", "ISU_cpZ", [S[0]]))
    for i in range(p):
        g = leaves[i][1]
        for j in range(len(g) - 1, -1, -1):
            st.append(("use", "ISU_cpS", [S[0], g[j], G[i][j + 1] if j + 1 < len(g) else 0, sf(g[j]),
                                          T[i][j + 1] if j + 1 < len(g) else 0, G[i][j], T[i][j]]))
        st += [("use", "rf_sf", [G[i][0], S[0], T[i][0], leaves[i][0], 0, W[i], wx[i]]),
               ("use", "sf_fun", [0, T[i][0], leaves[i][0], wx[i], wv[i]]),
               ("use", "deriv_tr", ["G", wv[i], wx[i]]),
               ("use", "I_impE", ["G", wx[i], psi[i + 1], psi[i]])]
    st += [("use", "sfs_ex", [0, S[0], EX, psiE, "C"]), ("open", ["e1"]),
           ("use", "lcf_inv_ex", [0, psiE, "e1"]),
           ("use", "fresh3", ["G", "e1", "goal"]), ("open", ["pz"]),
           ("use", "pv_tot", ["pz"]), ("open", ["xz"]),
           ("use", "I_ctPv", ["pz", "xz"]),
           ("use", "of_tot", ["xz", "e1", 1, 0]), ("open", ["e1z"]),
           ("use", "cns_tot", ["e1z", "G"]), ("open", ["G'"]),
           ("back", "exE_b", ["G", "e1", "goal", "pz", "e1z", psiE, "xz", "G'"]),
           ("use", "I_hyp", ["e1z", "G", "G'"]),
           ("use", "ct_cl", ["xz"]),
           ("use", "sing_tot", ["xz"]), ("open", ["lz"]),
           ("use", "of_sf", ["xz", "lz", "e1", 0, "e1z"]),
           ("use", "cns_tot", ["xz", S[0]]), ("open", ["zl"]),
           ("use", "ISU_clCons", ["xz", S[0], "zl"]),
           ("use", "sf_cons", [S[0], "lz", "zl", "xz", "C", 0, "e1", "e1z"])]
    vx = []
    cur, curc = "e1z", "C"
    for j in range(q):
        if j < q - 1:
            nxtc = Cn[j + 1] if j + 1 < q - 1 else V[q - 1]
            a, b = f"vx{j}", (f"rest{j}" if j + 1 < q - 1 else f"vx{q - 1}")
            st += [("use", "sfs_and", [0, "zl", curc, cur, V[j], nxtc]), ("open", [a, b]),
                   ("use", "I_andE₁", ["G'", a, b, cur]), ("use", "I_andE₂", ["G'", a, b, cur])]
            vx.append(a)
            cur, curc = b, nxtc
        else:
            vx.append(cur)
    st.append(("use", "ISU_nthZ", ["xz", S[0], "zl"]))
    for j in range(k):
        st.append(("use", "ISU_nthS", ["xz", S[0], j, sf(j), "zl"]))
    st.append(("use", "ISU_cpZ", ["zl"]))
    for i, (Q, h) in enumerate(cleaves):
        for j in range(len(h) - 1, -1, -1):
            st += [("use", "cns_tot", [zl(h[j]), U[i][j + 1] if j + 1 < len(h) else 0]), ("open", [U[i][j]])]
        for j in range(len(h) - 1, -1, -1):
            st.append(("use", "ISU_cpS", ["zl", h[j], H[i][j + 1] if j + 1 < len(h) else 0, zl(h[j]),
                                          U[i][j + 1] if j + 1 < len(h) else 0, H[i][j], U[i][j]]))
        st.append(("use", "rf_sf", [H[i][0], "zl", U[i][0], Q, 0, V[i], vx[i]]))
    st += [("ih", ["xz", "G'", "e1z"] + vx + [x for us in U for x in us]), ("lean", "ha_hyp")]
    t = theorem(lname, ldoc, binders, stmt, st).replace("s_simp; ha_intros", "r_simp; ha_intros", 1)
    return d, t
