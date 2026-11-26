"""The arrow case of `red_expand` (used by genrx.py): `rarr_open`, `rarr_inst`,
`rx_arr`, with `Red_{A→B}(x) = ∀y. Closed(y) ⊃ Red_A(y) ⊃ ∀z. App(x, y, z) ⊃ Red_B(z)`."""
from sproof import theorem


def arrow_case(OUT):
    def T(name, doc, binders, stmt, steps):
        OUT.append(theorem(name, doc, binders, stmt, steps).replace("s_simp; ha_intros", "r_simp; ha_intros", 1))

    T("rarr_open", "`c = ∀(cl ⊃ ρA ⊃ ∀(ap ⊃ σ))` opened at `t` is `∀(cl ⊃ ρA ⊃ ∀(ap' ⊃ σ))`, `ap'` the "
      "opening of `ap` at `2`.", "cl ρA ap σ c X X1 Y Z t ρt".split(),
      """fIsF c (allP (pv X)) →ₕ fIsF X (impP (pv cl) (pv X1)) →ₕ fIsF X1 (impP (pv ρA) (pv Y)) →ₕ
    fIsF Y (allP (pv Z)) →ₕ fIsF Z (impP (pv ap) (pv σ)) →ₕ LocClosedFm (pn 1) (pv cl) →ₕ
    LocClosedFm (pn 1) (pv ρA) →ₕ LocClosedFm (pn 1) (pv σ) →ₕ ClosedTm (pv t) →ₕ
    OpenFm (pn 0) (pv c) (pv t) (pv ρt) →ₕ
    ∃ₕ X' X1' Y' Z' ap', fIsF ρt (allP (pv X')) ∧ₕ fIsF X' (impP (pv cl) (pv X1')) ∧ₕ
      fIsF X1' (impP (pv ρA) (pv Y')) ∧ₕ fIsF Y' (allP (pv Z')) ∧ₕ fIsF Z' (impP (pv ap') (pv σ)) ∧ₕ
      OpenFm (pn 2) (pv ap) (pv t) (pv ap')""",
      [("use", "ofs_all", [0, "c", "t", "ρt", "X"]), ("open", ["X'"]),
       ("use", "ofs_imp", [1, "X", "t", "X'", "cl", "X1"]), ("open", ["cl1", "X1'"]),
       ("use", "ofs_imp", [1, "X1", "t", "X1'", "ρA", "Y"]), ("open", ["ρA1", "Y'"]),
       ("use", "ofs_all", [1, "Y", "t", "Y'", "Z"]), ("open", ["Z'"]),
       ("use", "ofs_imp", [2, "Z", "t", "Z'", "ap", "σ"]), ("open", ["ap'", "σ1"]),
       ("use", "of_id11", ["t", "cl"]), ("use", "of_fun", [1, "t", "cl", "cl1", "cl"]),
       ("use", "of_id11", ["t", "ρA"]), ("use", "of_fun", [1, "t", "ρA", "ρA1", "ρA"]),
       ("use", "of_id12", ["t", "σ"]), ("use", "of_fun", [2, "t", "σ", "σ1", "σ"]),
       ("lean", "ha_split; ha_auto")])

    T("rarr_inst", "From `Red_{A→B}(r) = ∀(cl ⊃ ρA ⊃ ∀(apr ⊃ σ))`, `Closed(a)`, `Red_A(a)` and "
      "`App(r, a, c)` (`ap3`): `Red_B(c)`.", "G cl ρA σ ρr X' X1' Y' Z' apr a c cla ρAa ap2 ap3".split(),
      """fIsF ρr (allP (pv X')) →ₕ fIsF X' (impP (pv cl) (pv X1')) →ₕ fIsF X1' (impP (pv ρA) (pv Y')) →ₕ
    fIsF Y' (allP (pv Z')) →ₕ fIsF Z' (impP (pv apr) (pv σ)) →ₕ Deriv (pv G) (pv ρr) →ₕ
    LocClosedFm (pn 0) (pv ρr) →ₕ LocClosedFm (pn 1) (pv σ) →ₕ ClosedTm (pv a) →ₕ ClosedTm (pv c) →ₕ
    OpenFm (pn 0) (pv cl) (pv a) (pv cla) →ₕ Deriv (pv G) (pv cla) →ₕ
    OpenFm (pn 0) (pv ρA) (pv a) (pv ρAa) →ₕ Deriv (pv G) (pv ρAa) →ₕ
    OpenFm (pn 1) (pv apr) (pv a) (pv ap2) →ₕ OpenFm (pn 0) (pv ap2) (pv c) (pv ap3) →ₕ Deriv (pv G) (pv ap3) →ₕ
    ∃ₕ σc, OpenFm (pn 0) (pv σ) (pv c) (pv σc) ∧ₕ Deriv (pv G) (pv σc)""",
      [("use", "lcf_inv_all", [0, "ρr", "X'"]),
       ("use", "of_tot", ["a", "X'", 1, 0]), ("open", ["Xa"]),
       ("use", "deriv_allE", ["G", "X'", "ρr", "a", "Xa"]),
       ("use", "ofs_imp", [0, "X'", "a", "Xa", "cl", "X1'"]), ("open", ["cla1", "X1a"]),
       ("use", "of_fun", [0, "a", "cl", "cla1", "cla"]),
       ("use", "deriv_tr", ["G", "cla", "cla1"]),
       ("use", "I_impE", ["G", "cla1", "X1a", "Xa"]),
       ("use", "ofs_imp", [0, "X1'", "a", "X1a", "ρA", "Y'"]), ("open", ["ρAa1", "Ya"]),
       ("use", "of_fun", [0, "a", "ρA", "ρAa1", "ρAa"]),
       ("use", "deriv_tr", ["G", "ρAa", "ρAa1"]),
       ("use", "I_impE", ["G", "ρAa1", "Ya", "X1a"]),
       ("use", "ofs_all", [0, "Y'", "a", "Ya", "Z'"]), ("open", ["Za"]),
       ("use", "ofs_imp", [1, "Z'", "a", "Za", "apr", "σ"]), ("open", ["ap2'", "σ1"]),
       ("use", "of_fun", [1, "a", "apr", "ap2'", "ap2"]),
       ("use", "of_id11", ["a", "σ"]), ("use", "of_fun", [1, "a", "σ", "σ1", "σ"]),
       ("use", "open_lc", ["a", "X'", 0, "Xa"]),
       ("use", "lcf_inv_imp", [0, "Xa", "cla1", "X1a"]), ("split",),
       ("use", "lcf_inv_imp", [0, "X1a", "ρAa1", "Ya"]), ("split",),
       ("use", "lcf_inv_all", [0, "Ya", "Za"]),
       ("use", "of_tot", ["c", "Za", 1, 0]), ("open", ["W"]),
       ("use", "deriv_allE", ["G", "Za", "Ya", "c", "W"]),
       ("use", "ofs_imp", [0, "Za", "c", "W", "ap2'", "σ1"]), ("open", ["ap3'", "σc"]),
       ("use", "of_fun2", [0, "c", "ap2'", "ap2", "ap3'", "ap3"]),
       ("use", "deriv_tr", ["G", "ap3", "ap3'"]),
       ("use", "I_impE", ["G", "ap3'", "σc", "W"]),
       ("use", "of_tr", [0, "σ", "σ1", "c", "σc"]),
       ("ex", ["σc"]),
       ("lean", "apply Proves.andI\n· ha_hyp\n· ha_hyp")])

    AB = "wh ap cl ρA σ c X X1 Y Z La La1 La2 L G t r m l w ρt ρr".split()
    AS = """fIsF c (allP (pv X)) →ₕ fIsF X (impP (pv cl) (pv X1)) →ₕ fIsF X1 (impP (pv ρA) (pv Y)) →ₕ
    fIsF Y (allP (pv Z)) →ₕ fIsF Z (impP (pv ap) (pv σ)) →ₕ LocClosedFm (pn 1) (pv c) →ₕ LocClosedFm (pn 1) (pv cl) →ₕ
    LocClosedFm (pn 1) (pv ρA) →ₕ LocClosedFm (pn 1) (pv σ) →ₕ LocClosedFm (pn 3) (pv ap) →ₕ
    fIsF La (allP (pv La1)) →ₕ fIsF La1 (allP (pv La2)) →ₕ fIsF La2 (exP (pv ap)) →ₕ
    LocClosedFm (pn 0) (pv La) →ₕ Deriv (pn 0) (pv La) →ₕ CongFacts (pv wh) (pv ap) (pv L) →ₕ
    RXF (pv wh) (pv σ) →ₕ
    ClosedTm (pv t) →ₕ ClosedTm (pv r) →ₕ fIsF m (cnsP (pv t) (pn 0)) →ₕ
    fIsF l (cnsP (pv r) (pv m)) →ₕ SubFm (pn 0) (pv l) (pv wh) (pv w) →ₕ
    OpenFm (pn 0) (pv c) (pv t) (pv ρt) →ₕ OpenFm (pn 0) (pv c) (pv r) (pv ρr) →ₕ
    Deriv (pv G) (pv w) →ₕ Deriv (pv G) (pv ρr) →ₕ Deriv (pv G) (pv ρt)"""
    RO = ["cl", "ρA", "ap", "σ", "c", "X", "X1", "Y", "Z"]
    st = [("use", "rarr_open", RO + ["t", "ρt"]), ("open", ["Xt", "X1t", "Yt", "Zt", "apt"]),
          ("use", "rarr_open", RO + ["r", "ρr"]), ("open", ["Xr", "X1r", "Yr", "Zr", "apr"]),
          ("use", "open_lc", ["t", "c", 0, "ρt"]), ("use", "lcf_inv_all", [0, "ρt", "Xt"]),
          ("use", "open_lc", ["r", "c", 0, "ρr"]),
          # `∀I`: a fresh `a` (code `xa`); `⊃I` twice
          ("use", "fresh2", ["G", "Xt"]), ("open", ["pa"]),
          ("use", "pv_tot", ["pa"]), ("open", ["xa"]),
          ("use", "I_ctPv", ["pa", "xa"]),
          ("use", "of_tot", ["xa", "Xt", 1, 0]), ("open", ["Xta"]),
          ("back", "allI_b", ["G", "Xt", "pa", "Xta", "ρt", "xa"]),
          ("use", "ofs_imp", [0, "Xt", "xa", "Xta", "cl", "X1t"]), ("open", ["cla", "X1ta"]),
          ("use", "ofs_imp", [0, "X1t", "xa", "X1ta", "ρA", "Yt"]), ("open", ["ρAa", "Yta"]),
          ("use", "ofs_all", [0, "Yt", "xa", "Yta", "Zt"]), ("open", ["Zta"]),
          ("use", "ofs_imp", [1, "Zt", "xa", "Zta", "apt", "σ"]), ("open", ["apta", "σ1"]),
          ("use", "of_id11", ["xa", "σ"]), ("use", "of_fun", [1, "xa", "σ", "σ1", "σ"]),
          ("use", "cns_tot", ["cla", "G"]), ("open", ["G0"]),
          ("back", "I_impI", ["G", "cla", "X1ta", "Xta", "G0"]),
          ("use", "cns_tot", ["ρAa", "G0"]), ("open", ["G1"]),
          ("back", "I_impI", ["G0", "ρAa", "Yta", "X1ta", "G1"]),
          # `∀I`: a fresh `b` (code `xb`); `⊃I`
          ("use", "open_lc", ["xa", "Xt", 0, "Xta"]),
          ("use", "lcf_inv_imp", [0, "Xta", "cla", "X1ta"]), ("split",),
          ("use", "lcf_inv_imp", [0, "X1ta", "ρAa", "Yta"]), ("split",),
          ("use", "lcf_inv_all", [0, "Yta", "Zta"]),
          ("use", "fresh2", ["G1", "Zta"]), ("open", ["pb"]),
          ("use", "pv_tot", ["pb"]), ("open", ["xb"]),
          ("use", "I_ctPv", ["pb", "xb"]),
          ("use", "of_tot", ["xb", "Zta", 1, 0]), ("open", ["Ztab"]),
          ("back", "allI_b", ["G1", "Zta", "pb", "Ztab", "Yta", "xb"]),
          ("use", "ofs_imp", [0, "Zta", "xb", "Ztab", "apta", "σ1"]), ("open", ["aptab", "σb"]),
          ("use", "of_tr", [0, "σ", "σ1", "xb", "σb"]),
          ("use", "cns_tot", ["aptab", "G1"]), ("open", ["G2"]),
          ("back", "I_impI", ["G1", "aptab", "σb", "Ztab", "G2"]),
          # `App(r, a, c)` for some fresh `c` (`∃E` on the fixed lemma)
          ("use", "open_lc", ["r", "ap", 2, "apr"]),
          ("use", "of_tot", ["xa", "apr", 2, 1]), ("open", ["apra"]),
          ("use", "app_ex", ["G2", "La", "La1", "La2", "ap", "r", "xa", "apr", "apra"]), ("open", ["e"]),
          ("use", "open_lc", ["xa", "apr", 1, "apra"]),
          ("use", "fresh3", ["G2", "apra", "σb"]), ("open", ["pc"]),
          ("use", "pv_tot", ["pc"]), ("open", ["xc"]),
          ("use", "I_ctPv", ["pc", "xc"]),
          ("use", "of_tot", ["xc", "apra", 1, 0]), ("open", ["aprac"]),
          ("use", "cns_tot", ["aprac", "G2"]), ("open", ["G3"]),
          ("back", "exE_b", ["G2", "apra", "σb", "pc", "aprac", "e", "xc", "G3"])]
    chain = [("cla", "G", "G0"), ("ρAa", "G0", "G1"), ("aptab", "G1", "G2"), ("aprac", "G2", "G3")]
    for h in ["w", "ρr"]:
        for (ψ, a, b) in chain:
            st.append(("use", "I_weak", [h, ψ, a, b]))
    for k, (ψ, a, b) in enumerate(chain):
        st.append(("use", "I_hyp", [ψ, a, b]))
        for (ψ2, a2, b2) in chain[k + 1:]:
            st.append(("use", "I_weak", [ψ, ψ2, a2, b2]))
    st += [
          # `Red_B(c)`, from `Red_{A→B}(r)`
          ("use", "rarr_inst", ["G3", "cl", "ρA", "σ", "ρr", "Xr", "X1r", "Yr", "Zr", "apr", "xa", "xc", "cla",
                                "ρAa", "apra", "aprac"]),
          ("open", ["σc"]),
          # `b ⟶wh c`, from the congruence lemma
          ("use", "ct_cl", ["t"]), ("use", "ct_cl", ["r"]), ("use", "ct_cl", ["xa"]), ("use", "ct_cl", ["xb"]),
          ("use", "ct_cl", ["xc"]),
          ("use", "sing_tot", ["xa"]), ("open", ["lsa"]),
          ("use", "sing_tot", ["xb"]), ("open", ["lsb"]),
          ("use", "sing_tot", ["xc"]), ("open", ["lsc"]),
          ("use", "cns_tot", ["xa", "m"]), ("open", ["n1"]),
          ("use", "cns_tot", ["xb", "n1"]), ("open", ["la1"]),
          ("use", "cns_tot", ["r", 0]), ("open", ["mr"]),
          ("use", "cns_tot", ["xa", "mr"]), ("open", ["n2"]),
          ("use", "cns_tot", ["xc", "n2"]), ("open", ["la2"]),
          ("use", "open3_sub_c", ["ap", "t", "xa", "xb", "apt", "apta", "aptab", "m", "n1", "la1", "lsa", "lsb"]),
          ("use", "open3_sub_c", ["ap", "r", "xa", "xc", "apr", "apra", "aprac", "mr", "n2", "la2", "lsa", "lsc"]),
          ("use", "cong_inst", ["G3", "L", "wh", "ap", "t", "r", "xa", "xb", "xc", "m", "l", "n1", "la1", "mr", "n2",
                                "la2", "w", "aptab", "aprac"]),
          ("open", ["lbb", "lcb", "w2"]),
          # the induction hypothesis at `B`
          ("ih", ["G3", "xb", "xc", "lbb", "lcb", "w2", "σb", "σc"]),
          ("lean", "ha_hyp")]
    T("rx_arr", "**The arrow case of `red_expand`.** If `Red_B` (`σ`) is closed under weak-head expansion, "
      "so is `Red_{A→B}` (`c`).", AB, AS, st)
