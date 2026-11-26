# Second half of genrect1.py (exec'd there, sharing its globals): `rx_star`.

STRUCT = """fIsF ψ (allP (pv Y1)) →ₕ fIsF Y1 (impP (pv ρ) (pv Y2)) →ₕ fIsF Y2 (allP (pv Y3)) →ₕ
    fIsF Y3 (impP (pv wb) (pv ρ)) →ₕ"""
T("psi_open", "`ψ = ∀(ρ ⊃ ∀(wb ⊃ ρ))` opened at `t`: only `wb` changes (opened at `2`).",
  "ρ wb ψ Y1 Y2 Y3 t ψt".split(),
  STRUCT + """ LocClosedFm (pn 1) (pv ρ) →ₕ ClosedTm (pv t) →ₕ OpenFm (pn 0) (pv ψ) (pv t) (pv ψt) →ₕ
    ∃ₕ U1 U2 U3 wbt, fIsF ψt (allP (pv U1)) ∧ₕ fIsF U1 (impP (pv ρ) (pv U2)) ∧ₕ fIsF U2 (allP (pv U3)) ∧ₕ
      fIsF U3 (impP (pv wbt) (pv ρ)) ∧ₕ OpenFm (pn 2) (pv wb) (pv t) (pv wbt)""",
  [("use", "ofs_all", [0, "ψ", "t", "ψt", "Y1"]), ("open", ["Y1t"]),
   ("use", "ofs_imp", [1, "Y1", "t", "Y1t", "ρ", "Y2"]), ("open", ["ρ1", "Y2t"]),
   ("use", "ofs_all", [1, "Y2", "t", "Y2t", "Y3"]), ("open", ["Y3t"]),
   ("use", "ofs_imp", [2, "Y3", "t", "Y3t", "wb", "ρ"]), ("open", ["wbt", "ρ2"]),
   ("use", "of_id11", ["t", "ρ"]), ("use", "of_fun", [1, "t", "ρ", "ρ1", "ρ"]),
   ("use", "of_id12", ["t", "ρ"]), ("use", "of_fun", [2, "t", "ρ", "ρ2", "ρ"]),
   ("lean", "ha_split; ha_auto")])

T("psi_inst", "From `ψ = ∀(ρ ⊃ ∀(wbt ⊃ ρ))`, `ρ(b)` and `wbt[b, c]`: `ρ(c)`.",
  "G ρ ψ Y1 Y2 Y3 wbt b c ρb wbtb wbtbc".split(),
  """fIsF ψ (allP (pv Y1)) →ₕ fIsF Y1 (impP (pv ρ) (pv Y2)) →ₕ fIsF Y2 (allP (pv Y3)) →ₕ
    fIsF Y3 (impP (pv wbt) (pv ρ)) →ₕ Deriv (pv G) (pv ψ) →ₕ LocClosedFm (pn 0) (pv ψ) →ₕ
    LocClosedFm (pn 1) (pv ρ) →ₕ ClosedTm (pv b) →ₕ ClosedTm (pv c) →ₕ
    OpenFm (pn 0) (pv ρ) (pv b) (pv ρb) →ₕ Deriv (pv G) (pv ρb) →ₕ
    OpenFm (pn 1) (pv wbt) (pv b) (pv wbtb) →ₕ OpenFm (pn 0) (pv wbtb) (pv c) (pv wbtbc) →ₕ Deriv (pv G) (pv wbtbc) →ₕ
    ∃ₕ ρc, OpenFm (pn 0) (pv ρ) (pv c) (pv ρc) ∧ₕ Deriv (pv G) (pv ρc)""",
  [("use", "lcf_inv_all", [0, "ψ", "Y1"]),
   ("use", "of_tot", ["b", "Y1", 1, 0]), ("open", ["Y1b"]),
   ("use", "deriv_allE", ["G", "Y1", "ψ", "b", "Y1b"]),
   ("use", "ofs_imp", [0, "Y1", "b", "Y1b", "ρ", "Y2"]), ("open", ["ρb1", "Y2b"]),
   ("use", "of_fun", [0, "b", "ρ", "ρb1", "ρb"]),
   ("use", "deriv_tr", ["G", "ρb", "ρb1"]),
   ("use", "I_impE", ["G", "ρb1", "Y2b", "Y1b"]),
   ("use", "ofs_all", [0, "Y2", "b", "Y2b", "Y3"]), ("open", ["Y3b"]),
   ("use", "ofs_imp", [1, "Y3", "b", "Y3b", "wbt", "ρ"]), ("open", ["wbtb1", "ρ1"]),
   ("use", "of_fun", [1, "b", "wbt", "wbtb1", "wbtb"]),
   ("use", "of_id11", ["b", "ρ"]), ("use", "of_fun", [1, "b", "ρ", "ρ1", "ρ"]),
   ("use", "open_lc", ["b", "Y1", 0, "Y1b"]),
   ("use", "lcf_inv_imp", [0, "Y1b", "ρb1", "Y2b"]), ("split",),
   ("use", "lcf_inv_all", [0, "Y2b", "Y3b"]),
   ("use", "of_tot", ["c", "Y3b", 1, 0]), ("open", ["W"]),
   ("use", "deriv_allE", ["G", "Y3b", "Y2b", "c", "W"]),
   ("use", "ofs_imp", [0, "Y3b", "c", "W", "wbtb1", "ρ1"]), ("open", ["wbtbc1", "ρc"]),
   ("use", "of_fun2", [0, "c", "wbtb1", "wbtb", "wbtbc1", "wbtbc"]),
   ("use", "deriv_tr", ["G", "wbtbc", "wbtbc1"]),
   ("use", "I_impE", ["G", "wbtbc1", "ρc", "W"]),
   ("use", "of_tr", [0, "ρ", "ρ1", "c", "ρc"]),
   ("ex", ["ρc"]), ("lean", "apply Proves.andI\n· ha_hyp\n· ha_hyp")])

T("zeroat_sub", "The instance of `bv 0 = 0` at `[x]` is `x = 0`.", "Z0 x z' l e".split(),
  """fIsF l (cnsP (pv x) (pn 0)) →ₕ fIsF z' zP →ₕ fIsF e (eqP (pv x) (pv z')) →ₕ ZeroAtF Z0 →ₕ
    SubFm (pn 0) (pv l) (pv Z0) (pv e)""",
  [("open", ["b0", "z"]),
   ("use", "ISU_offZ", [0]), ("use", "ISU_nthZ", ["x", 0, "l"]),
   ("use", "ISU_stBvGe", [0, "l", 0, 0, "x", "b0"]),
   ("use", "st2_z", [0, "l", "z", "z'"]),
   ("use", "ISU_sfEq", [0, "l", "b0", "z", "x", "z'", "Z0", "e"]), ("lean", "ha_hyp")])


def intro2(G, ct, Ys, wbt, b, c, Gs):
    """On `ct = ∀(ρ ⊃ ∀(wbt ⊃ ρ))` (flat `Ys`, `LC 0 ct`): `∀I b, ⊃I ρ(b), ∀I c, ⊃I wbt[b, c]`;
    the goal becomes `ρ(c)` (code `ρ` + `c`)."""
    Y1, Y2, Y3 = Ys
    G1, G2 = Gs
    return [
      ("use", "lcf_inv_all", [0, ct, Y1]),
      ("use", "fresh2", [G, Y1]), ("open", ["p" + b]),
      ("use", "pv_tot", ["p" + b]), ("open", [b]),
      ("use", "I_ctPv", ["p" + b, b]),
      ("use", "of_tot", [b, Y1, 1, 0]), ("open", [Y1 + b]),
      ("back", "allI_b", [G, Y1, "p" + b, Y1 + b, ct, b]),
      ("use", "ofs_imp", [0, Y1, b, Y1 + b, "ρ", Y2]), ("open", ["ρ" + b, Y2 + b]),
      ("use", "ofs_all", [0, Y2, b, Y2 + b, Y3]), ("open", [Y3 + b]),
      ("use", "ofs_imp", [1, Y3, b, Y3 + b, wbt, "ρ"]), ("open", [wbt + b, "ρ1" + b]),
      ("use", "of_id11", [b, "ρ"]), ("use", "of_fun", [1, b, "ρ", "ρ1" + b, "ρ"]),
      ("use", "cns_tot", ["ρ" + b, G]), ("open", [G1]),
      ("back", "I_impI", [G, "ρ" + b, Y2 + b, Y1 + b, G1]),
      ("use", "open_lc", [b, Y1, 0, Y1 + b]),
      ("use", "lcf_inv_imp", [0, Y1 + b, "ρ" + b, Y2 + b]), ("split",),
      ("use", "lcf_inv_all", [0, Y2 + b, Y3 + b]),
      ("use", "fresh2", [G1, Y3 + b]), ("open", ["p" + c]),
      ("use", "pv_tot", ["p" + c]), ("open", [c]),
      ("use", "I_ctPv", ["p" + c, c]),
      ("use", "of_tot", [c, Y3 + b, 1, 0]), ("open", [Y3 + b + c]),
      ("back", "allI_b", [G1, Y3 + b, "p" + c, Y3 + b + c, Y2 + b, c]),
      ("use", "ofs_imp", [0, Y3 + b, c, Y3 + b + c, wbt + b, "ρ1" + b]), ("open", [wbt + b + c, "ρ" + c]),
      ("use", "of_tr", [0, "ρ", "ρ1" + b, c, "ρ" + c]),
      ("use", "cns_tot", [wbt + b + c, G1]), ("open", [G2]),
      ("back", "I_impI", [G1, wbt + b + c, "ρ" + c, Y3 + b + c, G2])]


FIX = "Z0 Sz E L0 Ls".split()
FIXP = """LocClosedFm (pn 1) (pv ρ) →ₕ LocClosedFm (pn 3) (pv wb) →ₕ ZeroAtF Z0 →ₕ SuccAtF Sz →ₕ EqAtF E →ₕ
    WB0H (pv Z0) (pv wb) (pv E) (pv L0) →ₕ WBSH (pv Sz) (pv wb) (pv wh) (pv Ls) →ₕ"""
PSIP = STRUCT + " LocClosedFm (pn 1) (pv ψ) →ₕ"
PSIA = ["ρ", "wb", "ψ", "Y1", "Y2", "Y3"]

T("rxs_base", "The base of `rx_star`: `ψ[0]`.", ["G", "ρ", "wb", "wh"] + FIX + "ψ Y1 Y2 Y3 zc ψ0".split(),
  FIXP + "\n    " + PSIP + " fIsF zc zP →ₕ OpenFm (pn 0) (pv ψ) (pv zc) (pv ψ0) →ₕ Deriv (pv G) (pv ψ0)",
  [("use", "I_ctZ", ["zc"]),
   ("use", "psi_open", PSIA + ["zc", "ψ0"]), ("open", ["U1", "U2", "U3", "wbz"]),
   ("use", "open_lc", ["zc", "ψ", 0, "ψ0"])]
  + intro2("G", "ψ0", ["U1", "U2", "U3"], "wbz", "xb", "xa", ["G1", "G2"])
  + [("use", "I_hyp", ["ρxb", "G", "G1"]), ("use", "I_weak", ["ρxb", "wbzxbxa", "G1", "G2"]),
     ("use", "I_hyp", ["wbzxbxa", "G1", "G2"]),
     ("use", "ct_cl", ["zc"]), ("use", "ct_cl", ["xb"]), ("use", "ct_cl", ["xa"]),
     ("use", "sing_tot", ["xb"]), ("open", ["sxb"]),
     ("use", "sing_tot", ["xa"]), ("open", ["sxa"]),
     ("use", "cns_tot", ["zc", 0]), ("open", ["k1"]),
     ("use", "cns_tot", ["xb", "k1"]), ("open", ["k2"]),
     ("use", "cns_tot", ["xa", "k2"]), ("open", ["k3"]),
     ("use", "open3_sub_c", ["wb", "zc", "xb", "xa", "wbz", "wbzxb", "wbzxbxa", "k1", "k2", "k3", "sxb", "sxa"]),
     ("use", "eq_tot", ["zc", "zc"]), ("open", ["qz"]),
     ("use", "zeroat_sub", ["Z0", "zc", "zc", "k1", "qz"]),
     ("use", "I_refl", ["G2", "zc", "qz"]),
     ("use", "wb0_inst", ["G2", "L0", "Z0", "wb", "E", "zc", "xb", "xa", "k1", "qz", "k3", "k2", "k1", "wbzxbxa"]),
     ("open", ["e0", "e1", "we"]),
     ("use", "eq_tot", ["xa", "xb"]), ("open", ["q1"]),
     ("use", "eqat_sub", ["E", "xa", "xb", "e1", "e0", "q1"]),
     ("use", "sf_fun", [0, "e0", "E", "q1", "we"]),
     ("use", "deriv_tr", ["G2", "we", "q1"]),
     ("use", "eq_tot", ["xb", "xa"]), ("open", ["q2"]),
     ("use", "eq_sym", ["G2", "xa", "xb", "q1", "q2"]),
     ("use", "eq_rw", ["G2", "ρ", "xb", "xa", "ρxb", "ρxa", "q2"]),
     ("lean", "ha_hyp")])

T("rxs_step", "The step of `rx_star`: `ψ[a] ⊢ ψ[S a]`.",
  ["G", "ρ", "wb", "wh"] + FIX + "ψ Y1 Y2 Y3 pa xa sxa ψa ψs G'".split(),
  FIXP + "\n    " + PSIP + """ RXF (pv wh) (pv ρ) →ₕ fIsF xa (pvP (pv pa)) →ₕ fIsF sxa (sP (pv xa)) →ₕ
    OpenFm (pn 0) (pv ψ) (pv xa) (pv ψa) →ₕ OpenFm (pn 0) (pv ψ) (pv sxa) (pv ψs) →ₕ
    fIsF G' (cnsP (pv ψa) (pv G)) →ₕ Deriv (pv G') (pv ψs)""",
  [("use", "I_ctPv", ["pa", "xa"]), ("use", "I_ctS", ["xa", "sxa"]),
   ("use", "psi_open", PSIA + ["xa", "ψa"]), ("open", ["A1", "A2", "A3", "wba"]),
   ("use", "open_lc", ["xa", "ψ", 0, "ψa"]),
   ("use", "psi_open", PSIA + ["sxa", "ψs"]), ("open", ["S1", "S2", "S3", "wbs"]),
   ("use", "open_lc", ["sxa", "ψ", 0, "ψs"]),
   ("use", "I_hyp", ["ψa", "G", "G'"])]
  + intro2("G'", "ψs", ["S1", "S2", "S3"], "wbs", "xb", "xc", ["G1", "G2"])
  + [("use", "I_weak", ["ψa", "ρxb", "G'", "G1"]), ("use", "I_weak", ["ψa", "wbsxbxc", "G1", "G2"]),
     ("use", "I_hyp", ["ρxb", "G'", "G1"]), ("use", "I_weak", ["ρxb", "wbsxbxc", "G1", "G2"]),
     ("use", "I_hyp", ["wbsxbxc", "G1", "G2"]),
     ("use", "ct_cl", ["sxa"]), ("use", "ct_cl", ["xa"]), ("use", "ct_cl", ["xb"]), ("use", "ct_cl", ["xc"]),
     ("use", "cns_tot", ["xa", 0]), ("open", ["m1"]),
     ("use", "cns_tot", ["sxa", "m1"]), ("open", ["m0"]),
     ("use", "eq_tot", ["sxa", "sxa"]), ("open", ["qs"]),
     ("use", "succat_sub", ["Sz", "sxa", "xa", "m1", "m0", "sxa", "qs"]),
     ("use", "I_refl", ["G2", "sxa", "qs"]),
     ("use", "sing_tot", ["xb"]), ("open", ["sxb"]),
     ("use", "sing_tot", ["xc"]), ("open", ["sxc"]),
     ("use", "cns_tot", ["sxa", 0]), ("open", ["n1"]),
     ("use", "cns_tot", ["xb", "n1"]), ("open", ["n2"]),
     ("use", "cns_tot", ["xc", "n2"]), ("open", ["n3"]),
     ("use", "open3_sub_c", ["wb", "sxa", "xb", "xc", "wbs", "wbsxb", "wbsxbxc", "n1", "n2", "n3", "sxb", "sxc"]),
     ("back", "wbs_inst", ["G2", "ρxc", "Ls", "Sz", "wb", "wh", "sxa", "xa", "xb", "xc", "m0", "m1", "qs",
                           "n3", "n2", "n1", "wbsxbxc"]),
     ("intros", ["xz", "G3", "h", "v0", "v1", "u0_0", "u0_1", "u1_0", "u1_1", "u1_2"]),
     ("use", "I_weak", ["ψa", "h", "G2", "G3"]), ("use", "I_weak", ["ρxb", "h", "G2", "G3"]),
     ("use", "ct_cl", ["xz"]),
     ("use", "open_lc", ["xa", "wb", 2, "wba"]),
     ("use", "of_tot", ["xb", "wba", 2, 1]), ("open", ["wbaxb"]),
     ("use", "open_lc", ["xb", "wba", 1, "wbaxb"]),
     ("use", "of_tot", ["xz", "wbaxb", 1, 0]), ("open", ["wbaxbxz"]),
     ("use", "sing_tot", ["xz"]), ("open", ["sxz"]),
     ("use", "open3_sub_c", ["wb", "xa", "xb", "xz", "wba", "wbaxb", "wbaxbxz", "u1_2", "u1_1", "u1_0", "sxb", "sxz"]),
     ("use", "sf_fun", [0, "u1_0", "wb", "wbaxbxz", "v1"]),
     ("use", "deriv_tr", ["G3", "v1", "wbaxbxz"]),
     ("use", "psi_inst", ["G3", "ρ", "ψa", "A1", "A2", "A3", "wba", "xb", "xz", "ρxb", "wbaxb", "wbaxbxz"]),
     ("open", ["ρxz"]),
     ("ih", ["G3", "xc", "xz", "u0_1", "u0_0", "v0", "ρxc", "ρxz"]),
     ("lean", "ha_hyp")])

T("rx_star_all", "`∀i. ψ(i)` is derivable.", ["G", "ρ", "wb", "wh"] + FIX + "ψ Y1 Y2 Y3 c".split(),
  FIXP + "\n    " + PSIP + " RXF (pv wh) (pv ρ) →ₕ fIsF c (allP (pv ψ)) →ₕ Deriv (pv G) (pv c)",
  [("lean", "refine Proves.cut (Proves.ofNil z_tot) ?_; r_simp"), ("open", ["zc"]),
   ("use", "of_tot", ["zc", "ψ", 1, 0]), ("open", ["ψ0"]),
   ("use", "rxs_base", ["G", "ρ", "wb", "wh"] + FIX + ["ψ", "Y1", "Y2", "Y3", "zc", "ψ0"]),
   ("back", "ind_b", ["G", "ψ", "c", "ψ0", "zc"]),
   ("intros", ["pa", "xa", "sxa", "ψa", "ψs", "G'"]),
   ("use", "rxs_step", ["G", "ρ", "wb", "wh"] + FIX + ["ψ", "Y1", "Y2", "Y3", "pa", "xa", "sxa", "ψa", "ψs", "G'"]),
   ("lean", "ha_hyp")])

RS = ["G", "ρ", "wb", "wh"] + FIX + "i r r' li2 li1 li0 w ρr' ρr".split()
T("rx_star", "**`Red` is closed under expansion by `i` weak-head steps**: from `WB(i, r, r')` and `ρ(r')`, `ρ(r)`.",
  RS, FIXP + """ RXF (pv wh) (pv ρ) →ₕ ClosedTm (pv i) →ₕ ClosedTm (pv r) →ₕ ClosedTm (pv r') →ₕ
    fIsF li2 (cnsP (pv i) (pn 0)) →ₕ fIsF li1 (cnsP (pv r') (pv li2)) →ₕ fIsF li0 (cnsP (pv r) (pv li1)) →ₕ
    SubFm (pn 0) (pv li0) (pv wb) (pv w) →ₕ Deriv (pv G) (pv w) →ₕ
    OpenFm (pn 0) (pv ρ) (pv r') (pv ρr') →ₕ Deriv (pv G) (pv ρr') →ₕ OpenFm (pn 0) (pv ρ) (pv r) (pv ρr) →ₕ
    Deriv (pv G) (pv ρr)""",
  [("use", "imp_tot", ["wb", "ρ"]), ("open", ["Y3"]),
   ("use", "all_tot", ["Y3"]), ("open", ["Y2"]),
   ("use", "imp_tot", ["ρ", "Y2"]), ("open", ["Y1"]),
   ("use", "all_tot", ["Y1"]), ("open", ["ψ"]),
   ("use", "all_tot", ["ψ"]), ("open", ["c"]),
   ("use", "lc_psiS", ["ρ", "wb", "ψ", "Y1", "Y2", "Y3"]),
   ("use", "lc_all0", ["ψ", "c"]),
   ("use", "rx_star_all", ["G", "ρ", "wb", "wh"] + FIX + ["ψ", "Y1", "Y2", "Y3", "c"]),
   ("use", "of_tot", ["i", "ψ", 1, 0]), ("open", ["ψi"]),
   ("use", "deriv_allE", ["G", "ψ", "c", "i", "ψi"]),
   ("use", "psi_open", PSIA + ["i", "ψi"]), ("open", ["I1", "I2", "I3", "wbi"]),
   ("use", "open_lc", ["i", "ψ", 0, "ψi"]),
   ("use", "open_lc", ["i", "wb", 2, "wbi"]),
   ("use", "of_tot", ["r'", "wbi", 2, 1]), ("open", ["wbir'"]),
   ("use", "open_lc", ["r'", "wbi", 1, "wbir'"]),
   ("use", "of_tot", ["r", "wbir'", 1, 0]), ("open", ["wbir'r"]),
   ("use", "ct_cl", ["i"]), ("use", "ct_cl", ["r"]), ("use", "ct_cl", ["r'"]),
   ("use", "sing_tot", ["r'"]), ("open", ["sr'"]),
   ("use", "sing_tot", ["r"]), ("open", ["sr"]),
   ("use", "open3_sub_c", ["wb", "i", "r'", "r", "wbi", "wbir'", "wbir'r", "li2", "li1", "li0", "sr'", "sr"]),
   ("use", "sf_fun", [0, "li0", "wb", "wbir'r", "w"]),
   ("use", "deriv_tr", ["G", "w", "wbir'r"]),
   ("use", "psi_inst", ["G", "ρ", "ψi", "I1", "I2", "I3", "wbi", "r'", "r", "ρr'", "wbir'", "wbir'r"]),
   ("open", ["ρc"]),
   ("use", "of_fun", [0, "r", "ρ", "ρr", "ρc"]),
   ("use", "deriv_tr", ["G", "ρc", "ρr"]),
   ("lean", "ha_hyp")])

src = HEAD + "\n".join(OUT) + "\nend PC\n"
open("../PeanoPlaying/PfRect1.lean", "w", encoding="utf-8").write(src)
print("ok")
