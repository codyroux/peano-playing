import PeanoPlaying.PfTait

/-!
# `CodeNormAt` means what it should

`codeNormAt_spec`: `CodeNormAt(x, f)` holds iff `f` is the code of `∃n. Norm(ẋ, n)`.
Soundness and completeness of the tables involved: `FixK` (the code pack), `NumCode`
(numeral codes, table `JustRC`) and `OpenClosed` (opening a code at a closed term,
table `JustPf`), and opening commutes with coding (`encF_inst0`).
-/

namespace PC
open HA Rz Rz.DSL D PT

/-! ## `FixK` -/

/-- A fact derivable in a one-rule table is the rule's value. -/
theorem derSem_one {v f : Nat} (h : DerSem (fun _ x => x = v) f) : f = v :=
  DerSem.inv (P := fun x => x = v) (fun _ _ _ hx => hx) h

theorem sat_derK (e : Nat → Nat) (f : HA.Tm) :
    sat e (HA.Formula.der JustK f) ↔ eval e f = ptVal kPT := by
  rw [show JustK = oneRule kPT from rfl,
    sat_der (oneRule kPT) (fun _ x => x = ptVal kPT) (fun e => sat_oneRule kPT_cl e)]
  constructor
  · exact derSem_one
  · intro h; rw [h]
    exact Der.sem (fun _ _ _ _ h => h) (Der.step (fun _ _ _ _ h => h) [] (by simp) rfl)

theorem sp_eq_iff {a b c d : Nat} : sp a b = sp c d ↔ a = c ∧ b = d :=
  ⟨sp_inj, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

/-! ## Numeral codes -/

/-- **Soundness of `NumCode`**: a derivable numeral fact `ncF m t` has `t` the code of `m̄`. -/
theorem nc_sound (ρ : Nat → Nat) {f : Nat} (h : DerSem RRC f) :
    ∀ m t, f = ncF m t → t = (encT ρ 0 (Tm.num m)).code := by
  refine DerSem.inv (P := fun f => ∀ m t, f = ncF m t → t = (encT ρ 0 (Tm.num m)).code) ?_ h
  intro E x ih hR m t hx
  subst hx
  simp only [RRC, rcF, fcF, ncF, kC, zC, sC, sp_eq_iff, Nat.reduceEqDiff, false_and, and_false,
    exists_false, exists_const, false_or, or_false, true_and] at hR
  rcases hR with ⟨rfl, rfl⟩ | ⟨m₁, w, ⟨rfl, rfl⟩, hE⟩
  · rfl
  · simp only [Tm.num, encT, LT.code, ih _ hE m₁ w rfl]

/-! ## Opening -/

/-- What derivable opening facts mean. -/
def OpSound (x : Nat) : Prop :=
  (∀ d (t w : LT) r, x = otF d t.code w.code r → r = (t.op d w).code) ∧
  (∀ d (φ : LF) (w : LT) r, x = ofF d φ.code w.code r → r = (φ.op d w).code) ∧
  (∀ (φ : LF) (w : LT) r, x = ocF φ.code w.code r → r = (φ.op 0 w).code)

macro "rpf_simp" : tactic => `(tactic| simp only [RPf, otF, ofF, ctF, pfF, ocF, ioF, eoF, bvC, pvC, zC, sC,
  aC, mC, eqC, botC, andC, orC, impC, exC, allC, LT.code, LF.code, sp_eq_iff, Nat.reduceEqDiff, false_and,
  and_false, exists_false, exists_const, false_or, or_false, true_and, and_true, exists_and_left,
  exists_eq_left, exists_eq_left'] at *)

theorem op_sound {f : Nat} (h : DerSem RPf f) : OpSound f := by
  refine DerSem.inv (P := OpSound) ?_ h
  intro E x ih hR
  refine ⟨?_, ?_, ?_⟩
  · intro d t w r hx
    subst hx
    cases t with
    | bv k =>
      rpf_simp
      rcases hR with ⟨_, _, _, ⟨rfl, rfl, rfl, rfl⟩, hk⟩ | ⟨_, _, _, ⟨rfl, rfl, rfl, rfl⟩, hk⟩ | ⟨rfl, rfl⟩
      · simp only [LT.op, Nat.ne_of_lt hk, ite_false, LT.code]
      · simp only [LT.op, Nat.ne_of_gt hk, ite_false, LT.code]
      · simp only [LT.op, ite_true]
    | pv a => rpf_simp; subst hR; rfl
    | zero => rpf_simp; subst hR; rfl
    | succ t =>
      rpf_simp
      obtain ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, hE⟩ := hR
      simp only [LT.op, LT.code, (ih _ hE).1 _ t w _ rfl]
    | add t u =>
      rpf_simp
      obtain ⟨_, _, _, _, _, _, ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩, hE₁, hE₂⟩ := hR
      simp only [LT.op, LT.code, (ih _ hE₁).1 _ t w _ rfl, (ih _ hE₂).1 _ u w _ rfl]
    | mul t u =>
      rpf_simp
      obtain ⟨_, _, _, _, _, _, ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩, hE₁, hE₂⟩ := hR
      simp only [LT.op, LT.code, (ih _ hE₁).1 _ t w _ rfl, (ih _ hE₂).1 _ u w _ rfl]
  · intro d φ w r hx
    subst hx
    cases φ with
    | eq t u =>
      rpf_simp
      obtain ⟨_, _, _, _, _, _, ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩, hE₁, hE₂⟩ := hR
      simp only [LF.op, LF.code, (ih _ hE₁).1 _ t w _ rfl, (ih _ hE₂).1 _ u w _ rfl]
    | bot => rpf_simp; subst hR; rfl
    | and φ ψ =>
      rpf_simp
      obtain ⟨_, _, _, _, _, _, ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩, hE₁, hE₂⟩ := hR
      simp only [LF.op, LF.code, (ih _ hE₁).2.1 _ φ w _ rfl, (ih _ hE₂).2.1 _ ψ w _ rfl]
    | or φ ψ =>
      rpf_simp
      obtain ⟨_, _, _, _, _, _, ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩, hE₁, hE₂⟩ := hR
      simp only [LF.op, LF.code, (ih _ hE₁).2.1 _ φ w _ rfl, (ih _ hE₂).2.1 _ ψ w _ rfl]
    | imp φ ψ =>
      rpf_simp
      obtain ⟨_, _, _, _, _, _, ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩, hE₁, hE₂⟩ := hR
      simp only [LF.op, LF.code, (ih _ hE₁).2.1 _ φ w _ rfl, (ih _ hE₂).2.1 _ ψ w _ rfl]
    | ex φ =>
      rpf_simp
      obtain ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, hE⟩ := hR
      simp only [LF.op, LF.code, (ih _ hE).2.1 _ φ w _ rfl]
    | all φ =>
      rpf_simp
      obtain ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, hE⟩ := hR
      simp only [LF.op, LF.code, (ih _ hE).2.1 _ φ w _ rfl]
  · intro φ w r hx
    subst hx
    rpf_simp
    obtain ⟨_, _, _, ⟨rfl, rfl, rfl⟩, hE, -⟩ := hR
    exact (ih _ hE).2.1 0 φ w _ rfl

/-! ## The meaning of `CodeNormAt` -/

theorem num_closed (ρ : Nat → Nat) : ∀ x : Nat, (encT ρ 0 (Tm.num x)).closed
  | 0 => trivial
  | x + 1 => num_closed ρ x

/-- The unfolded statement, over abstract codes (no concrete code is ever evaluated). -/
theorem cna_iff (N : LF) (a₁ a₂ a₃ a₄ a₅ a₆ x f : Nat) :
    (∃ K n ap fs sn cl sb wh t, K = kC N.code a₁ a₂ a₃ a₄ a₅ a₆ ∧
        K = _root_.npair n (_root_.npair ap (_root_.npair fs (_root_.npair sn (_root_.npair cl
          (_root_.npair sb wh))))) ∧
        DerSem RRC (_root_.npair 2 (_root_.npair x t)) ∧
        DerSem RPf (_root_.npair 4 (_root_.npair n (_root_.npair t f)))) ↔
      f = (N.op 0 (encT (fun _ => 0) 0 (Tm.num x))).code := by
  constructor
  · intro h
    obtain ⟨K, n, ap, fs, sn, cl, sb, wh, t, hK₁, hK₂, hnc, hoc⟩ := h
    have hn : n = N.code := ((npair_inj (hK₂.symm.trans hK₁)).1)
    have ht : t = (encT (fun _ => 0) 0 (Tm.num x)).code := nc_sound (fun _ => 0) hnc x t rfl
    rw [hn, ht] at hoc
    exact (op_sound hoc).2.2 _ _ f rfl
  · intro hf
    rw [hf]
    exact ⟨_, N.code, a₁, a₂, a₃, a₄, a₅, a₆, (encT (fun _ => 0) 0 (Tm.num x)).code, rfl, rfl,
      nc_sem (fun _ => 0) x, Der.sem RPf.mono (oc_complete _ _ (num_closed _ x))⟩

/-- **`CodeNormAt` means what it should** (variables: `x` is `1`, `f` is `0`): `f` is the code of
`∃n. Norm(ẋ, n)`. -/
theorem codeNormAt_spec (e : Nat → Nat) (x f : Nat) :
    sat (scons f (scons x e)) (CodeNormAtD (lv 0) (lv 1) 2) ↔
      f = (codeOf 0 (objNormEx.inst (Tm.num x))).code := by
  simp only [CodeNormAtD, FixK, KIs, kP, NumCode, ncP, OpenClosed, ocP]
  simp only [fEx, fAnd, sat_ex, sat_and]
  fact_simp
  simp only [fDerK, fDerRC, lv, sat_derK, sat_der _ _ sat_JustRC, eval, scons_succ, scons_zero,
    Nat.reduceSub, ptVal_kPT]
  rw [show codeOf 0 (objNormEx.inst (Tm.num x)) =
      (codeOf 1 objNormEx).op 0 (encT (fun _ => 0) 0 (Tm.num x)) from encF_inst0 _ _ _]
  exact cna_iff _ _ _ _ _ _ _ x f

end PC
