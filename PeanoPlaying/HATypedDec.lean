import PeanoPlaying.HATyped

/-!
# Decidability of typing, inside HA: the inductions
-/

namespace Rz
open DSL HA
open HA.Tm (var zero succ add mul)

namespace DSL
open PT
/-- Lookups are unique, or there is none. -/
@[simp] def LkU (G k : T) : F :=
  fOr (fEx fun A => fAnd (LkH (pv G) (pv k) (pv A))
      (fAll fun B => fImp (LkH (pv G) (pv k) (pv B)) (fEq B A)))
    (fAll fun B => fNot (LkH (pv G) (pv k) (pv B)))
/-- Types are unique, or there is none. -/
@[simp] def TyU (G a : T) : F :=
  fOr (fEx fun A => fAnd (TyH (pv G) (pv a) (pv A))
      (fAll fun B => fImp (TyH (pv G) (pv a) (pv B)) (fEq B A)))
    (fAll fun B => fNot (TyH (pv G) (pv a) (pv B)))
@[simp] def OkD (A : T) : F := fOr (OkH (pv A)) (fNot (OkH (pv A)))
@[simp] def fLtF (a b : T) : F := fun d => HA.Formula.lt (a d) (b d)
end DSL

macro "dsl_simp'" : tactic => `(tactic| simp only [LkU, TyU, OkD, fLtF, fEx, fAll, fAnd, fOr, fImp, fEq,
  fBot, tAdd, tMul, tS, tZ, tN, fAnds, fOrs, fPF, fEF, letPF, buildF, fIsF, fPremF, fNot, fDerH,
  TyH, LkH, OkH, tyP, lkP, okP, arrP, prodP, rectP, ps9, PT.v, PT.n, PT.s, PT.p, lv,
  Nat.reduceSub, Nat.reduceAdd, Nat.sub_zero, Nat.zero_sub])

/-- Use a closed lemma once, forward. -/
macro "ha_apply " t:term : tactic => `(tactic| (
  refine HA.Proves.cut (HA.Proves.ofNil $t) ?_
  dsl_simp'
  ha_fwd_head))

/-- Add a closed lemma to the context. -/
macro "ha_have " t:term : tactic => `(tactic| (
  refine HA.Proves.cut (HA.Proves.ofNil $t) ?_
  dsl_simp'))

macro "hs" : tactic => `(tactic| try ha_simp)

theorem lk_dec : [] ⊢ₕ (fAll fun k => fAll fun G => LkU G k) 0 := by
  dsl_simp'
  apply Proves.ind
  · hs
    apply Proves.allI; hs
    ha_get zs := zero_or_succ.inst1 (var 0)
    refine Proves.cut zs.ofNil ?_
    ha_split
    · apply Proves.orI₂; ha_intros; ha_split
      ha_apply lk_inv
      ha_split
      all_goals ha_cc
    · ha_get ps := pair_surj.inst1 (var 0)
      refine Proves.cut ps.ofNil ?_
      ha_split
      apply Proves.orI₁
      ha_apply lk_intro0
      ha_split
      ha_wit; hs
      apply Proves.andI
      · ha_auto
      · ha_intros; ha_split
        ha_apply lk_inv
        ha_split
        all_goals ha_cc
  · ha_intros
    ha_get zs := zero_or_succ.inst1 (var 0)
    refine Proves.cut zs.ofNil ?_
    ha_split
    · apply Proves.orI₂; ha_intros; ha_split
      ha_apply lk_inv
      ha_split
      all_goals ha_cc
    · ha_get ps := pair_surj.inst1 (var 0)
      refine Proves.cut ps.ofNil ?_
      ha_split
      refine Proves.cut (Proves.allE (t := var 0) (#h 2)) ?_; hs
      ha_split
      · apply Proves.orI₁
        ha_apply lk_intro1
        ha_split
        ha_wit; hs
        apply Proves.andI
        · ha_auto
        · ha_intros; ha_split
          ha_apply lk_inv
          ha_split
          all_goals ha_chain
      · apply Proves.orI₂; ha_intros; ha_split
        ha_apply lk_inv
        ha_split
        all_goals ha_chain

/-! ## Bounds on components -/

theorem lt_inner : [] ⊢ₕ (fAll fun t => fAll fun p => fAll fun c => fAll fun x => fAll fun y =>
    fImp (fPF (tS t) p c) (fImp (fPF x y p) (fAnd (fLtF x c) (fLtF y c)))) 0 := by
  dsl_simp'; ha_intros
  exact .andI (Proves.pair_lt_inner (#h 1) (#h 0)).1 (Proves.pair_lt_inner (#h 1) (#h 0)).2

theorem lt_snd : [] ⊢ₕ (fAll fun t => fAll fun p => fAll fun c =>
    fImp (fPF (tS t) p c) (fLtF p c)) 0 := by
  dsl_simp'; ha_intros
  exact Proves.pair_lt_snd (#h 0)

theorem lt_comp : [] ⊢ₕ (fAll fun x => fAll fun y => fAll fun q => fAll fun c =>
    fImp (fPF x y q) (fImp (fLtF q c) (fAnd (fLtF x c) (fLtF y c)))) 0 := by
  dsl_simp'; ha_intros
  refine Proves.cut (Proves.pair_le (#h 1)) ?_
  unfold Formula.lt
  refine Proves.exE (#h 1) (Proves.exE (#h 1) ?_)
  ha_simp
  exact .andI (Proves.exI (t := add (add (var 1) (var 0)) (var 4)) (by ha_simp; ha_ring))
    (Proves.exI (t := add (add (var 1) (var 0)) (var 5)) (by ha_simp; ha_ring))

theorem lt_inner₂ : [] ⊢ₕ (fAll fun t => fAll fun p => fAll fun c => fAll fun x => fAll fun y =>
    fImp (fPF (tS t) p c) (fImp (fPF x y p) (fLtF y c))) 0 := by
  dsl_simp'; ha_intros
  exact (Proves.pair_lt_inner (#h 1) (#h 0)).2

theorem lt_rect : [] ⊢ₕ (fAll fun t => fAll fun p => fAll fun c => fAll fun z => fAll fun q =>
    fAll fun f => fAll fun n => fImp (fPF (tS t) p c) (fImp (fPF z q p) (fImp (fPF f n q)
      (fAnds [fLtF z c, fLtF f c, fLtF n c])))) 0 := by
  dsl_simp'; ha_intros
  refine Proves.andI (Proves.pair_lt_inner (#h 2) (#h 1)).1 ?_
  refine Proves.cut (Proves.pair_lt_inner (#h 2) (#h 1)).2 ?_
  refine Proves.cut (Proves.pair_le (#h 1)) ?_
  unfold Formula.lt
  refine Proves.exE (#h 1) (Proves.exE (#h 1) ?_)
  ha_simp
  exact .andI (Proves.exI (t := add (add (var 1) (var 0)) (var 2)) (by ha_simp; ha_ring))
    (Proves.exI (t := add (add (var 1) (var 0)) (var 3)) (by ha_simp; ha_ring))

/-! ## Type codes -/

/-- Introduce, or refute, a disjunction, with the given introduction and
inversion lemmas. -/
macro "decide_by " i:term " , " v:term : tactic => `(tactic| first
  | (apply HA.Proves.orI₁; (first | ha_apply $i | ha_have $i); ha_split; ha_auto; done)
  | (apply HA.Proves.orI₂; ha_intros; ha_split; ha_apply $v; ha_split; ha_chain; done))

theorem ok_dec : [] ⊢ₕ (fAll fun A => OkD A) 0 := by
  dsl_simp'
  apply Proves.strongInd
  apply Proves.allI; apply Proves.impI; simp only [Formula.prior]; hs
  ha_get ps := pair_surj.inst1 (var 0)
  refine Proves.cut ps.ofNil ?_; ha_split
  ha_get ps₂ := pair_surj.inst1 (var 0)
  refine Proves.cut ps₂.ofNil ?_; ha_split
  -- `Y, X, r, g, A` are `0, …, 4`
  ha_get z₁ := zero_or_succ.inst1 (var 3)
  refine Proves.cut z₁.ofNil ?_; ha_split
  · ha_get ed := (eq_dec.inst1 (var 4)).inst1 zero
    refine Proves.cut ed.ofNil ?_; ha_split
    · decide_by ok_intro_0, ok_inv_0
    · decide_by ok_intro_0, ok_inv_0
  · ha_get z₂ := zero_or_succ.inst1 (var 0)
    refine Proves.cut z₂.ofNil ?_; ha_split
    · ha_apply lt_inner; ha_split
      ha_chain
      all_goals decide_by ok_intro_1, ok_inv_1
    · ha_get z₃ := zero_or_succ.inst1 (var 0)
      refine Proves.cut z₃.ofNil ?_; ha_split
      · ha_apply lt_inner; ha_split
        ha_chain
        all_goals decide_by ok_intro_2, ok_inv_2
      · decide_by ok_intro_0, ok_inv_big

/-! ## Terms -/

/-- Introduce, or refute, unique typing. -/
macro "decide_ty " i:term " , " v:term : tactic => `(tactic| first
  | (apply HA.Proves.orI₁; (first | ha_apply $i | ha_have $i); ha_split; ha_wit; hs;
     apply HA.Proves.andI; focus (ha_auto; done);
     ha_intros; ha_split; ha_apply $v; ha_split; ha_chain; done)
  | (apply HA.Proves.orI₂; ha_intros; ha_split; ha_apply $v; ha_split; ha_chain; done))

macro "zs " t:term : tactic => `(tactic| (
  have zs := zero_or_succ.inst1 $t
  ha_simp at zs
  refine HA.Proves.cut zs.ofNil ?_; clear zs; ha_split))

macro "surj " t:term : tactic => `(tactic| (
  have ps := pair_surj.inst1 $t
  ha_simp at ps
  refine HA.Proves.cut ps.ofNil ?_; clear ps; ha_split))

macro "eqdec " t:term " , " u:term : tactic => `(tactic| (
  have ed := (eq_dec.inst1 $t).inst1 $u
  ha_simp at ed
  refine HA.Proves.cut ed.ofNil ?_; clear ed; ha_split))

namespace DSL
/-- The induction hypothesis for terms. -/
@[simp] def IHty (a : T) : F := fAll fun y => fImp (fLtF y a) (fAll fun G => TyU G y)
end DSL

/-- The statement of a case: the term `a = ⟨g, r⟩` with tag `g`. -/
abbrev caseStmt (k : Nat) : HA.Formula := (fAll fun a => fAll fun G => fAll fun g => fAll fun r =>
  fImp (fPF g r a) (fImp (fEq g (tN k)) (fImp (IHty a) (TyU G a)))) 0

macro "case_start" : tactic => `(tactic| (
  simp only [caseStmt, IHty]; dsl_simp'; ha_intros; ha_split))

set_option maxHeartbeats 0 in
theorem case_app : [] ⊢ₕ caseStmt 1 := by
  case_start
  -- `r, g, G, a` are `0, …, 3`
  surj (var 0)
  ha_apply lt_inner; ha_split
  ha_fwd; ha_fwd
  ha_spec (var 4); ha_spec (var 4); ha_split
  · -- both typed: `A₂, A₁` are `3, 7`; decompose `A₁ = ⟨h, ⟨X, Y⟩⟩`
    surj (var 7); surj (var 0)
    zs (var 3)
    · decide_ty ty_intro_app, ty_inv_app
    zs (var 0)
    · eqdec (var 2), (var 8)
      all_goals decide_ty ty_intro_app, ty_inv_app
    · decide_ty ty_intro_app, ty_inv_app
  all_goals decide_ty ty_intro_app, ty_inv_app

set_option maxHeartbeats 0 in
theorem case_var : [] ⊢ₕ caseStmt 0 := by
  case_start
  ha_inst lk_dec at [var 0, var 2]; dsl_simp'; hs; ha_split
  all_goals decide_ty ty_intro_var, ty_inv_var

set_option maxHeartbeats 0 in
theorem case_lam : [] ⊢ₕ caseStmt 2 := by
  case_start
  surj (var 0)
  -- `b, A₀, r, g, G, a` are `0, …, 5`
  ha_apply lt_inner₂; ha_fwd
  ha_inst ok_dec at [var 1]; dsl_simp'; hs
  refine Proves.exE (Proves.pair_ex (var 1) (var 4)) ?_; hs
  ha_spec (succ (var 0)); ha_split
  all_goals decide_ty ty_intro_lam, ty_inv_lam

set_option maxHeartbeats 0 in
theorem case_zero : [] ⊢ₕ caseStmt 3 := by
  case_start
  eqdec (var 0), zero
  · apply HA.Proves.orI₁
    ha_inst ty_intro_zero at [var 2, var 3]; dsl_simp'; hs
    apply HA.Proves.impL; focus (ha_auto; done)
    ha_split; ha_wit; hs
    apply HA.Proves.andI
    · ha_auto
    ha_intros; ha_split; ha_apply ty_inv_zero; ha_split
    ha_chain
  · decide_ty ty_intro_zero, ty_inv_zero

set_option maxHeartbeats 0 in
theorem case_succ : [] ⊢ₕ caseStmt 4 := by
  case_start
  ha_apply lt_snd; ha_fwd
  ha_spec (var 2); ha_split
  · eqdec (var 3), zero
    all_goals decide_ty ty_intro_succ, ty_inv_succ
  · decide_ty ty_intro_succ, ty_inv_succ

set_option maxHeartbeats 0 in
theorem case_pair : [] ⊢ₕ caseStmt 6 := by
  case_start
  surj (var 0)
  ha_apply lt_inner; ha_split
  ha_fwd; ha_fwd
  ha_spec (var 4); ha_spec (var 4); ha_split
  all_goals decide_ty ty_intro_pair, ty_inv_pair

set_option maxHeartbeats 0 in
theorem case_fst : [] ⊢ₕ caseStmt 7 := by
  case_start
  ha_apply lt_snd; ha_fwd
  ha_spec (var 2); ha_split
  · -- `A'` is `3`; decompose `A' = ⟨h, ⟨X, Y⟩⟩`
    surj (var 3); surj (var 0)
    -- `Y, X, q, h` are `0, …, 3`
    zs (var 3)
    · decide_ty ty_intro_fst, ty_inv_fst
    zs (var 0)
    · decide_ty ty_intro_fst, ty_inv_fst
    zs (var 0)
    · decide_ty ty_intro_fst, ty_inv_fst
    · decide_ty ty_intro_fst, ty_inv_fst
  · decide_ty ty_intro_fst, ty_inv_fst

set_option maxHeartbeats 0 in
theorem case_snd : [] ⊢ₕ caseStmt 8 := by
  case_start
  ha_apply lt_snd; ha_fwd
  ha_spec (var 2); ha_split
  · surj (var 3); surj (var 0)
    zs (var 3)
    · decide_ty ty_intro_snd, ty_inv_snd
    zs (var 0)
    · decide_ty ty_intro_snd, ty_inv_snd
    zs (var 0)
    · decide_ty ty_intro_snd, ty_inv_snd
    · decide_ty ty_intro_snd, ty_inv_snd
  · decide_ty ty_intro_snd, ty_inv_snd

set_option maxHeartbeats 0 in
theorem case_rect : [] ⊢ₕ caseStmt 5 := by
  case_start
  surj (var 0); surj (var 0)
  -- `n, f, q, z, r, g, G, a` are `0, …, 7`
  ha_apply lt_rect; ha_split
  ha_fwd; ha_fwd; ha_fwd
  ha_spec (var 6); ha_spec (var 6); ha_spec (var 6); ha_split
  · -- all typed: `A_z, A_n, A_f` are `3, 7, 11`
    eqdec (var 7), zero
    · surj (var 11); surj (var 0)
      -- `Y₁, X₁, q₁, h₁` are `0, …, 3`; `A_z` is `7`
      zs (var 3)
      · decide_ty ty_intro_rect, ty_inv_rect
      zs (var 0)
      · eqdec (var 2), zero
        · surj (var 1); surj (var 0)
          -- `Y₂, X₂, q₂, h₂` are `0, …, 3`; `A_z` is `12`
          zs (var 3)
          · decide_ty ty_intro_rect, ty_inv_rect
          zs (var 0)
          · eqdec (var 2), (var 13)
            · eqdec (var 1), (var 13)
              all_goals decide_ty ty_intro_rect, ty_inv_rect
            · decide_ty ty_intro_rect, ty_inv_rect
          · decide_ty ty_intro_rect, ty_inv_rect
        · decide_ty ty_intro_rect, ty_inv_rect
      · decide_ty ty_intro_rect, ty_inv_rect
    · decide_ty ty_intro_rect, ty_inv_rect
  all_goals decide_ty ty_intro_rect, ty_inv_rect

theorem case_big : [] ⊢ₕ (fAll fun a => fAll fun G => fAll fun g => fAll fun r => fAll fun h =>
    fImp (fPF g r a) (fImp (fEq g (tS (tS (tS (tS (tS (tS (tS (tS (tS h)))))))))) (TyU G a))) 0 := by
  dsl_simp'; ha_intros; ha_split
  apply Proves.orI₂; ha_intros; ha_split
  ha_apply ty_inv_big; ha_split

macro "use_case " t:term " at " "[" ws:term,* "]" : tactic => `(tactic| (
  ha_inst $t at [$ws,*]
  simp only [caseStmt, IHty]; dsl_simp'; hs
  repeat (apply HA.Proves.impL; focus (ha_auto; done))
  ha_cc))

set_option maxHeartbeats 0 in
theorem ty_dec : [] ⊢ₕ (fAll fun a => fAll fun G => TyU G a) 0 := by
  dsl_simp'
  apply Proves.strongInd
  apply Proves.allI; apply Proves.impI; simp only [Formula.prior]; hs
  apply Proves.allI; hs
  -- `G, a` are `0, 1`
  surj (var 1)
  -- `r, g, G, a` are `0, …, 3`
  zs (var 1)
  · use_case case_var at [var 3, var 2, var 1, var 0]
  zs (var 0)
  · use_case case_app at [var 4, var 3, var 2, var 1]
  zs (var 0)
  · use_case case_lam at [var 5, var 4, var 3, var 2]
  zs (var 0)
  · use_case case_zero at [var 6, var 5, var 4, var 3]
  zs (var 0)
  · use_case case_succ at [var 7, var 6, var 5, var 4]
  zs (var 0)
  · use_case case_rect at [var 8, var 7, var 6, var 5]
  zs (var 0)
  · use_case case_pair at [var 9, var 8, var 7, var 6]
  zs (var 0)
  · use_case case_fst at [var 10, var 9, var 8, var 7]
  zs (var 0)
  · use_case case_snd at [var 11, var 10, var 9, var 8]
  · ha_inst case_big at [var 12, var 11, var 10, var 9, var 0]
    dsl_simp'; hs
    repeat (apply HA.Proves.impL; focus (ha_auto; done))
    ha_cc

end Rz
