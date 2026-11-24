import PeanoPlaying.HAMono

/-!
# Derivation tables in HA

For a rule formula `J` (free variables `x, i, t, s` as `0, 1, 2, 3`):

* `rule J s t i x`: the fact `x` at index `i` of the table `(s, t)` is
  justified by `J`;
* `tab J s t n`: every entry of `(s, t)` below `n` is justified;
* `der J f`: some table contains `f` (the derivability of `f`).

We prove inside HA, for every `J` accepted by `monoCheck`, that tables can be
joined and extended by a justified fact, and that derivations can be
inverted.
-/

namespace HA

open Tm Formula

/-! ## Definitions -/

/-- Plug `s, t, i, x` into a rule formula. -/
def ruleσ (s t i x : Tm) : Nat → Tm
  | 0 => x
  | 1 => i
  | 2 => t
  | 3 => s
  | _ => zero

def Formula.rule (J : Formula) (s t i x : Tm) : Formula := J.subst (ruleσ s t i x)

@[simp, ha_simps] theorem Formula.rule_subst (J : Formula) (s t i x : Tm) (σ : Nat → Tm) :
    (Formula.rule J s t i x).subst σ =
      Formula.rule J (s.subst σ) (t.subst σ) (i.subst σ) (x.subst σ) := by
  simp only [Formula.rule, Formula.subst_comp]
  apply Formula.subst_congr; intro k
  rcases k with _ | _ | _ | _ | k <;> rfl

/-- Every entry below `n` is justified. -/
def Formula.tab (J : Formula) (s t n : Tm) : Formula :=
  ∀' (Formula.lt (var 0) (Tm.lift n) ⊃ ∃' (
    Formula.beta (Tm.lift (Tm.lift s)) (Tm.lift (Tm.lift t)) (var 1) (var 0) ⋏
    Formula.rule J (Tm.lift (Tm.lift s)) (Tm.lift (Tm.lift t)) (var 1) (var 0)))

@[simp, ha_simps] theorem Formula.tab_subst (J : Formula) (s t n : Tm) (σ : Nat → Tm) :
    (Formula.tab J s t n).subst σ = Formula.tab J (s.subst σ) (t.subst σ) (n.subst σ) := by
  simp only [Formula.tab, Formula.subst, Formula.lt_subst, Formula.beta_subst, Formula.rule_subst,
    Tm.subst, Tm.lift_subst_up, Tm.up_zero, Tm.up_succ, Tm.lift_eq, Tm.lift_var]

/-- `f` is derivable: some justified table contains it. -/
def Formula.der (J : Formula) (f : Tm) : Formula :=
  ∃' (∃' (∃' (Formula.fe (var 2) (var 1) (var 0) (Tm.lift (Tm.lift (Tm.lift f))) ⋏
    Formula.tab J (var 2) (var 1) (var 0))))

@[simp, ha_simps] theorem Formula.der_subst (J : Formula) (f : Tm) (σ : Nat → Tm) :
    (Formula.der J f).subst σ = Formula.der J (f.subst σ) := by
  simp only [Formula.der, Formula.subst, Formula.fe_subst, Formula.tab_subst, Tm.subst,
    Tm.lift_subst_up, Tm.up_zero, Tm.up_succ, Tm.lift_eq, Tm.lift_var]

/-- `(s', t')` contains the entries of `(s₁, t₁)` below `n₁`, shifted by `o`. -/
def Formula.agree (s₁ t₁ n₁ s t o : Tm) : Formula :=
  ∀' (Formula.lt (var 0) (Tm.lift n₁) ⊃ ∀' (
    Formula.beta (Tm.lift (Tm.lift s₁)) (Tm.lift (Tm.lift t₁)) (var 1) (var 0) ⊃
    Formula.beta (Tm.lift (Tm.lift s)) (Tm.lift (Tm.lift t)) (add (Tm.lift (Tm.lift o)) (var 1)) (var 0)))

@[simp, ha_simps] theorem Formula.agree_subst (s₁ t₁ n₁ s t o : Tm) (σ : Nat → Tm) :
    (Formula.agree s₁ t₁ n₁ s t o).subst σ = Formula.agree (s₁.subst σ) (t₁.subst σ) (n₁.subst σ)
      (s.subst σ) (t.subst σ) (o.subst σ) := by
  simp only [Formula.agree, Formula.subst, Formula.lt_subst, Formula.beta_subst, Tm.subst,
    Tm.lift_subst_up, Tm.up_zero, Tm.up_succ, Tm.lift_eq, Tm.lift_var]

/-! ## Using the definitions -/

section Use
variable {Γ : List Formula}

theorem Proves.fe_intro {s t i y : Tm} (j : Tm) (hj : Proves Γ (Formula.lt j i))
    (hb : Proves Γ (Formula.beta s t j y)) : Proves Γ (Formula.fe s t i y) := by
  unfold Formula.fe
  refine Proves.exI (t := j) ?_
  ha_simp
  exact .andI hj hb

theorem Proves.emb_ap {s t i s' t' i' y : Tm} (h : Proves Γ (Formula.emb s t i s' t' i'))
    (hy : Proves Γ (Formula.fe s t i y)) : Proves Γ (Formula.fe s' t' i' y) := by
  have e := h.inst1 y
  unfold Formula.emb at e
  ha_simp at e
  exact Proves.impE e hy

theorem Proves.agree_ap {s₁ t₁ n₁ s t o j y : Tm} (h : Proves Γ (Formula.agree s₁ t₁ n₁ s t o))
    (hj : Proves Γ (Formula.lt j n₁)) (hb : Proves Γ (Formula.beta s₁ t₁ j y)) :
    Proves Γ (Formula.beta s t (add o j) y) := by
  have e := h.inst1 j
  unfold Formula.agree at e
  ha_simp at e
  have e' := (Proves.impE e hj).inst1 y
  ha_simp at e'
  exact Proves.impE e' hb

theorem Proves.tab_entry {J : Formula} {s t n i : Tm} (h : Proves Γ (Formula.tab J s t n))
    (hi : Proves Γ (Formula.lt i n)) :
    Proves Γ (∃' (Formula.beta (Tm.lift s) (Tm.lift t) (Tm.lift i) (var 0) ⋏
      Formula.rule J (Tm.lift s) (Tm.lift t) (Tm.lift i) (var 0))) := by
  have e := h.inst1 i
  unfold Formula.tab at e
  ha_simp at e
  exact Proves.impE e hi

theorem Proves.agree_intro {s₁ t₁ n₁ s t o : Tm}
    (h : Proves (Formula.beta s₁.lift.lift t₁.lift.lift (var 1) (var 0) ::
      Formula.lt (var 1) n₁.lift.lift :: (Γ.map Formula.lift).map Formula.lift)
      (Formula.beta s.lift.lift t.lift.lift (add o.lift.lift (var 1)) (var 0))) :
    Proves Γ (Formula.agree s₁ t₁ n₁ s t o) := by
  unfold Formula.agree
  apply Proves.allI; apply Proves.impI; apply Proves.allI; apply Proves.impI
  first | exact h | (ha_simp; exact h)

/-- **Monotonicity** of an accepted rule formula. -/
theorem Proves.rule_mono {J : Formula} (hJ : monoCheck 0 J = true) {s t i s' t' i' x : Tm}
    (he : Proves Γ (Formula.emb s t i s' t' i')) (h : Proves Γ (Formula.rule J s t i x)) :
    Proves Γ (Formula.rule J s' t' i' x) :=
  mono_sound J hJ (σ := ruleσ s t i x) (σ' := ruleσ s' t' i' x)
    ⟨fun k hk => by rcases k with _ | _ | _ | _ | k <;> first | rfl | omega, he⟩ h

theorem Proves.lt_trans' {a b c : Tm} (h₁ : Proves Γ (Formula.lt a b)) (h₂ : Proves Γ (Formula.lt b c)) :
    Proves Γ (Formula.lt a c) := by
  ha_get e := ((lt_trans.inst1 a).inst1 b).inst1 c
  exact Proves.impE (Proves.impE e.ofNil h₁) h₂

theorem Proves.lt_add_left {a b : Tm} (c : Tm) (h : Proves Γ (Formula.lt a b)) :
    Proves Γ (Formula.lt (add c a) (add c b)) := by
  unfold Formula.lt at h ⊢
  refine Proves.exE h ?_; ha_simp
  refine Proves.exI (t := var 0) ?_; ha_simp
  ha_ring

theorem Proves.lt_add_right {a b : Tm} (c : Tm) (h : Proves Γ (Formula.lt a b)) :
    Proves Γ (Formula.lt a (add b c)) := by
  unfold Formula.lt at h ⊢
  refine Proves.exE h ?_; ha_simp
  refine Proves.exI (t := add (var 0) (Tm.lift c)) ?_; ha_simp
  ha_ring

/-- **Copying** an entry: if `(s, t)` contains the entries of the table
`(s₁, t₁, n₁)` shifted by `o`, then the entry `i` of the latter is a justified
entry `i' = o + i` of the former. -/
theorem Proves.tab_copy {J : Formula} (hJ : monoCheck 0 J = true) {s₁ t₁ n₁ s t o i i' : Tm}
    (h : Proves Γ (Formula.tab J s₁ t₁ n₁)) (ha : Proves Γ (Formula.agree s₁ t₁ n₁ s t o))
    (hi : Proves Γ (Formula.lt i n₁)) (hi' : Proves Γ (i' ≐ add o i)) :
    Proves Γ (∃' (Formula.beta (Tm.lift s) (Tm.lift t) (Tm.lift i') (var 0) ⋏
      Formula.rule J (Tm.lift s) (Tm.lift t) (Tm.lift i') (var 0))) := by
  refine Proves.cut h (Proves.cut ha.wk (Proves.cut hi.wk.wk (Proves.cut hi'.wk.wk.wk
    (Proves.exE (Proves.tab_entry h hi).wk.wk.wk.wk ?_))))
  ha_simp
  apply Proves.andL
  refine Proves.exI (t := var 0) ?_; ha_simp
  refine Proves.andI ?_ ?_
  · exact Proves.beta_congr (Proves.agree_ap (Proves.ix 4) (Proves.ix 3) (Proves.ix 0)) .refl .refl
      (Proves.symm (Proves.ix 2)) .refl
  · refine Proves.rule_mono hJ ?_ (Proves.ix 1)
    unfold Formula.emb
    apply Proves.allI; apply Proves.impI; ha_simp
    refine Proves.exE (Proves.ix 0) ?_; ha_simp
    apply Proves.andL
    -- `j, y, x` are the variables `0, 1, 2`
    exact Proves.fe_intro (add o.lift.lift.lift (var 0))
      (Proves.lt_congr (Proves.lt_add_left _ (Proves.ix 0)) .refl (Proves.symm (Proves.ix 5)))
      (Proves.agree_ap (Proves.ix 7) (Proves.lt_trans' (Proves.ix 0) (Proves.ix 6)) (Proves.ix 1))

/-- `ext1` in context: `(s', t')` agrees with `(s, t)` below `n`, and has `v` at `n`. -/
theorem Proves.ext {s t n v : Tm} :
    Proves Γ (∃' (∃' (Formula.agree (Tm.lift (Tm.lift s)) (Tm.lift (Tm.lift t)) (Tm.lift (Tm.lift n))
      (var 1) (var 0) zero ⋏ Formula.beta (var 1) (var 0) (Tm.lift (Tm.lift n)) (Tm.lift (Tm.lift v))))) := by
  ha_get e := (((ext1.inst1 s).inst1 t).inst1 n).inst1 v
  refine Proves.exE e.ofNil ?_; ha_simp
  refine Proves.exE (Proves.ix 0) ?_; ha_simp
  apply Proves.andL
  refine Proves.exI (t := var 1) ?_; ha_simp
  refine Proves.exI (t := var 0) ?_; ha_simp
  refine Proves.andI ?_ (Proves.ix 1)
  unfold Formula.agree
  apply Proves.allI; apply Proves.impI; apply Proves.allI; apply Proves.impI; ha_simp
  -- `y, j` are the variables `0, 1`
  refine Proves.beta_congr (i := var 1) ?_ .refl .refl (by ha_ring) .refl
  refine Proves.cut (Proves.mp_all (#h 2) (var 1) (by ha_simp <;> rfl) (#h 1)) ?_
  exact Proves.mp_all (#h 0) (var 0) (by ha_simp <;> rfl) (#h 1)

end Use

/-! ## Merging β-codes -/

/-- Some `(s, t)` contains `(s₁, t₁)` below `n₁`, followed by `(s₂, t₂)` below `k`. -/
def Formula.mergeInv (s₁ t₁ n₁ s₂ t₂ k : Tm) : Formula :=
  ∃' (∃' (Formula.agree (Tm.lift (Tm.lift s₁)) (Tm.lift (Tm.lift t₁)) (Tm.lift (Tm.lift n₁)) (var 1) (var 0) zero ⋏
    Formula.agree (Tm.lift (Tm.lift s₂)) (Tm.lift (Tm.lift t₂)) (Tm.lift (Tm.lift k)) (var 1) (var 0)
      (Tm.lift (Tm.lift n₁))))

@[simp, ha_simps] theorem Formula.mergeInv_subst (s₁ t₁ n₁ s₂ t₂ k : Tm) (σ : Nat → Tm) :
    (Formula.mergeInv s₁ t₁ n₁ s₂ t₂ k).subst σ = Formula.mergeInv (s₁.subst σ) (t₁.subst σ)
      (n₁.subst σ) (s₂.subst σ) (t₂.subst σ) (k.subst σ) := by
  simp only [Formula.mergeInv, Formula.subst, Formula.agree_subst, Tm.subst, Tm.lift_subst_up,
    Tm.up_zero, Tm.up_succ, Tm.lift_eq, Tm.lift_var]

section Merge
variable {Γ : List Formula}

/-- **Merging** two β-codes. -/
theorem Proves.merge (s₁ t₁ n₁ s₂ t₂ n₂ : Tm) : Proves Γ (Formula.mergeInv s₁ t₁ n₁ s₂ t₂ n₂) := by
  have h : Proves Γ (∀' (Formula.mergeInv s₁.lift t₁.lift n₁.lift s₂.lift t₂.lift (var 0))) := by
    apply Proves.ind
    · ha_simp
      unfold Formula.mergeInv
      refine Proves.exI (t := s₁) ?_; ha_simp
      refine Proves.exI (t := t₁) ?_; ha_simp
      refine Proves.andI ?_ ?_
      · apply Proves.agree_intro; ha_simp
        exact Proves.beta_congr (#h 0) .refl .refl (by ha_ring) .refl
      · apply Proves.agree_intro; ha_simp
        exact Proves.lt_zero (#h 1)
    apply Proves.allI; apply Proves.impI; ha_simp
    unfold Formula.mergeInv
    refine Proves.exE (#h 0) ?_; ha_simp
    refine Proves.exE (#h 0) ?_; ha_simp
    apply Proves.andL
    -- `t, s, k` are the variables `0, 1, 2`
    refine Proves.exE (Proves.beta_exists s₂.lift.lift.lift t₂.lift.lift.lift (var 2)) ?_; ha_simp
    -- `v, t, s, k` are `0, 1, 2, 3`
    refine Proves.exE (Proves.ext (s := var 2) (t := var 1) (n := add n₁.lift.lift.lift.lift (var 3))
      (v := var 0)) ?_
    ha_simp
    refine Proves.exE (#h 0) ?_; ha_simp
    apply Proves.andL
    -- `t', s', v, t, s, k` are `0, …, 5`
    refine Proves.exI (t := var 1) ?_; ha_simp
    refine Proves.exI (t := var 0) ?_; ha_simp
    refine Proves.andI ?_ ?_
    · apply Proves.agree_intro; ha_simp
      -- `y, j` are `0, 1`
      refine Proves.beta_congr (i := add zero (add zero (var 1))) (Proves.agree_ap (#h 2)
        (Proves.lt_congr (Proves.lt_add_right (var 7) (#h 1)) (by ha_ring) .refl)
        (Proves.agree_ap (#h 6) (#h 1) (#h 0))) .refl .refl (by ha_ring) .refl
    · apply Proves.agree_intro; ha_simp
      refine Proves.lt_split (#h 1) ?_ ?_
      · refine Proves.beta_congr (i := add zero (add n₁.lift.lift.lift.lift.lift.lift.lift.lift (var 1)))
          (Proves.agree_ap (#h 3) (Proves.lt_add_left _ (#h 0)) (Proves.agree_ap (#h 8) (#h 0) (#h 1)))
          .refl .refl (by ha_ring) .refl
      · exact Proves.beta_congr (#h 4) .refl .refl (by ha_ring)
          (Proves.symm (Proves.beta_uniq (Proves.beta_congr (#h 1) .refl .refl (#h 0) .refl) (#h 6)))
  have := h.inst1 n₂
  ha_simp at this
  exact this

end Merge

/-! ## Tables -/

section Tables
variable {Γ : List Formula} {J : Formula}

theorem Proves.inst3 {φ : Formula} (h : Proves Γ (∀' (∀' (∀' φ)))) (a b c : Tm) :
    Proves Γ (((φ.subst (Tm.up (Tm.up (Tm.inst a)))).subst (Tm.up (Tm.inst b))).inst c) :=
  Proves.allE (Proves.allE (Proves.allE h))

theorem Proves.tab_intro {s t n : Tm}
    (h : Proves (Formula.lt (var 0) n.lift :: Γ.map Formula.lift) (∃' (
      Formula.beta s.lift.lift t.lift.lift (var 1) (var 0) ⋏
      Formula.rule J s.lift.lift t.lift.lift (var 1) (var 0)))) :
    Proves Γ (Formula.tab J s t n) := by
  unfold Formula.tab
  exact Proves.allI (Proves.impI h)

theorem Proves.emb_intro {s t i s' t' i' : Tm}
    (h : Proves (Formula.fe s.lift t.lift i.lift (var 0) :: Γ.map Formula.lift)
      (Formula.fe s'.lift t'.lift i'.lift (var 0))) :
    Proves Γ (Formula.emb s t i s' t' i') := by
  unfold Formula.emb
  exact Proves.allI (Proves.impI h)

/-- Entries copied with offset `o` are visible below any `i ≥ o + n`. -/
theorem Proves.emb_of_agree {s t n s' t' o i : Tm} (ha : Proves Γ (Formula.agree s t n s' t' o))
    (hle : Proves Γ (∃' (add (Tm.lift (add o n)) (var 0) ≐ Tm.lift i))) :
    Proves Γ (Formula.emb s t n s' t' i) := by
  refine Proves.cut ha (Proves.cut hle.wk ?_)
  apply Proves.emb_intro; ha_simp
  refine Proves.exE (#h 0) ?_; ha_simp
  apply Proves.andL
  -- `j, y` are `0, 1`; context: `j < n`, `β(s, t, j) = y`, `fe`, `o + n ≤ i`, `agree`
  refine Proves.exE (#h 3) ?_; ha_simp
  refine Proves.exE (#h 1) ?_; ha_simp
  -- `k, w, j, y` are `0, 1, 2, 3`: `j + S k = n`, `o + n + w = i`
  refine Proves.fe_intro (add o.lift.lift.lift.lift (var 2)) ?_ (Proves.agree_ap (#h 6) (#h 2) (#h 3))
  unfold Formula.lt
  refine Proves.exI (t := add (var 0) (var 1)) ?_; ha_simp
  ha_ring

theorem Proves.der_intro {s t n f : Tm} (h : Proves Γ (Formula.tab J s t n))
    (hf : Proves Γ (Formula.fe s t n f)) : Proves Γ (Formula.der J f) := by
  unfold Formula.der
  refine Proves.exI (t := s) ?_; ha_simp
  refine Proves.exI (t := t) ?_; ha_simp
  refine Proves.exI (t := n) ?_; ha_simp
  exact .andI hf h

/-- Restricting a table to a shorter length. -/
theorem Proves.tab_restrict {s t n m : Tm} (h : Proves Γ (Formula.tab J s t n))
    (hm : Proves Γ (Formula.lt m (succ n))) : Proves Γ (Formula.tab J s t m) := by
  refine Proves.cut h (Proves.cut hm.wk ?_)
  apply Proves.tab_intro; ha_simp
  -- `i < m`, `m < S n`
  refine Proves.tab_entry (i := var 0) (#h 2) ?_
  refine Proves.lt_split (#h 1) ?_ ?_
  · exact Proves.lt_trans' (#h 1) (#h 0)
  · exact Proves.lt_congr (#h 1) .refl (#h 0)

/-- **Extending** a table by a fact `f` that is justified in every table
containing the current one. -/
theorem Proves.snoc (hJ : monoCheck 0 J = true) {s t n f : Tm} (h : Proves Γ (Formula.tab J s t n))
    (hr : Proves Γ (∀' (∀' (∀' (Formula.emb s.lift.lift.lift t.lift.lift.lift n.lift.lift.lift
      (var 2) (var 1) (var 0) ⊃ Formula.rule J (var 2) (var 1) (var 0) f.lift.lift.lift))))) :
    Proves Γ (∃' (∃' (Formula.tab J (var 1) (var 0) (succ n.lift.lift) ⋏
      Formula.emb s.lift.lift t.lift.lift n.lift.lift (var 1) (var 0) (succ n.lift.lift) ⋏
      Formula.fe (var 1) (var 0) (succ n.lift.lift) f.lift.lift))) := by
  refine Proves.cut h (Proves.cut hr.wk (Proves.exE (Proves.ext (s := s) (t := t) (n := n) (v := f)).wk.wk ?_))
  ha_simp
  refine Proves.exE (#h 0) ?_; ha_simp
  apply Proves.andL
  -- `t', s'` are `0, 1`; context: `agree`, `β(s', t', n) = f`, _, `hr`, `h`
  refine Proves.exI (t := var 1) ?_; ha_simp
  refine Proves.exI (t := var 0) ?_; ha_simp
  refine Proves.andI ?_ (Proves.andI ?_ ?_)
  · apply Proves.tab_intro; ha_simp
    refine Proves.lt_split (#h 0) ?_ ?_
    · exact Proves.tab_copy hJ (s := var 2) (t := var 1) (i := var 0) (i' := var 0) (#h 6) (#h 2) (#h 0)
        (by ha_ring)
    · refine Proves.exI (t := f.lift.lift.lift) ?_; ha_simp
      refine Proves.andI (Proves.beta_congr (#h 3) .refl .refl (Proves.symm (#h 0)) .refl) ?_
      refine Proves.cut (Proves.inst3 (#h 5) (var 2) (var 1) (var 0)) ?_; ha_simp
      refine Proves.impE (#h 0) (Proves.emb_of_agree (#h 3) ?_)
      refine Proves.exI (t := zero) ?_; ha_simp
      ha_ring
  · refine Proves.emb_of_agree (#h 0) ?_
    refine Proves.exI (t := succ zero) ?_; ha_simp
    ha_ring
  · exact Proves.fe_intro n.lift.lift (Proves.lt_self_succ _) (#h 1)

/-- **Joining** two tables. -/
theorem Proves.join (hJ : monoCheck 0 J = true) {s₁ t₁ n₁ s₂ t₂ n₂ : Tm}
    (h₁ : Proves Γ (Formula.tab J s₁ t₁ n₁)) (h₂ : Proves Γ (Formula.tab J s₂ t₂ n₂)) :
    Proves Γ (∃' (∃' (Formula.tab J (var 1) (var 0) (add n₁ n₂).lift.lift ⋏
      Formula.emb s₁.lift.lift t₁.lift.lift n₁.lift.lift (var 1) (var 0) (add n₁ n₂).lift.lift ⋏
      Formula.emb s₂.lift.lift t₂.lift.lift n₂.lift.lift (var 1) (var 0) (add n₁ n₂).lift.lift))) := by
  refine Proves.cut h₁ (Proves.cut h₂.wk (Proves.exE (Proves.merge s₁ t₁ n₁ s₂ t₂ n₂).wk.wk ?_))
  ha_simp
  refine Proves.exE (#h 0) ?_; ha_simp
  apply Proves.andL
  -- `t, s` are `0, 1`; context: `agree₁`, `agree₂`, _, `h₂`, `h₁`
  refine Proves.exI (t := var 1) ?_; ha_simp
  refine Proves.exI (t := var 0) ?_; ha_simp
  refine Proves.andI ?_ (Proves.andI ?_ ?_)
  · apply Proves.tab_intro; ha_simp
    -- `i` is `0`
    ha_get tr := (trichotomy.inst1 (var 0)).inst1 n₁.lift.lift.lift
    refine Proves.orE tr.ofNil ?_ ?_
    · exact Proves.tab_copy hJ (s := var 2) (t := var 1) (i := var 0) (i' := var 0) (#h 6) (#h 2) (#h 0)
        (by ha_ring)
    refine Proves.orE (#h 0) ?_ ?_
    · refine Proves.tab_copy hJ (s := var 2) (t := var 1) (i := zero) (i' := var 0) (#h 6) (#h 4) ?_
        (by ha_ring)
      refine Proves.exE (#h 2) ?_; ha_simp
      unfold Formula.lt
      refine Proves.exI (t := var 0) ?_; ha_simp
      ha_ring
    · refine Proves.exE (#h 0) ?_; ha_simp
      -- `k, i` are `0, 1`: `n₁ + S k = i`
      refine Proves.tab_copy hJ (s := var 3) (t := var 2) (i := succ (var 0)) (i' := var 1) (#h 7) (#h 5) ?_
        (by ha_ring)
      refine Proves.exE (#h 3) ?_; ha_simp
      unfold Formula.lt
      refine Proves.exI (t := var 0) ?_; ha_simp
      ha_ring
  · refine Proves.emb_of_agree (#h 0) ?_
    refine Proves.exI (t := n₂.lift.lift) ?_; ha_simp
    ha_ring
  · refine Proves.emb_of_agree (#h 1) ?_
    refine Proves.exI (t := zero) ?_; ha_simp
    ha_ring

theorem Proves.rule_congr_x {s t i x x' : Tm} (h : Proves Γ (Formula.rule J s t i x))
    (e : Proves Γ (x ≐ x')) : Proves Γ (Formula.rule J s t i x') := by
  have key : ∀ y : Tm, (J.subst (ruleσ s.lift t.lift i.lift (var 0))).inst y = Formula.rule J s t i y := by
    intro y
    simp only [Formula.inst, Formula.rule, Formula.subst_comp]
    apply Formula.subst_congr; intro k
    rcases k with _ | _ | _ | _ | k <;> simp [Tm.comp, ruleσ, Tm.subst, Tm.inst, Tm.scons]
  have := Proves.eqSubst (φ := J.subst (ruleσ s.lift t.lift i.lift (var 0))) e ((key x).symm ▸ h)
  rwa [key] at this

/-- **Inversion**: a derivable fact is justified, in some table, by premises
that are all derivable. -/
theorem Proves.der_inv {f : Tm} (h : Proves Γ (Formula.der J f)) :
    Proves Γ (∃' (∃' (∃' (Formula.rule J (var 2) (var 1) (var 0) f.lift.lift.lift ⋏
      ∀' (Formula.fe (var 3) (var 2) (var 1) (var 0) ⊃ Formula.der J (var 0)))))) := by
  refine Proves.exE h ?_; ha_simp
  refine Proves.exE (#h 0) ?_; ha_simp
  refine Proves.exE (#h 0) ?_; ha_simp
  apply Proves.andL
  refine Proves.exE (#h 0) ?_; ha_simp
  apply Proves.andL
  -- `j, n, t, s` are `0, 1, 2, 3`
  refine Proves.exE (Proves.tab_entry (i := var 0) (#h 3) (#h 0)) ?_; ha_simp
  apply Proves.andL
  -- `x, j, n, t, s` are `0, …, 4`
  refine Proves.exI (t := var 4) ?_; ha_simp
  refine Proves.exI (t := var 3) ?_; ha_simp
  refine Proves.exI (t := var 1) ?_; ha_simp
  refine Proves.andI (Proves.rule_congr_x (#h 1) (Proves.beta_uniq (#h 0) (#h 3))) ?_
  apply Proves.allI; apply Proves.impI; ha_simp
  exact Proves.der_intro (s := var 5) (t := var 4) (n := var 2)
    (Proves.tab_restrict (#h 6) (Proves.lt_succ_right (#h 3))) (#h 0)

/-- Extending a table by a fact, packaged as a derivation. -/
theorem Proves.der_snoc (hJ : monoCheck 0 J = true) {s t n f : Tm} (h : Proves Γ (Formula.tab J s t n))
    (hr : Proves Γ (∀' (∀' (∀' (Formula.emb s.lift.lift.lift t.lift.lift.lift n.lift.lift.lift
      (var 2) (var 1) (var 0) ⊃ Formula.rule J (var 2) (var 1) (var 0) f.lift.lift.lift))))) :
    Proves Γ (Formula.der J f) := by
  refine Proves.exE (Proves.snoc hJ h hr) ?_; ha_simp
  refine Proves.exE (#h 0) ?_; ha_simp
  apply Proves.andL; apply Proves.andL₂
  exact Proves.der_intro (s := var 1) (t := var 0) (n := succ n.lift.lift) (#h 0) (#h 2)

/-- A rule without premises. -/
theorem Proves.der_app0 (hJ : monoCheck 0 J = true) {f : Tm}
    (hr : Proves Γ (∀' (∀' (∀' (Formula.rule J (var 2) (var 1) (var 0) f.lift.lift.lift))))) :
    Proves Γ (Formula.der J f) := by
  refine Proves.der_snoc hJ (s := zero) (t := zero) (n := zero) ?_ ?_
  · apply Proves.tab_intro; exact Proves.lt_zero (#h 0)
  · refine Proves.cut hr ?_
    apply Proves.allI; apply Proves.allI; apply Proves.allI; apply Proves.impI; ha_simp
    refine Proves.cast (Proves.inst3 (#h 1) (var 2) (var 1) (var 0)) ?_
    ha_simp

/-- A rule with one premise. -/
theorem Proves.der_app1 (hJ : monoCheck 0 J = true) {y f : Tm} (h : Proves Γ (Formula.der J y))
    (hr : Proves Γ (∀' (∀' (∀' (Formula.fe (var 2) (var 1) (var 0) y.lift.lift.lift ⊃
      Formula.rule J (var 2) (var 1) (var 0) f.lift.lift.lift))))) :
    Proves Γ (Formula.der J f) := by
  refine Proves.cut hr (Proves.exE h.wk ?_); ha_simp
  refine Proves.exE (#h 0) ?_; ha_simp
  refine Proves.exE (#h 0) ?_; ha_simp
  apply Proves.andL
  -- `n, t, s` are `0, 1, 2`; context: `fe s t n y`, `tab s t n`, _, _, `hr`
  refine Proves.der_snoc hJ (s := var 2) (t := var 1) (n := var 0) (#h 1) ?_
  apply Proves.allI; apply Proves.allI; apply Proves.allI; apply Proves.impI; ha_simp
  refine Proves.cut (Proves.inst3 (#h 5) (var 2) (var 1) (var 0)) ?_; ha_simp
  exact Proves.impE (#h 0) (Proves.emb_ap (#h 1) (#h 2))

/-- A rule with two premises. -/
theorem Proves.der_app2 (hJ : monoCheck 0 J = true) {y₁ y₂ f : Tm}
    (h₁ : Proves Γ (Formula.der J y₁)) (h₂ : Proves Γ (Formula.der J y₂))
    (hr : Proves Γ (∀' (∀' (∀' (Formula.fe (var 2) (var 1) (var 0) y₁.lift.lift.lift ⊃
      Formula.fe (var 2) (var 1) (var 0) y₂.lift.lift.lift ⊃
      Formula.rule J (var 2) (var 1) (var 0) f.lift.lift.lift))))) :
    Proves Γ (Formula.der J f) := by
  refine Proves.cut hr (Proves.cut h₂.wk (Proves.exE h₁.wk.wk ?_)); ha_simp
  refine Proves.exE (#h 0) ?_; ha_simp
  refine Proves.exE (#h 0) ?_; ha_simp
  apply Proves.andL
  -- `n₁, t₁, s₁` are `0, 1, 2`; context: `fe₁`, `tab₁`, _, _, `h₂`, `hr`
  refine Proves.exE (#h 4) ?_; ha_simp
  refine Proves.exE (#h 0) ?_; ha_simp
  refine Proves.exE (#h 0) ?_; ha_simp
  apply Proves.andL
  -- `n₂, t₂, s₂, n₁, t₁, s₁` are `0, …, 5`; context: `fe₂`, `tab₂`, _, _, `fe₁`, `tab₁`, …
  refine Proves.exE (Proves.join hJ (#h 5) (#h 1)) ?_; ha_simp
  refine Proves.exE (#h 0) ?_; ha_simp
  apply Proves.andL; apply Proves.andL₂
  -- `t, s` are `0, 1`; context: `tab`, `emb₁`, `emb₂`, _, `fe₂`, `tab₂`, _, _, _, `fe₁`, …
  refine Proves.der_snoc hJ (s := var 1) (t := var 0) (n := add (var 5) (var 2)) (#h 0) ?_
  apply Proves.allI; apply Proves.allI; apply Proves.allI; apply Proves.impI; ha_simp
  refine Proves.cut (Proves.inst3 (#h 14) (var 2) (var 1) (var 0)) ?_; ha_simp
  refine Proves.impE (Proves.impE (#h 0) ?_) ?_
  · exact Proves.emb_ap (#h 1) (Proves.emb_ap (#h 3) (#h 10))
  · exact Proves.emb_ap (#h 1) (Proves.emb_ap (#h 4) (#h 6))

end Tables

end HA
