import Lean
import PeanoPlaying.HA
import PeanoPlaying.HASimpAttr

/-!
# A toolkit for building HA derivations

* weakening, and use of closed theorems in any context;
* `ha_simp`, which computes substitutions on concrete syntax;
* congruence for equality;
* the commutative semiring laws, proved in HA by induction;
* `TmQ Γ`: terms modulo provable equality in context `Γ`, a commutative
  semiring, so that equations between terms can be proved with `grind`.
-/

namespace HA

open Tm Formula

/-! ## Weakening -/

theorem Proves.weaken {Γ : List Formula} {φ : Formula} (h : Γ ⊢ₕ φ) :
    ∀ {Δ : List Formula}, (∀ ψ ∈ Γ, ψ ∈ Δ) → Proves Δ φ := by
  have hcons : ∀ {Γ Δ : List Formula} (χ : Formula), (∀ ψ ∈ Γ, ψ ∈ Δ) →
      ∀ ψ ∈ χ :: Γ, ψ ∈ χ :: Δ := by
    intro Γ Δ χ h ψ hψ
    rcases List.mem_cons.mp hψ with rfl | hψ
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h ψ hψ)
  have hmap : ∀ {Γ Δ : List Formula}, (∀ ψ ∈ Γ, ψ ∈ Δ) →
      ∀ ψ ∈ Γ.map Formula.lift, ψ ∈ Δ.map Formula.lift := by
    intro Γ Δ h ψ hψ
    obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hψ
    exact List.mem_map_of_mem (h χ hχ)
  induction h with
  | hyp hm => intro Δ hΔ; exact .hyp (hΔ _ hm)
  | andI _ _ ih₁ ih₂ => intro Δ hΔ; exact .andI (ih₁ hΔ) (ih₂ hΔ)
  | andE₁ _ ih => intro Δ hΔ; exact .andE₁ (ih hΔ)
  | andE₂ _ ih => intro Δ hΔ; exact .andE₂ (ih hΔ)
  | orI₁ _ ih => intro Δ hΔ; exact .orI₁ (ih hΔ)
  | orI₂ _ ih => intro Δ hΔ; exact .orI₂ (ih hΔ)
  | orE _ _ _ ih ih₁ ih₂ =>
    intro Δ hΔ; exact .orE (ih hΔ) (ih₁ (hcons _ hΔ)) (ih₂ (hcons _ hΔ))
  | impI _ ih => intro Δ hΔ; exact .impI (ih (hcons _ hΔ))
  | impE _ _ ih₁ ih₂ => intro Δ hΔ; exact .impE (ih₁ hΔ) (ih₂ hΔ)
  | botE _ ih => intro Δ hΔ; exact .botE (ih hΔ)
  | allI _ ih => intro Δ hΔ; exact .allI (ih (hmap hΔ))
  | allE _ ih => intro Δ hΔ; exact .allE (ih hΔ)
  | exI _ ih => intro Δ hΔ; exact .exI (ih hΔ)
  | exE _ _ ih₁ ih₂ => intro Δ hΔ; exact .exE (ih₁ hΔ) (ih₂ (hcons _ (hmap hΔ)))
  | refl => intros; exact .refl
  | eqSubst _ _ ih₁ ih₂ => intro Δ hΔ; exact .eqSubst (ih₁ hΔ) (ih₂ hΔ)
  | zero_ne_succ _ ih => intro Δ hΔ; exact .zero_ne_succ (ih hΔ)
  | succ_inj _ ih => intro Δ hΔ; exact .succ_inj (ih hΔ)
  | add_zero => intros; exact .add_zero
  | add_succ => intros; exact .add_succ
  | mul_zero => intros; exact .mul_zero
  | mul_succ => intros; exact .mul_succ
  | ind _ _ ih₁ ih₂ => intro Δ hΔ; exact .ind (ih₁ hΔ) (ih₂ hΔ)

/-- A closed theorem holds in every context. -/
theorem Proves.ofNil {Γ : List Formula} {φ : Formula} (h : [] ⊢ₕ φ) : Γ ⊢ₕ φ :=
  h.weaken (by simp)

/-- Weakening by one hypothesis. -/
theorem Proves.wk {Γ : List Formula} {φ ψ : Formula} (h : Γ ⊢ₕ φ) : (ψ :: Γ) ⊢ₕ φ :=
  h.weaken fun _ hm => List.mem_cons_of_mem _ hm

/-! ## Computing substitutions -/

@[simp] theorem Tm.scons_zero' (t : Tm) (σ : Nat → Tm) : Tm.scons t σ 0 = t := rfl
@[simp] theorem Tm.scons_succ' (t : Tm) (σ : Nat → Tm) (k : Nat) :
    Tm.scons t σ (k + 1) = σ k := rfl
@[simp] theorem Tm.shift_apply (k : Nat) : Tm.shift k = Tm.var (k + 1) := rfl
@[simp] theorem Tm.up_zero (σ : Nat → Tm) : Tm.up σ 0 = Tm.var 0 := rfl
@[simp] theorem Tm.up_succ (σ : Nat → Tm) (k : Nat) : Tm.up σ (k + 1) = (σ k).subst Tm.shift := rfl
@[simp] theorem Tm.inst_apply (u : Tm) (k : Nat) : Tm.inst u k = Tm.scons u Tm.var k := rfl

theorem Tm.lift_eq (t : Tm) : t.subst Tm.shift = Tm.lift t := rfl

@[simp] theorem Tm.lift_subst_up (t : Tm) (σ : Nat → Tm) :
    (Tm.lift t).subst (Tm.up σ) = Tm.lift (t.subst σ) := by
  simp only [Tm.lift, Tm.subst_comp]
  rfl

@[simp] theorem Tm.lift_subst_scons (t u : Tm) (σ : Nat → Tm) :
    (Tm.lift t).subst (Tm.scons u σ) = t.subst σ := by
  simp only [Tm.lift, Tm.subst_comp]
  rfl

@[simp] theorem Tm.subst_var' (t : Tm) : t.subst Tm.var = t := Tm.subst_var t

@[simp] theorem Tm.lift_subst_inst (t u : Tm) : (Tm.lift t).subst (Tm.inst u) = t :=
  Tm.lift_inst t u

@[simp] theorem Tm.lift_var (k : Nat) : Tm.lift (Tm.var k) = Tm.var (k + 1) := rfl
@[simp] theorem Tm.lift_zero : Tm.lift Tm.zero = Tm.zero := rfl
@[simp] theorem Tm.lift_succ (a : Tm) : Tm.lift (Tm.succ a) = Tm.succ (Tm.lift a) := rfl
@[simp] theorem Tm.lift_add (a b : Tm) : Tm.lift (Tm.add a b) = Tm.add (Tm.lift a) (Tm.lift b) := rfl
@[simp] theorem Tm.lift_mul (a b : Tm) : Tm.lift (Tm.mul a b) = Tm.mul (Tm.lift a) (Tm.lift b) := rfl

/-- `a < b`, as `∃k. a + S k = b`. -/
def Formula.lt (a b : Tm) : Formula := ∃' (Tm.add (Tm.lift a) (Tm.succ (Tm.var 0)) ≐ Tm.lift b)

@[simp, ha_simps] theorem Formula.lt_subst (a b : Tm) (σ : Nat → Tm) :
    (Formula.lt a b).subst σ = Formula.lt (a.subst σ) (b.subst σ) := by
  simp only [Formula.lt, Formula.subst, Tm.subst, Tm.lift_subst_up, Tm.up_zero]

/-- Compute substitutions, instantiations and liftings on concrete syntax. -/
macro "ha_simp" : tactic => `(tactic| simp only [Formula.inst, Formula.lift, Formula.succInst,
  Formula.subst, Formula.neg, Formula.iff, Tm.subst, Tm.inst_apply, Tm.scons_zero',
  Tm.scons_succ', Tm.shift_apply, Tm.up_zero, Tm.up_succ, Tm.lift_subst_up,
  Tm.lift_subst_scons, Tm.lift_subst_inst, Tm.subst_var', Tm.lift_eq, Tm.lift_var, Tm.lift_zero,
  Tm.lift_succ, Tm.lift_add, Tm.lift_mul, ha_simps, List.map_cons, List.map_nil, Nat.reduceAdd,
  Nat.zero_add])

macro "ha_simp" " at " h:ident : tactic => `(tactic| simp only [Formula.inst, Formula.lift,
  Formula.succInst, Formula.subst, Formula.neg, Formula.iff, Tm.subst, Tm.inst_apply,
  Tm.scons_zero', Tm.scons_succ', Tm.shift_apply, Tm.up_zero, Tm.up_succ, Tm.lift_subst_up,
  Tm.lift_subst_scons, Tm.lift_subst_inst, Tm.subst_var', Tm.lift_eq, Tm.lift_var, Tm.lift_zero,
  Tm.lift_succ, Tm.lift_add, Tm.lift_mul, ha_simps, List.map_cons, List.map_nil, Nat.reduceAdd,
  Nat.zero_add] at $h:ident)

/-! ## Equality -/

section Eq
variable {Γ : List Formula}

theorem Proves.cong_succ {a b : Tm} (h : Γ ⊢ₕ a ≐ b) : Γ ⊢ₕ succ a ≐ succ b := by
  have := Proves.eqSubst (φ := succ a.lift ≐ succ (var 0)) h (by ha_simp; exact .refl)
  ha_simp at this
  exact this

theorem Proves.cong_add {a a' b b' : Tm} (h₁ : Γ ⊢ₕ a ≐ a') (h₂ : Γ ⊢ₕ b ≐ b') :
    Γ ⊢ₕ add a b ≐ add a' b' := by
  have e₁ := Proves.eqSubst (φ := add a.lift b.lift ≐ add (var 0) b.lift) h₁ (by ha_simp; exact .refl)
  ha_simp at e₁
  have e₂ := Proves.eqSubst (φ := add a.lift b.lift ≐ add a'.lift (var 0)) h₂ (by ha_simp; exact e₁)
  ha_simp at e₂
  exact e₂

theorem Proves.cong_mul {a a' b b' : Tm} (h₁ : Γ ⊢ₕ a ≐ a') (h₂ : Γ ⊢ₕ b ≐ b') :
    Γ ⊢ₕ mul a b ≐ mul a' b' := by
  have e₁ := Proves.eqSubst (φ := mul a.lift b.lift ≐ mul (var 0) b.lift) h₁ (by ha_simp; exact .refl)
  ha_simp at e₁
  have e₂ := Proves.eqSubst (φ := mul a.lift b.lift ≐ mul a'.lift (var 0)) h₂ (by ha_simp; exact e₁)
  ha_simp at e₂
  exact e₂

/-- Rewrite with an equation inside an arbitrary formula `φ` (with the hole as
variable `0`). -/
theorem Proves.rw {a b : Tm} (φ : Formula) (h : Γ ⊢ₕ a ≐ b) (hφ : Γ ⊢ₕ φ.inst a) :
    Γ ⊢ₕ φ.inst b := Proves.eqSubst h hφ

end Eq

/-! ## Instantiating universal statements -/

theorem Proves.inst1 {Γ : List Formula} {φ : Formula} (h : Γ ⊢ₕ ∀' φ) (a : Tm) :
    Γ ⊢ₕ φ.inst a := Proves.allE h

/-! ## The semiring laws -/

/-- `∀x. 0 + x = x` -/
theorem zero_add : [] ⊢ₕ ∀' (add zero (var 0) ≐ var 0) := by
  apply Proves.ind
  · ha_simp; exact Proves.add_zero
  · apply Proves.allI
    apply Proves.impI
    ha_simp
    exact Proves.trans Proves.add_succ (Proves.cong_succ (Proves.hyp List.mem_cons_self))

/-- `∀x y. S x + y = S (x + y)` -/
theorem succ_add : [] ⊢ₕ ∀' (∀' (add (succ (var 1)) (var 0) ≐ succ (add (var 1) (var 0)))) := by
  apply Proves.allI
  apply Proves.ind
  · ha_simp
    exact Proves.trans Proves.add_zero (Proves.cong_succ (Proves.symm Proves.add_zero))
  · apply Proves.allI
    apply Proves.impI
    ha_simp
    refine Proves.trans Proves.add_succ ?_
    refine Proves.trans (Proves.cong_succ (Proves.hyp List.mem_cons_self)) ?_
    exact Proves.cong_succ (Proves.symm Proves.add_succ)

/-- `∀x y. x + y = y + x` -/
theorem add_comm : [] ⊢ₕ ∀' (∀' (add (var 1) (var 0) ≐ add (var 0) (var 1))) := by
  apply Proves.allI
  apply Proves.ind
  · ha_simp
    exact Proves.trans Proves.add_zero (Proves.symm (Proves.ofNil zero_add |>.inst1 (var 0)))
  · apply Proves.allI
    apply Proves.impI
    ha_simp
    refine Proves.trans Proves.add_succ ?_
    refine Proves.trans (Proves.cong_succ (Proves.hyp List.mem_cons_self)) ?_
    have := (succ_add.inst1 (var 0)).inst1 (var 1)
    ha_simp at this
    exact Proves.symm this.ofNil

/-- `∀x y z. (x + y) + z = x + (y + z)` -/
theorem add_assoc :
    [] ⊢ₕ ∀' (∀' (∀' (add (add (var 2) (var 1)) (var 0) ≐ add (var 2) (add (var 1) (var 0))))) := by
  apply Proves.allI; apply Proves.allI
  apply Proves.ind
  · ha_simp
    exact Proves.trans Proves.add_zero (Proves.cong_add Proves.refl (Proves.symm Proves.add_zero))
  · apply Proves.allI
    apply Proves.impI
    ha_simp
    refine Proves.trans Proves.add_succ ?_
    refine Proves.trans (Proves.cong_succ (Proves.hyp List.mem_cons_self)) ?_
    refine Proves.trans (Proves.symm Proves.add_succ) ?_
    exact Proves.cong_add Proves.refl (Proves.symm Proves.add_succ)

/-- `∀x. 0 * x = 0` -/
theorem zero_mul : [] ⊢ₕ ∀' (mul zero (var 0) ≐ zero) := by
  apply Proves.ind
  · ha_simp; exact Proves.mul_zero
  · apply Proves.allI
    apply Proves.impI
    ha_simp
    exact Proves.trans Proves.mul_succ (Proves.trans Proves.add_zero (Proves.hyp List.mem_cons_self))

/-- `∀a b c. (a + b) + c = (a + c) + b` -/
theorem add_right_comm :
    [] ⊢ₕ ∀' (∀' (∀' (add (add (var 2) (var 1)) (var 0) ≐ add (add (var 2) (var 0)) (var 1)))) := by
  apply Proves.allI; apply Proves.allI; apply Proves.allI
  ha_simp
  have h₁ := ((add_assoc.inst1 (var 2)).inst1 (var 1)).inst1 (var 0)
  have h₂ := (add_comm.inst1 (var 1)).inst1 (var 0)
  have h₃ := ((add_assoc.inst1 (var 2)).inst1 (var 0)).inst1 (var 1)
  ha_simp at h₁; ha_simp at h₂; ha_simp at h₃
  exact Proves.trans h₁.ofNil (Proves.trans (Proves.cong_add Proves.refl h₂.ofNil) (Proves.symm h₃.ofNil))

/-- `∀x y. S x * y = x * y + y` -/
theorem succ_mul : [] ⊢ₕ ∀' (∀' (mul (succ (var 1)) (var 0) ≐ add (mul (var 1) (var 0)) (var 0))) := by
  apply Proves.allI
  apply Proves.ind
  · ha_simp
    exact Proves.trans Proves.mul_zero (Proves.symm (Proves.trans Proves.add_zero Proves.mul_zero))
  · apply Proves.allI
    apply Proves.impI
    ha_simp
    have h := ((add_right_comm.inst1 (mul (var 1) (var 0))).inst1 (var 0)).inst1 (var 1)
    ha_simp at h
    refine Proves.trans Proves.mul_succ ?_
    refine Proves.trans (Proves.cong_add (Proves.hyp List.mem_cons_self) Proves.refl) ?_
    refine Proves.trans Proves.add_succ ?_
    refine Proves.trans (Proves.cong_succ h.ofNil) ?_
    exact Proves.symm (Proves.trans (Proves.cong_add Proves.mul_succ Proves.refl) Proves.add_succ)

/-- `∀x y. x * y = y * x` -/
theorem mul_comm : [] ⊢ₕ ∀' (∀' (mul (var 1) (var 0) ≐ mul (var 0) (var 1))) := by
  apply Proves.allI
  apply Proves.ind
  · ha_simp
    exact Proves.trans Proves.mul_zero (Proves.symm ((zero_mul.inst1 (var 0)).ofNil))
  · apply Proves.allI
    apply Proves.impI
    ha_simp
    have h := (succ_mul.inst1 (var 0)).inst1 (var 1)
    ha_simp at h
    exact Proves.trans Proves.mul_succ
      (Proves.trans (Proves.cong_add (Proves.hyp List.mem_cons_self) Proves.refl) (Proves.symm h.ofNil))

/-- `∀x y z. x * (y + z) = x * y + x * z` -/
theorem left_distrib : [] ⊢ₕ ∀' (∀' (∀' (mul (var 2) (add (var 1) (var 0)) ≐
    add (mul (var 2) (var 1)) (mul (var 2) (var 0))))) := by
  apply Proves.allI; apply Proves.allI
  apply Proves.ind
  · ha_simp
    exact Proves.trans (Proves.cong_mul Proves.refl Proves.add_zero)
      (Proves.symm (Proves.trans (Proves.cong_add Proves.refl Proves.mul_zero) Proves.add_zero))
  · apply Proves.allI
    apply Proves.impI
    ha_simp
    have h := ((add_assoc.inst1 (mul (var 2) (var 1))).inst1 (mul (var 2) (var 0))).inst1 (var 2)
    ha_simp at h
    refine Proves.trans (Proves.cong_mul Proves.refl Proves.add_succ) ?_
    refine Proves.trans Proves.mul_succ ?_
    refine Proves.trans (Proves.cong_add (Proves.hyp List.mem_cons_self) Proves.refl) ?_
    exact Proves.trans h.ofNil (Proves.cong_add Proves.refl (Proves.symm Proves.mul_succ))

/-- `∀x y z. (x * y) * z = x * (y * z)` -/
theorem mul_assoc : [] ⊢ₕ ∀' (∀' (∀' (mul (mul (var 2) (var 1)) (var 0) ≐
    mul (var 2) (mul (var 1) (var 0))))) := by
  apply Proves.allI; apply Proves.allI
  apply Proves.ind
  · ha_simp
    exact Proves.trans Proves.mul_zero
      (Proves.symm (Proves.trans (Proves.cong_mul Proves.refl Proves.mul_zero) Proves.mul_zero))
  · apply Proves.allI
    apply Proves.impI
    ha_simp
    have h := ((left_distrib.inst1 (var 2)).inst1 (mul (var 1) (var 0))).inst1 (var 1)
    ha_simp at h
    refine Proves.trans Proves.mul_succ ?_
    refine Proves.trans (Proves.cong_add (Proves.hyp List.mem_cons_self) Proves.refl) ?_
    exact Proves.symm (Proves.trans (Proves.cong_mul Proves.refl Proves.mul_succ) h.ofNil)

/-- `∀x y z. x + z = y + z ⊃ x = y` -/
theorem add_right_cancel : [] ⊢ₕ ∀' (∀' (∀' (add (var 2) (var 0) ≐ add (var 1) (var 0) ⊃
    var 2 ≐ var 1))) := by
  apply Proves.allI; apply Proves.allI
  apply Proves.ind
  · ha_simp
    apply Proves.impI
    exact Proves.trans (Proves.symm Proves.add_zero)
      (Proves.trans (Proves.hyp List.mem_cons_self) Proves.add_zero)
  · apply Proves.allI
    apply Proves.impI
    ha_simp
    apply Proves.impI
    exact Proves.impE (Proves.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
      (Proves.succ_inj (Proves.trans (Proves.symm Proves.add_succ)
        (Proves.trans (Proves.hyp List.mem_cons_self) Proves.add_succ)))

/-! ## Terms modulo provable equality form a commutative semiring -/

/-- Numerals. -/
def Tm.num : Nat → Tm
  | 0 => zero
  | n + 1 => succ (Tm.num n)

def tmSetoid (Γ : List Formula) : Setoid Tm where
  r a b := Proves Γ (a ≐ b)
  iseqv := ⟨fun _ => .refl, Proves.symm, Proves.trans⟩

/-- Terms modulo equality provable from `Γ`. -/
def TmQ (Γ : List Formula) : Type := Quotient (tmSetoid Γ)

namespace TmQ

variable {Γ : List Formula}

def mk (Γ : List Formula) (a : Tm) : TmQ Γ := Quotient.mk (tmSetoid Γ) a

theorem eq_iff {a b : Tm} : mk Γ a = mk Γ b ↔ Proves Γ (a ≐ b) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem ind {P : TmQ Γ → Prop} (h : ∀ a, P (mk Γ a)) (x : TmQ Γ) : P x := Quotient.ind h x

instance : Add (TmQ Γ) :=
  ⟨Quotient.lift₂ (fun a b => mk Γ (add a b))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (Proves.cong_add h₁ h₂))⟩
instance : Mul (TmQ Γ) :=
  ⟨Quotient.lift₂ (fun a b => mk Γ (mul a b))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (Proves.cong_mul h₁ h₂))⟩
instance : NatCast (TmQ Γ) := ⟨fun n => mk Γ (Tm.num n)⟩
instance (n : Nat) : OfNat (TmQ Γ) n := ⟨mk Γ (Tm.num n)⟩
instance : SMul Nat (TmQ Γ) := ⟨fun n a => (n : TmQ Γ) * a⟩

def pow (a : TmQ Γ) : Nat → TmQ Γ
  | 0 => 1
  | n + 1 => pow a n * a

instance : HPow (TmQ Γ) Nat (TmQ Γ) := ⟨pow⟩

@[simp] theorem mk_add (a b : Tm) : mk Γ (add a b) = mk Γ a + mk Γ b := rfl
@[simp] theorem mk_mul (a b : Tm) : mk Γ (mul a b) = mk Γ a * mk Γ b := rfl
@[simp] theorem mk_zero : mk Γ zero = 0 := rfl

theorem mk_succ (a : Tm) : mk Γ (succ a) = mk Γ a + 1 := by
  refine eq_iff.mpr (Proves.symm (Proves.trans Proves.add_succ (Proves.cong_succ Proves.add_zero)))

/-- Instantiate closed laws in context `Γ`. -/
macro "ha_inst" h:ident " := " e:term : tactic =>
  `(tactic| (have $h:ident := $e; ha_simp at $h:ident; replace $h:ident := Proves.ofNil (Γ := Γ) $h:ident))

instance : Lean.Grind.CommSemiring (TmQ Γ) where
  add_zero x := by
    induction x using ind with | h a => exact eq_iff.mpr Proves.add_zero
  add_comm x y := by
    induction x using ind with | h a =>
    induction y using ind with | h b =>
    ha_inst e := (add_comm.inst1 a).inst1 b
    exact eq_iff.mpr e
  add_assoc x y z := by
    induction x using ind with | h a =>
    induction y using ind with | h b =>
    induction z using ind with | h c =>
    ha_inst e := ((add_assoc.inst1 a).inst1 b).inst1 c
    exact eq_iff.mpr e
  mul_assoc x y z := by
    induction x using ind with | h a =>
    induction y using ind with | h b =>
    induction z using ind with | h c =>
    ha_inst e := ((mul_assoc.inst1 a).inst1 b).inst1 c
    exact eq_iff.mpr e
  mul_one x := by
    induction x using ind with | h a =>
    ha_inst e := zero_add.inst1 a
    exact eq_iff.mpr (Proves.trans Proves.mul_succ (Proves.trans (Proves.cong_add Proves.mul_zero Proves.refl) e))
  one_mul x := by
    induction x using ind with | h a =>
    ha_inst e := zero_add.inst1 a
    ha_inst c := (mul_comm.inst1 (succ zero)).inst1 a
    exact eq_iff.mpr (Proves.trans c
      (Proves.trans Proves.mul_succ (Proves.trans (Proves.cong_add Proves.mul_zero Proves.refl) e)))
  left_distrib x y z := by
    induction x using ind with | h a =>
    induction y using ind with | h b =>
    induction z using ind with | h c =>
    ha_inst e := ((left_distrib.inst1 a).inst1 b).inst1 c
    exact eq_iff.mpr e
  right_distrib x y z := by
    induction x using ind with | h a =>
    induction y using ind with | h b =>
    induction z using ind with | h c =>
    ha_inst e := ((left_distrib.inst1 c).inst1 a).inst1 b
    ha_inst c₁ := (mul_comm.inst1 (add a b)).inst1 c
    ha_inst c₂ := (mul_comm.inst1 a).inst1 c
    ha_inst c₃ := (mul_comm.inst1 b).inst1 c
    exact eq_iff.mpr (Proves.trans c₁ (Proves.trans e
      (Proves.cong_add (Proves.symm c₂) (Proves.symm c₃))))
  zero_mul x := by
    induction x using ind with | h a =>
    ha_inst e := zero_mul.inst1 a
    exact eq_iff.mpr e
  mul_zero x := by
    induction x using ind with | h a => exact eq_iff.mpr Proves.mul_zero
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := mk_succ (Tm.num n)
  mul_comm x y := by
    induction x using ind with | h a =>
    induction y using ind with | h b =>
    ha_inst e := (mul_comm.inst1 a).inst1 b
    exact eq_iff.mpr e

instance : Lean.Grind.AddRightCancel (TmQ Γ) where
  add_right_cancel x y z h := by
    induction x using ind with | h a =>
    induction y using ind with | h b =>
    induction z using ind with | h c =>
    ha_inst e := ((add_right_cancel.inst1 a).inst1 b).inst1 c
    exact eq_iff.mpr (Proves.impE e (eq_iff.mp h))

end TmQ

theorem Proves.hyp_mem {Γ : List Formula} {φ : Formula} (h : List.Mem φ Γ) : Proves Γ φ :=
  Proves.hyp h

theorem TmQ.of_proves {Γ : List Formula} {a b : Tm} (h : Proves Γ (a ≐ b)) :
    TmQ.mk Γ a = TmQ.mk Γ b := TmQ.eq_iff.mpr h

section Tactic
open Lean Meta Elab Tactic

/-- The elements of a list literal, with proofs of membership. -/
partial def memProofs (Γ : Expr) : MetaM (Array (Expr × Expr)) := do
  let Γ' ← whnfR Γ
  match Γ'.getAppFnArgs with
  | (``List.cons, #[_, x, rest]) =>
    let here ← mkAppOptM ``List.Mem.head #[none, x, rest]
    let later ← memProofs rest
    let later ← later.mapM fun (y, p) => do
      return (y, ← mkAppOptM ``List.Mem.tail #[none, none, x, rest, p])
    return #[(x, here)] ++ later
  | _ => return #[]

/-- Add `mk Γ a = mk Γ b` for every equation `a ≐ b` of the context of the
goal `Proves Γ _`, and for every local hypothesis `Proves Γ (a ≐ b)`. -/
elab "ha_eqs" : tactic => withMainContext do
  let tgt ← whnfR (← getMainTarget)
  let some (Γ, _) := tgt.app2? ``HA.Proves | throwError "ha_eqs: goal is not `Proves Γ φ`"
  let mut g ← getMainGoal
  for (x, mem) in ← memProofs Γ do
    let x ← whnfR x
    if x.isAppOfArity ``HA.Formula.eq 2 then
      let pf ← mkAppM ``HA.Proves.hyp_mem #[mem]
      let pf ← mkAppM ``HA.TmQ.of_proves #[pf]
      let (_, g') ← (← g.assert `hΓ (← inferType pf) pf).intro1P
      g := g'
  replaceMainGoal [g]
  withMainContext do
    let mut g ← getMainGoal
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← whnfR d.type
      if let some (_, φ) := ty.app2? ``HA.Proves then
        let φ ← whnfR φ
        if φ.isAppOfArity ``HA.Formula.eq 2 then
          let pf ← mkAppM ``HA.TmQ.of_proves #[d.toExpr]
          let (_, g') ← (← g.assert `hL (← inferType pf) pf).intro1P
          g := g'
    replaceMainGoal [g]

end Tactic

/-- Prove an equation `Γ ⊢ t ≐ u` by commutative semiring reasoning, from the
equations in `Γ` and the local hypotheses `Γ ⊢ a ≐ b`. -/
macro "ha_ring" : tactic => `(tactic| first
  | exact Proves.refl
  | (ha_eqs
     apply TmQ.eq_iff.mp
     try simp only [TmQ.mk_add, TmQ.mk_mul, TmQ.mk_zero, TmQ.mk_succ] at *
     grind))

end HA

