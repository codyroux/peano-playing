import PeanoPlaying.HA
import PeanoPlaying.Arith

/-!
# Coded HA proofs: syntax

To talk about HA provability inside HA we code HA formulas as numbers. We use
a *locally nameless* syntax: bound variables are de Bruijn indices `bv k`,
free variables are named parameters `pv a`. Going under a binder in a proof
(`∀`-introduction, `∃`-elimination, induction) opens the binder with a fresh
parameter instead of shifting the context, so the coded proof rules never
need to lift a whole context.

Codes are nested Cantor pairs (`sp = npair`), as for System T terms.

* `LT`, `LF`: locally nameless terms and formulas, with `op d s` opening
  index `d` with `s`, and codes `LT.code`, `LF.code`, `ctxCode`;
* `LPf Γ φ`: natural deduction on these, with freshness of a parameter `a`
  expressed by `code < a` (codes bound the parameters they contain);
* `encF ρ d φ`: the translation of a de Bruijn HA formula, at binder depth
  `d`, reading free variable `k` as parameter `ρ k`;
* `LPf.complete`: every HA derivation translates to an `LPf` derivation.
-/

namespace PC

/-! ## Pairing

Codes are nested Cantor pairs `npair`, as for System T terms and typing
facts, so that the HA-internal reasoning about codes is the same as for
typing derivations. -/

def sp (a b : Nat) : Nat := npair a b

theorem le_sp_left (a b : Nat) : a ≤ sp a b := Rz.le_npair_left a b

theorem le_sp_right (a b : Nat) : b ≤ sp a b := Rz.le_npair_right a b

theorem sp_inj {a b c d : Nat} (h : sp a b = sp c d) : a = c ∧ b = d := npair_inj h

/-! ## Locally nameless syntax -/

inductive LT where
  | bv (k : Nat)
  | pv (a : Nat)
  | zero
  | succ (t : LT)
  | add (t u : LT)
  | mul (t u : LT)
  deriving DecidableEq, Repr

inductive LF where
  | eq (t u : LT)
  | bot
  | and (φ ψ : LF)
  | or (φ ψ : LF)
  | imp (φ ψ : LF)
  | ex (φ : LF)
  | all (φ : LF)
  deriving DecidableEq, Repr

namespace LT

/-- Replace the bound index `d` by `s`. -/
def op : LT → Nat → LT → LT
  | bv k, d, s => if k = d then s else bv k
  | pv a, _, _ => pv a
  | zero, _, _ => zero
  | succ t, d, s => succ (op t d s)
  | add t u, d, s => add (op t d s) (op u d s)
  | mul t u, d, s => mul (op t d s) (op u d s)

/-- No bound indices. -/
def closed : LT → Prop
  | bv _ => False
  | pv _ => True
  | zero => True
  | succ t => t.closed
  | add t u => t.closed ∧ u.closed
  | mul t u => t.closed ∧ u.closed

def code : LT → Nat
  | bv k => sp 0 k
  | pv a => sp 1 a
  | zero => sp 2 0
  | succ t => sp 3 t.code
  | add t u => sp 4 (sp t.code u.code)
  | mul t u => sp 5 (sp t.code u.code)

end LT

namespace LF

def op : LF → Nat → LT → LF
  | eq t u, d, s => eq (t.op d s) (u.op d s)
  | bot, _, _ => bot
  | and φ ψ, d, s => and (op φ d s) (op ψ d s)
  | or φ ψ, d, s => or (op φ d s) (op ψ d s)
  | imp φ ψ, d, s => imp (op φ d s) (op ψ d s)
  | ex φ, d, s => ex (op φ (d + 1) s)
  | all φ, d, s => all (op φ (d + 1) s)

def code : LF → Nat
  | eq t u => sp 0 (sp t.code u.code)
  | bot => sp 1 0
  | and φ ψ => sp 2 (sp φ.code ψ.code)
  | or φ ψ => sp 3 (sp φ.code ψ.code)
  | imp φ ψ => sp 4 (sp φ.code ψ.code)
  | ex φ => sp 5 φ.code
  | all φ => sp 6 φ.code

end LF

def ctxCode : List LF → Nat
  | [] => 0
  | φ :: Γ => sp φ.code (ctxCode Γ) + 1

/-! ## Natural deduction on codes -/

open LF in
inductive LPf : List LF → LF → Prop where
  | hyp {Γ : List LF} {φ : LF} : LPf (φ :: Γ) φ
  | weak {Γ : List LF} {φ : LF} {ψ : LF} : LPf Γ φ → LPf (ψ :: Γ) φ
  | andI {Γ : List LF} {φ : LF} {ψ : LF} : LPf Γ φ → LPf Γ ψ → LPf Γ (and φ ψ)
  | andE₁ {Γ : List LF} {φ : LF} {ψ : LF} : LPf Γ (and φ ψ) → LPf Γ φ
  | andE₂ {Γ : List LF} {φ : LF} {ψ : LF} : LPf Γ (and φ ψ) → LPf Γ ψ
  | orI₁ {Γ : List LF} {φ : LF} {ψ : LF} : LPf Γ φ → LPf Γ (or φ ψ)
  | orI₂ {Γ : List LF} {φ : LF} {ψ : LF} : LPf Γ ψ → LPf Γ (or φ ψ)
  | orE {Γ : List LF} {φ : LF} {ψ : LF} {χ : LF} : LPf Γ (or φ ψ) → LPf (φ :: Γ) χ → LPf (ψ :: Γ) χ → LPf Γ χ
  | impI {Γ : List LF} {φ : LF} {ψ : LF} : LPf (φ :: Γ) ψ → LPf Γ (imp φ ψ)
  | impE {Γ : List LF} {φ : LF} {ψ : LF} : LPf Γ (imp φ ψ) → LPf Γ φ → LPf Γ ψ
  | botE {Γ : List LF} {φ : LF} : LPf Γ bot → LPf Γ φ
  | allI {Γ : List LF} {φ : LF} {a : Nat} : LPf Γ (φ.op 0 (.pv a)) → ctxCode Γ < a → φ.code < a → LPf Γ (all φ)
  | allE {Γ : List LF} {φ : LF} {s : LT} : LPf Γ (all φ) → s.closed → LPf Γ (φ.op 0 s)
  | exI {Γ : List LF} {φ : LF} {s : LT} : LPf Γ (φ.op 0 s) → s.closed → LPf Γ (ex φ)
  | exE {Γ : List LF} {φ : LF} {ψ : LF} {a : Nat} : LPf Γ (ex φ) → LPf (φ.op 0 (.pv a) :: Γ) ψ → ctxCode Γ < a → φ.code < a →
      ψ.code < a → LPf Γ ψ
  | refl {Γ : List LF} {t : LT} : LPf Γ (eq t t)
  | eqSubst {Γ : List LF} {φ : LF} {t : LT} {u : LT} : LPf Γ (eq t u) → LPf Γ (φ.op 0 t) → t.closed → u.closed →
      LPf Γ (φ.op 0 u)
  | zero_ne_succ {Γ : List LF} {t : LT} : LPf Γ (eq .zero (.succ t)) → LPf Γ bot
  | succ_inj {Γ : List LF} {t : LT} {u : LT} : LPf Γ (eq (.succ t) (.succ u)) → LPf Γ (eq t u)
  | add_zero {Γ : List LF} {t : LT} : LPf Γ (eq (.add t .zero) t)
  | add_succ {Γ : List LF} {t : LT} {u : LT} : LPf Γ (eq (.add t (.succ u)) (.succ (.add t u)))
  | mul_zero {Γ : List LF} {t : LT} : LPf Γ (eq (.mul t .zero) .zero)
  | mul_succ {Γ : List LF} {t : LT} {u : LT} : LPf Γ (eq (.mul t (.succ u)) (.add (.mul t u) t))
  | ind {Γ : List LF} {φ : LF} {a : Nat} : LPf Γ (φ.op 0 .zero) → LPf Γ (imp (φ.op 0 (.pv a)) (φ.op 0 (.succ (.pv a)))) →
      ctxCode Γ < a → φ.code < a → LPf Γ (all φ)

theorem LPf.mem {Γ : List LF} {φ : LF} (h : φ ∈ Γ) : LPf Γ φ := by
  induction Γ with
  | nil => cases h
  | cons ψ Γ ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact .hyp
    · exact .weak (ih h)

/-! ## Translating de Bruijn formulas -/

def pcons (a : Nat) (ρ : Nat → Nat) : Nat → Nat
  | 0 => a
  | k + 1 => ρ k

def encT (ρ : Nat → Nat) (d : Nat) : HA.Tm → LT
  | .var k => if k < d then .bv k else .pv (ρ (k - d))
  | .zero => .zero
  | .succ t => .succ (encT ρ d t)
  | .add t u => .add (encT ρ d t) (encT ρ d u)
  | .mul t u => .mul (encT ρ d t) (encT ρ d u)

def encF (ρ : Nat → Nat) : Nat → HA.Formula → LF
  | d, .eq t u => .eq (encT ρ d t) (encT ρ d u)
  | _, .bot => .bot
  | d, .and φ ψ => .and (encF ρ d φ) (encF ρ d ψ)
  | d, .or φ ψ => .or (encF ρ d φ) (encF ρ d ψ)
  | d, .imp φ ψ => .imp (encF ρ d φ) (encF ρ d ψ)
  | d, .ex φ => .ex (encF ρ (d + 1) φ)
  | d, .all φ => .all (encF ρ (d + 1) φ)

theorem encT_closed (ρ : Nat → Nat) : ∀ t : HA.Tm, (encT ρ 0 t).closed
  | .var k => by simp [encT, LT.closed]
  | .zero => trivial
  | .succ t => encT_closed ρ t
  | .add t u => ⟨encT_closed ρ t, encT_closed ρ u⟩
  | .mul t u => ⟨encT_closed ρ t, encT_closed ρ u⟩

/-! ### Opening with a parameter -/

theorem encT_pcons (a : Nat) (ρ : Nat → Nat) (d : Nat) :
    ∀ t : HA.Tm, encT (pcons a ρ) d t = (encT ρ (d + 1) t).op d (.pv a)
  | .var k => by
    simp only [encT, LT.op]
    by_cases h : k < d
    · simp [h, show k < d + 1 by omega, show k ≠ d by omega, LT.op]
    · by_cases h' : k = d
      · subst h'; simp [LT.op, pcons]
      · have : k - d = (k - (d + 1)) + 1 := by omega
        simp [h, show ¬ k < d + 1 by omega, LT.op, this, pcons]
  | .zero => rfl
  | .succ t => by simp [encT, LT.op, encT_pcons a ρ d t]
  | .add t u => by simp [encT, LT.op, encT_pcons a ρ d t, encT_pcons a ρ d u]
  | .mul t u => by simp [encT, LT.op, encT_pcons a ρ d t, encT_pcons a ρ d u]

theorem encF_pcons (a : Nat) (ρ : Nat → Nat) :
    ∀ (φ : HA.Formula) (d : Nat), encF (pcons a ρ) d φ = (encF ρ (d + 1) φ).op d (.pv a)
  | .eq t u, d => by simp [encF, LF.op, encT_pcons]
  | .bot, d => rfl
  | .and φ ψ, d => by simp [encF, LF.op, encF_pcons a ρ φ d, encF_pcons a ρ ψ d]
  | .or φ ψ, d => by simp [encF, LF.op, encF_pcons a ρ φ d, encF_pcons a ρ ψ d]
  | .imp φ ψ, d => by simp [encF, LF.op, encF_pcons a ρ φ d, encF_pcons a ρ ψ d]
  | .ex φ, d => by simp [encF, LF.op, encF_pcons a ρ φ (d + 1)]
  | .all φ, d => by simp [encF, LF.op, encF_pcons a ρ φ (d + 1)]

/-! ### Lifting -/

/-- `σ` is the lifting substitution, under `d` binders. -/
def HLift (σ : Nat → HA.Tm) (d : Nat) : Prop :=
  ∀ k, σ k = if k < d then .var k else .var (k + 1)

theorem HLift.up {σ : Nat → HA.Tm} {d : Nat} (h : HLift σ d) : HLift (HA.Tm.up σ) (d + 1) := by
  intro k
  cases k with
  | zero => simp; rfl
  | succ k =>
    show HA.Tm.subst HA.Tm.shift (σ k) = _
    rw [h k]
    by_cases hk : k < d
    · simp [hk, HA.Tm.subst, HA.Tm.shift]
    · simp [hk, HA.Tm.subst, HA.Tm.shift]

theorem encT_lift (a : Nat) (ρ : Nat → Nat) {σ : Nat → HA.Tm} {d : Nat} (hσ : HLift σ d) :
    ∀ t : HA.Tm, encT (pcons a ρ) d (t.subst σ) = encT ρ d t
  | .var k => by
    simp only [HA.Tm.subst, hσ k]
    by_cases h : k < d
    · simp [h, encT]
    · have : k + 1 - d = (k - d) + 1 := by omega
      simp [h, encT, show ¬ k + 1 < d by omega, this, pcons]
  | .zero => rfl
  | .succ t => by simp [HA.Tm.subst, encT, encT_lift a ρ hσ t]
  | .add t u => by simp [HA.Tm.subst, encT, encT_lift a ρ hσ t, encT_lift a ρ hσ u]
  | .mul t u => by simp [HA.Tm.subst, encT, encT_lift a ρ hσ t, encT_lift a ρ hσ u]

theorem encF_lift (a : Nat) (ρ : Nat → Nat) :
    ∀ (φ : HA.Formula) {σ : Nat → HA.Tm} {d : Nat}, HLift σ d →
      encF (pcons a ρ) d (φ.subst σ) = encF ρ d φ
  | .eq t u, _, _, h => by simp [HA.Formula.subst, encF, encT_lift a ρ h]
  | .bot, _, _, _ => rfl
  | .and φ ψ, _, _, h => by simp [HA.Formula.subst, encF, encF_lift a ρ φ h, encF_lift a ρ ψ h]
  | .or φ ψ, _, _, h => by simp [HA.Formula.subst, encF, encF_lift a ρ φ h, encF_lift a ρ ψ h]
  | .imp φ ψ, _, _, h => by simp [HA.Formula.subst, encF, encF_lift a ρ φ h, encF_lift a ρ ψ h]
  | .ex φ, _, _, h => by simp [HA.Formula.subst, encF, encF_lift a ρ φ h.up]
  | .all φ, _, _, h => by simp [HA.Formula.subst, encF, encF_lift a ρ φ h.up]

theorem encF_lift0 (a : Nat) (ρ : Nat → Nat) (φ : HA.Formula) :
    encF (pcons a ρ) 0 (HA.Formula.lift φ) = encF ρ 0 φ :=
  encF_lift a ρ φ (σ := HA.Tm.shift) (d := 0) (fun k => by simp [HA.Tm.shift])

/-! ### Instantiation -/

/-- `t` lifted over `d` binders. -/
def liftN (d : Nat) (t : HA.Tm) : HA.Tm := t.subst fun j => .var (j + d)

theorem liftN_zero (t : HA.Tm) : liftN 0 t = t := by
  have : (fun j => HA.Tm.var (j + 0)) = HA.Tm.var := by funext j; rfl
  rw [liftN, this, HA.Tm.subst_var]

theorem liftN_succ (d : Nat) (t : HA.Tm) :
    HA.Tm.subst HA.Tm.shift (liftN d t) = liftN (d + 1) t := by
  rw [liftN, liftN, HA.Tm.subst_comp]
  congr 1

theorem encT_liftN (ρ : Nat → Nat) (d : Nat) : ∀ t : HA.Tm, encT ρ d (liftN d t) = encT ρ 0 t
  | .var k => by simp [liftN, HA.Tm.subst, encT]
  | .zero => rfl
  | .succ t => by
    have := encT_liftN ρ d t
    simp only [liftN, HA.Tm.subst, encT] at this ⊢; rw [this]
  | .add t u => by
    have h₁ := encT_liftN ρ d t; have h₂ := encT_liftN ρ d u
    simp only [liftN, HA.Tm.subst, encT] at h₁ h₂ ⊢; rw [h₁, h₂]
  | .mul t u => by
    have h₁ := encT_liftN ρ d t; have h₂ := encT_liftN ρ d u
    simp only [liftN, HA.Tm.subst, encT] at h₁ h₂ ⊢; rw [h₁, h₂]

/-- `σ` substitutes `t` for variable `0`, under `d` binders. -/
def HInst (σ : Nat → HA.Tm) (d : Nat) (t : HA.Tm) : Prop :=
  ∀ k, σ k = if k < d then .var k else if k = d then liftN d t else .var (k - 1)

theorem HInst.up {σ : Nat → HA.Tm} {d : Nat} {t : HA.Tm} (h : HInst σ d t) :
    HInst (HA.Tm.up σ) (d + 1) t := by
  intro k
  cases k with
  | zero => simp; rfl
  | succ k =>
    show HA.Tm.subst HA.Tm.shift (σ k) = _
    rw [h k]
    by_cases hk : k < d
    · simp [hk, HA.Tm.subst, HA.Tm.shift]
    · by_cases hk' : k = d
      · subst hk'; simp [liftN_succ]
      · have : k - 1 + 1 = k := by omega
        simp [hk, hk', HA.Tm.subst, HA.Tm.shift, this]

theorem encT_inst (ρ : Nat → Nat) {σ : Nat → HA.Tm} {d : Nat} {t : HA.Tm} (hσ : HInst σ d t) :
    ∀ u : HA.Tm, encT ρ d (u.subst σ) = (encT ρ (d + 1) u).op d (encT ρ 0 t)
  | .var k => by
    simp only [HA.Tm.subst, hσ k]
    by_cases h : k < d
    · simp [h, encT, show k < d + 1 by omega, LT.op, show k ≠ d by omega]
    · by_cases h' : k = d
      · subst h'; simp [encT_liftN, encT, LT.op]
      · have : k - 1 - d = k - (d + 1) := by omega
        simp [h, h', encT, show ¬ k - 1 < d by omega, show ¬ k < d + 1 by omega, LT.op, this]
  | .zero => rfl
  | .succ u => by simp [HA.Tm.subst, encT, LT.op, encT_inst ρ hσ u]
  | .add u v => by simp [HA.Tm.subst, encT, LT.op, encT_inst ρ hσ u, encT_inst ρ hσ v]
  | .mul u v => by simp [HA.Tm.subst, encT, LT.op, encT_inst ρ hσ u, encT_inst ρ hσ v]

theorem encF_inst (ρ : Nat → Nat) :
    ∀ (φ : HA.Formula) {σ : Nat → HA.Tm} {d : Nat} {t : HA.Tm}, HInst σ d t →
      encF ρ d (φ.subst σ) = (encF ρ (d + 1) φ).op d (encT ρ 0 t)
  | .eq u v, _, _, _, h => by simp [HA.Formula.subst, encF, LF.op, encT_inst ρ h]
  | .bot, _, _, _, _ => rfl
  | .and φ ψ, _, _, _, h => by
    simp [HA.Formula.subst, encF, LF.op, encF_inst ρ φ h, encF_inst ρ ψ h]
  | .or φ ψ, _, _, _, h => by
    simp [HA.Formula.subst, encF, LF.op, encF_inst ρ φ h, encF_inst ρ ψ h]
  | .imp φ ψ, _, _, _, h => by
    simp [HA.Formula.subst, encF, LF.op, encF_inst ρ φ h, encF_inst ρ ψ h]
  | .ex φ, _, _, _, h => by simp [HA.Formula.subst, encF, LF.op, encF_inst ρ φ h.up]
  | .all φ, _, _, _, h => by simp [HA.Formula.subst, encF, LF.op, encF_inst ρ φ h.up]

theorem encF_inst0 (ρ : Nat → Nat) (φ : HA.Formula) (t : HA.Tm) :
    encF ρ 0 (φ.inst t) = (encF ρ 1 φ).op 0 (encT ρ 0 t) :=
  encF_inst ρ φ (σ := HA.Tm.inst t) (d := 0) (t := t) (fun k => by
    cases k with
    | zero => simp [liftN_zero]; rfl
    | succ k => simp; rfl)

/-! ### Successor instance -/

/-- `σ` replaces variable `d` by its successor. -/
def HSucc (σ : Nat → HA.Tm) (d : Nat) : Prop :=
  ∀ k, σ k = if k = d then .succ (.var d) else .var k

theorem HSucc.up {σ : Nat → HA.Tm} {d : Nat} (h : HSucc σ d) : HSucc (HA.Tm.up σ) (d + 1) := by
  intro k
  cases k with
  | zero => simp; rfl
  | succ k =>
    show HA.Tm.subst HA.Tm.shift (σ k) = _
    rw [h k]
    by_cases hk : k = d
    · subst hk; simp [HA.Tm.subst, HA.Tm.shift]
    · simp [hk, HA.Tm.subst, HA.Tm.shift]

theorem encT_succ (ρ : Nat → Nat) {σ : Nat → HA.Tm} {d : Nat} (hσ : HSucc σ d) (s : LT) :
    ∀ u : HA.Tm, (encT ρ (d + 1) (u.subst σ)).op d s = (encT ρ (d + 1) u).op d (.succ s)
  | .var k => by
    simp only [HA.Tm.subst, hσ k]
    by_cases h : k = d
    · subst h; simp [encT, LT.op]
    · simp only [h, ite_false]
      by_cases h' : k < d + 1
      · simp [encT, h', LT.op, h]
      · simp [encT, h', LT.op]
  | .zero => rfl
  | .succ u => by simp [HA.Tm.subst, encT, LT.op, encT_succ ρ hσ s u]
  | .add u v => by simp [HA.Tm.subst, encT, LT.op, encT_succ ρ hσ s u, encT_succ ρ hσ s v]
  | .mul u v => by simp [HA.Tm.subst, encT, LT.op, encT_succ ρ hσ s u, encT_succ ρ hσ s v]

theorem encF_succ (ρ : Nat → Nat) (s : LT) :
    ∀ (φ : HA.Formula) {σ : Nat → HA.Tm} {d : Nat}, HSucc σ d →
      (encF ρ (d + 1) (φ.subst σ)).op d s = (encF ρ (d + 1) φ).op d (.succ s)
  | .eq u v, _, _, h => by simp [HA.Formula.subst, encF, LF.op, encT_succ ρ h s]
  | .bot, _, _, _ => rfl
  | .and φ ψ, _, _, h => by
    simp [HA.Formula.subst, encF, LF.op, encF_succ ρ s φ h, encF_succ ρ s ψ h]
  | .or φ ψ, _, _, h => by
    simp [HA.Formula.subst, encF, LF.op, encF_succ ρ s φ h, encF_succ ρ s ψ h]
  | .imp φ ψ, _, _, h => by
    simp [HA.Formula.subst, encF, LF.op, encF_succ ρ s φ h, encF_succ ρ s ψ h]
  | .ex φ, _, _, h => by simp [HA.Formula.subst, encF, LF.op, encF_succ ρ s φ h.up]
  | .all φ, _, _, h => by simp [HA.Formula.subst, encF, LF.op, encF_succ ρ s φ h.up]

theorem encF_succInst (ρ : Nat → Nat) (φ : HA.Formula) (s : LT) :
    (encF ρ 1 (HA.Formula.succInst φ)).op 0 s = (encF ρ 1 φ).op 0 (.succ s) :=
  encF_succ ρ s φ (σ := HA.Tm.scons (.succ (.var 0)) HA.Tm.shift) (d := 0) (fun k => by
    cases k with
    | zero => rfl
    | succ k => simp; rfl)

/-! ## Completeness: HA derivations translate -/

theorem map_lift_enc (a : Nat) (ρ : Nat → Nat) (Γ : List HA.Formula) :
    (Γ.map HA.Formula.lift).map (encF (pcons a ρ) 0) = Γ.map (encF ρ 0) := by
  induction Γ with
  | nil => rfl
  | cons ψ Γ ih => simp only [List.map_cons, encF_lift0, ih]

theorem LPf.complete {Γ : List HA.Formula} {φ : HA.Formula} (h : HA.Proves Γ φ) :
    ∀ ρ : Nat → Nat, LPf (Γ.map (encF ρ 0)) (encF ρ 0 φ) := by
  induction h with
  | hyp hm => intro ρ; exact LPf.mem (List.mem_map_of_mem hm)
  | andI _ _ ih₁ ih₂ => intro ρ; exact .andI (ih₁ ρ) (ih₂ ρ)
  | andE₁ _ ih => intro ρ; exact .andE₁ (ih ρ)
  | andE₂ _ ih => intro ρ; exact .andE₂ (ih ρ)
  | orI₁ _ ih => intro ρ; exact .orI₁ (ih ρ)
  | orI₂ _ ih => intro ρ; exact .orI₂ (ih ρ)
  | orE _ _ _ ih₁ ih₂ ih₃ => intro ρ; exact .orE (ih₁ ρ) (ih₂ ρ) (ih₃ ρ)
  | impI _ ih => intro ρ; exact .impI (ih ρ)
  | impE _ _ ih₁ ih₂ => intro ρ; exact .impE (ih₁ ρ) (ih₂ ρ)
  | botE _ ih => intro ρ; exact .botE (ih ρ)
  | @allI φ Γ _ ih =>
    intro ρ
    let a := ctxCode (Γ.map (encF ρ 0)) + (encF ρ 1 φ).code + 1
    have h := ih (pcons a ρ)
    rw [map_lift_enc, encF_pcons] at h
    exact .allI h (by omega) (by simp only [Nat.zero_add]; omega)
  | @allE Γ φ t _ ih =>
    intro ρ
    rw [encF_inst0]
    exact .allE (ih ρ) (encT_closed ρ t)
  | @exI Γ φ t _ ih =>
    intro ρ
    have h := ih ρ
    rw [encF_inst0] at h
    exact .exI h (encT_closed ρ t)
  | @exE Γ φ ψ _ _ ih₁ ih₂ =>
    intro ρ
    let a := ctxCode (Γ.map (encF ρ 0)) + (encF ρ 1 φ).code + (encF ρ 0 ψ).code + 1
    have h := ih₂ (pcons a ρ)
    rw [List.map_cons, map_lift_enc, encF_lift0, encF_pcons] at h
    exact .exE (ih₁ ρ) h (by omega) (by simp only [Nat.zero_add]; omega) (by omega)
  | refl => intro ρ; exact .refl
  | @eqSubst Γ t u φ _ _ ih₁ ih₂ =>
    intro ρ
    have h := ih₂ ρ
    rw [encF_inst0] at h ⊢
    exact .eqSubst (ih₁ ρ) h (encT_closed ρ t) (encT_closed ρ u)
  | zero_ne_succ _ ih => intro ρ; exact .zero_ne_succ (ih ρ)
  | succ_inj _ ih => intro ρ; exact .succ_inj (ih ρ)
  | add_zero => intro ρ; exact .add_zero
  | add_succ => intro ρ; exact .add_succ
  | mul_zero => intro ρ; exact .mul_zero
  | mul_succ => intro ρ; exact .mul_succ
  | @ind Γ φ _ _ ih₁ ih₂ =>
    intro ρ
    let a := ctxCode (Γ.map (encF ρ 0)) + (encF ρ 1 φ).code + 1
    have h₁ := ih₁ ρ
    rw [encF_inst0] at h₁
    have h₂ := LPf.allE (s := .pv a) (ih₂ ρ) trivial
    simp only [encF, LF.op, Nat.zero_add] at h₂
    rw [encF_succInst] at h₂
    exact .ind h₁ h₂ (by omega) (by simp only [Nat.zero_add]; omega)

/-- Closed HA theorems translate (any parameter assignment works). -/
theorem LPf.of_proves {φ : HA.Formula} (h : HA.Proves [] φ) : LPf [] (encF (fun _ => 0) 0 φ) :=
  LPf.complete h _

end PC
