import PeanoPlaying.PfHornTrue

/-!
# Completeness of the code tables on actual codes (bundle stage A)

The bundle's facts about the tables `JustSU` (renamings, `∀^k`: `PfHorn.lean`),
`JustLC`, `JustPf` (`pr_complete`), and here:

* `lcf_encF_d`: `LocClosedFm d` of any code `encF ρ d φ` (the fixed codes, `KLC`);
* `nc_complete`: `NumCode k t̄` for the code `t̄` of the numeral `k` (`JustRC`);
* closed patterns (`PT` without variables): `sat_fIsF_closed` — `fIsF x pt`
  means `x = ptVal pt` — and `der_one`: the one-rule table `fIsF (lv 3) pt 4`
  (`JustK`, for `FixK`) derives `ptVal pt`;
* `LT.toPT` / `LF.toPT` (code trees as patterns, moved here from `PfTait.lean`)
  with `ptVal_toPT : ptVal φ.toPT = φ.code`.
-/

namespace PC
open HA Rz Rz.DSL D PT

/-! ## Local closure at depth `d` -/

theorem lcf_encF_d (ρ : Nat → Nat) (d : Nat) (φ : HA.Formula) :
    DerSem RLC (lcfF d (encF ρ d φ).code) :=
  Der.sem RLC.mono (lcf_complete _ d (encF_lc ρ φ d))

/-! ## Numeral codes -/

/-- `NumCode k t̄`, `t̄` the code of the numeral `k`. -/
theorem nc_complete (ρ : Nat → Nat) : ∀ k : Nat, DRC (ncF k (encT ρ 0 (HA.Tm.num k)).code)
  | 0 => Der.step RRC.mono [] (by simp) RRC.ncZ
  | k + 1 => by
    have h := nc_complete ρ k
    exact Der.step RRC.mono [_] (by simp [h]) (RRC.ncS m0)

theorem nc_sem (ρ : Nat → Nat) (k : Nat) : DerSem RRC (ncF k (encT ρ 0 (HA.Tm.num k)).code) :=
  Der.sem RRC.mono (nc_complete ρ k)

/-! ## Closed patterns -/

/-- No variables. -/
def ptCl : PT → Prop
  | .v _ => False
  | .n _ => True
  | .s a => ptCl a
  | .p a b => ptCl a ∧ ptCl b

/-- The value of a closed pattern. -/
def ptVal : PT → Nat
  | .v _ => 0
  | .n m => m
  | .s a => ptVal a + 1
  | .p a b => _root_.npair (ptVal a) (ptVal b)

/-- Extending an environment by the values of more binders (newest first). -/
def ext : List Nat → (Nat → Nat) → Nat → Nat
  | [], e => e
  | u :: us, e => scons u (ext us e)

theorem ext_append (e : Nat → Nat) : ∀ us ws : List Nat, ext us (ext ws e) = ext (us ++ ws) e
  | [], _ => rfl
  | u :: us, ws => by simp only [ext, List.cons_append, ext_append e us ws]

theorem ext_len (e : Nat → Nat) : ∀ vs : List Nat, ext vs e vs.length = e 0
  | [] => rfl
  | u :: us => by simp only [ext, List.length_cons, scons_succ, ext_len e us]

/-- `y` has the value `v` at depth `d` in `e`, and keeps it under more binders. -/
def Val (y : T) (d : Nat) (e : Nat → Nat) (v : Nat) : Prop :=
  ∀ vs : List Nat, eval (ext vs e) (y (d + vs.length)) = v

theorem eval_tN (e : Nat → Nat) (d : Nat) : ∀ m : Nat, eval e (tN m d) = m
  | 0 => rfl
  | m + 1 => by simp only [tN, tS, eval_succ, eval_tN e d m]

theorem Val_ext {y : T} {d : Nat} {e : Nat → Nat} {v : Nat} (h : Val y d e v) (ws : List Nat) :
    Val y (d + ws.length) (ext ws e) v := by
  intro vs
  have := h (vs ++ ws)
  rw [ext_append, show d + ws.length + vs.length = d + (vs ++ ws).length by simp; omega]
  exact this

theorem Val_lv (d n : Nat) (e : Nat → Nat) : Val (lv d) (d + 1) (scons n e) n := by
  intro vs
  simp only [lv, eval, show d + 1 + vs.length - d - 1 = vs.length by omega, ext_len, scons_zero]

theorem sat_letPF {x y : T} {k : T → F} {D : Nat} {E : Nat → Nat} {va vb : Nat}
    (hx : Val x D E va) (hy : Val y D E vb) :
    sat E (letPF x y k D) ↔ sat (scons (_root_.npair va vb) E) (k (lv D) (D + 1)) := by
  have hv : ∀ n, eval (scons n E) (x (D + 1)) = va ∧ eval (scons n E) (y (D + 1)) = vb :=
    fun n => ⟨hx [n], hy [n]⟩
  simp only [letPF, fEx, fAnd, fPF, sat_ex, sat_and, sat_pairF]
  constructor
  · rintro ⟨n, h1, h2⟩
    rw [(hv n).1, (hv n).2] at h1
    simp only [lv, eval, show D + 1 - D - 1 = 0 by omega, scons_zero] at h1
    exact h1 ▸ h2
  · intro h
    refine ⟨_, ?_, h⟩
    rw [(hv _).1, (hv _).2]
    simp only [lv, eval, show D + 1 - D - 1 = 0 by omega, scons_zero]

/-- The meaning of `buildF` on a closed pattern, for a continuation that only
depends on the value of its argument. -/
theorem build_sem : ∀ (pt : PT), ptCl pt → ∀ (k : T → F) (d : Nat) (e : Nat → Nat) (Q : Prop),
    (∀ (ws : List Nat) (y : T), Val y (d + ws.length) (ext ws e) (ptVal pt) →
      (sat (ext ws e) (k y (d + ws.length)) ↔ Q)) →
    (sat e (buildF pt k d) ↔ Q)
  | .v _, h, _, _, _, _, _ => h.elim
  | .n m, _, k, d, e, Q, hk => by
    have := hk [] (tN m) (fun vs => eval_tN _ _ m)
    simpa [buildF, ext] using this
  | .s a, ha, k, d, e, Q, hk => by
    simp only [buildF]
    refine build_sem a ha (fun x => k (tS x)) d e Q ?_
    intro ws y hy
    exact hk ws (tS y) (fun vs => by simp only [tS, eval_succ, hy vs, ptVal])
  | .p a b, hab, k, d, e, Q, hk => by
    simp only [buildF]
    refine build_sem a hab.1 _ d e Q ?_
    intro ws x hx
    refine build_sem b hab.2 _ (d + ws.length) (ext ws e) Q ?_
    intro us y hy
    have hx' := Val_ext hx us
    rw [sat_letPF hx' hy]
    have hl := Val_lv (d + ws.length + us.length) (_root_.npair (ptVal a) (ptVal b)) (ext us (ext ws e))
    have := hk (_root_.npair (ptVal a) (ptVal b) :: (us ++ ws)) (lv (d + ws.length + us.length))
    simp only [ext, ext_append, List.length_cons, List.length_append] at this hl
    rw [show d + (us.length + ws.length + 1) = d + ws.length + us.length + 1 by omega] at this
    rw [ext_append]; exact this hl

/-- **`fIsF` on a closed pattern**: `x = ptVal pt`. -/
theorem sat_fIsF_closed {pt : PT} (hpt : ptCl pt) {x : T} {d : Nat} {e : Nat → Nat} {v : Nat}
    (hx : Val x d e v) : sat e (fIsF x pt d) ↔ v = ptVal pt := by
  refine build_sem pt hpt _ d e _ ?_
  intro ws y hy
  have h1 : eval (ext ws e) (x (d + ws.length)) = v := Val_ext hx ws []
  have h2 : eval (ext ws e) (y (d + ws.length)) = ptVal pt := hy []
  simp only [fEq, sat_eq, h1, h2]

/-- The one-rule table `x = pt`. -/
def oneRule (pt : PT) : HA.Formula := fIsF (lv 3) pt 4

theorem sat_oneRule {pt : PT} (hpt : ptCl pt) (e : Nat → Nat) :
    sat e (oneRule pt) ↔ e 0 = ptVal pt := by
  refine sat_fIsF_closed hpt (fun vs => ?_)
  simp only [lv, eval, show 4 + vs.length - 3 - 1 = vs.length by omega, ext_len]

/-- **`der` in a one-rule table**: its value is derivable. -/
theorem der_one {pt : PT} (hpt : ptCl pt) (e : Nat → Nat) (f : HA.Tm) (hf : eval e f = ptVal pt) :
    sat e (HA.Formula.der (oneRule pt) f) := by
  rw [sat_der (oneRule pt) (fun _ x => x = ptVal pt) (fun e => sat_oneRule hpt e), hf]
  exact Der.sem (fun _ _ _ _ h => h) (Der.step (fun _ _ _ _ h => h) [] (by simp) rfl)

/-! ## Code trees as patterns -/

/-- Code trees as `PT` patterns (linear in the size of the formula). -/
def LT.toPT : LT → PT
  | .bv k => pp (pn 0) (pn k)
  | .pv a => pp (pn 1) (pn a)
  | .zero => pp (pn 2) (pn 0)
  | .succ t => pp (pn 3) t.toPT
  | .add t u => pp (pn 4) (pp t.toPT u.toPT)
  | .mul t u => pp (pn 5) (pp t.toPT u.toPT)

def LF.toPT : LF → PT
  | .eq t u => pp (pn 0) (pp (LT.toPT t) (LT.toPT u))
  | .bot => pp (pn 1) (pn 0)
  | .and φ ψ => pp (pn 2) (pp φ.toPT ψ.toPT)
  | .or φ ψ => pp (pn 3) (pp φ.toPT ψ.toPT)
  | .imp φ ψ => pp (pn 4) (pp φ.toPT ψ.toPT)
  | .ex φ => pp (pn 5) φ.toPT
  | .all φ => pp (pn 6) φ.toPT

theorem LT.toPT_cl : ∀ t : LT, ptCl t.toPT
  | .bv _ => ⟨trivial, trivial⟩
  | .pv _ => ⟨trivial, trivial⟩
  | .zero => ⟨trivial, trivial⟩
  | .succ t => ⟨trivial, LT.toPT_cl t⟩
  | .add t u => ⟨trivial, LT.toPT_cl t, LT.toPT_cl u⟩
  | .mul t u => ⟨trivial, LT.toPT_cl t, LT.toPT_cl u⟩

theorem LF.toPT_cl : ∀ φ : LF, ptCl φ.toPT
  | .eq t u => ⟨trivial, LT.toPT_cl t, LT.toPT_cl u⟩
  | .bot => ⟨trivial, trivial⟩
  | .and φ ψ => ⟨trivial, LF.toPT_cl φ, LF.toPT_cl ψ⟩
  | .or φ ψ => ⟨trivial, LF.toPT_cl φ, LF.toPT_cl ψ⟩
  | .imp φ ψ => ⟨trivial, LF.toPT_cl φ, LF.toPT_cl ψ⟩
  | .ex φ => ⟨trivial, LF.toPT_cl φ⟩
  | .all φ => ⟨trivial, LF.toPT_cl φ⟩

theorem LT.ptVal_toPT : ∀ t : LT, ptVal t.toPT = t.code
  | .bv _ => rfl
  | .pv _ => rfl
  | .zero => rfl
  | .succ t => by simp only [LT.toPT, ptVal, LT.code, LT.ptVal_toPT t]; rfl
  | .add t u => by simp only [LT.toPT, ptVal, LT.code, LT.ptVal_toPT t, LT.ptVal_toPT u]; rfl
  | .mul t u => by simp only [LT.toPT, ptVal, LT.code, LT.ptVal_toPT t, LT.ptVal_toPT u]; rfl

theorem LF.ptVal_toPT : ∀ φ : LF, ptVal φ.toPT = φ.code
  | .eq t u => by simp only [LF.toPT, ptVal, LF.code, LT.ptVal_toPT]; rfl
  | .bot => rfl
  | .and φ ψ => by simp only [LF.toPT, ptVal, LF.code, LF.ptVal_toPT φ, LF.ptVal_toPT ψ]; rfl
  | .or φ ψ => by simp only [LF.toPT, ptVal, LF.code, LF.ptVal_toPT φ, LF.ptVal_toPT ψ]; rfl
  | .imp φ ψ => by simp only [LF.toPT, ptVal, LF.code, LF.ptVal_toPT φ, LF.ptVal_toPT ψ]; rfl
  | .ex φ => by simp only [LF.toPT, ptVal, LF.code, LF.ptVal_toPT φ]; rfl
  | .all φ => by simp only [LF.toPT, ptVal, LF.code, LF.ptVal_toPT φ]; rfl

end PC
