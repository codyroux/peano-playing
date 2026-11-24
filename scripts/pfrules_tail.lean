
/-! ## The rule formula and its meaning

Free variables: the table `(s, t)` as `3, 2`, the index `i` as `1`, the fact
`x` as `0`. -/

def JustPf : HA.Formula := fOrs (pfRules (lv 0) (lv 1) (lv 2) (lv 3)) 4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sat_JustPf (e : Nat → Nat) : sat e JustPf ↔ RPf (Below (e 3) (e 2) (e 1)) (e 0) := by
  simp [JustPf, pfRules, fOrs, fAnds, RPf, Below, sp, bvC, pvC, zC, sC, aC, mC, eqC, botC, andC,
    orC, impC, exC, allC, cnsC, otF, ofF, ctF, pfF, ocF, ioF, eoF]

theorem RPf.mono : Mono RPf := by
  intro E E' x hE
  unfold RPf
  mono_tac hE

/-! ## Provability -/

/-- `Pr(x)`: `x` codes an HA theorem. -/
def PrD (x : T) : F := build (pfP (pn 0) (pv x)) fun f d => HA.Formula.der JustPf (f d)

/-- `Pr` with its argument as variable `0`. -/
def Pr : HA.Formula := PrD (lv 0) 1

theorem sat_Pr (e : Nat → Nat) : sat e Pr ↔ DerSem RPf (pfF 0 (e 0)) := by
  simp [Pr, PrD, sat_der _ _ sat_JustPf, pfF, sp]

/-! ## Completeness: every coded proof is in some table -/

abbrev DP := Der RPf

theorem DP.mk (Ls : List Nat) (h : ∀ a ∈ Ls, DP a) {x : Nat} (hx : RPf (· ∈ Ls) x) : DP x :=
  Der.step RPf.mono Ls h hx

theorem m0 {a : Nat} {l : List Nat} : a ∈ a :: l := List.mem_cons_self
theorem m1 {a b : Nat} {l : List Nat} : b ∈ a :: b :: l := List.mem_cons_of_mem _ m0
theorem m2 {a b c : Nat} {l : List Nat} : c ∈ a :: b :: c :: l := List.mem_cons_of_mem _ m1
theorem m3 {a b c d : Nat} {l : List Nat} : d ∈ a :: b :: c :: d :: l := List.mem_cons_of_mem _ m2
theorem m4 {a b c d f : Nat} {l : List Nat} : f ∈ a :: b :: c :: d :: f :: l :=
  List.mem_cons_of_mem _ m3
theorem m5 {a b c d f g : Nat} {l : List Nat} : g ∈ a :: b :: c :: d :: f :: g :: l :=
  List.mem_cons_of_mem _ m4

theorem LT.code_bv (k : Nat) : (LT.bv k).code = bvC k := rfl
theorem LT.code_pv (a : Nat) : (LT.pv a).code = pvC a := rfl

theorem ot_complete : ∀ (w : LT) (d : Nat) (u : LT), DP (otF d w.code u.code (w.op d u).code)
  | .bv k, d, u => by
    by_cases h : k = d
    · subst h; simp only [LT.op, ite_true]
      exact DP.mk [] (by simp) RPf.otBvEq
    · simp only [LT.op, h, ite_false]
      rcases Nat.lt_or_gt_of_ne h with h' | h'
      · exact DP.mk [] (by simp) (RPf.otBvLt h')
      · exact DP.mk [] (by simp) (RPf.otBvGt h')
  | .pv a, d, u => DP.mk [] (by simp) RPf.otPv
  | .zero, d, u => DP.mk [] (by simp) RPf.otZ
  | .succ w, d, u => by
    have := ot_complete w d u
    exact DP.mk [_] (by simp [this]) (RPf.otS m0)
  | .add w₁ w₂, d, u => by
    have h₁ := ot_complete w₁ d u; have h₂ := ot_complete w₂ d u
    exact DP.mk [_, _] (by simp [h₁, h₂]) (RPf.otA m0 m1)
  | .mul w₁ w₂, d, u => by
    have h₁ := ot_complete w₁ d u; have h₂ := ot_complete w₂ d u
    exact DP.mk [_, _] (by simp [h₁, h₂]) (RPf.otM m0 m1)

theorem of_complete : ∀ (φ : LF) (d : Nat) (u : LT), DP (ofF d φ.code u.code (φ.op d u).code)
  | .eq w₁ w₂, d, u => by
    have h₁ := ot_complete w₁ d u; have h₂ := ot_complete w₂ d u
    exact DP.mk [_, _] (by simp [h₁, h₂]) (RPf.ofEq m0 m1)
  | .bot, d, u => DP.mk [] (by simp) RPf.ofBot
  | .and φ ψ, d, u => by
    have h₁ := of_complete φ d u; have h₂ := of_complete ψ d u
    exact DP.mk [_, _] (by simp [h₁, h₂]) (RPf.ofAnd m0 m1)
  | .or φ ψ, d, u => by
    have h₁ := of_complete φ d u; have h₂ := of_complete ψ d u
    exact DP.mk [_, _] (by simp [h₁, h₂]) (RPf.ofOr m0 m1)
  | .imp φ ψ, d, u => by
    have h₁ := of_complete φ d u; have h₂ := of_complete ψ d u
    exact DP.mk [_, _] (by simp [h₁, h₂]) (RPf.ofImp m0 m1)
  | .ex φ, d, u => by
    have h := of_complete φ (d + 1) u
    exact DP.mk [_] (by simp [h]) (RPf.ofEx m0)
  | .all φ, d, u => by
    have h := of_complete φ (d + 1) u
    exact DP.mk [_] (by simp [h]) (RPf.ofAll m0)

theorem ct_complete : ∀ (w : LT), w.closed → DP (ctF w.code)
  | .bv _, h => h.elim
  | .pv a, _ => DP.mk [] (by simp) RPf.ctPv
  | .zero, _ => DP.mk [] (by simp) RPf.ctZ
  | .succ w, h => by
    have := ct_complete w h
    exact DP.mk [_] (by simp [this]) (RPf.ctS m0)
  | .add w₁ w₂, h => by
    have h₁ := ct_complete w₁ h.1; have h₂ := ct_complete w₂ h.2
    exact DP.mk [_, _] (by simp [h₁, h₂]) (RPf.ctA m0 m1)
  | .mul w₁ w₂, h => by
    have h₁ := ct_complete w₁ h.1; have h₂ := ct_complete w₂ h.2
    exact DP.mk [_, _] (by simp [h₁, h₂]) (RPf.ctM m0 m1)

theorem DP.one {a x : Nat} (ha : DP a) (h : RPf (· = a) x) : DP x :=
  DP.mk [a] (by simp [ha]) (RPf.mono _ _ _ (by simp) h)
theorem DP.two {a b x : Nat} (ha : DP a) (hb : DP b) (h : RPf (fun y => y = a ∨ y = b) x) : DP x :=
  DP.mk [a, b] (by simp [ha, hb]) (RPf.mono _ _ _ (by simp) h)
theorem DP.three {a b c x : Nat} (ha : DP a) (hb : DP b) (hc : DP c)
    (h : RPf (fun y => y = a ∨ y = b ∨ y = c) x) : DP x :=
  DP.mk [a, b, c] (by simp [ha, hb, hc]) (RPf.mono _ _ _ (by simp) h)
theorem DP.five {a b c d f x : Nat} (ha : DP a) (hb : DP b) (hc : DP c) (hd : DP d) (hf : DP f)
    (h : RPf (fun y => y = a ∨ y = b ∨ y = c ∨ y = d ∨ y = f) x) : DP x :=
  DP.mk [a, b, c, d, f] (by simp [ha, hb, hc, hd, hf]) (RPf.mono _ _ _ (by simp) h)
theorem DP.six {a b c d f g x : Nat} (ha : DP a) (hb : DP b) (hc : DP c) (hd : DP d) (hf : DP f)
    (hg : DP g) (h : RPf (fun y => y = a ∨ y = b ∨ y = c ∨ y = d ∨ y = f ∨ y = g) x) : DP x :=
  DP.mk [a, b, c, d, f, g] (by simp [ha, hb, hc, hd, hf, hg]) (RPf.mono _ _ _ (by simp) h)

theorem oc_complete (φ : LF) (w : LT) (hw : w.closed) : DP (ocF φ.code w.code (φ.op 0 w).code) :=
  DP.two (of_complete φ 0 w) (ct_complete w hw) (RPf.ocI (.inl rfl) (.inr rfl))

theorem pf_complete {Γ : List LF} {φ : LF} (h : LPf Γ φ) : DP (pfF (ctxCode Γ) φ.code) := by
  induction h with
  | hyp => exact DP.mk [] (by simp) RPf.hyp
  | weak _ ih => exact DP.one ih (RPf.weak rfl)
  | andI _ _ ih₁ ih₂ => exact DP.two ih₁ ih₂ (RPf.andI (.inl rfl) (.inr rfl))
  | andE₁ _ ih => exact DP.one ih (RPf.andE₁ rfl)
  | andE₂ _ ih => exact DP.one ih (RPf.andE₂ rfl)
  | orI₁ _ ih => exact DP.one ih (RPf.orI₁ rfl)
  | orI₂ _ ih => exact DP.one ih (RPf.orI₂ rfl)
  | orE _ _ _ ih₁ ih₂ ih₃ =>
    exact DP.three ih₁ ih₂ ih₃ (RPf.orE (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl)))
  | impI _ ih => exact DP.one ih (RPf.impI rfl)
  | impE _ _ ih₁ ih₂ => exact DP.two ih₁ ih₂ (RPf.impE (.inl rfl) (.inr rfl))
  | botE _ ih => exact DP.one ih (RPf.botE rfl)
  | @allI Γ φ a _ hΓ hφ ih =>
    exact DP.two (of_complete φ 0 (.pv a)) ih (RPf.allI (.inl rfl) (.inr rfl) hΓ hφ)
  | @allE Γ φ s _ hs ih =>
    exact DP.two ih (oc_complete φ s hs) (RPf.allE (.inl rfl) (.inr rfl))
  | @exI Γ φ s _ hs ih =>
    exact DP.two ih (oc_complete φ s hs) (RPf.exI (.inl rfl) (.inr rfl))
  | @exE Γ φ ψ a _ _ hΓ hφ hψ ih₁ ih₂ =>
    exact DP.three ih₁ (of_complete φ 0 (.pv a)) ih₂
      (RPf.exE (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl)) hΓ hφ hψ)
  | refl => exact DP.mk [] (by simp) RPf.refl
  | @eqSubst Γ φ t u _ _ ht hu ih₁ ih₂ =>
    have he := DP.two (oc_complete φ t ht) (oc_complete φ u hu) (RPf.eoI (.inl rfl) (.inr rfl))
    exact DP.three ih₁ he ih₂ (RPf.eqSubst (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl)))
  | zero_ne_succ _ ih => exact DP.one ih (RPf.zeroNeSucc rfl)
  | succ_inj _ ih => exact DP.one ih (RPf.succInj rfl)
  | add_zero => exact DP.mk [] (by simp) RPf.addZero
  | add_succ => exact DP.mk [] (by simp) RPf.addSucc
  | mul_zero => exact DP.mk [] (by simp) RPf.mulZero
  | mul_succ => exact DP.mk [] (by simp) RPf.mulSucc
  | @ind Γ φ a _ _ hΓ hφ ih₁ ih₂ =>
    have hi := DP.three (of_complete φ 0 .zero) (of_complete φ 0 (.pv a))
      (of_complete φ 0 (.succ (.pv a))) (RPf.ioI (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl)))
    exact DP.three hi ih₁ ih₂ (RPf.ind (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl)) hΓ hφ)

/-- **Completeness of `Pr`**: it holds of the code of every HA theorem. -/
theorem pr_complete {φ : HA.Formula} (h : HA.Proves [] φ) :
    DerSem RPf (pfF 0 (encF (fun _ => 0) 0 φ).code) :=
  Der.sem RPf.mono (pf_complete (LPf.of_proves h))

end PC
