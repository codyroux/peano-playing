import PeanoPlaying.HATable

/-!
# Automation for HA proofs about codes

* `ha_split`: decompose every `∃`, `∧`, `∨` and `⊥` hypothesis of a concrete
  context.
* `ha_cc`: congruence closure over the equations of the context, closed
  under injectivity and functionality of pairing (`Formula.pair`) and of
  successor; it proves equations, pairing facts, `der` and `fe` facts up to
  equality, and any goal when the context contains a clash (`0 = S t`, or an
  equation that is refuted by a hypothesis `¬ a = b`).
* `ha_wit`: choose a witness for an existential goal, by matching the
  pairing facts, equations and `der`/`fe` facts below it against the context.
* `ha_auto`: `ha_cc`, `ha_wit` and `∧`-introduction, repeatedly.
-/

namespace HA

open Tm Formula

/-! ## Lemmas used by the tactics -/

section Lemmas
variable {Γ : List Formula} {J : Formula}

theorem Proves.exL {φ ψ : Formula} (h : Proves (φ :: Γ.map Formula.lift) (Formula.lift ψ)) :
    Proves ((∃' φ) :: Γ) ψ := by
  refine Proves.exE (Proves.hyp List.mem_cons_self) (Proves.weaken h ?_)
  intro χ hχ
  simp only [List.map_cons, List.mem_cons] at hχ ⊢
  rcases hχ with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

theorem Proves.orL {φ ψ χ : Formula} (h₁ : Proves (φ :: Γ) χ) (h₂ : Proves (ψ :: Γ) χ) :
    Proves ((φ ⋎ ψ) :: Γ) χ := by
  have sub : ∀ θ : Formula, ∀ δ ∈ θ :: Γ, δ ∈ θ :: (φ ⋎ ψ) :: Γ := by
    intro θ δ hδ
    simp only [List.mem_cons] at hδ ⊢
    rcases hδ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  exact Proves.orE (Proves.hyp List.mem_cons_self) (Proves.weaken h₁ (sub φ)) (Proves.weaken h₂ (sub ψ))

theorem Proves.botL {χ : Formula} : Proves (⊥' :: Γ) χ := Proves.botE (Proves.hyp List.mem_cons_self)

theorem Proves.pull (Γ₁ Γ₂ : List Formula) (φ χ : Formula) (h : Proves (φ :: (Γ₁ ++ Γ₂)) χ) :
    Proves (Γ₁ ++ φ :: Γ₂) χ := by
  refine Proves.weaken h ?_
  intro δ hδ
  simp only [List.mem_cons, List.mem_append] at hδ ⊢
  rcases hδ with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

theorem Proves.pair_congr {a b z a' b' z' : Tm} (h : Proves Γ (Formula.pair a b z))
    (ea : Proves Γ (a ≐ a')) (eb : Proves Γ (b ≐ b')) (ez : Proves Γ (z ≐ z')) :
    Proves Γ (Formula.pair a' b' z') := by
  unfold Formula.pair at h ⊢
  ha_ring

theorem Proves.pair_inj₁ {a b z c d z' : Tm} (h : Proves Γ (Formula.pair a b z))
    (h' : Proves Γ (Formula.pair c d z')) (e : Proves Γ (z ≐ z')) : Proves Γ (a ≐ c) :=
  (Proves.pair_inj h (Proves.pair_congr h' .refl .refl (Proves.symm e))).1

theorem Proves.pair_inj₂ {a b z c d z' : Tm} (h : Proves Γ (Formula.pair a b z))
    (h' : Proves Γ (Formula.pair c d z')) (e : Proves Γ (z ≐ z')) : Proves Γ (b ≐ d) :=
  (Proves.pair_inj h (Proves.pair_congr h' .refl .refl (Proves.symm e))).2

theorem Proves.pair_zero_zero : Proves Γ (Formula.pair zero zero zero) := by
  unfold Formula.pair; ha_ring

theorem Proves.pair_zero₁ {a b z : Tm} (h : Proves Γ (Formula.pair a b z)) (e : Proves Γ (z ≐ zero)) :
    Proves Γ (a ≐ zero) :=
  (Proves.pair_inj h (Proves.pair_congr Proves.pair_zero_zero .refl .refl (Proves.symm e))).1

theorem Proves.pair_zero₂ {a b z : Tm} (h : Proves Γ (Formula.pair a b z)) (e : Proves Γ (z ≐ zero)) :
    Proves Γ (b ≐ zero) :=
  (Proves.pair_inj h (Proves.pair_congr Proves.pair_zero_zero .refl .refl (Proves.symm e))).2

theorem Proves.pair_fun' {a b z c d z' : Tm} (h : Proves Γ (Formula.pair a b z))
    (h' : Proves Γ (Formula.pair c d z')) (ea : Proves Γ (a ≐ c)) (eb : Proves Γ (b ≐ d)) :
    Proves Γ (z ≐ z') :=
  Proves.pair_fun h (Proves.pair_congr h' (Proves.symm ea) (Proves.symm eb) .refl)

theorem Proves.der_congr {J : Formula} {y y' : Tm} (h : Proves Γ (Formula.der J y))
    (e : Proves Γ (y ≐ y')) : Proves Γ (Formula.der J y') := by
  have := Proves.eqSubst (φ := Formula.der J (var 0)) e (by ha_simp; exact h)
  ha_simp at this
  exact this

theorem Proves.fe_congr {s t i y s' t' i' y' : Tm} (h : Proves Γ (Formula.fe s t i y))
    (es : Proves Γ (s ≐ s')) (et : Proves Γ (t ≐ t')) (ei : Proves Γ (i ≐ i'))
    (ey : Proves Γ (y ≐ y')) : Proves Γ (Formula.fe s' t' i' y') := by
  unfold Formula.fe at h
  refine Proves.cut es (Proves.cut et.wk (Proves.cut ei.wk.wk (Proves.cut ey.wk.wk.wk
    (Proves.exE h.wk.wk.wk.wk ?_))))
  ha_simp
  apply Proves.andL
  exact Proves.fe_intro (var 0) (Proves.lt_congr (#h 0) .refl (#h 3))
    (Proves.beta_congr (#h 1) (#h 5) (#h 4) .refl (#h 2))

theorem Proves.impL {A B χ : Formula} (h₁ : Proves Γ A) (k : Proves (B :: Γ) χ) :
    Proves ((A ⊃ B) :: Γ) χ := by
  refine Proves.cut (Proves.impE (Proves.hyp List.mem_cons_self) h₁.wk) (Proves.weaken k ?_)
  intro δ hδ
  simp only [List.mem_cons] at hδ ⊢
  rcases hδ with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

theorem Proves.drop2 {C L χ : Formula} (h : Proves (C :: Γ) χ) : Proves (C :: L :: Γ) χ := by
  refine Proves.weaken h ?_
  intro δ hδ
  simp only [List.mem_cons] at hδ ⊢
  rcases hδ with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

theorem Proves.drop3 {C P L χ : Formula} (h : Proves (C :: P :: Γ) χ) : Proves (C :: P :: L :: Γ) χ := by
  refine Proves.weaken h ?_
  intro δ hδ
  simp only [List.mem_cons] at hδ ⊢
  rcases hδ with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

theorem Proves.neg_absurd {a b : Tm} {φ : Formula} (h : Proves Γ ((a ≐ b) ⊃ ⊥'))
    (e : Proves Γ (a ≐ b)) : Proves Γ φ := Proves.botE (Proves.impE h e)

/-- A rule with three premises. -/
theorem Proves.der_app3 (hJ : monoCheck 0 J = true) {y₁ y₂ y₃ f : Tm}
    (h₁ : Proves Γ (Formula.der J y₁)) (h₂ : Proves Γ (Formula.der J y₂))
    (h₃ : Proves Γ (Formula.der J y₃))
    (hr : Proves Γ (∀' (∀' (∀' (Formula.fe (var 2) (var 1) (var 0) y₁.lift.lift.lift ⊃
      Formula.fe (var 2) (var 1) (var 0) y₂.lift.lift.lift ⊃
      Formula.fe (var 2) (var 1) (var 0) y₃.lift.lift.lift ⊃
      Formula.rule J (var 2) (var 1) (var 0) f.lift.lift.lift))))) :
    Proves Γ (Formula.der J f) := by
  refine Proves.cut hr (Proves.cut h₃.wk (Proves.cut h₂.wk.wk (Proves.exE h₁.wk.wk.wk ?_))); ha_simp
  refine Proves.exE (#h 0) ?_; ha_simp
  refine Proves.exE (#h 0) ?_; ha_simp
  apply Proves.andL
  refine Proves.exE (#h 4) ?_; ha_simp
  refine Proves.exE (#h 0) ?_; ha_simp
  refine Proves.exE (#h 0) ?_; ha_simp
  apply Proves.andL
  refine Proves.exE (Proves.join hJ (#h 5) (#h 1)) ?_; ha_simp
  refine Proves.exE (#h 0) ?_; ha_simp
  apply Proves.andL; apply Proves.andL₂
  refine Proves.exE (#h 13) ?_; ha_simp
  refine Proves.exE (#h 0) ?_; ha_simp
  refine Proves.exE (#h 0) ?_; ha_simp
  apply Proves.andL
  refine Proves.exE (Proves.join hJ (#h 4) (#h 1)) ?_; ha_simp
  refine Proves.exE (#h 0) ?_; ha_simp
  apply Proves.andL; apply Proves.andL₂
  refine Proves.der_snoc hJ (s := var 1) (t := var 0) (n := add (add (var 10) (var 7)) (var 2)) (#h 0) ?_
  apply Proves.allI; apply Proves.allI; apply Proves.allI; apply Proves.impI; ha_simp
  refine Proves.cut (Proves.inst3 (#h 23) (var 2) (var 1) (var 0)) ?_; ha_simp
  refine Proves.impE (Proves.impE (Proves.impE (#h 0) ?_) ?_) ?_
  · exact Proves.emb_ap (#h 1) (Proves.emb_ap (#h 3) (Proves.emb_ap (#h 11) (#h 18)))
  · exact Proves.emb_ap (#h 1) (Proves.emb_ap (#h 3) (Proves.emb_ap (#h 12) (#h 14)))
  · exact Proves.emb_ap (#h 1) (Proves.emb_ap (#h 4) (#h 6))
end Lemmas

/-! ## The tactics -/

namespace CC
open Lean Meta Elab Tactic

/-- A key for a term, insensitive to the representation of numerals. -/
partial def tmKey (e : Expr) : MetaM String := do
  let e ← instantiateMVars e
  match e.getAppFnArgs with
  | (``Tm.var, #[n]) =>
    match ← (evalNat n).run with
    | some k => return s!"v{k}"
    | none => return s!"?{← ppExpr e}"
  | (``Tm.zero, #[]) => return "z"
  | (``Tm.succ, #[a]) => return s!"s({← tmKey a})"
  | (``Tm.add, #[a, b]) => return s!"a({← tmKey a},{← tmKey b})"
  | (``Tm.mul, #[a, b]) => return s!"m({← tmKey a},{← tmKey b})"
  | _ => return s!"?{← ppExpr e}"

structure St where
  Γ : Expr
  keys : Std.HashMap String Nat := {}
  terms : Array Expr := #[]
  succOf : Array (Option Nat) := #[]
  /-- `(i, j, p)` with `p : Proves Γ (terms[i] ≐ terms[j])`. -/
  edges : Array (Nat × Nat × Expr) := #[]
  /-- `(a, b, z, p)` with `p : Proves Γ (pair a b z)`. -/
  pairs : Array (Nat × Nat × Nat × Expr) := #[]
  /-- `(a, b, p)` with `p : Proves Γ ((a ≐ b) ⊃ ⊥)`. -/
  negs : Array (Nat × Nat × Expr) := #[]
  /-- `(J, y, p)` with `p : Proves Γ (der J y)`. -/
  ders : Array (Expr × Nat × Expr) := #[]
  /-- `(s, t, i, y, p)` with `p : Proves Γ (fe s t i y)`. -/
  fes : Array (Nat × Nat × Nat × Nat × Expr) := #[]
  /-- `(a, b, p)` with `p : Proves Γ (lt a b)`. -/
  lts : Array (Nat × Nat × Expr) := #[]
  rep : Array Nat := #[]

abbrev M := StateT St MetaM

partial def reg (e : Expr) : M Nat := do
  let e ← instantiateMVars e
  let k ← tmKey e
  if let some i := (← get).keys[k]? then return i
  let sub ← match e.getAppFnArgs with
    | (``Tm.succ, #[a]) => some <$> reg a
    | _ => pure none
  modify fun s => { s with
    keys := (s.keys.insert k s.terms.size)
    terms := (s.terms.push e)
    succOf := (s.succOf.push sub) }
  return (← get).terms.size - 1

/-- Recompute the union-find representatives. -/
def recompute : M Unit := do
  let s ← get
  let n := s.terms.size
  let mut p : Array Nat := Array.range n
  let find := fun (p : Array Nat) (x : Nat) => Id.run do
    let mut x := x
    for _ in [0:n] do
      if p[x]! == x then break
      x := p[x]!
    return x
  for (i, j, _) in s.edges do
    let a := find p i
    let b := find p j
    if a != b then p := p.set! a b
  let mut r : Array Nat := #[]
  for i in [0:n] do
    r := r.push (find p i)
  modify fun s => { s with rep := r }

def same (i j : Nat) : M Bool := do
  let r := (← get).rep
  return r[i]! == r[j]!

/-- A proof of `terms[i] ≐ terms[j]`, by a path of edges. -/
def path (i j : Nat) : M Expr := do
  let s ← get
  if i == j then
    return ← mkAppOptM ``Proves.refl #[s.Γ, s.terms[i]!]
  let n := s.terms.size
  -- adjacency
  let mut adj : Array (Array (Nat × Nat × Bool)) := Array.replicate n #[]
  for k in [0:s.edges.size] do
    let (a, b, _) := s.edges[k]!
    adj := adj.modify a (·.push (b, k, true))
    adj := adj.modify b (·.push (a, k, false))
  let mut prev : Array (Option (Nat × Nat × Bool)) := Array.replicate n none
  let mut seen : Array Bool := (Array.replicate n false).set! i true
  let mut queue : Array Nat := #[i]
  let mut qi := 0
  while qi < queue.size do
    let x := queue[qi]!
    qi := qi + 1
    for (y, k, fwd) in adj[x]! do
      unless seen[y]! do
        seen := seen.set! y true
        prev := prev.set! y (some (x, k, fwd))
        queue := queue.push y
  unless seen[j]! do throwError "ha_cc: no path"
  -- reconstruct from `j` back to `i`
  let mut steps : List Expr := []
  let mut cur := j
  while cur != i do
    let some (x, k, fwd) := prev[cur]! | throwError "ha_cc: broken path"
    let (_, _, p) := s.edges[k]!
    let p ← if fwd then pure p else mkAppM ``Proves.symm #[p]
    steps := p :: steps
    cur := x
  match steps with
  | [] => mkAppOptM ``Proves.refl #[s.Γ, s.terms[i]!]
  | p :: ps => ps.foldlM (fun acc q => mkAppM ``Proves.trans #[acc, q]) p

def isBot (e : Expr) : Bool := e.isConstOf ``Formula.bot

/-- Recognize `add z z ≐ add (mul (add a b) (succ (add a b))) (add b b)`. -/
def rawPair? (l r : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let some (z₁, z₂) := l.app2? ``Tm.add | return none
  let some (m, bb) := r.app2? ``Tm.add | return none
  let some (ab, sab) := m.app2? ``Tm.mul | return none
  let some (a, b) := ab.app2? ``Tm.add | return none
  let some _ := sab.app1? ``Tm.succ | return none
  let some (b₁, _) := bb.app2? ``Tm.add | return none
  if (← tmKey z₁) == (← tmKey z₂) && (← tmKey b) == (← tmKey b₁) then
    return some (a, b, z₁)
  return none

/-- Read the facts of the context. -/
def init (Γ : Expr) : M Unit := do
  discard <| reg (mkConst ``Tm.zero)
  for (x, mem) in ← memProofs Γ do
    let x ← instantiateMVars x
    let pf ← mkAppM ``Proves.hyp_mem #[mem]
    match x.getAppFnArgs with
    | (``Formula.pair, #[a, b, z]) =>
      let a' ← reg a; let b' ← reg b; let z' ← reg z
      modify fun s => { s with pairs := s.pairs.push (a', b', z', pf) }
    | (``Formula.eq, #[l, r]) =>
      if let some (a, b, z) ← rawPair? l r then
        let a' ← reg a; let b' ← reg b; let z' ← reg z
        let ty := mkApp2 (mkConst ``Proves) Γ (mkApp3 (mkConst ``Formula.pair) a b z)
        let pf ← mkExpectedTypeHint pf ty
        modify fun s => { s with pairs := s.pairs.push (a', b', z', pf) }
      else
        let l' ← reg l; let r' ← reg r
        modify fun s => { s with edges := s.edges.push (l', r', pf) }
    | (``Formula.imp, #[p, q]) =>
      if isBot q then
        if let some (a, b) := p.app2? ``Formula.eq then
          let a' ← reg a; let b' ← reg b
          modify fun s => { s with negs := s.negs.push (a', b', pf) }
    | (``Formula.neg, #[p]) =>
      if let some (a, b) := p.app2? ``Formula.eq then
        let a' ← reg a; let b' ← reg b
        let ty := mkApp2 (mkConst ``Proves) Γ (mkApp2 (mkConst ``Formula.imp) p (mkConst ``Formula.bot))
        let pf ← mkExpectedTypeHint pf ty
        modify fun s => { s with negs := s.negs.push (a', b', pf) }
    | (``Formula.der, #[J, y]) =>
      let y' ← reg y
      modify fun s => { s with ders := s.ders.push (J, y', pf) }
    | (``Formula.fe, #[a, b, c, y]) =>
      let a' ← reg a; let b' ← reg b; let c' ← reg c; let y' ← reg y
      modify fun s => { s with fes := s.fes.push (a', b', c', y', pf) }
    | (``Formula.lt, #[a, b]) =>
      let a' ← reg a; let b' ← reg b
      modify fun s => { s with lts := s.lts.push (a', b', pf) }
    | _ => pure ()

/-- Close the equations under injectivity and functionality of pairing and
successor. -/
def saturate : M Unit := do
  for _ in [0:100] do
    recompute
    let s ← get
    let mut new : Array (Nat × Nat × Expr) := #[]
    for i in [0:s.pairs.size] do
      for j in [i+1:s.pairs.size] do
        let (a, b, z, p) := s.pairs[i]!
        let (c, d, z', q) := s.pairs[j]!
        if ← same z z' then
          if !(← same a c) then
            new := new.push (a, c, ← mkAppM ``Proves.pair_inj₁ #[p, q, ← path z z'])
          if !(← same b d) then
            new := new.push (b, d, ← mkAppM ``Proves.pair_inj₂ #[p, q, ← path z z'])
        else if (← same a c) && (← same b d) then
          new := new.push (z, z', ← mkAppM ``Proves.pair_fun' #[p, q, ← path a c, ← path b d])
    if let some z0 := s.keys["z"]? then
      for (a, b, z, p) in s.pairs do
        if ← same z z0 then
          if !(← same a z0) then
            new := new.push (a, z0, ← mkAppM ``Proves.pair_zero₁ #[p, ← path z z0])
          if !(← same b z0) then
            new := new.push (b, z0, ← mkAppM ``Proves.pair_zero₂ #[p, ← path z z0])
    for i in [0:s.terms.size] do
      for j in [i+1:s.terms.size] do
        if let (some x, some y) := (s.succOf[i]!, s.succOf[j]!) then
          if (← same i j) && !(← same x y) then
            new := new.push (x, y, ← mkAppM ``Proves.succ_inj #[← path i j])
          else if (← same x y) && !(← same i j) then
            new := new.push (i, j, ← mkAppM ``Proves.cong_succ #[← path x y])
    if new.isEmpty then return
    -- keep one edge per pair of classes
    let mut kept : Array (Nat × Nat × Expr) := #[]
    let mut seenK : Std.HashSet (Nat × Nat) := {}
    for (a, b, p) in new do
      let ra := s.rep[a]!
      let rb := s.rep[b]!
      let key := if ra < rb then (ra, rb) else (rb, ra)
      unless seenK.contains key do
        seenK := seenK.insert key
        kept := kept.push (a, b, p)
    modify fun s => { s with edges := s.edges ++ kept }
  recompute

/-- A proof of `⊥` from a clash. -/
def clash? : M (Option Expr) := do
  let s ← get
  if let some z := s.keys["z"]? then
    for i in [0:s.terms.size] do
      if (s.succOf[i]!).isSome && (← same z i) then
        return some (← mkAppM ``Proves.zero_ne_succ #[← path z i])
  for (a, b, p) in s.negs do
    if ← same a b then
      return some (← mkAppM ``Proves.impE #[p, ← path a b])
  return none

def goalParts (g : MVarId) : MetaM (Expr × Expr) := do
  let tgt ← instantiateMVars (← g.getType)
  let some (Γ, φ) := tgt.app2? ``Proves | throwError "not a `Proves` goal"
  return (Γ, φ)

def closeWith (g : MVarId) (e : Expr) : MetaM Unit := do
  let ty ← inferType e
  unless ← isDefEq ty (← g.getType) do throwError "ha_cc: proof does not match the goal"
  g.assign e

def prepare (Γ φ : Expr) : M Unit := do
  init Γ
  match φ.getAppFnArgs with
  | (``Formula.eq, #[a, b]) => discard <| reg a; discard <| reg b
  | (``Formula.pair, #[a, b, z]) => discard <| reg a; discard <| reg b; discard <| reg z
  | (``Formula.der, #[_, y]) => discard <| reg y
  | (``Formula.fe, #[a, b, c, y]) =>
    discard <| reg a; discard <| reg b; discard <| reg c; discard <| reg y
  | (``Formula.lt, #[a, b]) => discard <| reg a; discard <| reg b
  | _ => pure ()
  saturate

def ccCore (g : MVarId) : MetaM Unit := g.withContext do
  let (Γ, φ) ← goalParts g
  for (x, mem) in ← memProofs Γ do
    if (← instantiateMVars x) == φ then
      closeWith g (← mkAppM ``Proves.hyp_mem #[mem])
      return
  let go : M Unit := do
    prepare Γ φ
    if let some pf ← clash? then
      closeWith g (← mkAppOptM ``Proves.botE #[Γ, φ, pf])
      return
    match φ.getAppFnArgs with
    | (``Formula.eq, #[a, b]) =>
      let a ← reg a; let b ← reg b
      unless ← same a b do throwError "ha_cc: not equal"
      closeWith g (← path a b)
    | (``Formula.pair, #[a, b, z]) =>
      let a ← reg a; let b ← reg b; let z ← reg z
      for (a', b', z', p) in (← get).pairs do
        if (← same a a') && (← same b b') && (← same z z') then
          closeWith g (← mkAppM ``Proves.pair_congr #[p, ← path a' a, ← path b' b, ← path z' z])
          return
      throwError "ha_cc: no matching pair"
    | (``Formula.der, #[J, y]) =>
      let y ← reg y
      for (J', y', p) in (← get).ders do
        if (← same y y') && (← isDefEq J J') then
          closeWith g (← mkAppM ``Proves.der_congr #[p, ← path y' y])
          return
      throwError "ha_cc: no matching derivation"
    | (``Formula.fe, #[a, b, c, y]) =>
      let a ← reg a; let b ← reg b; let c ← reg c; let y ← reg y
      for (a', b', c', y', p) in (← get).fes do
        if (← same a a') && (← same b b') && (← same c c') && (← same y y') then
          closeWith g (← mkAppM ``Proves.fe_congr
            #[p, ← path a' a, ← path b' b, ← path c' c, ← path y' y])
          return
      throwError "ha_cc: no matching premise"
    | (``Formula.lt, #[a, b]) =>
      let a ← reg a; let b ← reg b
      for (a', b', p) in (← get).lts do
        if (← same a a') && (← same b b') then
          closeWith g (← mkAppM ``Proves.lt_congr #[p, ← path a' a, ← path b' b])
          return
      throwError "ha_cc: no matching order fact"
    | _ => throwError "ha_cc: no clash, and the goal is not an atom"
  discard <| go.run { Γ := Γ }

elab "ha_cc" : tactic => do
  let g ← getMainGoal
  ccCore g
  replaceMainGoal []

/-! ### Moving a compound hypothesis to the front -/

def isCompound (e : Expr) : Bool :=
  e.isAppOf ``Formula.ex || e.isAppOf ``Formula.and || e.isAppOf ``Formula.or ||
    e.isConstOf ``Formula.bot

def fmlTy : Expr := mkConst ``Formula

def mkCons (x tail : Expr) : Expr := mkApp3 (mkConst ``List.cons [Level.zero]) fmlTy x tail
def mkNil : Expr := mkApp (mkConst ``List.nil [Level.zero]) fmlTy

elab "ha_front" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let (Γ, φ) ← goalParts g
  let mut elems : Array Expr := #[]
  let mut rest := Γ
  repeat
    let r ← whnfR rest
    match r.getAppFnArgs with
    | (``List.cons, #[_, x, tl]) =>
      elems := elems.push (← instantiateMVars x)
      rest := tl
    | _ => break
  let some k := elems.findIdx? isCompound | throwError "ha_front: no compound hypothesis"
  if k == 0 then return
  let Γ₁ := (elems.extract 0 k).foldr mkCons mkNil
  let Γ₂ := (elems.extract (k+1) elems.size).foldr mkCons rest
  let all := (elems.extract 0 k).foldr mkCons Γ₂
  let x := elems[k]!
  let newTy := mkApp2 (mkConst ``Proves) (mkCons x all) φ
  let m ← mkFreshExprSyntheticOpaqueMVar newTy
  closeWith g (mkAppN (mkConst ``Proves.pull) #[Γ₁, Γ₂, x, φ, m])
  replaceMainGoal [m.mvarId!]

/-! ### Witnesses -/

inductive PTm where
  | pv : Nat → PTm
  | known : Expr → PTm
  | succ : PTm → PTm
  | other : PTm

inductive Conj where
  | pair : PTm → PTm → PTm → Conj
  | eq : PTm → PTm → Conj
  | der : Expr → PTm → Conj
  | fe : PTm → PTm → PTm → PTm → Conj
  | lt : PTm → PTm → Conj

/-- Shift the variables of `e` down by `d`, if none is below `d`. -/
partial def shiftDown (e : Expr) (d : Nat) : MetaM (Option Expr) := do
  if d == 0 then return some e
  let e ← instantiateMVars e
  match e.getAppFnArgs with
  | (``Tm.var, #[n]) =>
    let some k ← (evalNat n).run | return none
    if k < d then return none
    return some (mkApp (mkConst ``Tm.var) (mkNatLit (k - d)))
  | (``Tm.zero, #[]) => return some e
  | (``Tm.succ, #[a]) => return (← shiftDown a d).map (mkApp (mkConst ``Tm.succ))
  | (``Tm.add, #[a, b]) =>
    let some a ← shiftDown a d | return none
    let some b ← shiftDown b d | return none
    return some (mkApp2 (mkConst ``Tm.add) a b)
  | (``Tm.mul, #[a, b]) =>
    let some a ← shiftDown a d | return none
    let some b ← shiftDown b d | return none
    return some (mkApp2 (mkConst ``Tm.mul) a b)
  | (``Tm.lift, #[a]) => shiftDown a (d - 1)
  | _ => return none

/-- Convert a term below binders `stack` (outermost first) to a pattern. -/
partial def toPat (e : Expr) (stack : Array Nat) : MetaM PTm := do
  let d := stack.size
  let e ← instantiateMVars e
  match e.getAppFnArgs with
  | (``Tm.var, #[n]) =>
    let some k ← (evalNat n).run | return .other
    if k < d then return .pv stack[d - 1 - k]!
    return .known (mkApp (mkConst ``Tm.var) (mkNatLit (k - d)))
  | (``Tm.succ, #[a]) =>
    match ← toPat a stack with
    | .known a' => return .known (mkApp (mkConst ``Tm.succ) a')
    | .other => return .other
    | p => return .succ p
  | _ =>
    match ← shiftDown e d with
    | some e' => return .known e'
    | none => return .other

structure WSt where
  next : Nat := 0
  conjs : Array Conj := #[]

partial def collect (φ : Expr) (stack : Array Nat) : StateT WSt MetaM Unit := do
  let φ ← instantiateMVars φ
  match φ.getAppFnArgs with
  | (``Formula.ex, #[ψ]) =>
    let n := (← get).next
    modify fun s => { s with next := n + 1 }
    collect ψ (stack.push n)
  | (``Formula.and, #[a, b]) => collect a stack; collect b stack
  | (``Formula.pair, #[a, b, z]) =>
    let c := Conj.pair (← toPat a stack) (← toPat b stack) (← toPat z stack)
    modify fun s => { s with conjs := s.conjs.push c }
  | (``Formula.eq, #[a, b]) =>
    let c := Conj.eq (← toPat a stack) (← toPat b stack)
    modify fun s => { s with conjs := s.conjs.push c }
  | (``Formula.der, #[J, y]) =>
    let c := Conj.der J (← toPat y stack)
    modify fun s => { s with conjs := s.conjs.push c }
  | (``Formula.fe, #[a, b, c, y]) =>
    let c := Conj.fe (← toPat a stack) (← toPat b stack) (← toPat c stack) (← toPat y stack)
    modify fun s => { s with conjs := s.conjs.push c }
  | (``Formula.lt, #[a, b]) =>
    let c := Conj.lt (← toPat a stack) (← toPat b stack)
    modify fun s => { s with conjs := s.conjs.push c }
  | _ => pure ()

abbrev Asg := Std.HashMap Nat Nat

/-- Register the known parts of a pattern. -/
partial def regPat : PTm → M Unit
  | .known e => discard <| reg e
  | .succ p => regPat p
  | _ => pure ()

def regConj : Conj → M Unit
  | .pair a b z => do regPat a; regPat b; regPat z
  | .eq a b => do regPat a; regPat b
  | .der _ y => regPat y
  | .fe a b c y => do regPat a; regPat b; regPat c; regPat y
  | .lt a b => do regPat a; regPat b

/-- The atom a pattern denotes under `asg`, if it is determined. -/
partial def resolve (p : PTm) (asg : Asg) : M (Option Nat) := do
  match p with
  | .pv i => return asg[i]?
  | .known e => return some (← reg e)
  | .succ q =>
    let some x ← resolve q asg | return none
    let s ← get
    for k in [0:s.terms.size] do
      if let some y := s.succOf[k]! then
        if ← same y x then return some k
    return none
  | .other => return none

/-- All extensions of `asg` matching the pattern with the atom `c`. -/
partial def matchT (p : PTm) (c : Nat) (asg : Asg) : M (Array Asg) := do
  match p with
  | .pv i =>
    match asg[i]? with
    | some j => return if ← same j c then #[asg] else #[]
    | none => return #[asg.insert i c]
  | .known e => return if ← same (← reg e) c then #[asg] else #[]
  | .succ q =>
    let s ← get
    let mut out := #[]
    for k in [0:s.terms.size] do
      if let some x := s.succOf[k]! then
        if ← same k c then
          out := out ++ (← matchT q x asg)
    return out
  | .other => return #[]

def matchAll (ps : List (PTm × Nat)) (asg : Asg) : M (Array Asg) :=
  ps.foldlM (fun acc (p, c) => acc.flatMapM (matchT p c)) #[asg]

def options (c : Conj) (asg : Asg) : M (Array Asg) := do
  let s ← get
  match c with
  | .pair a b z =>
    let mut out := #[]
    for (a', b', z', _) in s.pairs do
      out := out ++ (← matchAll [(a, a'), (b, b'), (z, z')] asg)
    return out
  | .eq a b =>
    match ← resolve a asg, ← resolve b asg with
    | some x, some y => return if ← same x y then #[asg] else #[]
    | some x, none => matchT b x asg
    | none, some y => matchT a y asg
    | none, none => return #[asg]
  | .der J y =>
    let mut out := #[]
    for (J', y', _) in s.ders do
      if ← isDefEq J J' then
        out := out ++ (← matchT y y' asg)
    return out
  | .fe a b c' y =>
    let mut out := #[]
    for (a', b', c'', y', _) in s.fes do
      out := out ++ (← matchAll [(a, a'), (b, b'), (c', c''), (y, y')] asg)
    return out
  | .lt a b =>
    let mut out := #[]
    for (a', b', _) in s.lts do
      out := out ++ (← matchAll [(a, a'), (b, b')] asg)
    return out

/-- Search assignments of the binders `want`; with `full`, all conjuncts
must be matched. At most `lim` results. -/
partial def search (cs : List Conj) (asg : Asg) (want : List Nat) (full : Bool) (lim : Nat) :
    M (Array Asg) := do
  let done := want.all asg.contains
  if !full && done then return #[asg]
  match cs with
  | [] => return if done then #[asg] else #[]
  | c :: rest =>
    let mut out := #[]
    for a in ← options c asg do
      if out.size ≥ lim then break
      out := out ++ (← search rest a want full (lim - out.size))
    return out

def searchBoth (cs : List Conj) (want : List Nat) (lim : Nat) : M (Array Asg) := do
  let r ← search cs {} want true lim
  if r.isEmpty then search cs {} want false lim else return r

elab "ha_wit" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let (Γ, φ) ← goalParts g
  let some body := φ.app1? ``Formula.ex | throwError "ha_wit: not an existential"
  let ((), ws) ← (collect φ #[]).run {}
  let go : M Expr := do
    init Γ
    for c in ws.conjs do regConj c
    saturate
    let some asg := (← searchBoth ws.conjs.toList [0] 1)[0]? | throwError "ha_wit: no witness"
    let some i := asg[0]? | throwError "ha_wit: no witness"
    return (← get).terms[i]!
  let (w, _) ← go.run { Γ := Γ }
  let newTy := mkApp2 (mkConst ``Proves) Γ (mkApp2 (mkConst ``Formula.inst) body w)
  let m ← mkFreshExprSyntheticOpaqueMVar newTy
  closeWith g (← mkAppOptM ``Proves.exI #[Γ, body, w, m])
  replaceMainGoal [m.mvarId!]


/-- Decompose the `∃`, `∧`, `∨`, `⊥` hypotheses of a concrete context. -/
macro "ha_split" : tactic => `(tactic| repeat' (ha_front; first
  | exact Proves.botL
  | apply Proves.andL
  | apply Proves.orL
  | (apply Proves.exL; try ha_simp)))

/-- Prove a goal built from `∃`, `∧` and atoms from the context. -/
macro "ha_auto" : tactic => `(tactic| repeat' (first
  | ha_cc
  | (ha_wit; ha_simp)
  | apply Proves.andI))


/-! ### Forward chaining -/

/-- Split `∀x̄. A₁ ⊃ ⋯ ⊃ Aₖ ⊃ C` into the number of binders and the premises. -/
partial def peel (φ : Expr) : MetaM (Nat × Array Expr) := do
  let φ ← instantiateMVars φ
  match φ.getAppFnArgs with
  | (``Formula.all, #[ψ]) => let (n, ps) ← peel ψ; return (n + 1, ps)
  | _ =>
    let mut ps := #[]
    let mut cur := φ
    repeat
      match cur.getAppFnArgs with
      | (``Formula.imp, #[a, b]) => ps := ps.push a; cur := b
      | _ => break
    return (0, ps)

def mkAnds (ps : Array Expr) : Expr :=
  if ps.isEmpty then mkApp2 (mkConst ``Formula.eq) (mkConst ``Tm.zero) (mkConst ``Tm.zero)
  else (ps.extract 0 (ps.size - 1)).foldr (mkApp2 (mkConst ``Formula.and)) ps[ps.size - 1]!

/-- Instantiate the leading `∀`s of the proof `e`. -/
def instAll (Γ e : Expr) (ws : List Expr) : MetaM Expr := do
  let mut e := e
  for w in ws do
    let ty ← whnf (← inferType e)
    let some (_, φ) := ty.app2? ``Proves | throwError "instAll"
    let φ ← whnf φ
    let some body := φ.app1? ``Formula.all | throwError "instAll: not a ∀"
    e ← mkAppOptM ``Proves.allE #[Γ, body, w, e]
  return e

/-- Candidates: proofs of hypotheses `∀x̄. A ⊃ ⋯`, with the witnesses. -/
def fwdCandidates (Γ : Expr) (headOnly : Bool := false) : MetaM (Array (Expr × List Expr)) := do
  let mut out := #[]
  let hyps ← memProofs Γ
  let hyps := if headOnly then hyps.extract 0 1 else hyps
  for (x, mem) in hyps do
    let x ← instantiateMVars x
    let (n, ps) ← peel x
    if ps.isEmpty then continue
    -- negated equations are handled by `ha_cc`
    if n == 0 && ps.size == 1 && (ps[0]!.isAppOf ``Formula.eq) then continue
    let pf ← mkAppM ``Proves.hyp_mem #[mem]
    if n == 0 then
      out := out.push (pf, [])
      continue
    let ex := (List.range n).foldl (fun acc _ => mkApp (mkConst ``Formula.ex) acc) (mkAnds ps)
    let ((), ws) ← (collect ex #[]).run {}
    let go : M (Array (List Expr)) := do
      init Γ
      for c in ws.conjs do regConj c
      saturate
      let asgs ← searchBoth ws.conjs.toList (List.range n) 8
      let s ← get
      return asgs.map fun a => (List.range n).map fun i => s.terms[a[i]!]!
    let (wss, _) ← go.run { Γ := Γ }
    for w in wss do out := out.push (pf, w)
  return out

def listElems (Γ : Expr) : MetaM (Array Expr) := do
  let mut elems : Array Expr := #[]
  let mut rest := Γ
  repeat
    let r ← whnfR rest
    match r.getAppFnArgs with
    | (``List.cons, #[_, x, tl]) =>
      elems := elems.push (← instantiateMVars x)
      rest := tl
    | _ => break
  return elems

partial def peelImps (φ : Expr) : Array Expr × Expr :=
  match φ.app2? ``Formula.imp with
  | some (a, b) => let (ps, c) := peelImps b; (#[a] ++ ps, c)
  | none => (#[], φ)

/-- Try to use one hypothesis `∀x̄. A₁ ⊃ ⋯ ⊃ C`: add its instance to the
context (unless already there), prove the `Aᵢ` by `ha_auto`, and add `C`.
Hypotheses without `∀` are used only for refutations (`C = ⊥`). -/
def fwdStep (headOnly : Bool := false) : TacticM Bool := do
  let g ← getMainGoal
  let (Γ, _) ← g.withContext (goalParts g)
  let cands ← g.withContext (fwdCandidates Γ headOnly)
  for (pf, ws) in cands do
    let st ← saveState
    try
      g.withContext do
        let e ← instAll Γ pf ws
        let ty ← inferType e
        let some (_, ψ) := ty.app2? ``Proves | throwError "fwd"
        let (Γ', φ) ← goalParts g
        let m ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Proves) (mkCons ψ Γ') φ)
        closeWith g (← mkAppM ``Proves.cut #[e, m])
        setGoals [m.mvarId!]
      evalTactic (← `(tactic| try ha_simp))
      let g ← getMainGoal
      g.withContext do
        let (Γ, φ) ← goalParts g
        let es ← listElems Γ
        let some ψ := es[0]? | throwError "fwd"
        if !ws.isEmpty && (es.extract 1 es.size).contains ψ then throwError "fwd: duplicate"
        let (prems, concl) := peelImps ψ
        if ws.isEmpty && !isBot concl then throwError "fwd: not a refutation"
        if prems.isEmpty then throwError "fwd: no premise"
        let some (_, mem) := (← memProofs Γ)[0]? | throwError "fwd"
        let mut acc ← mkAppM ``Proves.hyp_mem #[mem]
        let mut pgoals := #[]
        for a in prems do
          let pm ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Proves) Γ a)
          pgoals := pgoals.push pm.mvarId!
          acc ← mkAppM ``Proves.impE #[acc, pm]
        let mf ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Proves) (mkCons concl Γ) φ)
        closeWith g (← mkAppM ``Proves.cut #[acc, mf])
        for pg in pgoals do
          setGoals [pg]
          evalTactic (← `(tactic| ha_auto))
          unless (← getGoals).isEmpty do throwError "fwd: premise"
        setGoals [mf.mvarId!]
      return true
    catch _ =>
      st.restore
  return false

elab "ha_fwd" : tactic => do
  unless ← fwdStep do throwError "ha_fwd: nothing to add"

/-- `ha_fwd` with the first hypothesis only, which is then dropped. -/
elab "ha_fwd_head" : tactic => do
  unless ← fwdStep true do throwError "ha_fwd_head: nothing to add"
  evalTactic (← `(tactic| apply Proves.drop3))


/-- Invert the first derivation `der J y` of the context (`der_inv`). -/
elab "ha_inv" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let (Γ, φ) ← goalParts g
  for (x, mem) in ← memProofs Γ do
    let x ← instantiateMVars x
    if x.isAppOf ``Formula.der then
      let pf ← mkAppM ``Proves.hyp_mem #[mem]
      let e ← mkAppM ``Proves.der_inv #[pf]
      let ty ← inferType e
      let some (_, ψ) := ty.app2? ``Proves | throwError "ha_inv"
      let m ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Proves) (mkCons ψ Γ) φ)
      closeWith g (← mkAppM ``Proves.cut #[e, m])
      replaceMainGoal [m.mvarId!]
      return
  throwError "ha_inv: no derivation in the context"


/-- Apply a rule to all the derivations of the context: `der_app0`–`der_app3`. -/
elab "ha_derapp " hJ:term : tactic => do
  let g ← getMainGoal
  g.withContext do
  let (Γ, φ) ← goalParts g
  let some (J, _) := φ.app2? ``Formula.der | throwError "ha_derapp: not a derivation"
  let hJ ← Term.elabTerm hJ none
  let mut ds := #[]
  for (x, mem) in ← memProofs Γ do
    let x ← instantiateMVars x
    if let some (J', _) := x.app2? ``Formula.der then
      if J' == J then ds := ds.push (← mkAppM ``Proves.hyp_mem #[mem])
  let lem := match ds.size with
    | 0 => ``Proves.der_app0 | 1 => ``Proves.der_app1 | 2 => ``Proves.der_app2 | _ => ``Proves.der_app3
  let ds3 := ds.extract 0 3
  let e ← mkAppOptM lem #[some Γ, some J, some hJ]
  let (mvs, _, ty) ← forallMetaTelescope (← inferType e)
  for (m, d) in (mvs.extract (mvs.size - 1 - ds3.size) (mvs.size - 1)).zip ds3 do
    unless ← isDefEq m d do throwError "ha_derapp: premise"
  unless ← isDefEq ty (← g.getType) do throwError "ha_derapp: conclusion"
  g.assign (mkAppN e mvs)
  replaceMainGoal [mvs[mvs.size - 1]!.mvarId!]

/-- Create the pair needed by the first pairing conjunct of an existential
goal whose components are known, if the context lacks it. -/
elab "ha_newpair" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let (Γ, φ) ← goalParts g
  unless φ.isAppOf ``Formula.ex do throwError "ha_newpair: not an existential"
  let ((), ws) ← (collect φ #[]).run {}
  let go : M (Option (Expr × Expr)) := do
    init Γ
    for c in ws.conjs do regConj c
    saturate
    for c in ws.conjs do
      if let .pair (.known a) (.known b) (.pv _) := c then
        let a' ← reg a; let b' ← reg b
        for (x, y, _, _) in (← get).pairs do
          if (← same x a') && (← same y b') then return none
        return some (a, b)
    return none
  let (r, _) ← go.run { Γ := Γ }
  let some (a, b) := r | throwError "ha_newpair: nothing to create"
  let e ← mkAppOptM ``Proves.pair_ex #[Γ, a, b]
  let ty ← inferType e
  let some (_, ψ) := ty.app2? ``Proves | throwError "ha_newpair"
  let m ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Proves) (mkCons ψ Γ) φ)
  closeWith g (← mkAppM ``Proves.cut #[e, m])
  replaceMainGoal [m.mvarId!]


/-- Instantiate the first hypothesis `∀x. φ` without premises at `t`, whose
instance is new. -/
elab "ha_spec " t:term : tactic => do
  let g ← getMainGoal
  let (Γ, φ) ← g.withContext (goalParts g)
  let t ← g.withContext (Term.elabTerm t (some (mkConst ``Tm)))
  for (x, mem) in ← g.withContext (memProofs Γ) do
    let x ← instantiateMVars x
    let (n, ps) ← g.withContext (peel x)
    if n == 0 || !ps.isEmpty then continue
    let st ← saveState
    try
      g.withContext do
        let pf ← mkAppM ``Proves.hyp_mem #[mem]
        let e ← instAll Γ pf [t]
        let ty ← inferType e
        let some (_, ψ) := ty.app2? ``Proves | throwError "ha_spec"
        let m ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Proves) (mkCons ψ Γ) φ)
        closeWith g (← mkAppM ``Proves.cut #[e, m])
        replaceMainGoal [m.mvarId!]
      evalTactic (← `(tactic| try ha_simp))
      let g' ← getMainGoal
      let (Γ', _) ← g'.withContext (goalParts g')
      let es ← listElems Γ'
      if es.size > 0 && (es.extract 1 es.size).contains es[0]! then throwError "dup"
      return
    catch _ => st.restore
  throwError "ha_spec: no new instance"

/-- Print the context with indices (debugging). -/
elab "ha_show" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let (Γ, φ) ← goalParts g
  let es ← listElems Γ
  let mut msg := m!""
  for i in [0:es.size] do
    let e := es[i]!
    if e.isAppOf ``Formula.pair || e.isAppOf ``Formula.eq || e.isAppOf ``Formula.der ||
        e.isAppOf ``Formula.lt then
      msg := msg ++ m!"{i}: {e}
"
    else
      msg := msg ++ m!"{i}: <{e.getAppFn}>
"
  logInfo (msg ++ m!"⊢ {φ}")

/-- Add the instance of the proof `t` at the terms `ws` to the context. -/
elab "ha_inst " t:term " at " "[" ws:term,* "]" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let (Γ, φ) ← goalParts g
  let e ← Term.elabTerm t none
  let e ← instantiateMVars e
  let ety ← whnfR (← inferType e)
  let e ← match ety.app2? ``Proves with
    | some (Δ, ψ) =>
      if (← whnfR Δ).isAppOf ``List.nil then mkAppOptM ``Proves.ofNil #[Γ, ψ, e] else pure e
    | none => pure e
  let mut ws' : List Expr := []
  for w in ws.getElems do
    ws' := ws' ++ [← Term.elabTerm w (some (mkConst ``Tm))]
  let ws := ws'
  let e ← instAll Γ e ws
  let ty ← inferType e
  let some (_, ψ) := ty.app2? ``Proves | throwError "ha_inst"
  let m ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Proves) (mkCons ψ Γ) φ)
  closeWith g (← mkAppM ``Proves.cut #[e, m])
  replaceMainGoal [m.mvarId!]
end CC

/-- Build a fact: existential witnesses, new pairs, and rule applications. -/
macro "ha_build " hJ:term : tactic => `(tactic| repeat' (first
  | ha_cc
  | (ha_wit; ha_simp)
  | (ha_newpair; apply Proves.exL; ha_simp)
  | apply Proves.andI
  | ha_derapp $hJ))

/-- Forward chaining, then splitting. -/
macro "ha_chain" : tactic => `(tactic| repeat' (first | ha_cc | (ha_fwd; ha_split)))


end HA
