import PeanoPlaying.HACC

/-!
# Backward application of a lemma

`ha_back_head`: with a hypothesis `∀x̄. A₁ ⊃ ⋯ ⊃ Aₙ ⊃ C` at the head of
the context, prove the goal `G` from an instance:

* the binders that occur in `C` are found by matching `C` against `G` (or
  against the body of `G`, when `G` is an existential: its witness is then
  the matching binder);
* the others by matching the premises against the context, as `ha_wit`;
* a pair with known components that a premise `x = ⟨…⟩` needs is created
  first (`pair_ex`).

The premises become goals, attempted with `ha_auto`; those without a
`der` must be closed. The instance of `C` is added to the context of the
main goal, which is attempted with `ha_split; ha_auto`.
-/

namespace HA
namespace CC
open Lean Meta Elab Tactic Tm Formula

/-- Match the pattern `c` (below `depth` binders of its own, and `n` binders
of the lemma) against `g`, extending the assignment of lemma binders
(numbered outermost first). With `ex`, `g` is the body of an existential
goal: its variable `depth` is the witness, and the lemma binder matched with
it is recorded. -/
partial def matchE (c g : Expr) (depth n : Nat) (ex : Bool)
    (st : Std.HashMap Nat Expr × Option Nat) : MetaM (Option (Std.HashMap Nat Expr × Option Nat)) := do
  let (asg, xb) := st
  let c ← instantiateMVars c
  let g ← instantiateMVars g
  match c.getAppFnArgs with
  | (``Tm.var, #[k]) =>
    let some k ← (evalNat k).run | return none
    if k < depth then
      match g.getAppFnArgs with
      | (``Tm.var, #[k']) =>
        let some k' ← (evalNat k').run | return none
        return if k == k' then some st else none
      | _ => return none
    else
      let j := k - depth
      if j ≥ n then
        -- a variable of the context
        match g.getAppFnArgs with
        | (``Tm.var, #[k']) =>
          let some k' ← (evalNat k').run | return none
          let off := if ex then depth + 1 else depth
          return if k' ≥ off && k' - off == j - n then some st else none
        | _ => return none
      let bid := n - 1 - j
      if ex then
        if let (``Tm.var, #[k']) := g.getAppFnArgs then
          if (← (evalNat k').run) == some depth then
            match xb with
            | some b => return if b == bid then some st else none
            | none => return some (asg, some bid)
      let some g' ← shiftDown g (if ex then depth + 1 else depth) | return none
      match asg[bid]? with
      | some e => return if (← tmKey e) == (← tmKey g') then some st else none
      | none => return some (asg.insert bid g', xb)
  | (cf, cargs) =>
    let (gf, gargs) := g.getAppFnArgs
    if cf != gf || cargs.size != gargs.size then return none
    if cargs.isEmpty then return if c == g then some st else none
    let d' := if cf == ``Formula.ex || cf == ``Formula.all then depth + 1 else depth
    let mut a := st
    for (x, y) in cargs.zip gargs do
      let some a' ← matchE x y d' n ex a | return none
      a := a'
    return some a

/-- `∀x̄. A₁ ⊃ ⋯ ⊃ Aₖ ⊃ C`: the number of binders, the premises, `C`. -/
partial def peelAll (φ : Expr) : MetaM (Nat × Array Expr × Expr) := do
  let φ ← instantiateMVars φ
  match φ.getAppFnArgs with
  | (``Formula.all, #[ψ]) => let (n, ps, c) ← peelAll ψ; return (n + 1, ps, c)
  | _ =>
    let mut ps := #[]
    let mut cur := φ
    repeat
      match cur.getAppFnArgs with
      | (``Formula.imp, #[a, b]) => ps := ps.push a; cur := b
      | _ => break
    return (0, ps, cur)

partial def ptVars : PTm → List Nat
  | .pv i => [i]
  | .succ q => ptVars q
  | _ => []

def conjVars : Conj → List Nat
  | .pair a b z => ptVars a ++ ptVars b ++ ptVars z
  | .eq a b => ptVars a ++ ptVars b
  | .der _ y => ptVars y
  | .fe a b c y => ptVars a ++ ptVars b ++ ptVars c ++ ptVars y
  | .lt a b => ptVars a ++ ptVars b

/-- Priority of a group: its lemma binders (`< n`) that are assigned, minus
those that are not. -/
def groupScore (g : Array Conj) (asg : Asg) (n : Nat) : Int := Id.run do
  let vs := (g.toList.flatMap conjVars).filter (· < n) |>.eraseDups
  let a := vs.filter asg.contains
  -- a code `x = ⟨…⟩` with `x` known is determined by the context
  let rooted := g.any fun c => match c with
    | .eq (.pv i) _ | .eq _ (.pv i) => i < n && asg.contains i
    | _ => false
  return (if rooted then 100 else 0) + (a.length : Int) - (vs.length - a.length : Nat)

def bestGroup (gs : Array (Array Conj)) (asg : Asg) (n : Nat) : Nat := Id.run do
  let mut best := 0
  let mut bs : Int := -1000
  for i in [0:gs.size] do
    let sc := groupScore gs[i]! asg n
    if sc > bs then bs := sc; best := i
  return best

/-- Match the premises, the most determined first: each is matched
completely against the context, or, if it is a derivation, skipped (it then
becomes a goal). -/
partial def searchGroups (gs : Array (Array Conj)) (asg : Asg) (n : Nat) (skip : Bool) :
    M (Option Asg) := do
  if gs.isEmpty then
    return if (List.range n).all asg.contains then some asg else none
  let i := bestGroup gs asg n
  let g := gs[i]!
  let rest := gs.eraseIdx! i
  let opts ← search g.toList asg [] true 8
  for a in opts do
    if let some r ← searchGroups rest a n skip then return some r
  if skip && g.any (fun c => c matches .der _ _) then searchGroups rest asg n skip
  else return none

inductive BackRes where
  | ok (ws : List Expr) (xb : Option Nat)
  | create (a b : Expr)

/-- Match the groups greedily, the most determined first, and return a
pair with known components that a structural group needs. -/
def findCreatable (groups : Array (Array Conj)) (asg : Asg) (n : Nat) : M (Option (Nat × Nat)) := do
  let mut asg := asg
  let mut pending := groups
  for _ in [0:groups.size] do
    if pending.isEmpty then break
    let i := bestGroup pending asg n
    let g := pending[i]!
    pending := pending.eraseIdx! i
    match (← search g.toList asg [] true 1)[0]? with
    | some a => asg := a
    | none =>
      if g.any (fun c => c matches .der _ _) then continue
      let mut a := asg
      for c in g do
        match (← options c a)[0]? with
        | some a' => a := a'
        | none =>
          if let .pair x y _ := c then
            if let (some i, some j) := (← resolve x a, ← resolve y a) then
              return some (i, j)
          break
  return none

/-- Witnesses for the lemma `H`, to prove the goal `G` (or the body of the
existential goal `G`), or a pair to create first. -/
def analyze (Γ G H : Expr) : MetaM BackRes := do
  let (n, ps, c) ← peelAll H
  let (asg0, xb) ← match ← matchE c G 0 n false ({}, none) with
    | some r => pure r
    | none =>
      match G.app1? ``Formula.ex with
      | some body =>
        match ← matchE c body 0 n true ({}, none) with
        | some r => pure r
        | none => throwError "ha_back: the conclusion does not match the goal"
      | none => throwError "ha_back: the conclusion does not match the goal"
  let stack := Array.range n
  let mut groups : Array (Array Conj) := #[]
  let mut next := n
  for p in ps do
    let ((), ws) ← (collect p stack).run { next := next }
    next := ws.next
    groups := groups.push ws.conjs
  let go : M BackRes := do
    init Γ
    for g in groups do
      for c in g do regConj c
    let mut asg : Asg := {}
    for (bid, e) in asg0.toList do
      asg := asg.insert bid (← reg e)
    saturate
    let finish (a : Asg) : M BackRes := do
      let s ← get
      let ws ← (List.range n).mapM fun i => do
        let some k := a[i]? | throwError "ha_back: binder {i} is not determined"
        return s.terms[k]!
      return .ok ws xb
    if let some a ← searchGroups groups asg n false then return ← finish a
    if let some (i, j) ← findCreatable groups asg n then
      let s ← get; return .create s.terms[i]! s.terms[j]!
    if let some a ← searchGroups groups asg n true then return ← finish a
    throwError "ha_back: no witnesses"
  let (r, _) ← go.run { Γ := Γ }
  return r

/-- Apply the lemma at position `pos` of the context at the witnesses `ws`;
the premises become goals. -/
def backApply (pos : Nat) (ws : List Expr) : TacticM Unit := do
  let g ← getMainGoal
  let (Γ, G) ← g.withContext (goalParts g)
  let some (_, mem) := (← g.withContext (memProofs Γ))[pos]? | throwError "ha_back"
  let gs ← g.withContext do
    let pf ← mkAppM ``Proves.hyp_mem #[mem]
    let e ← instAll Γ pf ws
    let ty ← inferType e
    let some (_, ψ) := ty.app2? ``Proves | throwError "ha_back"
    let m ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Proves) (mkCons ψ Γ) G)
    closeWith g (← mkAppM ``Proves.cut #[e, m])
    return [m.mvarId!]
  setGoals gs
  evalTactic (← `(tactic| try ha_simp))
  let g ← getMainGoal
  let mut extra : Array MVarId := #[]
  let mf ← g.withContext do
    let (Γ, φ) ← goalParts g
    let es ← listElems Γ
    let some ψ := es[0]? | throwError "ha_back"
    let (prems, concl) := peelImps ψ
    let some (_, mem) := (← memProofs Γ)[0]? | throwError "ha_back"
    let mut acc ← mkAppM ``Proves.hyp_mem #[mem]
    let mut pgoals := #[]
    for a in prems do
      let pm ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Proves) Γ a)
      pgoals := pgoals.push pm.mvarId!
      acc ← mkAppM ``Proves.impE #[acc, pm]
    let mf ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Proves) (mkCons concl Γ) φ)
    closeWith g (← mkAppM ``Proves.cut #[acc, mf])
    return (mf.mvarId!, pgoals)
  for pg in mf.2 do
    setGoals [pg]
    try evalTactic (← `(tactic| (ha_auto; done))) catch _ => pure ()
    let left ← getGoals
    for l in left do
      let ty ← instantiateMVars (← l.getType)
      if (ty.find? (·.isConstOf ``Formula.der)).isNone then
        throwError "ha_back: a premise without derivation is not provable"
    extra := extra ++ left.toArray
  setGoals [mf.1]
  try evalTactic (← `(tactic| (ha_split; ha_auto; done))) catch _ => pure ()
  setGoals ((← getGoals) ++ extra.toList)

/-- `ha_back_head`, with the lemma at position `pos` of the context. -/
partial def backLoop (pos fuel : Nat) : TacticM Unit := do
  if fuel == 0 then throwError "ha_back: out of fuel"
  let g ← getMainGoal
  let (Γ, G) ← g.withContext (goalParts g)
  let es ← g.withContext (listElems Γ)
  let some H := es[pos]? | throwError "ha_back: no lemma"
  match ← g.withContext (analyze Γ G H) with
  | .ok ws none => backApply pos ws
  | .ok ws (some b) =>
    -- choose the witness of the existential goal, and retry
    let t := ws[b]!
    let some body := G.app1? ``Formula.ex | throwError "ha_back"
    let m ← g.withContext <| mkFreshExprSyntheticOpaqueMVar
      (mkApp2 (mkConst ``Proves) Γ (mkApp2 (mkConst ``Formula.inst) body t))
    g.withContext <| closeWith g (← mkAppOptM ``Proves.exI #[Γ, body, t, m])
    setGoals [m.mvarId!]
    evalTactic (← `(tactic| try ha_simp))
    backLoop pos (fuel - 1)
  | .create a b =>
    let e ← g.withContext <| mkAppOptM ``Proves.pair_ex #[Γ, a, b]
    let ty ← inferType e
    let some (_, ψ) := ty.app2? ``Proves | throwError "ha_back"
    let m ← g.withContext <|
      mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Proves) (mkCons ψ Γ) G)
    g.withContext <| closeWith g (← mkAppM ``Proves.cut #[e, m])
    setGoals [m.mvarId!]
    evalTactic (← `(tactic| (apply Proves.exL; try ha_simp)))
    backLoop (pos + 1) (fuel - 1)

elab "ha_back_head" : tactic => backLoop 0 20

/-- `ha_back` with the first hypothesis of the context that applies. -/
elab "ha_back_any" : tactic => do
  let g ← getMainGoal
  let (Γ, _) ← g.withContext (goalParts g)
  let es ← g.withContext (listElems Γ)
  for pos in [0:es.size] do
    let e := es[pos]!
    unless e.isAppOf ``Formula.all || e.isAppOf ``Formula.imp do continue
    let st ← saveState
    try
      backLoop pos 20
      return
    catch _ => st.restore
  throwError "ha_back_any: no hypothesis applies"

end CC
end HA
