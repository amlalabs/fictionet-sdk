import FragileLint.Shapes
import FragileLint.Resolve

/-!
Positional reads and builds measured across a chain.

The `slots` rule refuses one tuple pattern or anonymous constructor with
more than 4 slots. The same read split into small pieces is the same
fragile proof: `obtain ⟨a, h⟩ := h; obtain ⟨b, h⟩ := h; …`, `rintro ⟨i, j,
k, hrest⟩` then `hrest.1` and `hrest.2`, `Exists.intro i ⟨s, c, hm, hd⟩`,
`And.intro a (And.intro b …)`, `refine ⟨a, ?_⟩` then `exact ⟨b, c⟩`,
`Or.inr (Or.inr (Or.inr (Or.inl h)))`. Add a conjunct and each breaks.

This file follows each such chain to its origin and counts the slots read
or built from it:

- a read starts at a hypothesis (a local that a tuple pattern, `rcases`
  alternatives `a | b`, a `cases … with | intro x h` or `| inl a | inr b`
  alternative, an `intro`, `match` or `fun` pattern `⟨x, h⟩`, a numeric
  projection or an `∧` projection by name (`h.left.right`, `And.left h`)
  takes apart) and goes on through the names they bind (by the local each
  name is, from the info trees, so a name used again for another hypothesis
  starts a chain of its own), through projections of them, through
  `have x := h.2.2`, and through `simp … at h` and `rw … at h` (the new `h`
  stands where the old one did);
- a build starts at a goal (the expected type of a constructor, or the goal
  of `refine`, `exact` or `apply`) and goes on through the holes (`?_`, `by`)
  in its slots and through `left`, `right`, `constructor`, `exists` and
  `use`. Its pieces are anonymous constructors, `And.intro`, `Exists.intro`,
  `Or.inl` and `Or.inr`.

Each chain is a tree of binary positions (`⟨a, b, c⟩` is `⟨a, ⟨b, c⟩⟩`, `.1`
and `.2` step left and right, `.i` is `i - 1` steps right); its slots are its
leaves, one more than its inner nodes, wherever the pieces nest. A chain of
one piece is the `slots` site of that piece, except a piece with no site of
its own (a `cases` alternative, `rcases` alternatives, a projection by name,
`exists`, `use`): a chain with one is always a site. A chain of two or more pieces is
a site of its own (shape `read` or `build`), refused when it has more than
`maxSlots` slots and none of its pieces is refused already.
-/

open Lean

namespace FragileLint

/-- A position in a chain: the steps from its origin (1 left, 2 right), the
last step first. -/
abbrev Path := List Nat

/-- One chain. -/
structure Chain where
  /-- `read` or `build`. -/
  kind : String
  /-- Its inner nodes. -/
  inner : Std.HashSet Path := {}
  /-- Its pieces: syntax, the piece's own size, whether the piece's own rule
  refuses it. -/
  pieces : Array (Syntax × Nat × Bool) := #[]
  /-- The source positions of the pieces, so a piece is counted once. -/
  seen : Std.HashSet Nat := {}
  /-- Whether a piece has no `slots` site of its own (`cases … with | intro
  x h`), so the chain is a site even when it is that one piece. -/
  bare : Bool := false

/-- The slots of a chain: one more than its inner nodes. -/
def Chain.slots (c : Chain) : Nat := c.inner.size + 1

/-- The walk's state. -/
structure ChainState where
  chains : Array Chain := #[]
  /-- The position each local read so far stands at. -/
  locals : Std.HashMap FVarId (Nat × Path) := {}
  /-- The position each goal built so far stands at. -/
  goals : Std.HashMap MVarId (Nat × Path) := {}

abbrev ChainM := ReaderT Index (StateT ChainState IO)

def leftOf (p : Path) : Path := 1 :: p
def rightOf (p : Path) : Path := 2 :: p

def newChain (kind : String) : ChainM Nat := do
  modifyGet fun s => (s.chains.size, { s with chains := s.chains.push { kind } })

/-- Chain `c` has a piece with no `slots` site of its own. -/
def setBare (c : Nat) : ChainM Unit :=
  modify fun s => { s with chains := s.chains.modify c fun ch => { ch with bare := true } }

/-- Local `fv` stands at `n`. -/
def bindLocal (fv : FVarId) (n : Nat × Path) : ChainM Unit :=
  modify fun s => { s with locals := s.locals.insert fv n }

def markInner (c : Nat) (p : Path) : ChainM Unit :=
  modify fun s => { s with chains := s.chains.modify c fun ch => { ch with inner := ch.inner.insert p } }

/-- `ch` with the piece at `pos` added, unless it has it. -/
def Chain.add (ch : Chain) (pos : Nat) (piece : Syntax × Nat × Bool) : Chain :=
  if ch.seen.contains pos then ch
  else { ch with pieces := ch.pieces.push piece, seen := ch.seen.insert pos }

def addPiece (c : Nat) (stx : Syntax) (size : Nat) (refused : Bool) : ChainM Unit := do
  let pos := (stx.getPos?.map (·.byteIdx)).getD 0
  modify fun s => { s with chains := s.chains.modify c (·.add pos (stx, size, refused)) }

/-- The position of local `fv`: where a chain left it, else the origin of a
new read chain. -/
def localNode (fv : FVarId) : ChainM (Nat × Path) := do
  if let some n := (← get).locals.get? fv then return n
  let c ← newChain "read"
  modify fun s => { s with locals := s.locals.insert fv (c, []) }
  return (c, [])

/-- The position of goal `g`: where a chain left it, else the origin of a
new build chain. -/
def goalNode (g : MVarId) : ChainM (Nat × Path) := do
  if let some n := (← get).goals.get? g then return n
  let c ← newChain "build"
  modify fun s => { s with goals := s.goals.insert g (c, []) }
  return (c, [])

/-- The local the info trees elaborated `stx` to, if any. -/
def localAt? (stx : Syntax) : ChainM (Option FVarId) := do
  return match exprAt? (← read) stx with
    | some (.fvar fv) => some fv
    | _ => none

/-- The metavariable the info trees elaborated `stx` to, if any. -/
def mvarAt? (stx : Syntax) : ChainM (Option MVarId) := do
  return match exprAt? (← read) stx with
    | some (.mvar m) => some m
    | _ => none

/-- Step from `p` to the field `i` (from 1) of a numeric projection, marking
the inner nodes passed. -/
def projStep (c : Nat) (p : Path) (i : Nat) : ChainM Path := do
  if i ≤ 1 then
    markInner c p
    return leftOf p
  let mut q := p
  for _ in [:i - 1] do
    markInner c q
    q := rightOf q
  return q

/-- The field indices of a numeric projection chain, from the base out, and
its base. -/
partial def projFields (stx : Syntax) : List Nat × Syntax :=
  if stx.getKind == projKind then
    match stx[2].isFieldIdx? with
    | some i =>
      let (fs, base) := projFields stx[0]
      (fs ++ [i], base)
    | none => ([], stx)
  else ([], stx)

/-- `stx` without the parentheses around it. -/
partial def dropParens (stx : Syntax) : Syntax :=
  if stx.getKind == `Lean.Parser.Term.paren then dropParens stx[1] else stx

/-- The position of a term that names a local or a numeric projection of
one (`h`, `h.2.2`), marking the inner nodes the projections pass. -/
def termNode? (t : Syntax) : ChainM (Option (Nat × Path)) := do
  let t := dropParens t
  let (fields, base) := projFields t
  let start ← if base.isIdent then
      match ← localAt? base with
      | some fv => some <$> localNode fv
      | none => pure none
    else pure none
  let some (c, p) := start | return none
  let mut q := p
  for i in fields do
    q ← projStep c q i
  return some (c, q)

/-- A name in a pattern. -/
def oneKind : SyntaxNodeKind := `Lean.Parser.Tactic.rcasesPat.one

/-- The pattern of a tuple slot when it is one name (`h`, `_hr0001`). -/
def slotName? (lo : Syntax) : Option Syntax :=
  if lo.getKind == oneKind then some lo
  else
    let pats := items lo[0]
    if lo[1].getNumArgs == 0 && pats.size == 1 && pats[0]!.getKind == oneKind then some pats[0]!
    else none

mutual

/-- Place the slots of tuple pattern `t` at `(c, p)`: tuples in its slots
nest, names in its slots stand at their position for the reads after. `tail`:
whether `t` is the last slot of a tuple (part of that tuple's `slots` site). -/
partial def placeTuple (t : Syntax) (c : Nat) (p : Path) (tail : Bool := false) : ChainM Unit := do
  unless tail do
    let n := tupleSlots t
    addPiece c t n (n > maxSlots)
  let els := t[1].getSepArgs
  let mut q := p
  for i in [:els.size] do
    let el := els[i]!
    let last := i + 1 == els.size
    let here := if last then q else leftOf q
    unless last do markInner c q
    match tupleOf? el with
    | some inner => placeTuple inner c here (tail := last)
    | none =>
      if let some one := slotName? el then
        if let some fv ← localAt? one then bindLocal fv (c, here)
      else if el.getKind == `Lean.Parser.Tactic.rcasesPatLo && el[1].getNumArgs == 0 &&
          (items el[0]).size > 1 then
        placeAlts el (items el[0]) c here
    q := rightOf q

/-- `a | b | c` in an `rcases` pattern: the alternatives match the target's
constructors (the disjuncts of an `∨`) by position, as the slots of a tuple
do; each alternative stands at its position. -/
partial def placeAlts (ref : Syntax) (alts : Array Syntax) (c : Nat) (p : Path) : ChainM Unit := do
  setBare c
  addPiece c ref alts.size false
  let mut q := p
  for i in [:alts.size] do
    let alt := alts[i]!
    let last := i + 1 == alts.size
    unless last do markInner c q
    let here := if last then q else leftOf q
    match tupleOf? alt with
    | some t => placeTuple t c here
    | none =>
      if let some one := slotName? alt then
        if let some fv ← localAt? one then bindLocal fv (c, here)
    q := rightOf q

end

/-- The position of the target of `cases`, or the origin of a new chain. -/
def targetNode (target : Syntax) : ChainM (Nat × Path) := do
  match ← termNode? target[target.getNumArgs - 1] with
  | some n => pure n
  | none => pure (← newChain "read", [])

/-- The constructor name and binders of an `inductionAlt` with one left-hand
side. -/
def altParts? (alt : Syntax) : Option (Name × Array Syntax) := do
  let lhss := alt.getArg 0 |>.getArgs
  guard (lhss.size == 1)
  let lhs := lhss[0]!
  let ctor ← lhs[1].find? (·.isIdent)
  return (ctor.getId, lhs[2].getArgs)

/-- `cases h with | inl a => … | inr b => …`: the disjunct taken, by
position (`inl` left, `inr` right); a nested `cases` of `b` goes on. -/
def placeOrCases (stx target : Syntax) (alts : Array Syntax) : ChainM Unit := do
  let some (n0, b0) := altParts? alts[0]! | return
  let some (n1, b1) := altParts? alts[1]! | return
  let names := [n0, n1]
  unless names.contains `inl && names.contains `inr && b0.size ≤ 1 && b1.size ≤ 1 do return
  let (c, p) ← targetNode target
  setBare c
  addPiece c stx 2 false
  markInner c p
  for (n, bs) in [(n0, b0), (n1, b1)] do
    if let some b := bs[0]? then
      if let some fv ← localAt? b then
        bindLocal fv (c, (if n == `inl then leftOf p else rightOf p))

/-- `cases h with | intro x h => …`: one alternative takes the target apart,
one binder per field, as a tuple pattern of that many slots would. The
binders stand at their positions for the reads after. -/
def placeCases (stx : Syntax) : ChainM Unit := do
  let targets := stx[1].getSepArgs
  if targets.size != 1 || stx[3].getNumArgs == 0 then return
  let alts := stx[3][0][2].getArgs.filter (·.getKind == `Lean.Parser.Tactic.inductionAlt)
  let target := targets[0]!
  if alts.size == 2 then
    placeOrCases stx target alts
    return
  if alts.size != 1 then return
  let lhss := alts[0]!.getArg 0 |>.getArgs
  if lhss.size != 1 then return
  let lhs := lhss[0]!
  let binders := lhs[2].getArgs
  if binders.isEmpty then return
  let (c, p) ← targetNode target
  setBare c
  addPiece c lhs binders.size false
  let mut q := p
  for i in [:binders.size] do
    let b := binders[i]!
    let last := i + 1 == binders.size
    unless last do markInner c q
    let here := if last then q else leftOf q
    if let some fv ← localAt? b then
      modify fun s => { s with locals := s.locals.insert fv (c, here) }
    q := rightOf q

/-- `intro ⟨x, h⟩`: an anonymous constructor pattern takes the introduced
hypothesis apart; names in its slots stand at their positions. -/
partial def placeAnonPattern (stx : Syntax) (c : Nat) (p : Path) (tail : Bool := false) : ChainM Unit := do
  unless tail do
    let n := anonSlots stx
    addPiece c stx n (n > maxSlots)
  let els := stx[1].getSepArgs
  let mut q := p
  for i in [:els.size] do
    let el := dropParens els[i]!
    let last := i + 1 == els.size
    unless last do markInner c q
    let here := if last then q else leftOf q
    if el.getKind == anonKind then placeAnonPattern el c here (tail := last)
    else if el.isIdent then
      if let some fv ← localAt? el then
        modify fun s => { s with locals := s.locals.insert fv (c, here) }
    q := rightOf q

/-- The local an `∧` projection chain reads (`h.left.right`, `And.left h`,
`(And.right h).2`) and its steps from the local out. -/
partial def andPath? (e : Expr) : Option (FVarId × List Nat) :=
  match e.consumeMData with
  | .fvar fv => some (fv, [])
  | .proj ``And i x => (andPath? x).map fun (fv, s) => (fv, s ++ [i + 1])
  | e =>
    if e.isAppOfArity ``And.left 3 then
      (andPath? e.appArg!).map fun (fv, s) => (fv, s ++ [1])
    else if e.isAppOfArity ``And.right 3 then
      (andPath? e.appArg!).map fun (fv, s) => (fv, s ++ [2])
    else none

/-- Whether `stx` reads a field by its name: a dotted name (`h.left`), a
projection by name (`(h).left`), or an application (`And.left h`). -/
def namedRead (stx : Syntax) : Bool :=
  (stx.isIdent && stx.getId.getNumParts > 1) ||
  (stx.getKind == projKind && (stx[2].isFieldIdx?).isNone) ||
  stx.getKind == `Lean.Parser.Term.app

/-- The explicit arguments of an application, when none is named or `..`. -/
def plainArgs? (stx : Syntax) : Option (Array Syntax) :=
  let args := stx[1].getArgs
  if args.any (fun a => a.getKind == `Lean.Parser.Term.namedArgument ||
      a.getKind == `Lean.Parser.Term.ellipsis) then none else some args

/-- The constructor an application builds, when it is `And.intro a b`,
`Exists.intro w h`, `Or.inl h` or `Or.inr h` (also written `.intro`, `.inl`,
`.inr`) with all its explicit arguments: the arguments and the steps each
goes to. -/
def ctorApp? (stx : Syntax) : ChainM (Option (Array (Syntax × Nat))) := do
  if stx.getKind != `Lean.Parser.Term.app then return none
  let some args := plainArgs? stx | return none
  let head ← match exprAt? (← read) stx with
    | some e => pure (e.getAppFn.constName?.getD .anonymous)
    | none => pure .anonymous
  let head ← if head.isAnonymous && stx[0].isIdent then constAt (← read) stx[0] else pure head
  return match head, args.size with
    | ``And.intro, 2 | ``Exists.intro, 2 => some #[(args[0]!, 1), (args[1]!, 2)]
    | ``Or.inl, 1 => some #[(args[0]!, 1)]
    | ``Or.inr, 1 => some #[(args[0]!, 2)]
    | _, _ => none

/-- Whether `stx` is a piece of a build chain. -/
def isBuildPiece (stx : Syntax) : ChainM Bool := do
  let stx := dropParens stx
  return stx.getKind == anonKind || (← ctorApp? stx).isSome

/-- After a tactic `at` the hypotheses of `loc` (or all of them, `at *`),
each new local of the same name stands where the old one did. -/
def carryAt (stx loc : Syntax) : ChainM Unit := do
  let some t := tacticAt? (← read) stx | return
  let some g := t.before.head? | return
  let some g' := t.after.head? | return
  let some before := t.mctxBefore.findDecl? g | return
  let some after := t.mctxAfter.findDecl? g' | return
  let names : Array Name :=
    if loc[1].getKind == `Lean.Parser.Tactic.locationHyp then
      loc[1][0].getArgs.filterMap fun h => if h.isIdent then some h.getId else none
    else before.lctx.foldl (init := #[]) fun acc d => acc.push d.userName
  for n in names do
    let some old := before.lctx.findFromUserName? n | continue
    let some new := after.lctx.findFromUserName? n | continue
    if old.fvarId == new.fvarId then continue
    if let some at_ := (← get).locals.get? old.fvarId then bindLocal new.fvarId at_

mutual

/-- Place the build piece `stx` and its slots at `(c, p)`. `tail`: whether it
is the last slot of an anonymous constructor (part of that one's `slots`
site). -/
partial def placeBuild (stx : Syntax) (c : Nat) (p : Path) (tail : Bool := false) : ChainM Unit := do
  let stx := dropParens stx
  if stx.getKind == anonKind then
    unless tail do
      let n := anonSlots stx
      addPiece c stx n (n > maxSlots)
    let els := stx[1].getSepArgs
    let mut q := p
    for i in [:els.size] do
      let el := els[i]!
      let last := i + 1 == els.size
      unless last do markInner c q
      let here := if last then q else leftOf q
      placeSlot el c here (tail := last && (dropParens el).getKind == anonKind)
      q := rightOf q
    return
  if let some args ← ctorApp? stx then
    addPiece c stx 0 false
    markInner c p
    for (a, step) in args do
      placeSlot a c (step :: p)
    return
  placeSlot stx c p

/-- A slot of a build piece: another piece, a hole the goal goes on from, or
a term walked on its own. -/
partial def placeSlot (stx : Syntax) (c : Nat) (p : Path) (tail : Bool := false) : ChainM Unit := do
  let s := dropParens stx
  if ← isBuildPiece s then
    placeBuild s c p (tail := tail)
    return
  let k := s.getKind
  if k == `Lean.Parser.Term.syntheticHole || k == `Lean.Parser.Term.byTactic then
    if let some m ← mvarAt? s then
      modify fun st => { st with goals := st.goals.insert m (c, p) }
  chainWalk s

/-- Every chain in `stx`, in source order. -/
partial def chainWalk (stx : Syntax) : ChainM Unit := do
  let k := stx.getKind
  let ix ← read
  -- `refine`, `exact`, `apply` of a build piece: it builds the tactic's goal.
  if k == `Lean.Parser.Tactic.refine || k == `Lean.Parser.Tactic.refine' ||
      k == `Lean.Parser.Tactic.exact || k == `Lean.Parser.Tactic.apply then
    if ← isBuildPiece stx[1] then
      let (c, p) ← match goalsAt? ix stx with
        | some (g :: _, _) => goalNode g
        | _ => do pure (← newChain "build", [])
      placeBuild stx[1] c p
      return
  -- `left`, `right`, `constructor`: one step of the goal.
  if k == `Lean.Parser.Tactic.left || k == `Lean.Parser.Tactic.right ||
      k == `Lean.Parser.Tactic.constructor then
    if let some (g :: rest, after) := goalsAt? ix stx then
      let made := after.take (after.length - rest.length)
      let (c, p) ← goalNode g
      let steps : List Nat :=
        if k == `Lean.Parser.Tactic.left then [1]
        else if k == `Lean.Parser.Tactic.right then [2]
        else if made.length == 2 then [1, 2] else []
      if steps.length == made.length && !steps.isEmpty then
        addPiece c stx 0 false
        markInner c p
        for (m, step) in made.zip steps do
          modify fun st => { st with goals := st.goals.insert m (c, step :: p) }
    return
  -- A build piece with no tactic around it builds its own goal.
  if ← isBuildPiece stx then
    let c ← newChain "build"
    placeBuild stx c []
    return
  -- `obtain pat := term` and `rcases term with pat`: the pattern reads the term.
  if k == obtainKind || k == rcasesKind then
    let (pats, terms) :=
      if k == obtainKind then
        (if stx[1].getNumArgs > 0 then items stx[1][0] else #[],
         if stx[3].getNumArgs > 0 then stx[3][1].getSepArgs else #[])
      else
        (if stx[2].getNumArgs > 0 then #[stx[2][1]] else #[],
         stx[1].getSepArgs.map fun t => t[t.getNumArgs - 1])
    -- `a | b | c`: alternatives by position.
    let alts := if pats.size == 1 && pats[0]!.getKind == `Lean.Parser.Tactic.rcasesPatLo &&
        pats[0]![1].getNumArgs == 0 then items pats[0]![0] else pats
    if alts.size > 1 && terms.size == 1 then
      let term := terms[0]!
      chainWalk term
      let (c, p) ← match ← termNode? term with
        | some n => pure n
        | none => pure (← newChain "read", [])
      placeAlts stx alts c p
      return
    if pats.size == 1 && terms.size == 1 then
      let term := terms[0]!
      chainWalk term
      let at? ← termNode? term
      match tupleOf? pats[0]! with
      | some t =>
        let (c, p) ← match at? with
          | some n => pure n
          | none => match ← localAt? t with
            | some fv => localNode fv
            | none => do pure (← newChain "read", [])
        placeTuple t c p
      | none =>
        -- `obtain x := h.2.2`: `x` stands where the term does.
        if let (some n, some one) := (at?, slotName? pats[0]!) then
          if let some fv ← localAt? one then
            modify fun s => { s with locals := s.locals.insert fv n }
      return
  -- `cases h with | intro x h`: one binder per field.
  if k == `Lean.Parser.Tactic.cases then
    placeCases stx
  -- `intro ⟨x, h⟩`: the pattern reads the introduced hypothesis.
  if k == `Lean.Parser.Tactic.intro then
    for a in stx[1].getArgs do
      let a := dropParens a
      if a.getKind == anonKind then
        let c ← newChain "read"
        placeAnonPattern a c []
    return
  -- Any other tuple pattern (`rintro`, alternatives): it reads the local the
  -- info trees give it.
  if k == tupleKind then
    let (c, p) ← match ← localAt? stx with
      | some fv => localNode fv
      | none => do pure (← newChain "read", [])
    placeTuple stx c p
    return
  -- `simp … at h`, `rw … at h`: the new `h` stands where the old one did.
  for a in stx.getArgs do
    let loc := if a.getKind == `Lean.Parser.Tactic.location then some a
      else a.getArgs.find? (·.getKind == `Lean.Parser.Tactic.location)
    if let some loc := loc then carryAt stx loc
  -- `match h with | ⟨x, h⟩ => …` and `fun ⟨x, h⟩ => …`: the patterns read
  -- the matched value.
  if k == `Lean.Parser.Term.match || k == `Lean.Parser.Tactic.match then
    let discrs := stx[3].getSepArgs
    for d in discrs do chainWalk d
    for alt in stx[5][0].getArgs do
      let groups := alt[1].getSepArgs
      if groups.size == 1 then
        let pats := groups[0]!.getSepArgs
        for i in [:pats.size] do
          let pat := dropParens pats[i]!
          if pat.getKind == anonKind then
            let (c, p) ← match discrs[i]? with
              | some d => targetNode d
              | none => pure (← newChain "read", [])
            placeAnonPattern pat c p
      chainWalk alt[alt.getNumArgs - 1]
    return
  if k == `Lean.Parser.Term.basicFun then
    for b in stx[0].getArgs do
      let b := dropParens b
      if b.getKind == anonKind then
        let c ← newChain "read"
        placeAnonPattern b c []
    chainWalk stx[stx.getNumArgs - 1]
    return
  -- `exists a, b` and `use a, b`: the witnesses fill the goal's slots by
  -- position, as `refine ⟨a, b, ?_⟩` does.
  if k == `Lean.Parser.Tactic.«tacticExists_,,» || k == `Mathlib.Tactic.useSyntax then
    if let some (g :: rest, after) := goalsAt? ix stx then
      let terms := stx[stx.getNumArgs - 1].getSepArgs
      let (c, p) ← goalNode g
      setBare c
      addPiece c stx (terms.size + 1) false
      let mut q := p
      for t in terms do
        markInner c q
        placeSlot t c (leftOf q)
        q := rightOf q
      let made := after.take (after.length - rest.length)
      if let [m] := made then
        modify fun st => { st with goals := st.goals.insert m (c, q) }
    return
  -- `h.left.right`, `And.left h`: an `∧` read by its fields' positions.
  if namedRead stx then
    if let some (fv, steps) := (exprAt? ix stx).bind andPath? then
      if !steps.isEmpty then
        let (c, p) ← localNode fv
        let mut q := p
        for i in steps do
          q ← projStep c q i
        setBare c
        addPiece c stx steps.length false
  -- `h.2.1`: a numeric projection chain reads its base.
  if k == projKind && (stx[2].isFieldIdx?).isSome then
    let (d, base) := projChain stx
    if let some (c, _) ← termNode? stx then
      addPiece c stx d (d > maxDepth)
    chainWalk base
    return
  -- `have x := h.2.2`: `x` stands where the term does.
  if k == `Lean.Parser.Term.letIdDecl then
    let value := stx[stx.getNumArgs - 1]
    if let some n ← termNode? value then
      if let some id := stx[0].find? (·.isIdent) then
        if let some fv ← localAt? id then
          modify fun s => { s with locals := s.locals.insert fv n }
  for a in stx.getArgs do
    chainWalk a

end

/-- The chains of a command. -/
def chains (stx : Syntax) (ix : Index) : IO (Array Chain) := do
  let ((), s) ← ((chainWalk stx).run ix).run {}
  return s.chains

end FragileLint
