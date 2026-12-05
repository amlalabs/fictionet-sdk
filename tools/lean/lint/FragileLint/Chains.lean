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

- a read starts at a hypothesis (a local the tuple pattern or numeric
  projection takes apart) and goes on through the names its patterns bind
  (by the local each name is, from the info trees, so a name used again for
  another hypothesis starts a chain of its own), through numeric projections
  of them, and through `have x := h.2.2`;
- a build starts at a goal (the expected type of a constructor, or the goal
  of `refine`, `exact` or `apply`) and goes on through the holes (`?_`, `by`)
  in its slots and through `left`, `right` and `constructor`. Its pieces are
  anonymous constructors, `And.intro`, `Exists.intro`, `Or.inl` and `Or.inr`.

Each chain is a tree of binary positions (`⟨a, b, c⟩` is `⟨a, ⟨b, c⟩⟩`, `.1`
and `.2` step left and right, `.i` is `i - 1` steps right); its slots are its
leaves, one more than its inner nodes, wherever the pieces nest. A chain of
one piece is the `slots` site of that piece. A chain of two or more pieces is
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
        if let some fv ← localAt? one then
          modify fun s => { s with locals := s.locals.insert fv (c, here) }
    q := rightOf q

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
  -- Any other tuple pattern (`rintro`, alternatives): it reads the local the
  -- info trees give it.
  if k == tupleKind then
    let (c, p) ← match ← localAt? stx with
      | some fv => localNode fv
      | none => do pure (← newChain "read", [])
    placeTuple stx c p
    return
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
