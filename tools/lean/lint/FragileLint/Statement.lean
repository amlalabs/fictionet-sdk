import Lean

/-!
The key of a declaration, for finding copies.

Two theorems get the same key when their statements are the same up to the
names of bound variables, binder kinds (implicit, explicit, instance),
universe levels (only `Prop` and the other sorts are told apart), η
(`fun x => f x` is `f`) and notation: a class operation applied to an
instance is read as the instance's function (`x >>= f` is
`Aeneas.Std.bind x f`, `a + b` on `Nat` is `Nat.add a b`). A definition's
key covers its body too, as written: two definitions of one type are copies
only when their bodies agree.

The lemma index writes it (`shape`, `tools/lean/lemmas/LemmaExtract.lean`),
`cargo xtask lemmas --duplicates` groups declarations by it, and the
`restated` rule (`FragileLint.Restated`) refuses a theorem with the key of a
shared lemma.
-/

open Lean

namespace FragileLint

/-- The key of an expression, with a cache: an expression shares its
subterms. -/
partial def exprKey (e : Expr) : StateM (Std.HashMap Expr UInt64) UInt64 := do
  if let some k := (← get)[e]? then return k
  let k ← match e with
    | .bvar i => pure (mixHash 11 (hash i))
    | .fvar id => pure (mixHash 13 (hash id.name))
    | .mvar id => pure (mixHash 17 (hash id.name))
    | .sort l => pure (mixHash 19 (if l.isZero then 0 else 1))
    | .const n _ => pure (mixHash 23 (hash n))
    | .app f a => return mixHash 29 (mixHash (← exprKey f) (← exprKey a))
    | .lam _ t b _ =>
      let reduced := e.eta
      if reduced.isLambda then return mixHash 31 (mixHash (← exprKey t) (← exprKey b))
      else exprKey reduced
    | .forallE _ t b _ => return mixHash 37 (mixHash (← exprKey t) (← exprKey b))
    | .letE _ t v b _ =>
      return mixHash 41 (mixHash (← exprKey t) (mixHash (← exprKey v) (← exprKey b)))
    | .lit l => pure (mixHash 43 (hash l))
    | .mdata _ inner => exprKey inner
    | .proj s i inner => return mixHash 47 (mixHash (hash s) (mixHash (hash i) (← exprKey inner)))
  modify (·.insert e k)
  return k

/-- A statement with every class operation applied to an instance read as
the instance's function (`Meta.unfoldProjInst?`), each once: what an
operation unfolds to is not unfolded again, so a large statement cannot grow
without end. -/
def unfoldInstances (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    match ← Meta.unfoldProjInst? e with
    | some unfolded => return .done unfolded.headBeta
    | none => return .done e)

/-- The heartbeats (in thousands) `declKey` spends reading notation; past
them it keys the statement as written. -/
def unfoldBudget : Nat := 20000

/-- The key of a declaration: its statement's, and for a definition its
body's too. -/
def declKey (info : ConstantInfo) : MetaM UInt64 := do
  -- Running out of heartbeats is a runtime exception, which `try` does not catch.
  let type ← tryCatchRuntimeEx
    (withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := unfoldBudget * 1000 })
      (withCurrHeartbeats (unfoldInstances info.type)))
    (fun _ => pure info.type)
  let key : StateM (Std.HashMap Expr UInt64) UInt64 := do
    let type ← exprKey type
    match info with
    | .defnInfo d => return mixHash type (← exprKey d.value)
    | _ => return type
  return key.run' {}

/-- A key as 16 hex digits. -/
def keyHex (k : UInt64) : String :=
  let hex := String.ofList (Nat.toDigits 16 k.toNat)
  "".pushn '0' (16 - hex.length) ++ hex

end FragileLint
