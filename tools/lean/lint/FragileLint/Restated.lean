import FragileLint.Statement

/-!
The `restated` rule: a theorem that states what a shared lemma already
states. The shared lemmas are the public theorems of the libraries `codec`
and `core` (`crates/base/codec/verification`, `crates/base/core/verification` in the root
`lakefile.lean`), found among the file's imports; "states the same" is
`declKey` (`FragileLint.Statement`). The fix is to delete the copy and use
the shared lemma.
-/

open Lean Elab Command

namespace FragileLint

/-- The modules of the shared lemma libraries, by their first name
component: the roots of `codec` and `core` in the root `lakefile.lean`. -/
def sharedRoots : List Name :=
  [`Library, `Proofs, `Driver, `CodecMeaning, `CodecRfc,
    `Table, `AddressOctets, `Endpoints, `QueueFacts, `Queue, `Deque, `Machine, `Wakes, `Kept,
    `Liveness, `Entropy, `EntropyFacts, `TimersFacts, `Timers, `Serial, `SerialFacts,
    `RttProofs, `RttFacts, `RttAdapter, `CreditProofs, `ReceiveBufferFacts,
    `ReceiveBufferProofs, `OctetsProofs, `Pool, `StorageLaws, `RfcRefines, `CallTime, `LayerRfc,
    `LayerJoin, `LayerOnTime, `LayerNoHangs, `StackForm, `StreamOver, `Feed, `CoreProofs]

/-- Whether `mod` is a module of a shared lemma library. -/
def isShared (mod : Name) : Bool :=
  sharedRoots.contains mod.getRoot

/-- The shared lemmas the file imports, by key; made once per file. -/
initialize sharedKeys : IO.Ref (Option (Std.HashMap UInt64 Name)) ← IO.mkRef none

/-- The public, hand-written theorems of the imported shared modules, by key. -/
def sharedTheorems : CommandElabM (Std.HashMap UInt64 Name) := do
  if let some keys ← sharedKeys.get then return keys
  let env ← getEnv
  let mut keys : Std.HashMap UInt64 Name := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless isShared mod do continue
    for n in data.constNames do
      if isPrivateName n || n.isInternal then continue
      -- Only theorems written in the source (equation lemmas and other
      -- theorems Lean makes have no declaration range).
      unless (← findDeclarationRanges? n).isSome do continue
      if let some info@(.thmInfo _) := env.find? n then
        keys := keys.insertIfNew (← liftTermElabM (declKey info)) n
  sharedKeys.set (some keys)
  return keys

register_option fragile.restated : Bool := {
  defValue := false
  descr := "report the restated rule: a theorem that states what a shared lemma of crates/base/codec or crates/base/core states (set in a library's leanOptions once the library has no such copy)"
}

/-- Whether the rule runs: where it is reported (`fragile.restated`, or
`fragile.strict`) and for the site inventory (`fragile.sites`). -/
def restatedOn : CommandElabM Bool := do
  let opts ← getOptions
  return fragile.restated.get opts || opts.get `fragile.strict false ||
    !(opts.get `fragile.sites "").isEmpty

/-- The shared lemma theorem `decl` restates, with its module, if any. -/
def restates? (decl : Name) : CommandElabM (Option (Name × Name)) := do
  unless ← restatedOn do return none
  let env ← getEnv
  let some info@(.thmInfo _) := env.find? decl | return none
  let keys ← sharedTheorems
  let some shared := keys[← liftTermElabM (declKey info)]? | return none
  let mod := (env.getModuleIdxFor? shared).bind (env.header.moduleNames[·.toNat]?)
  return some (shared, mod.getD .anonymous)

end FragileLint
