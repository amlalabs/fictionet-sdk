module

public import Aeneas.Std.Scalar.Core
public import Mathlib.Data.List.Basic

/-!+# The established byte stream below HTTP

| RFC section | Requirement | Definition |
| --- | --- | --- |
| 9112 2.2, 9.1 | Ordered octets, independent of transport and delivery cuts. | `Direction.accepted`, `Step.data`, `Safe.bytes` |
| 9112 6.3, 8, 9.8 | A clean end follows all accepted bytes; failure preserves the delivered prefix. | `Step.end`, `Step.fail`, `Safe.clean` |
| 9112 9.5 | Stop pulling when storage is occupied; temporary pressure is not an HTTP error. | `Step.grant`, `Step.data`, `Safe.memory` |
| 9112 9.6 | Finish writing after accepted writes, without closing the opposite direction. | `Step.finish`, `PairStep` |

The old engine interface described an ordered FIFO in prose, but had no
executable byte ownership or shutdown boundary. These are service laws, not
additional HTTP syntax rules. A direction has one outstanding write grant
and one outstanding receive lease. Providers may segment any larger write.
The grant reserves both bytes and its descriptor before HTTP emits a write.
Delivery transfers ownership; release frees it and is not a peer receipt.

`accepted`, `delivered`, and `abandoned` are ghost histories. `pending`,
`held`, and `grant` describe charged storage, including outstanding promises.
A failure can abandon only a suffix not yet transferred to the receiver.
It cannot revoke an already delivered clean end. In particular TLS truncation
is not a normal end. No HTTP rule is imposed on the bytes in these histories.
-/

@[expose] public section

namespace HttpSpec.ByteStream

/-- The byte representation of the shared wire prelude and Rust translation.
The legacy HTTP grammar uses UInt8; its port conversion preserves values. -/
abbrev Bytes := List Aeneas.Std.U8

structure Lease where
  incarnation : Nat
  serial : Nat
  deriving DecidableEq, Repr

inductive Failure where
  | reset | timeout | truncated | aborted | resources | transport
  deriving DecidableEq, Repr

inductive End where
  | normal
  | failed (cause : Failure)
  deriving DecidableEq, Repr

structure Direction where
  incarnation : Nat
  capacity : Nat
  nextLease : Nat := 0
  pending : Bytes := []
  held : Option (Lease × Bytes) := none
  grant : Option (Lease × Nat) := none
  sealed : Bool := false
  failure : Option Failure := none
  observedEnd : Option End := none
  accepted : Bytes := []
  delivered : Bytes := []
  abandoned : Bytes := []

def initial (incarnation capacity : Nat) : Direction := { incarnation, capacity }

def heldBytes (d : Direction) : Nat :=
  match d.held with | none => 0 | some (_, bs) => bs.length

def promised (d : Direction) : Nat :=
  match d.grant with | none => 0 | some (_, n) => n

def charged (d : Direction) : Nat := d.pending.length + heldBytes d + promised d

def fresh (d : Direction) : Lease := ⟨d.incarnation, d.nextLease⟩

/-- Checked lease numbering. Exhaustion never wraps into a live or retired
token. The provider can report a local resource failure and close (RFC 9112
9.5-9.6); exhaustion is never an HTTP syntax error or a peer receipt. -/
def leaseLimit : Nat := 2 ^ 64

inductive Action where
  | grant (amount : Nat)
  | write (lease : Lease) (bytes : Bytes)
  | returnGrant (lease : Lease)
  | data (amount : Nat)
  | release (lease : Lease)
  | finish
  | pollEnd
  | fail (cause : Failure)

inductive Result where
  | granted (lease : Lease) (amount : Nat)
  | written
  | returned
  | data (lease : Lease) (bytes : Bytes)
  | released
  | finished
  | ended (why : End)
  | failed

/-- RFC 9112 9.5: a service action transfers ownership only on success.
Unavailability leaves the action with its caller. There is no queue of
repeated demands. Terminal operations are idempotent. Late writes retire
their still-charged grant without publishing bytes after the barrier. -/
inductive Step : Direction → Action → Result → Direction → Prop where
  | grant (d : Direction) (n : Nat) :
      d.sealed = false → d.failure = none → d.grant = none →
      0 < n → charged d + n ≤ d.capacity → d.nextLease < leaseLimit →
      Step d (.grant n) (.granted (fresh d) n)
        { d with grant := some (fresh d, n), nextLease := d.nextLease + 1 }
  | write (d : Direction) (l : Lease) (n : Nat) (bs : Bytes) :
      d.grant = some (l, n) → d.sealed = false → d.failure = none →
      0 < bs.length → bs.length ≤ n →
      Step d (.write l bs) .written
        { d with grant := none, pending := d.pending ++ bs, accepted := d.accepted ++ bs }
  | lateWrite (d : Direction) (l : Lease) (n : Nat) (bs : Bytes) :
      d.grant = some (l, n) → (d.sealed = true ∨ d.failure ≠ none) →
      Step d (.write l bs) .returned { d with grant := none }
  | returnGrant (d : Direction) (l : Lease) (n : Nat) :
      d.grant = some (l, n) →
      Step d (.returnGrant l) .returned { d with grant := none }
  | data (d : Direction) (n : Nat) :
      d.failure = none → d.observedEnd = none → d.held = none →
      0 < n → n ≤ d.pending.length → d.nextLease < leaseLimit →
      Step d (.data n) (.data (fresh d) (d.pending.take n))
        { d with
          pending := d.pending.drop n
          held := some (fresh d, d.pending.take n), nextLease := d.nextLease + 1
          delivered := d.delivered ++ d.pending.take n }
  | release (d : Direction) (l : Lease) (bs : Bytes) :
      d.held = some (l, bs) →
      Step d (.release l) .released { d with held := none }
  | finish (d : Direction) :
      Step d .finish .finished { d with sealed := true }
  | cleanEnd (d : Direction) :
      d.sealed = true → d.failure = none → d.pending = [] → d.observedEnd = none →
      Step d .pollEnd (.ended .normal) { d with observedEnd := some .normal }
  | fail (d : Direction) (cause : Failure) :
      d.failure = none →
      Step d (.fail cause) .failed
        { d with
          sealed := true, failure := some cause
          abandoned := d.pending ++ d.abandoned, pending := [] }
  | failedEnd (d : Direction) (cause : Failure) :
      d.failure = some cause → d.observedEnd = none →
      Step d .pollEnd (.ended (.failed cause)) { d with observedEnd := some (.failed cause) }
  | failAgain (d : Direction) (cause prior : Failure) :
      d.failure = some prior → Step d (.fail cause) .failed d

/-- An executable witness for the boundary contract, including refusals.
This includes the ghost histories and is not a runtime storage representation.
RFC 9112 9.5: `none` means no ownership transfer and no HTTP error. -/
def evaluate (d : Direction) : Action → Option (Result × Direction)
  | .grant n =>
    if d.sealed = false ∧ d.failure = none ∧ d.grant = none ∧
        0 < n ∧ charged d + n ≤ d.capacity ∧ d.nextLease < leaseLimit then
      some (.granted (fresh d) n,
        { d with grant := some (fresh d, n), nextLease := d.nextLease + 1 })
    else none
  | .write l bs =>
    match d.grant with
    | none => none
    | some (token, n) =>
      if token ≠ l then none
      else if d.sealed = true ∨ d.failure ≠ none then
        some (.returned, { d with grant := none })
      else if 0 < bs.length ∧ bs.length ≤ n then
        some (.written,
          { d with grant := none, pending := d.pending ++ bs, accepted := d.accepted ++ bs })
      else none
  | .returnGrant l =>
    match d.grant with
    | none => none
    | some (token, _) =>
      if token = l then some (.returned, { d with grant := none }) else none
  | .data n =>
    if d.failure = none ∧ d.observedEnd = none ∧ d.held = none ∧
        0 < n ∧ n ≤ d.pending.length ∧ d.nextLease < leaseLimit then
      some (.data (fresh d) (d.pending.take n),
        { d with
          pending := d.pending.drop n
          held := some (fresh d, d.pending.take n), nextLease := d.nextLease + 1
          delivered := d.delivered ++ d.pending.take n })
    else none
  | .release l =>
    match d.held with
    | none => none
    | some (token, _) =>
      if token = l then some (.released, { d with held := none }) else none
  | .finish => some (.finished, { d with sealed := true })
  | .pollEnd =>
    if d.observedEnd ≠ none then none
    else match d.failure with
    | some cause => some (.ended (.failed cause), { d with observedEnd := some (.failed cause) })
    | none =>
      if d.sealed = true ∧ d.pending = [] then
        some (.ended .normal, { d with observedEnd := some .normal })
      else none
  | .fail cause =>
    match d.failure with
    | some _ => some (.failed, d)
    | none => some (.failed,
        { d with
          sealed := true, failure := some cause
          abandoned := d.pending ++ d.abandoned, pending := [] })

/-- A finite schedule may stop at any call or ownership boundary. -/
inductive Run : Direction → List (Action × Result) → Direction → Prop where
  | nil (d : Direction) : Run d [] d
  | cons {a b c : Direction} {i : Action} {o : Result} {xs : List (Action × Result)} :
      Step a i o b → Run b xs c → Run a ((i, o) :: xs) c

/-- Released bytes are ghost data only. Live storage includes all outstanding
grants and receive leases, even after shutdown or failure. -/
structure Safe (d : Direction) : Prop where
  bytes : d.accepted = d.delivered ++ d.pending ++ d.abandoned
  memory : charged d ≤ d.capacity
  openSuffix : d.failure = none → d.abandoned = []
  clean : d.observedEnd = some .normal → d.sealed = true ∧ d.accepted = d.delivered
  grantLease : ∀ l n, d.grant = some (l, n) →
    l.incarnation = d.incarnation ∧ l.serial < d.nextLease ∧ 0 < n
  heldLease : ∀ l bs, d.held = some (l, bs) →
    l.incarnation = d.incarnation ∧ l.serial < d.nextLease ∧ bs ≠ []
  distinct : ∀ l n bs, d.grant = some (l, n) → d.held = some (l, bs) → False
  counter : d.nextLease ≤ leaseLimit

/-- Full-duplex directions never share storage or lease namespaces. The owner
must use different incarnations. No action in one direction touches the other.
Graceful connection disposal seals both directions and then waits for every
lease to be returned; an abort is an explicit failure in each direction. -/
structure Pair where
  forward : Direction
  reverse : Direction

def initialPair (incarnation forwardCapacity reverseCapacity : Nat) : Pair :=
  ⟨initial (2 * incarnation) forwardCapacity, initial (2 * incarnation + 1) reverseCapacity⟩

def Directional (a : Action) : Prop := ∀ cause, a ≠ .fail cause

inductive PairStep : Pair → Bool → Action → Result → Pair → Prop where
  | forward {p : Pair} {d : Direction} {a : Action} {o : Result} :
      Directional a → Step p.forward a o d → PairStep p true a o { p with forward := d }
  | reverse {p : Pair} {d : Direction} {a : Action} {o : Result} :
      Directional a → Step p.reverse a o d → PairStep p false a o { p with reverse := d }
  | failure {p : Pair} {f r : Direction} (side : Bool) (cause : Failure) :
      Step p.forward (.fail cause) .failed f → Step p.reverse (.fail cause) .failed r →
      PairStep p side (.fail cause) .failed ⟨f, r⟩

structure PairSafe (p : Pair) : Prop where
  forward : Safe p.forward
  reverse : Safe p.reverse
  separate : p.forward.incarnation ≠ p.reverse.incarnation

inductive PairRun : Pair → List (Bool × Action × Result) → Pair → Prop where
  | nil (p : Pair) : PairRun p [] p
  | cons {p q r : Pair} {side : Bool} {a : Action} {o : Result}
      {xs : List (Bool × Action × Result)} :
      PairStep p side a o q → PairRun q xs r → PairRun p ((side, a, o) :: xs) r

def Retired (d : Direction) : Prop :=
  d.sealed = true ∧ d.pending = [] ∧ d.held = none ∧ d.grant = none ∧ d.observedEnd ≠ none

/-- This is the abstract provider interface. `step` is a relation so arbitrary
legal transport cuts and opportunities are retained. A concrete provider
proves every successful call refines it, refusals preserve ownership, and
under an available opportunity it services the pending demand. Failure is
reported separately from clean receive shutdown. -/
structure Provider (σ : Type) where
  incarnation : Nat
  capacity : Nat
  start : σ
  call : σ → Action → Option (Result × σ)
  relates : σ → Direction → Prop

structure Obligations {σ : Type} (p : Provider σ) : Prop where
  start : p.relates p.start (initial p.incarnation p.capacity)
  step : ∀ st d a o st', p.relates st d → p.call st a = some (o, st') →
    ∃ d', Step d a o d' ∧ p.relates st' d'
  services : ∀ st d a o d', p.relates st d → Step d a o d' →
    ∃ o' st' e, p.call st a = some (o', st') ∧ Step d a o' e ∧ p.relates st' e

end HttpSpec.ByteStream
