module


@[expose] public section

/-!
# The byte-stream service

The duplex service a byte-stream provider (TCP, TLS over TCP, a QUIC stream)
offers the protocol above it, HTTP/1 first. It is one connection incarnation
per provider instance. The provider takes commands from above
(`Command`), hands events up (`Event`), hands bytes and its FIN to the
transport below (`Wire`), and takes what the transport delivers
(`Arrival`). The design is `handoff/http1-design.md`, "Service statement".
This file has no HTTP reassembly and no QUIC stream IDs.

## Protocol meaning

The service boundary is an application contract, not a replacement for the
provider's transport and cryptographic protocol specifications.

| RFC and section | Service meaning | Stated by |
| --- | --- | --- |
| RFC 9293 2.2 | reliable, in-order byte stream, independent of write boundaries | `DirectionSafe`, `State.transmit`, `State.pull` |
| RFC 9293 3.6, 3.9.1.4 | closing the sending direction follows earlier sends and permits continued receiving | `State.seal`, `State.transmit`, `submit_finishWrite_recv` |
| RFC 8446 6.1 | close_notify ends only the sending direction; the underlying transport closing without it cannot certify complete reception | `ReceiveEnd`, `State.receive`, `State.pull` |

`Wire.fin` is the abstract ordered send barrier. A TLS provider implements it
with its required alert before transport shutdown; a TCP provider implements
it with FIN. This service does not equate local transmission or storage
release with remote acknowledgment. Lease admission, busy refusal and
retirement follow the owner's service design and capacity rule, rather than
imposing additional wire requirements on either RFC.

## The boundary

Every boundary operation is one `Action`, recorded at its linearization
point:

* `submit c o`: the user offered command `c` and the provider answered `o`.
  An `invalid` or `closed` answer leaves the command with its owner. The one
  exception is a late `write` after the send half shut: its grant is retired
  and its bytes are not sent (the design: "a late Write or ReturnWrite
  retires its lease exactly once without sending after the barrier").
* `pull e`: the user took event `e` from the provider. Taking it is the
  transfer: a `data` span belongs to the user from here, under its lease.
  Offering an event without the pull transfers nothing.
* `transmit room w`: the transport had room for `room` bytes and took `w`.
* `receive a taken`: the transport offered `a`; `taken` says whether the
  provider took it. Refused bytes stay with the transport.

A trace is the list of actions in order. `State` is the spec state the trace
reaches: the live state (leases, demand, flags) and the two ghost
`DirectionHistory` records. `replay` folds `State.apply` over a trace;
`BoundaryLegal` says no step is refused. An implementation keeps finite live
state and no history: the obligations are about its runs, through their
traces.

## The two directions

`State.send` is our sending direction: `accepted` is what `write` took,
`delivered` what went to the transport. `State.recv` is the receiving
direction: `accepted` is what the provider took from the transport,
`delivered` what the user took in `data` events. The transition relation
enforces the design's rules:

| Rule (design, "Service statement") | Stated by |
| --- | --- |
| a write is accepted only while the send half is open and its grant reserved room; its actual octets are appended; refusal leaves ownership and the trace unchanged | `State.submit`, `submit_invalid` |
| successive nonempty slices are published and delivered; no byte is invented, repeated or skipped; cuts are unrestricted | `State.pull` (`data`), `State.transmit`, `Grows`, `Inv.send`, `Inv.recv` |
| finish seals the accepted sequence; a clean end follows its complete delivery | `State.seal`, `Grows`, `DirectionSafe` |
| closing our write half does not change the other direction | `submit_finishWrite_recv` |
| failure can abandon an undelivered suffix; it cannot retract a delivered prefix, change it, or certify it complete | `State.drop`, `Grows` |
| receive-end status is distinct from later failure; a later failure does not revoke a delivered clean receive end | `Event.ended`, `Event.failed`, `Grows` |
| each handed-out span is retained until its owner releases it; releases are single-use and incarnation-specific | `Lease`, `State.submit` (`releaseRx`, `returnWrite`), `State.Fresh` |
| live bytes, references, notices and promised storage are counted, promised storage once | `State.retained`, `State.promised`, `State.txUsed`, `Inv` |
| graceful shutdown follows earlier writes; abort and failure cancel demand at once; issued grants stay counted until returned; closed does not invalidate live leases | `State.seal`, `State.drop`, `State.pull` (`closed`) |
| the clean-end law holds end to end between two providers over a link that delivers in order and invents nothing | `paired_cleanEnd` |

`Obligations.leases` additionally forbids reissuing a retired lease identity
within the incarnation: live-table freshness alone would allow a stale
release to alias a later span. `Obligations.retirement` removes terminal
instances once their ownership obligations have ended.

## Capacity

The provider's storage is trusted configuration (`Config.budget`,
`Config.rxSlots`, `Config.txSlots`), unlimited in the spec. What the peer can
make grow is bounded at the provider's own refusal: it takes arriving bytes
only while they fit (`State.receive`); transport flow control is its own
business. What the user can make grow is bounded by grants and receive
slots: a write needs a grant that reserved its room, a `data` event needs a
free receive slot, and the user holds at most one write demand.

## What an implementation proves

`Obligations`: from every trusted configuration it starts
(`initial`); every call returns (`total`); every run's trace is legal
(`safety`); retained plus promised storage stays within the budget
(`memory`); and it does the work the spec allows (`progress`): it offers an
event whenever one may be offered, sends whenever the transport has room and
something may be sent, and takes every arrival that fits.
-/

namespace ByteStream.Service

/-- Bytes as a mathematical list. -/
abbrev Bytes := List UInt8

/-! ## Boundary items -/

/-- A lease names one handed-out span or write grant of one incarnation. -/
structure Lease where
  incarnation : Nat
  id : Nat
deriving DecidableEq, Repr

/-- Commands from the user above. -/
inductive Command where
  /-- Ask for a write grant of at most `maximum` bytes. -/
  | requestWrite (maximum : Nat)
  /-- Write `span` under the grant `grant`. -/
  | write (span : Bytes) (grant : Lease)
  /-- Give back an unused grant. -/
  | returnWrite (grant : Lease)
  /-- Release a received span. -/
  | releaseRx (lease : Lease)
  /-- Shut our send half after every byte written so far. -/
  | finishWrite
  /-- Finish writing, then dispose of the connection. -/
  | close
  /-- Destroy the connection now. -/
  | abort
deriving DecidableEq, Repr

/-- How the receiving direction ended. -/
inductive ReceiveEnd where
  /-- The peer finished cleanly: TCP FIN, or TLS close_notify. -/
  | normal
  /-- It ended without proof of a clean end, such as TCP FIN under TLS
  without close_notify (RFC 8446 section 6.1). -/
  | truncated
deriving DecidableEq, Repr

/-- A transport failure. The provider's typed cause; this package does not
interpret it. -/
structure Failure where
  code : Nat
deriving DecidableEq, Repr

/-- Events to the user above. -/
inductive Event where
  /-- Received bytes, retained under `lease` until `releaseRx`. -/
  | data (span : Bytes) (lease : Lease)
  /-- Room for at most `capacity` bytes, reserved under `lease`. -/
  | writeGrant (lease : Lease) (capacity : Nat)
  /-- The receiving direction ended, after all its bytes. -/
  | ended (e : ReceiveEnd)
  /-- The transport failed. -/
  | failed (f : Failure)
  /-- A written span left the provider's storage. This is not an ACK. -/
  | writeReleased (lease : Lease)
  /-- Every written byte and the FIN went to the transport. -/
  | writeFinished
  /-- The connection is closed. Live leases stay live. -/
  | closed
deriving DecidableEq, Repr

/-- The provider's answer to a command. A second pending demand is busy;
the caller retains it and may retry after the first demand is serviced. -/
inductive Outcome where
  | accepted
  | busy
  | invalid
  | closed
deriving DecidableEq, Repr

/-- What the provider hands the transport. -/
inductive Wire where
  | bytes (b : Bytes)
  | fin
deriving DecidableEq, Repr

/-- What the transport hands the provider. -/
inductive Arrival where
  | bytes (b : Bytes)
  | peerEnd (e : ReceiveEnd)
  | fail (f : Failure)
deriving DecidableEq, Repr

/-- One boundary operation at its linearization point. -/
inductive Action where
  | submit (c : Command) (o : Outcome)
  | pull (e : Event)
  | transmit (room : Nat) (w : Wire)
  | receive (a : Arrival) (taken : Bool)
deriving DecidableEq, Repr

/-- Trusted configuration of one provider instance. -/
structure Config where
  /-- This instance's incarnation: leases of others are invalid here. -/
  incarnation : Nat
  /-- Storage in bytes: unsent, buffered and leased bytes, and promised grants. -/
  budget : Nat
  /-- Receive handles: received spans the user may hold at once. -/
  rxSlots : Nat
  /-- Write slots: grants, unsent writes and pending release notices. -/
  txSlots : Nat
deriving DecidableEq, Repr

/-! ## The ghost history of one direction -/

/-- One direction's history: what the sending side took, what the receiving
side's consumer took, where the sequence was sealed, and how it ended. -/
structure DirectionHistory where
  accepted : Bytes
  delivered : Bytes
  finishAt : Option Nat
  cleanEnd : Bool
  failed : Bool
deriving DecidableEq, Repr

/-- The state invariant of one direction. -/
def DirectionSafe (d : DirectionHistory) : Prop :=
  d.delivered <+: d.accepted ∧
  (∀ n, d.finishAt = some n → n = d.accepted.length) ∧
  (d.cleanEnd = true → d.finishAt = some d.delivered.length)

/-- How one step may change a direction: bytes are only appended, a seal is
kept and freezes the accepted sequence, a clean end and an abandonment are
never undone. -/
def Grows (d d' : DirectionHistory) : Prop :=
  d.accepted <+: d'.accepted ∧
  d.delivered <+: d'.delivered ∧
  (∀ n, d.finishAt = some n → d'.finishAt = some n ∧ d'.accepted = d.accepted) ∧
  (d.cleanEnd = true → d'.cleanEnd = true) ∧
  (d.failed = true → d'.failed = true)

/-- An empty direction. -/
def DirectionHistory.empty : DirectionHistory := ⟨[], [], none, false, false⟩

/-- Give up what is not yet delivered, unless the direction ended cleanly. -/
def DirectionHistory.abandon (d : DirectionHistory) : DirectionHistory :=
  if d.cleanEnd then d else { d with failed := true }

/-! ## Lease tables -/

/-- The value under `id` and the table without that entry. -/
def extract (id : Nat) : List (Nat × Nat) → Option (Nat × List (Nat × Nat))
  | [] => none
  | (k, v) :: rest =>
    if k = id then some (v, rest) else (extract id rest).map fun r => (r.1, (k, v) :: r.2)

/-- The sum of a table's values. -/
def sizes : List (Nat × Nat) → Nat
  | [] => 0
  | (_, v) :: rest => v + sizes rest

/-- Split writes, each with the offset just past its last byte, into those
still unsent once `d` bytes went out and the leases of those now released. -/
def settle (d : Nat) : List (Nat × Nat) → List (Nat × Nat) × List Nat
  | [] => ([], [])
  | (k, e) :: rest =>
    if e ≤ d then ((settle d rest).1, k :: (settle d rest).2)
    else ((k, e) :: (settle d rest).1, (settle d rest).2)

/-! ## The spec state -/

/-- Our sending direction. -/
structure Send where
  hist : DirectionHistory
  /-- The maximum of the user's unsatisfied write demand. -/
  demand : Option Nat
  /-- Unused grants: lease id and capacity. -/
  grants : List (Nat × Nat)
  /-- Accepted writes not yet released: lease id and the offset past their end. -/
  writes : List (Nat × Nat)
  /-- Write leases released and not yet reported. -/
  released : List Nat
  /-- `writeFinished` was taken. -/
  reported : Bool
deriving DecidableEq, Repr

/-- The receiving direction. -/
structure Receive where
  hist : DirectionHistory
  /-- Received spans the user holds: lease id and length. -/
  leases : List (Nat × Nat)
  /-- How the transport said the direction ended. -/
  peerEnd : Option ReceiveEnd
  /-- `ended` was taken. -/
  reported : Bool
deriving DecidableEq, Repr

/-- The provider instance as the spec sees it. -/
structure State where
  send : Send
  recv : Receive
  /-- `close` was accepted. -/
  closing : Bool
  /-- `abort` was accepted. -/
  aborted : Bool
  /-- The transport failure, if one came. -/
  failure : Option Failure
  /-- `failed` was taken. -/
  failureReported : Bool
  /-- `closed` was taken. -/
  closed : Bool
deriving DecidableEq, Repr

/-- A new instance. -/
def State.initial : State :=
  ⟨⟨.empty, none, [], [], [], false⟩, ⟨.empty, [], none, false⟩, false, false, none, false, false⟩

/-- The send half is shut: finished, aborted, failed or closed. -/
def State.shut (s : State) : Bool :=
  s.send.hist.finishAt.isSome || s.aborted || s.failure.isSome || s.closed

/-- The receiving direction still takes bytes. -/
def State.recvOpen (s : State) : Bool :=
  s.recv.peerEnd.isNone && !s.recv.hist.failed && !s.aborted && s.failure.isNone && !s.closed

/-- Bytes a direction holds between its two ends: accepted and not yet
delivered, unless abandoned. -/
def DirectionHistory.held (d : DirectionHistory) : Nat :=
  if d.failed then 0 else d.accepted.length - d.delivered.length

/-- Bytes the provider retains: unsent, buffered, and handed up under a live lease. -/
def State.retained (s : State) : Nat :=
  s.send.hist.held + s.recv.hist.held + sizes s.recv.leases

/-- Storage promised to unused grants. Counted once: a write moves its bytes
from here to `retained` and frees the rest. -/
def State.promised (s : State) : Nat := sizes s.send.grants

/-- Write slots in use: grants, unsent writes and pending release notices. -/
def State.txUsed (s : State) : Nat :=
  s.send.grants.length + s.send.writes.length + s.send.released.length

/-- Every live lease id. -/
def State.liveIds (s : State) : List Nat :=
  s.send.grants.map Prod.fst ++ s.send.writes.map Prod.fst ++ s.send.released ++
    s.recv.leases.map Prod.fst

/-- A lease id not outstanding. A new lease never reuses an outstanding one. -/
def State.Fresh (s : State) (id : Nat) : Prop := id ∉ s.liveIds

instance (s : State) (id : Nat) : Decidable (s.Fresh id) :=
  inferInstanceAs (Decidable (id ∉ s.liveIds))

/-- Seal the accepted sequence and cancel the write demand. Idempotent. -/
def State.seal (s : State) : State :=
  { s with send := { s.send with
      demand := none
      hist := { s.send.hist with
        finishAt := some (s.send.hist.finishAt.getD s.send.hist.accepted.length) } } }

/-- Abort or failure: cancel the demand, abandon both undelivered suffixes,
release every unsent write. Issued grants stay counted until returned. -/
def State.drop (s : State) : State :=
  { s with
    send := { s.send with
      hist := s.send.hist.abandon
      demand := none
      writes := []
      released := s.send.released ++ s.send.writes.map Prod.fst }
    recv := { s.recv with hist := s.recv.hist.abandon } }

/-! ## Transitions -/

/-- The answer to a command and the state after. Commands are deterministic. -/
def State.submit (cfg : Config) (s : State) : Command → Outcome × State
  | .requestWrite m =>
    if s.shut then (.closed, s)
    else if s.send.demand.isSome ∨ m = 0 then (if m = 0 then .invalid else .busy, s)
    else (.accepted, { s with send := { s.send with demand := some m } })
  | .write span g =>
    if g.incarnation ≠ cfg.incarnation then (.invalid, s) else
    match extract g.id s.send.grants with
    | none => (.invalid, s)
    | some (cap, rest) =>
      if span = [] ∨ cap < span.length then (.invalid, s)
      else if s.shut then (.closed, { s with send := { s.send with grants := rest } })
      else (.accepted, { s with send := { s.send with
        grants := rest
        writes := s.send.writes ++ [(g.id, s.send.hist.accepted.length + span.length)]
        hist := { s.send.hist with accepted := s.send.hist.accepted ++ span } } })
  | .returnWrite g =>
    if g.incarnation ≠ cfg.incarnation then (.invalid, s) else
    match extract g.id s.send.grants with
    | none => (.invalid, s)
    | some (_, rest) => (.accepted, { s with send := { s.send with grants := rest } })
  | .releaseRx l =>
    if l.incarnation ≠ cfg.incarnation then (.invalid, s) else
    match extract l.id s.recv.leases with
    | none => (.invalid, s)
    | some (_, rest) => (.accepted, { s with recv := { s.recv with leases := rest } })
  | .finishWrite =>
    if s.aborted ∨ s.failure.isSome ∨ s.closed then (.closed, s) else (.accepted, s.seal)
  | .close =>
    if s.closed then (.closed, s)
    else (.accepted, { (if s.aborted ∨ s.failure.isSome then s else s.seal) with closing := true })
  | .abort =>
    if s.closed then (.closed, s) else (.accepted, { s.drop with aborted := true })

/-- The state after the user takes event `e`, if `e` may be offered. -/
def State.pull (cfg : Config) (s : State) : Event → Option State
  | .writeGrant l cap =>
    match s.send.demand with
    | none => none
    | some m =>
      if l.incarnation = cfg.incarnation ∧ s.Fresh l.id ∧ s.shut = false ∧ 0 < cap ∧ cap ≤ m ∧
          s.retained + s.promised + cap ≤ cfg.budget ∧ s.txUsed < cfg.txSlots then
        some { s with send := { s.send with demand := none, grants := s.send.grants ++ [(l.id, cap)] } }
      else none
  | .writeReleased l =>
    if l.incarnation = cfg.incarnation ∧ l.id ∈ s.send.released then
      some { s with send := { s.send with released := s.send.released.erase l.id } }
    else none
  | .data b l =>
    if l.incarnation = cfg.incarnation ∧ s.Fresh l.id ∧ s.recv.hist.failed = false ∧ b ≠ [] ∧
        b.isPrefixOf (s.recv.hist.accepted.drop s.recv.hist.delivered.length) = true ∧
        s.recv.leases.length < cfg.rxSlots then
      some { s with recv := { s.recv with
        hist := { s.recv.hist with delivered := s.recv.hist.delivered ++ b }
        leases := s.recv.leases ++ [(l.id, b.length)] } }
    else none
  | .ended e =>
    if s.recv.peerEnd = some e ∧ s.recv.reported = false ∧ s.recv.hist.failed = false ∧
        s.recv.hist.delivered.length = s.recv.hist.accepted.length then
      some { s with recv := { s.recv with
        reported := true
        hist := match e with
          | .normal => { s.recv.hist with cleanEnd := true }
          | .truncated => { s.recv.hist with failed := true } } }
    else none
  | .failed f =>
    if s.failure = some f ∧ s.failureReported = false then some { s with failureReported := true }
    else none
  | .writeFinished =>
    if s.send.hist.cleanEnd = true ∧ s.send.reported = false then
      some { s with send := { s.send with reported := true } }
    else none
  | .closed =>
    if s.closed = false ∧
        (s.aborted = true ∨ (s.failure.isSome ∧ s.failureReported = true) ∨
          (s.closing = true ∧ s.send.reported = true)) then
      some { s with closed := true, recv := { s.recv with hist := s.recv.hist.abandon } }
    else none

/-- The state after the transport, with room for `room` bytes, takes `w`. -/
def State.transmit (s : State) (room : Nat) : Wire → Option State
  | .bytes b =>
    if s.send.hist.failed = false ∧ b ≠ [] ∧ b.length ≤ room ∧
        b.isPrefixOf (s.send.hist.accepted.drop s.send.hist.delivered.length) = true then
      some { s with send := { s.send with
        hist := { s.send.hist with delivered := s.send.hist.delivered ++ b }
        writes := (settle (s.send.hist.delivered.length + b.length) s.send.writes).1
        released := s.send.released ++ (settle (s.send.hist.delivered.length + b.length) s.send.writes).2 } }
    else none
  | .fin =>
    if s.send.hist.failed = false ∧ s.send.hist.cleanEnd = false ∧
        s.send.hist.finishAt = some s.send.hist.delivered.length then
      some { s with send := { s.send with hist := { s.send.hist with cleanEnd := true } } }
    else none

/-- The state after the transport offers `a` and the provider takes it or
not. Bytes may be refused; an end or a failure is always taken, and ignored
once the direction or the connection is over. -/
def State.receive (cfg : Config) (s : State) : Arrival → Bool → Option State
  | .bytes _, false => some s
  | .bytes b, true =>
    if s.recvOpen = true ∧ s.retained + s.promised + b.length ≤ cfg.budget then
      some { s with recv := { s.recv with
        hist := { s.recv.hist with accepted := s.recv.hist.accepted ++ b } } }
    else none
  | .peerEnd e, true =>
    some (if s.recvOpen then
      { s with recv := { s.recv with
        peerEnd := some e
        hist := { s.recv.hist with
          finishAt := match e with
            | .normal => some s.recv.hist.accepted.length
            | .truncated => none } } }
    else s)
  | .fail f, true =>
    some (if s.failure.isSome ∨ s.aborted ∨ s.closed then s else { s.drop with failure := some f })
  | .peerEnd _, false => none
  | .fail _, false => none

/-- One boundary step, if legal. -/
def State.apply (cfg : Config) (s : State) : Action → Option State
  | .submit c o => if (s.submit cfg c).1 = o then some (s.submit cfg c).2 else none
  | .pull e => s.pull cfg e
  | .transmit room w => s.transmit room w
  | .receive a t => s.receive cfg a t

/-- The state a trace reaches, if every step is legal. -/
def replay (cfg : Config) (tr : List Action) : Option State :=
  tr.foldlM (State.apply cfg) State.initial

/-- No step of the trace is refused. -/
def BoundaryLegal (cfg : Config) (tr : List Action) : Prop := (replay cfg tr).isSome

/-- Lease identities issued by successful boundary transfers. Returning a
lease does not make its identity available for another transfer. -/
def issued (tr : List Action) : List Lease := tr.filterMap fun a =>
  match a with
  | .pull (.data _ l) | .pull (.writeGrant l _) => some l
  | _ => none

/-- Closed state can leave its owner's table once every ownership obligation
has ended. The closed event alone cannot revoke a grant or receive lease. -/
def State.Retirable (s : State) : Prop := s.closed = true ∧ s.liveIds = []

instance (s : State) : Decidable s.Retirable := inferInstanceAs (Decidable (_ ∧ _))

theorem replay_append (cfg : Config) (tr : List Action) (a : Action) :
    replay cfg (tr ++ [a]) = (replay cfg tr).bind fun s => s.apply cfg a := by
  simp [replay, List.foldlM_append]

/-! ## What every legal trace keeps -/

/-- What every reachable spec state satisfies. -/
structure Inv (cfg : Config) (s : State) : Prop where
  send : DirectionSafe s.send.hist
  recv : DirectionSafe s.recv.hist
  /-- The receiving sequence is sealed exactly by a normal end. -/
  recvFinish : s.recv.hist.finishAt =
    match s.recv.peerEnd with
    | some .normal => some s.recv.hist.accepted.length
    | _ => none
  /-- Unsent bytes are abandoned only once the send half shut. -/
  sendFailed : s.send.hist.failed = true → s.shut = true
  memory : s.retained + s.promised ≤ cfg.budget
  rx : s.recv.leases.length ≤ cfg.rxSlots
  tx : s.txUsed ≤ cfg.txSlots

theorem extract_some {id : Nat} : ∀ {l : List (Nat × Nat)} {v rest},
    extract id l = some (v, rest) → sizes l = v + sizes rest ∧ l.length = rest.length + 1
  | [], _, _, h => by simp [extract] at h
  | (k, w) :: l, v, rest, h => by
    unfold extract at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [sizes]
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨v', r'⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      have := extract_some h1
      simp [sizes]; omega

theorem sizes_append : ∀ (l m : List (Nat × Nat)), sizes (l ++ m) = sizes l + sizes m
  | [], m => by simp [sizes]
  | (k, v) :: l, m => by simp [sizes, sizes_append l m]; omega

theorem settle_length (d : Nat) : ∀ l : List (Nat × Nat),
    (settle d l).1.length + (settle d l).2.length = l.length
  | [] => by simp [settle]
  | (k, e) :: l => by
    have := settle_length d l
    unfold settle; split <;> simp <;> omega

theorem prefix_of_isPrefixOf {d b a : Bytes} (hd : d <+: a)
    (hb : b.isPrefixOf (a.drop d.length) = true) : d ++ b <+: a := by
  rw [List.isPrefixOf_iff_prefix] at hb
  obtain ⟨t, rfl⟩ := hd
  simp only [List.drop_left] at hb
  obtain ⟨u, rfl⟩ := hb
  exact ⟨u, by simp⟩

theorem prefix_length {d a : Bytes} (h : d <+: a) : d.length ≤ a.length := h.length_le

theorem eq_of_prefix_of_length {d a : Bytes} (h : d <+: a) (hl : a.length ≤ d.length) : d = a :=
  h.eq_of_length (Nat.le_antisymm h.length_le hl)

theorem DirectionHistory.abandon_safe {d : DirectionHistory} (h : DirectionSafe d) :
    DirectionSafe d.abandon := by
  unfold DirectionHistory.abandon; split
  · exact h
  · exact ⟨h.1, h.2.1, fun hc => by simp_all⟩

theorem DirectionHistory.grows_abandon (d : DirectionHistory) : Grows d d.abandon := by
  unfold DirectionHistory.abandon Grows; split
  · exact ⟨List.prefix_refl _, List.prefix_refl _, fun n h => ⟨h, rfl⟩, id, id⟩
  · exact ⟨List.prefix_refl _, List.prefix_refl _, fun n h => ⟨h, rfl⟩, id, fun _ => rfl⟩

theorem DirectionHistory.grows_refl (d : DirectionHistory) : Grows d d :=
  ⟨List.prefix_refl _, List.prefix_refl _, fun _ h => ⟨h, rfl⟩, id, id⟩

theorem Grows.trans {a b c : DirectionHistory} (h : Grows a b) (h' : Grows b c) : Grows a c :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1,
    fun n hn => ⟨(h'.2.2.1 n (h.2.2.1 n hn).1).1, (h'.2.2.1 n (h.2.2.1 n hn).1).2.trans (h.2.2.1 n hn).2⟩,
    fun hc => h'.2.2.2.1 (h.2.2.2.1 hc), fun hf => h'.2.2.2.2 (h.2.2.2.2 hf)⟩

theorem DirectionHistory.held_abandon_le (d : DirectionHistory) : d.abandon.held ≤ d.held := by
  unfold DirectionHistory.held DirectionHistory.abandon; split <;> simp_all

theorem Inv.initial (cfg : Config) : Inv cfg State.initial := by
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp [State.initial, DirectionSafe, DirectionHistory.empty, State.retained, State.promised,
      DirectionHistory.held, sizes, State.txUsed]

/-- While the send half is open its sequence is not sealed, ended or abandoned. -/
theorem Inv.open_send {cfg : Config} {s : State} (h : Inv cfg s) (hs : s.shut = false) :
    s.send.hist.finishAt = none ∧ s.send.hist.cleanEnd = false ∧ s.send.hist.failed = false := by
  have hf : s.send.hist.finishAt = none := by
    cases hfin : s.send.hist.finishAt
    · rfl
    · simp [State.shut, hfin] at hs
  refine ⟨hf, ?_, ?_⟩
  · cases hc : s.send.hist.cleanEnd
    · rfl
    · have := h.send.2.2 hc; simp_all
  · cases hc : s.send.hist.failed
    · rfl
    · have := h.sendFailed hc; simp_all

/-- While the receiving direction is open its sequence is not sealed, ended or abandoned. -/
theorem Inv.open_recv {cfg : Config} {s : State} (h : Inv cfg s) (ho : s.recvOpen = true) :
    s.recv.peerEnd = none ∧ s.recv.hist.finishAt = none ∧ s.recv.hist.cleanEnd = false ∧
      s.recv.hist.failed = false := by
  simp only [State.recvOpen, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at ho
  have hp := ho.1.1.1.1
  have hf : s.recv.hist.finishAt = none := by rw [h.recvFinish, hp]
  refine ⟨hp, hf, ?_, ho.1.1.1.2⟩
  cases hc : s.recv.hist.cleanEnd
  · rfl
  · have := h.recv.2.2 hc; simp_all

/-- A slice taken from what is not yet delivered extends the delivered prefix. -/
theorem DirectionSafe.extend {d : DirectionHistory} (h : DirectionSafe d) {b : Bytes} (hb0 : b ≠ [])
    (hb : b.isPrefixOf (d.accepted.drop d.delivered.length) = true) :
    DirectionSafe { d with delivered := d.delivered ++ b } ∧
      (d.delivered ++ b).length ≤ d.accepted.length := by
  have hp := prefix_of_isPrefixOf h.1 hb
  refine ⟨⟨hp, h.2.1, fun hc => ?_⟩, hp.length_le⟩
  exfalso
  have h1 := h.2.1 _ (h.2.2 hc)
  have := hp.length_le
  simp only [List.length_append] at this
  have : b.length ≠ 0 := by simpa using hb0
  omega

theorem Inv.seal {cfg : Config} {s : State} (h : Inv cfg s) : Inv cfg s.seal := by
  have hs := h.send
  refine ⟨⟨hs.1, ?_, ?_⟩, h.recv, h.recvFinish, fun _ => by simp [State.shut, State.seal],
    h.memory, h.rx, h.tx⟩
  · intro n hn
    simp only [State.seal, Option.some.injEq] at hn
    cases hf : s.send.hist.finishAt with
    | none => simp [hf] at hn; exact hn.symm
    | some m => simp [hf] at hn; rw [← hn]; exact hs.2.1 m hf
  · intro hc
    simp [State.seal, hs.2.2 hc]

theorem Inv.drop {cfg : Config} {s : State} (h : Inv cfg s) (t : State) (hs : t.send = s.drop.send)
    (hr : t.recv = s.drop.recv) (shut : t.shut = true) : Inv cfg t := by
  have hsd := DirectionHistory.held_abandon_le s.send.hist
  have hrd := DirectionHistory.held_abandon_le s.recv.hist
  refine ⟨?_, ?_, ?_, fun _ => shut, ?_, ?_, ?_⟩
  · rw [hs]; exact DirectionHistory.abandon_safe h.send
  · rw [hr]; exact DirectionHistory.abandon_safe h.recv
  · rw [hr]; have := h.recvFinish
    simp only [State.drop, DirectionHistory.abandon]; split <;> simp_all
  · have := h.memory
    simp only [State.retained, State.promised, hs, hr, State.drop] at *
    omega
  · rw [hr]; exact h.rx
  · have := h.tx
    simp only [State.txUsed, hs, State.drop, List.length_append, List.length_map, List.length_nil] at *
    omega

theorem Inv.submit {cfg : Config} {s : State} (h : Inv cfg s) (c : Command) :
    Inv cfg (s.submit cfg c).2 := by
  cases c with
  | requestWrite m =>
    simp only [State.submit]
    split
    · exact h
    · split
      · exact h
      · exact ⟨h.send, h.recv, h.recvFinish, h.sendFailed, h.memory, h.rx, h.tx⟩
  | write span g =>
    simp only [State.submit]
    split
    · exact h
    split
    · exact h
    rename_i cap rest hx
    obtain ⟨hsz, hlen⟩ := extract_some hx
    split
    · exact h
    rename_i hspan
    split
    · refine ⟨h.send, h.recv, h.recvFinish, h.sendFailed, ?_, h.rx, ?_⟩
      · have := h.memory; simp only [State.retained, State.promised] at this ⊢; omega
      · have := h.tx; simp only [State.txUsed] at this ⊢; omega
    · rename_i hshut
      obtain ⟨hfin, hclean, hfail⟩ := h.open_send (by simpa using hshut)
      have hp := h.send.1
      refine ⟨⟨hp.trans (List.prefix_append _ _), by simp [hfin], by simp [hclean]⟩, h.recv,
        h.recvFinish, ?_, ?_, h.rx, ?_⟩
      · simp [hfail]
      · have := h.memory
        have := hp.length_le
        simp only [not_or, Nat.not_lt] at hspan
        simp only [State.retained, State.promised, DirectionHistory.held, hfail,
          List.length_append] at *
        simp only [Bool.false_eq_true, ↓reduceIte] at *
        omega
      · have := h.tx; simp only [State.txUsed, List.length_append, List.length_singleton] at *; omega
  | returnWrite g =>
    simp only [State.submit]
    split
    · exact h
    split
    · exact h
    rename_i cap rest hx
    obtain ⟨hsz, hlen⟩ := extract_some hx
    refine ⟨h.send, h.recv, h.recvFinish, h.sendFailed, ?_, h.rx, ?_⟩
    · have := h.memory; simp only [State.retained, State.promised] at this ⊢; omega
    · have := h.tx; simp only [State.txUsed] at this ⊢; omega
  | releaseRx l =>
    simp only [State.submit]
    split
    · exact h
    split
    · exact h
    rename_i cap rest hx
    obtain ⟨hsz, hlen⟩ := extract_some hx
    refine ⟨h.send, h.recv, h.recvFinish, h.sendFailed, ?_, ?_, h.tx⟩
    · have := h.memory; simp only [State.retained, State.promised] at this ⊢; omega
    · have := h.rx; simp only at this ⊢; omega
  | finishWrite =>
    simp only [State.submit]
    split
    · exact h
    · exact h.seal
  | close =>
    simp only [State.submit]
    split
    · exact h
    · split
      · exact ⟨h.send, h.recv, h.recvFinish, h.sendFailed, h.memory, h.rx, h.tx⟩
      · have h' := h.seal
        exact ⟨h'.send, h'.recv, h'.recvFinish, h'.sendFailed, h'.memory, h'.rx, h'.tx⟩
  | abort =>
    simp only [State.submit]
    split
    · exact h
    · exact h.drop _ rfl rfl (by simp [State.shut])

theorem Inv.pull {cfg : Config} {s s' : State} (h : Inv cfg s) (e : Event)
    (he : s.pull cfg e = some s') : Inv cfg s' := by
  cases e with
  | writeGrant l cap =>
    simp only [State.pull] at he
    split at he
    · cases he
    split at he
    · rename_i hc
      simp only [Option.some.injEq] at he; subst he
      obtain ⟨-, -, -, -, -, hmem, htx⟩ := hc
      refine ⟨h.send, h.recv, h.recvFinish, h.sendFailed, ?_, h.rx, ?_⟩
      · simp only [State.retained, State.promised, sizes_append, sizes] at *; omega
      · simp only [State.txUsed, List.length_append, List.length_singleton] at *; omega
    · cases he
  | writeReleased l =>
    simp only [State.pull] at he
    split at he
    · rename_i hc
      simp only [Option.some.injEq] at he; subst he
      refine ⟨h.send, h.recv, h.recvFinish, h.sendFailed, h.memory, h.rx, ?_⟩
      have := h.tx
      simp only [State.txUsed, List.length_erase_of_mem hc.2] at *
      have : 0 < s.send.released.length := List.length_pos_of_mem hc.2
      omega
    · cases he
  | data b l =>
    simp only [State.pull] at he
    split at he
    · rename_i hc
      simp only [Option.some.injEq] at he; subst he
      obtain ⟨-, -, hfail, hb0, hb, hrx⟩ := hc
      obtain ⟨hsafe, hlen⟩ := h.recv.extend hb0 hb
      refine ⟨h.send, hsafe, h.recvFinish, h.sendFailed, ?_, ?_, h.tx⟩
      · have := h.memory
        simp only [List.length_append] at hlen
        simp only [State.retained, State.promised, DirectionHistory.held, hfail, sizes_append,
          sizes, List.length_append] at *
        simp only [Bool.false_eq_true, ↓reduceIte] at *
        omega
      · simp only [List.length_append, List.length_singleton]; omega
    · cases he
  | ended e =>
    simp only [State.pull] at he
    split at he
    · rename_i hc
      simp only [Option.some.injEq] at he; subst he
      obtain ⟨hpe, -, hfail, hlen⟩ := hc
      have hr := h.recv
      cases e with
      | normal =>
        refine ⟨h.send, ⟨hr.1, hr.2.1, fun _ => ?_⟩, h.recvFinish, h.sendFailed, h.memory, h.rx, h.tx⟩
        have := h.recvFinish
        simp only [hpe] at this
        simp only; rw [this, hlen]
      | truncated =>
        refine ⟨h.send, ⟨hr.1, hr.2.1, hr.2.2⟩, h.recvFinish, h.sendFailed, ?_, h.rx, h.tx⟩
        have := h.memory
        simp only [State.retained, State.promised, DirectionHistory.held] at *
        simp only [↓reduceIte] at *
        omega
    · cases he
  | failed f =>
    simp only [State.pull] at he
    split at he
    · simp only [Option.some.injEq] at he; subst he
      exact ⟨h.send, h.recv, h.recvFinish, h.sendFailed, h.memory, h.rx, h.tx⟩
    · cases he
  | writeFinished =>
    simp only [State.pull] at he
    split at he
    · simp only [Option.some.injEq] at he; subst he
      exact ⟨h.send, h.recv, h.recvFinish, h.sendFailed, h.memory, h.rx, h.tx⟩
    · cases he
  | closed =>
    simp only [State.pull] at he
    split at he
    · simp only [Option.some.injEq] at he; subst he
      have hrd := DirectionHistory.held_abandon_le s.recv.hist
      refine ⟨h.send, DirectionHistory.abandon_safe h.recv, ?_, fun _ => by simp [State.shut], ?_,
        h.rx, h.tx⟩
      · have := h.recvFinish
        simp only [DirectionHistory.abandon]; split <;> simp_all
      · have := h.memory
        simp only [State.retained, State.promised] at *
        omega
    · cases he

theorem Inv.transmit {cfg : Config} {s s' : State} (h : Inv cfg s) (room : Nat) (w : Wire)
    (hw : s.transmit room w = some s') : Inv cfg s' := by
  cases w with
  | bytes b =>
    simp only [State.transmit] at hw
    split at hw
    · rename_i hc
      simp only [Option.some.injEq] at hw; subst hw
      obtain ⟨hfail, hb0, -, hb⟩ := hc
      obtain ⟨hsafe, hlen⟩ := h.send.extend hb0 hb
      have hset := settle_length (s.send.hist.delivered.length + b.length) s.send.writes
      refine ⟨hsafe, h.recv, h.recvFinish, h.sendFailed, ?_, h.rx, ?_⟩
      · have := h.memory
        simp only [List.length_append] at hlen
        simp only [State.retained, State.promised, DirectionHistory.held, hfail,
          List.length_append] at *
        simp only [Bool.false_eq_true, ↓reduceIte] at *
        omega
      · have := h.tx
        simp only [State.txUsed, List.length_append] at *
        omega
    · cases hw
  | fin =>
    simp only [State.transmit] at hw
    split at hw
    · rename_i hc
      simp only [Option.some.injEq] at hw; subst hw
      obtain ⟨-, -, hfin⟩ := hc
      have hs := h.send
      exact ⟨⟨hs.1, hs.2.1, fun _ => hfin⟩, h.recv, h.recvFinish, h.sendFailed, h.memory, h.rx, h.tx⟩
    · cases hw

theorem Inv.receive {cfg : Config} {s s' : State} (h : Inv cfg s) (a : Arrival) (t : Bool)
    (ha : s.receive cfg a t = some s') : Inv cfg s' := by
  cases a with
  | bytes b =>
    cases t with
    | false =>
      simp only [State.receive, Option.some.injEq] at ha; subst ha; exact h
    | true =>
      simp only [State.receive] at ha
      split at ha
      · rename_i hc
        simp only [Option.some.injEq] at ha; subst ha
        obtain ⟨ho, hmem⟩ := hc
        obtain ⟨hpe, hfin, hclean, hfail⟩ := h.open_recv ho
        have hr := h.recv
        refine ⟨h.send, ⟨hr.1.trans (List.prefix_append _ _), by simp [hfin], by simp [hclean]⟩,
          ?_, h.sendFailed, ?_, h.rx, h.tx⟩
        · simp [hpe, hfin]
        · have := hr.1.length_le
          simp only [State.retained, State.promised, DirectionHistory.held, hfail,
            List.length_append] at *
          simp only [Bool.false_eq_true, ↓reduceIte] at *
          omega
      · cases ha
  | peerEnd e =>
    cases t with
    | false => simp [State.receive] at ha
    | true =>
      simp only [State.receive, Option.some.injEq] at ha; subst ha
      split
      · rename_i ho
        obtain ⟨hpe, hfin, hclean, hfail⟩ := h.open_recv ho
        have hr := h.recv
        refine ⟨h.send, ⟨hr.1, ?_, by simp [hclean]⟩, ?_, h.sendFailed, h.memory, h.rx, h.tx⟩
        · intro n hn; cases e <;> simp_all
        · cases e <;> simp
      · exact h
  | fail f =>
    cases t with
    | false => simp [State.receive] at ha
    | true =>
      simp only [State.receive, Option.some.injEq] at ha; subst ha
      split
      · exact h
      · exact h.drop _ rfl rfl (by simp [State.shut])

/-- Every legal step keeps the invariant. -/
theorem Inv.apply {cfg : Config} {s s' : State} (h : Inv cfg s) (a : Action)
    (ha : s.apply cfg a = some s') : Inv cfg s' := by
  cases a with
  | submit c o =>
    simp only [State.apply] at ha
    split at ha
    · simp only [Option.some.injEq] at ha; subst ha; exact h.submit c
    · cases ha
  | pull e => exact h.pull e ha
  | transmit room w => exact h.transmit room w ha
  | receive a t => exact h.receive a t ha

theorem foldlM_cons_some {cfg : Config} {a : Action} {tr : List Action} {s0 s : State}
    (h : (a :: tr).foldlM (State.apply cfg) s0 = some s) :
    ∃ s1, s0.apply cfg a = some s1 ∧ tr.foldlM (State.apply cfg) s1 = some s := by
  rw [List.foldlM_cons] at h
  cases h1 : State.apply cfg s0 a with
  | none => simp [h1] at h
  | some s1 => exact ⟨s1, rfl, by simpa [h1] using h⟩

theorem Inv.foldlM {cfg : Config} : ∀ {tr : List Action} {s0 s : State},
    Inv cfg s0 → tr.foldlM (State.apply cfg) s0 = some s → Inv cfg s
  | [], s0, s, h0, h => by simp only [List.foldlM_nil] at h; cases h; exact h0
  | a :: tr, s0, s, h0, h => by
    obtain ⟨s1, h1, h2⟩ := foldlM_cons_some h
    exact Inv.foldlM (h0.apply a h1) h2

/-- Every state a legal trace reaches satisfies the invariant. -/
theorem Inv.replay {cfg : Config} {tr : List Action} {s : State} (h : replay cfg tr = some s) :
    Inv cfg s :=
  Inv.foldlM (Inv.initial cfg) h

/-! ## How each step changes the histories -/

theorem State.grows_drop (s : State) :
    Grows s.send.hist s.drop.send.hist ∧ Grows s.recv.hist s.drop.recv.hist :=
  ⟨DirectionHistory.grows_abandon _, DirectionHistory.grows_abandon _⟩

theorem State.grows_seal (s : State) :
    Grows s.send.hist s.seal.send.hist := by
  refine ⟨List.prefix_refl _, List.prefix_refl _, fun n hn => ?_, id, id⟩
  simp [State.seal, hn]

/-- What one legal step does to the two histories: bytes are only appended,
a seal stays and freezes the accepted bytes, a clean end and an abandonment
stay. So a failure never retracts or changes a delivered prefix, and a later
failure never revokes a clean receive end. -/
theorem State.grows_apply {cfg : Config} {s s' : State} (h : Inv cfg s) (a : Action)
    (ha : s.apply cfg a = some s') :
    Grows s.send.hist s'.send.hist ∧ Grows s.recv.hist s'.recv.hist := by
  have refl := fun (d : DirectionHistory) => DirectionHistory.grows_refl d
  cases a with
  | submit c o =>
    simp only [State.apply] at ha
    split at ha
    · simp only [Option.some.injEq] at ha; subst ha
      cases c with
      | write span g =>
        simp only [State.submit]
        split
        · exact ⟨refl _, refl _⟩
        split
        · exact ⟨refl _, refl _⟩
        split
        · exact ⟨refl _, refl _⟩
        split
        · exact ⟨refl _, refl _⟩
        · rename_i hshut
          obtain ⟨hfin, -, -⟩ := h.open_send (by simpa using hshut)
          exact ⟨⟨List.prefix_append _ _, List.prefix_refl _, fun n hn => by simp [hfin] at hn,
            id, id⟩, refl _⟩
      | finishWrite =>
        simp only [State.submit]
        split
        · exact ⟨refl _, refl _⟩
        · exact ⟨State.grows_seal s, refl _⟩
      | close =>
        simp only [State.submit]
        split
        · exact ⟨refl _, refl _⟩
        · split
          · exact ⟨refl _, refl _⟩
          · exact ⟨State.grows_seal s, refl _⟩
      | abort =>
        simp only [State.submit]
        split
        · exact ⟨refl _, refl _⟩
        · exact State.grows_drop s
      | requestWrite m =>
        simp only [State.submit]
        split
        · exact ⟨refl _, refl _⟩
        · split <;> exact ⟨refl _, refl _⟩
      | returnWrite g =>
        simp only [State.submit]
        split
        · exact ⟨refl _, refl _⟩
        · split <;> exact ⟨refl _, refl _⟩
      | releaseRx l =>
        simp only [State.submit]
        split
        · exact ⟨refl _, refl _⟩
        · split <;> exact ⟨refl _, refl _⟩
    · cases ha
  | pull e =>
    simp only [State.apply] at ha
    cases e with
    | data b l =>
      simp only [State.pull] at ha
      split at ha
      · simp only [Option.some.injEq] at ha; subst ha
        exact ⟨refl _, ⟨List.prefix_refl _, List.prefix_append _ _, fun n hn => ⟨hn, rfl⟩, id, id⟩⟩
      · cases ha
    | ended e =>
      simp only [State.pull] at ha
      split at ha
      · simp only [Option.some.injEq] at ha; subst ha
        refine ⟨refl _, ?_⟩
        cases e
        · exact ⟨List.prefix_refl _, List.prefix_refl _, fun n hn => ⟨hn, rfl⟩, fun _ => rfl, id⟩
        · exact ⟨List.prefix_refl _, List.prefix_refl _, fun n hn => ⟨hn, rfl⟩, id, fun _ => rfl⟩
      · cases ha
    | closed =>
      simp only [State.pull] at ha
      split at ha
      · simp only [Option.some.injEq] at ha; subst ha
        exact ⟨refl _, DirectionHistory.grows_abandon _⟩
      · cases ha
    | writeGrant l cap =>
      simp only [State.pull] at ha
      split at ha
      · cases ha
      split at ha
      · simp only [Option.some.injEq] at ha; subst ha; exact ⟨refl _, refl _⟩
      · cases ha
    | writeReleased l =>
      simp only [State.pull] at ha
      split at ha
      · simp only [Option.some.injEq] at ha; subst ha; exact ⟨refl _, refl _⟩
      · cases ha
    | failed f =>
      simp only [State.pull] at ha
      split at ha
      · simp only [Option.some.injEq] at ha; subst ha; exact ⟨refl _, refl _⟩
      · cases ha
    | writeFinished =>
      simp only [State.pull] at ha
      split at ha
      · simp only [Option.some.injEq] at ha; subst ha; exact ⟨refl _, refl _⟩
      · cases ha
  | transmit room w =>
    simp only [State.apply] at ha
    cases w with
    | bytes b =>
      simp only [State.transmit] at ha
      split at ha
      · simp only [Option.some.injEq] at ha; subst ha
        exact ⟨⟨List.prefix_refl _, List.prefix_append _ _, fun n hn => ⟨hn, rfl⟩, id, id⟩, refl _⟩
      · cases ha
    | fin =>
      simp only [State.transmit] at ha
      split at ha
      · simp only [Option.some.injEq] at ha; subst ha
        exact ⟨⟨List.prefix_refl _, List.prefix_refl _, fun n hn => ⟨hn, rfl⟩, fun _ => rfl, id⟩, refl _⟩
      · cases ha
  | receive a t =>
    simp only [State.apply] at ha
    cases a with
    | bytes b =>
      cases t with
      | false => simp only [State.receive, Option.some.injEq] at ha; subst ha; exact ⟨refl _, refl _⟩
      | true =>
        simp only [State.receive] at ha
        split at ha
        · rename_i hc
          simp only [Option.some.injEq] at ha; subst ha
          obtain ⟨-, hfin, -, -⟩ := h.open_recv hc.1
          exact ⟨refl _, ⟨List.prefix_append _ _, List.prefix_refl _,
            fun n hn => by simp [hfin] at hn, id, id⟩⟩
        · cases ha
    | peerEnd e =>
      cases t with
      | false => simp [State.receive] at ha
      | true =>
        simp only [State.receive, Option.some.injEq] at ha; subst ha
        split
        · rename_i ho
          obtain ⟨-, hfin, -, -⟩ := h.open_recv ho
          exact ⟨refl _, ⟨List.prefix_refl _, List.prefix_refl _,
            fun n hn => by simp [hfin] at hn, id, id⟩⟩
        · exact ⟨refl _, refl _⟩
    | fail f =>
      cases t with
      | false => simp [State.receive] at ha
      | true =>
        simp only [State.receive, Option.some.injEq] at ha; subst ha
        split
        · exact ⟨refl _, refl _⟩
        · exact State.grows_drop s

theorem grows_foldlM {cfg : Config} : ∀ {more : List Action} {s0 s : State},
    Inv cfg s0 → more.foldlM (State.apply cfg) s0 = some s →
      Grows s0.send.hist s.send.hist ∧ Grows s0.recv.hist s.recv.hist
  | [], s0, s, _, h => by
    simp only [List.foldlM_nil] at h; cases h
    exact ⟨DirectionHistory.grows_refl _, DirectionHistory.grows_refl _⟩
  | a :: more, s0, s, h0, h => by
    obtain ⟨s1, h1, h2⟩ := foldlM_cons_some h
    have g := State.grows_apply h0 a h1
    have g' := grows_foldlM (h0.apply a h1) h2
    exact ⟨g.1.trans g'.1, g.2.trans g'.2⟩

/-- Over any legal continuation of a trace the two histories only grow. -/
theorem replay_grows {cfg : Config} {tr more : List Action} {s s' : State}
    (h : replay cfg tr = some s) (h' : replay cfg (tr ++ more) = some s') :
    Grows s.send.hist s'.send.hist ∧ Grows s.recv.hist s'.recv.hist := by
  simp only [replay, List.foldlM_append] at h h'
  rw [h] at h'
  exact grows_foldlM (Inv.replay h) h'

/-! ## Laws of single commands -/

/-- An invalid command leaves the provider unchanged and the command with its owner. -/
theorem submit_invalid (cfg : Config) (s : State) (c : Command)
    (h : (s.submit cfg c).1 = .invalid) : (s.submit cfg c).2 = s := by
  cases c <;> simp only [State.submit] at h ⊢ <;> (repeat' split at h) <;> (repeat' split) <;>
    simp_all

/-- Busy admission keeps both the state and the caller's command unchanged. -/
theorem submit_busy (cfg : Config) (s : State) (c : Command)
    (h : (s.submit cfg c).1 = .busy) : (s.submit cfg c).2 = s := by
  cases c <;> simp only [State.submit] at h ⊢ <;> (repeat' split at h) <;> (repeat' split) <;>
    simp_all

/-- Shutting our write half does not change the receiving direction. -/
theorem submit_finishWrite_recv (cfg : Config) (s : State) :
    (s.submit cfg .finishWrite).2.recv = s.recv := by
  simp only [State.submit]; split <;> rfl

/-- The clean-end law end to end. Sender direction `a` of one provider feeds
receiving direction `b` of another over a link that delivers in order and
invents nothing: the receiving sequence is sealed only by the FIN, which the
link carries after every byte the sender handed it. Then a clean receive end
means the receiving user took exactly the bytes the sending user wrote. A
single endpoint cannot show this alone (the design, "Service statement"). -/
theorem paired_cleanEnd {a b : DirectionHistory} (ha : DirectionSafe a) (hb : DirectionSafe b)
    (link : b.finishAt.isSome → a.cleanEnd = true ∧ b.accepted = a.delivered)
    (hc : b.cleanEnd = true) : b.delivered = a.accepted := by
  have hbf := hb.2.2 hc
  obtain ⟨hac, hacc⟩ := link (by simp [hbf])
  have haf := ha.2.2 hac
  have h1 := ha.2.1 _ haf
  have h2 := hb.2.1 _ hbf
  have e1 : a.delivered = a.accepted := eq_of_prefix_of_length ha.1 (by omega)
  have e2 : b.delivered = b.accepted := eq_of_prefix_of_length hb.1 (by omega)
  rw [e2, hacc, e1]

/-! ## What an implementation must prove -/

/-- A provider implementation as the translation shows it. Each operation
returns `none` when the translated function fails. Commands and arrivals are
passed as spec values: the code must answer every one, turning a lease it
cannot represent into `invalid`. `next` is the user's pull; `none` inside
means nothing to offer. `transmit` is the transport's pull with the room it
has; `none` inside means nothing to send. `receive` answers whether the
arrival was taken. -/
structure Implementation where
  Machine : Type
  create : Config → Option Machine
  submit : Machine → Command → Option (Outcome × Machine)
  next : Machine → Option (Option Event × Machine)
  transmit : Machine → Nat → Option (Option Wire × Machine)
  receive : Machine → Arrival → Option (Bool × Machine)
  /-- Remove a terminal instance from its owner's live state, or retain it
  while it still has work or outstanding ownership. -/
  retire : Machine → Option Machine

/-- The machines an implementation reaches from configuration `cfg`, with
the trace of boundary actions that got there. An empty pull or an empty
transmit is no boundary action. -/
inductive Implementation.Run (i : Implementation) (cfg : Config) : i.Machine → List Action → Prop
  | create {s} : i.create cfg = some s → Run i cfg s []
  | submit {s tr c o s'} : Run i cfg s tr → i.submit s c = some (o, s') →
      Run i cfg s' (tr ++ [.submit c o])
  | pull {s tr e s'} : Run i cfg s tr → i.next s = some (some e, s') → Run i cfg s' (tr ++ [.pull e])
  | idle {s tr s'} : Run i cfg s tr → i.next s = some (none, s') → Run i cfg s' tr
  | transmit {s tr room w s'} : Run i cfg s tr → i.transmit s room = some (some w, s') →
      Run i cfg s' (tr ++ [.transmit room w])
  | wait {s tr room s'} : Run i cfg s tr → i.transmit s room = some (none, s') → Run i cfg s' tr
  | receive {s tr a t s'} : Run i cfg s tr → i.receive s a = some (t, s') →
      Run i cfg s' (tr ++ [.receive a t])

/-- The byte-stream service laws. Memory and the history laws follow from
`safety` (`Obligations.memory`, `Obligations.history`, and `replay_grows` along a run). -/
structure Obligations (i : Implementation) : Prop where
  /-- Trusted configuration is unlimited. -/
  initial : ∀ cfg, ∃ s, i.create cfg = some s
  /-- Every call returns. -/
  total : ∀ cfg s tr, i.Run cfg s tr →
    (∀ c, ∃ r, i.submit s c = some r) ∧ (∃ r, i.next s = some r) ∧
      (∀ room, ∃ r, i.transmit s room = some r) ∧ (∀ a, ∃ r, i.receive s a = some r)
  /-- Every trace is legal: each answer, event, transmission and take is one
  the spec allows. -/
  safety : ∀ cfg s tr, i.Run cfg s tr → BoundaryLegal cfg tr
  /-- Each lease identity is issued at most once in an incarnation. -/
  leases : ∀ cfg s tr, i.Run cfg s tr → (issued tr).Nodup
  /-- Closed state leaves the owner's live state exactly when ownership ends. -/
  retirement : ∀ cfg s tr g, i.Run cfg s tr → replay cfg tr = some g →
    i.retire s = if g.Retirable then none else some s
  /-- The provider does the work the spec allows. It offers an event whenever
  one may be offered; it sends whenever the transport has room and something
  may be sent; it takes every arrival the spec lets it take. -/
  progress : ∀ cfg s tr g, i.Run cfg s tr → replay cfg tr = some g →
    ((∃ e, (g.pull cfg e).isSome) → ∃ e s', i.next s = some (some e, s')) ∧
    (∀ room, (∃ w, (g.transmit room w).isSome) → ∃ w s', i.transmit s room = some (some w, s')) ∧
    (∀ a, (g.receive cfg a true).isSome → ∃ s', i.receive s a = some (true, s'))

/-- Retained plus promised storage stays within the budget, and leases
within their slots, on every run. -/
theorem Obligations.memory {i : Implementation} (h : Obligations i) {cfg : Config} {s : i.Machine}
    {tr : List Action} (hr : i.Run cfg s tr) :
    ∃ g, replay cfg tr = some g ∧ g.retained + g.promised ≤ cfg.budget ∧
      g.recv.leases.length ≤ cfg.rxSlots ∧ g.txUsed ≤ cfg.txSlots := by
  have hl := h.safety cfg s tr hr
  unfold BoundaryLegal at hl
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hl
  have inv := Inv.replay hg
  exact ⟨g, hg, inv.memory, inv.rx, inv.tx⟩

/-- On every run both directions are safe: delivered is a prefix of accepted,
a seal is at the end of the accepted bytes, a clean end follows complete
delivery. -/
theorem Obligations.history {i : Implementation} (h : Obligations i) {cfg : Config} {s : i.Machine}
    {tr : List Action} (hr : i.Run cfg s tr) :
    ∃ g, replay cfg tr = some g ∧ DirectionSafe g.send.hist ∧ DirectionSafe g.recv.hist := by
  have hl := h.safety cfg s tr hr
  unfold BoundaryLegal at hl
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hl
  have inv := Inv.replay hg
  exact ⟨g, hg, inv.send, inv.recv⟩

#print axioms Inv.replay
#print axioms replay_grows
#print axioms paired_cleanEnd
#print axioms submit_invalid
#print axioms submit_busy
#print axioms submit_finishWrite_recv
#print axioms Obligations.memory
#print axioms Obligations.history

end ByteStream.Service
