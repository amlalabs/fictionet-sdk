import TcpEngineRefines.View.Tcb

/-! # The sending side's storage as the spec's queues

The spec keeps queued text as `Tcb.unsent` and each retransmission-queue
entry's text in `Sent.data`. The engine keeps every octet from the oldest
unacknowledged one in the application's write ranges and the gather ring
(`send.Ranges`), and each queue entry as positions (`send.Sent`). A
`text` list stands between them: the retained octets in order, octet `i`
at sending position `base + i`.

- `RangesView`: the ranges, then the gather ring, hold `text` from `base`.
- `SentView`: the ring's entries, oldest first, are the spec's
  `outstanding`, each entry's text read from `text`; and the timestamp
  records are the spec's history records above SND.UNA, one per entry
  end (RFC 7323 section 4, RFC 6298 section 3; spec issue E10).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

/-! ## The write ranges and the gather ring -/

/-- The `len` live range slots, oldest first. -/
def liveSlots {B : Type} {SLOTS : Usize} (r : send.Ranges B SLOTS) :
    List (Option (byte_stream.octets.Octets B)) :=
  (List.range r.len.val).map fun j => r.slots.val.getD ((r.head.val + j) % SLOTS.val) none

/-- The octets the ranges hold, less the `skip` released from the oldest. -/
def rangesText {B : Type} {SLOTS : Usize} (view : B → Slice U8) (r : send.Ranges B SLOTS) :
    List UInt8 :=
  ((liveSlots r).flatMap fun o => (o.map (octets view)).getD []).drop r.skip.val

/-- The `gathered` octets of the gather ring from `gather_head`. -/
def gatherText {B : Type} {SLOTS : Usize} (r : send.Ranges B SLOTS) : List UInt8 :=
  (List.range r.gathered.val).map fun i =>
    octet (r.gather.val.getD ((r.gather_head.val + i) % r.gather.val.length) 0#u8)

/-- An `Octets` value lies inside its storage: a range's `start ≤ end ≤`
the buffer's length, a short value's `len` inside its array. Every value
core's API builds is formed (`Piece`'s fields are private and its
constructors keep them so); the Lean type also admits values that are not,
whose `len` is not the length of their `octets`. -/
def Formed {B : Type} (view : B → Slice U8) : byte_stream.octets.Octets B → Prop
  | .Range p => p.start.val ≤ p.end.val ∧ p.end.val ≤ (view p.bytes).val.length
  | .Short s => s.len.val ≤ s.octets.val.length

/-- The ranges then the gather ring hold `text`, from sending position `base`. -/
structure RangesView {B S : Type} {SLOTS : Usize} (W : World B S) (r : send.Ranges B SLOTS)
    (base : Int) (text : List UInt8) : Prop where
  head : r.head.val < SLOTS.val
  len : r.len.val ≤ SLOTS.val
  /-- Every live slot holds a range. -/
  present : ∀ o ∈ liveSlots r, o.isSome
  /-- Every live range lies inside its buffer, so its `len` is its length. -/
  formed : ∀ o ∈ liveSlots r, ∀ x, o = some x → Formed W.view x
  /-- The released prefix lies inside the oldest range. -/
  skip : r.skip.val = 0 ∨ ∃ o, (liveSlots r).head? = some (some o) ∧
    r.skip.val < (octets W.view o).length
  /-- `ring_index` subtracts the head from the length. -/
  gatherHead : r.gather_head.val ≤ r.gather.val.length
  gathered : r.gathered.val ≤ r.gather.val.length
  base : (r.base.val : Int) = base
  bytes : r.bytes.val = text.length
  text : text = rangesText W.view r ++ gatherText r

/-! ## The retransmission queue -/

/-- `send.Sent::length` (`TcpSpec.Sent.length`). -/
def sentLength (e : send.Sent) : Nat :=
  e.len.val + (if e.syn then 1 else 0) + (if e.fin then 1 else 0)

/-- The position after an entry (`send.Sent::end`). -/
def sentEnd (e : send.Sent) : Nat := e.start.val + sentLength e

/-- The position of an entry's first octet of text (`send.Sent::text_start`). -/
def textStart (e : send.Sent) : Nat := e.start.val + (if e.syn then 1 else 0)

/-- The ring's `len` entries, oldest first. -/
def ringEntries {SENT : Usize} (q : send.SentRing SENT) : List send.Sent :=
  (q.entries.val.rotate q.head.val).take q.len.val

/-- One engine entry is one spec entry; its text is `text` at its positions. -/
structure SentRel (base : Int) (text : List UInt8) (e : send.Sent) (s : TcpSpec.Sent) : Prop where
  start : spos e.start s.start
  syn : e.syn = s.syn
  fin : e.fin = s.fin
  psh : e.psh = s.psh
  len : e.len.val = s.data.length
  data : s.data = (text.drop ((textStart e : Int) - base).toNat).take e.len.val
  /-- The entry's text is retained: it starts at or after `base`. -/
  retained : base ≤ (textStart e : Int)
  firstSentAt : e.first_sent_at.val = s.firstSentAt
  sentAt : e.sent_at.val = s.sentAt
  transmissions : e.transmissions.val = s.transmissions
  timeoutSent : e.timeout_sent = s.timeoutSent
  probe : e.probe = s.probe
  probeMtu : e.probe_mtu.map (·.val) = s.probeMtu

/-- The ring holds the spec's queue, and its timestamp records are the
history records `live` (the spec's records above SND.UNA). -/
structure SentView {SENT : Usize} (q : send.SentRing SENT) (base : Int) (text : List UInt8)
    (outstanding : List TcpSpec.Sent) (live : List (UInt32 × TcpSpec.Tick × Int)) : Prop where
  head : q.head.val < SENT.val
  len : q.len.val ≤ SENT.val
  entries : List.Forall₂ (SentRel base text) (ringEntries q) outstanding
  /-- `SentRing::text`: how many entries carry text. -/
  texts : q.text.val = ((ringEntries q).filter fun e => 0 < e.len.val).length
  /-- RFC 7323 section 4: a record for each entry with a timestamp, keyed
  by the entry's end, and no other. -/
  stamps : ∀ h, h ∈ live ↔ ∃ e ∈ ringEntries q, ∃ v sent, e.ts = some (v, sent) ∧
    h = (seq v, sent.val, (sentEnd e : Int))
  keyed : (live.map fun h => h.2.2).Nodup

end TcpEngineRefines
