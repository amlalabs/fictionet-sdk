import Refines
import Queue

/-! # The engine's state as the spec's state

`Rel bytes s a` says the translated engine state `s` is the spec state `a`:
the binding table holds the spec's bound endpoints, each row's queue holds
that endpoint's unread deliveries in order and charges them as the spec's
`used` does, endpoints that are not bound have nothing waiting, and the
settings, the answer, what waits for IP and the drop counts agree (counts
modulo 2^64, the width of the engine's counters).

The environment is stated, not assumed to be anything in particular:
`AsRefLaw` says what the caller's buffers hold (their meaning is `bytes`),
and `IpLaw` says the engine's `Ip` calls are the spec's `addresses` and
`IpServices`. Every theorem holds for every such environment.

Transitions proved for every related state and every input, as spec
`Transition` steps: `read_refines` (drainUser), `bind_refines`,
`unbind_refines`, the queries and advice (`command_*_refines`), and
`receive_icmp_refines`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_udp
open UdpRefines

namespace UdpEngine

variable {P B : Type} {N M : Usize}

/-! ## The environment -/

/-- The caller's buffers: `as_ref` gives the bytes `bytes b`. -/
def AsRefLaw (asRef : core.convert.AsRef B (Slice U8)) (bytes : B → List UdpSpec.Octet) :
    Prop :=
  ∀ b, ∃ sl, asRef.as_ref b = ok sl ∧ sl.val.map octet = bytes b

/-- The engine's `Ip` calls are the spec's: `is_local` is membership in the
host's addresses, `source` is GET_SRCADDR and `max_sizes` is GET_MAXSIZES. -/
structure IpLaw (ipI : Ip P) (ip : P) (addresses : List UdpSpec.Address)
    (svc : UdpSpec.IpServices) : Prop where
  is_local : ∀ a, ipI.is_local ip a = ok (decide (addr a ∈ addresses))
  source : ∀ r t, ∃ o, ipI.source ip r t = ok o ∧ o.map addr = svc.source (addr r) (octet t)
  max_sizes : ∀ l r t, ∃ x y : Usize, ipI.max_sizes ip l r t = ok (x, y) ∧
    svc.maxSizes (addr l) (addr r) (octet t) = (x.val, y.val)

/-! ## Messages -/

section Messages

variable (bytes : B → List UdpSpec.Octet)

def icmpError (e : IcmpError B) : UdpSpec.IcmpError :=
  { sender := addr e.sender, destination := addr e.destination, options := bytes e.options,
    type := octet e.kind, code := octet e.code, rest := e.rest.val.map octet,
    originalHeader := bytes e.original_header, localAddress := addr e.local_address,
    remote := addr e.remote, quoted := bytes e.quoted }

def received (r : Received B) : UdpSpec.Received :=
  { source := addr r.source, sourcePort := r.source_port.val, destination := addr r.destination,
    specificDestination := addr r.specific_destination,
    destinationPort := r.destination_port.val,
    payload := ((bytes r.bytes).take r.data.«end».val).drop r.data.start.val,
    options := bytes r.options, tos := octet r.tos, checksummed := r.checksummed }

def delivery : Delivery B → UdpSpec.Delivery
  | .Datagram r => .datagram (received bytes r)
  | .IcmpError e => .icmpError ⟨icmpError bytes e.error, e.local_port.val, e.remote_port.val⟩

/-- A delivery the engine queued: a datagram's data starts after its 8-octet
header and ends inside the bytes IP gave. -/
def DeliveryOk : Delivery B → Prop
  | .Datagram r => r.data.start.val = 8 ∧ 8 ≤ r.data.«end».val ∧
      r.data.«end».val ≤ (bytes r.bytes).length
  | .IcmpError _ => True

end Messages

def bindError : BindError → UdpSpec.BindError
  | .AddressNotLocal => .addressNotLocal
  | .InUse => .inUse
  | .NoEphemeral => .noEphemeral
  | .NoRoom => .noRoom

def sendError : SendError → UdpSpec.SendError
  | .NotBound => .notBound
  | .SourceMismatch => .sourceMismatch
  | .TooLong => .tooLong
  | .ChecksumRequired => .checksumRequired
  | .FamilyMismatch => .familyMismatch
  | .SourceNotLocal => .sourceNotLocal
  | .NoSourceAddress => .noSourceAddress

def answerOf : Answer → UdpSpec.Answer
  | .Bound a p r => .bound (a.map addr) (port p) (match r with
      | .Ok b => .ok (binding b)
      | .Err e => .error (bindError e))
  | .Sent r => .sent (match r with
      | .Ok a => .ok (addr a)
      | .Err e => .error (sendError e))
  | .Source r t o => .source (addr r) (octet t) (o.map addr)
  | .MaxSizes l r t x y => .maxSizes (addr l) (addr r) (octet t) x.val y.val
  | .Advised a => .advised (advice a)

def reason : DropReason → UdpSpec.DropReason
  | .FamilyMismatch => .familyMismatch
  | .InvalidSource => .invalidSource
  | .Short => .short
  | .BadLength => .badLength
  | .Ipv6ZeroChecksum => .ipv6ZeroChecksum
  | .NoChecksum => .noChecksum
  | .BadChecksum => .badChecksum
  | .Full => .full
  | .NoPort => .noPort
  | .ReportWaiting => .reportWaiting
  | .IcmpShort => .icmpShort
  | .IcmpNoPort => .icmpNoPort

/-- The counter each spec drop reason is kept in. -/
def slot : UdpSpec.DropReason → Nat
  | .familyMismatch => 0
  | .invalidSource => 1
  | .short => 2
  | .badLength => 3
  | .ipv6ZeroChecksum => 4
  | .noChecksum => 5
  | .badChecksum => 6
  | .full => 7
  | .noPort => 8
  | .reportWaiting => 9
  | .icmpShort => 10
  | .icmpNoPort => 11

theorem slot_lt (r : UdpSpec.DropReason) : slot r < 12 := by cases r <;> decide

theorem slot_inj (r q : UdpSpec.DropReason) (h : slot r = slot q) : r = q := by
  cases r <;> cases q <;> first | rfl | (simp [slot] at h)

/-! ## The relation -/

/-- Row `o` of the binding table: its queue holds, in order, the unread
deliveries the spec holds for its endpoint, and its count of octets is the
spec's `used`. -/
def RowOk (bytes : B → List UdpSpec.Octet) (a : UdpSpec.State) :
    Option (Binding × Inbox B M) → Prop
  | none => True
  | some (k, v) => ∃ xs, QueueProofs.Holds v.deliveries xs ∧
      xs.map (delivery bytes) = a.inbox (binding k) ∧
      v.used.val = UdpSpec.used a (binding k) ∧ ∀ d ∈ xs, DeliveryOk bytes d

structure Rel (bytes : B → List UdpSpec.Octet) (s : Udp P B N M) (a : UdpSpec.State) :
    Prop where
  bound : BoundRel s.bindings a.bound
  nodup : a.bound.Nodup
  rows : ∀ o ∈ s.bindings.rows.val, RowOk bytes a o
  unbound : ∀ b, b ∉ a.bound → a.inbox b = []
  capacity : a.socketCapacity = N.val
  buffer : a.receiveBuffer = s.config.receive_buffer.val
  fits : a.receiveBuffer / 8 ≤ M.val
  within : ∀ b ∈ a.bound, UdpSpec.used a b ≤ a.receiveBuffer
  low : a.ephemeralPorts.low.val = s.config.ephemeral_low.val
  high : a.ephemeralPorts.high.val = s.config.ephemeral_high.val
  report : a.reportUnreachable = s.config.report_unreachable
  checksum : a.requireChecksum = s.config.require_checksum
  answer : s.answer.map answerOf = a.answer
  ip : IpRel bytes s a
  drops : ∀ r, (s.drops.val[slot r]!).val = a.drops r % 2 ^ 64

/-! ## Counting a drop -/

theorem index_spec (r : DropReason) :
    ∃ i, DropReason.index r = ok i ∧ i.val = slot (reason r) := by
  cases r <;> exact ⟨_, rfl, rfl⟩

theorem drop_spec (ipI : Ip P) (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M)
    (r : DropReason) :
    ∃ d : Array U64 12#usize, Udp.drop ipI asRef s r = ok { s with drops := d } ∧
      (d.val[slot (reason r)]!).val = ((s.drops.val[slot (reason r)]!).val + 1) % 2 ^ 64 ∧
      ∀ q, q ≠ slot (reason r) → d.val[q]! = s.drops.val[q]! := by
  obtain ⟨i, hi, hiv⟩ := index_spec r
  have hl : i.val < s.drops.val.length := by
    rw [s.drops.property, hiv]; exact slot_lt _
  unfold Udp.drop
  have hidx : Array.index_usize s.drops i = ok s.drops.val[i.val] := by
    simp [Array.index_usize, List.getElem?_eq_getElem hl]
  have hupd : ∀ x : U64, Array.update s.drops i x = ok (s.drops.set i x) := by
    intro x
    simp [Array.update, List.getElem?_eq_getElem hl]
    rfl
  simp only [hi, hidx, bind_ok, lift, hupd]
  refine ⟨_, rfl, ?_, fun q hq => ?_⟩
  · rw [← hiv]
    simp only [Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl,
      List.getElem?_eq_getElem hl, Option.getD_some]
    simp
    rw [U64.size_def, U64.numBits]; rfl
  · have hq' : i.val ≠ q := by omega
    simp only [Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne hq']

/-! ## Commands that only answer -/

/-- Setting a new answer, or a new answer and request, keeps the relation:
nothing else in either state moves. -/
theorem Rel.reply (bytes : B → List UdpSpec.Octet) {s : Udp P B N M} {a : UdpSpec.State}
    (h : Rel bytes s a) (x : Answer) (q : Option (Request B))
    (y : UdpSpec.Answer) (hx : answerOf x = y) :
    Rel bytes { s with answer := some x, pending := q }
      { a with answer := some y, pending := q.map (request bytes) } := by
  obtain ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, _, ⟨_, hrr, ht⟩, hd⟩ := h
  exact ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, by simp [hx], ⟨rfl, hrr, ht⟩, hd⟩

theorem header_len_val : fictionet_proto_udp.udp.HEADER_LEN.val = 8 := by
  simp [fictionet_proto_udp.udp.HEADER_LEN]

theorem max_payload_spec (ipI : Ip P) (asRef : core.convert.AsRef B (Slice U8)) (v4 : Bool)
    (size : Usize) :
    ∃ r : Usize, Udp.max_payload N M ipI asRef v4 size = ok r ∧
      r.val = UdpSpec.maxPayload v4 size.val := by
  unfold Udp.max_payload UdpSpec.maxPayload UdpSpec.lengthLimit
  have hf : ∃ f : Usize, (if v4 then 65535#usize - 20#usize else ok 65535#usize) = ok f ∧
      f.val = (if v4 then 65535 - 20 else 65535) := by
    cases v4
    · exact ⟨_, rfl, rfl⟩
    · obtain ⟨f, hf, hfv⟩ := Library.ok_of_spec (Usize.sub_spec (x := 65535#usize)
        (y := 20#usize) (by simp))
      exact ⟨f, by simpa using hf, by simp [hfv.1]⟩
  obtain ⟨f, hf, hfv⟩ := hf
  have hf8 : 8 ≤ f.val := by rw [hfv]; split <;> omega
  simp only [hf, bind_ok]
  have hc : ∃ c : Usize, (if size < f then ok size else ok f) = ok c ∧
      c.val = min size.val (if v4 then 65535 - 20 else 65535) - 0 := by
    by_cases hs : size < f
    · refine ⟨size, by simp [hs], ?_⟩
      have := (UScalar.lt_equiv _ _).mp hs; rw [← hfv]; omega
    · refine ⟨f, by simp [hs], ?_⟩
      have : ¬ size.val < f.val := fun h => hs ((UScalar.lt_equiv _ _).mpr h)
      rw [← hfv]; omega
  obtain ⟨c, hc, hcv⟩ := hc
  simp only [hc, bind_ok]
  by_cases h8 : c < fictionet_proto_udp.udp.HEADER_LEN
  · have := (UScalar.lt_equiv _ _).mp h8
    rw [header_len_val] at this
    refine ⟨0#usize, by simp [h8], ?_⟩
    show (0 : Nat) = _
    split at hcv <;> omega
  · have h8' : ¬ c.val < 8 := fun h => h8 ((UScalar.lt_equiv _ _).mpr (by rw [header_len_val]; exact h))
    obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (Usize.sub_spec (x := c)
      (y := fictionet_proto_udp.udp.HEADER_LEN) (by rw [header_len_val]; omega))
    refine ⟨r, by simp [h8, hr], ?_⟩
    rw [hrv.1, header_len_val, hcv]
    split <;> omega

theorem Rel.answer_only (bytes : B → List UdpSpec.Octet) {s : Udp P B N M}
    {a : UdpSpec.State} (h : Rel bytes s a) (x : Answer) :
    Rel bytes { s with answer := some x } { a with answer := some (answerOf x) } := by
  obtain ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, _, hip, hd⟩ := h
  exact ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, rfl, hip, hd⟩

/-- GET_SRCADDR, as the spec's `querySource` (RFC 1122 4.1.4, 3.4). -/
theorem command_source_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M) (a : UdpSpec.State)
    (h : Rel bytes s a) (hip : IpLaw ipI s.ip a.addresses a.ip) (remote : Address) (tos : U8) :
    ∃ s', Udp.command ipI asRef s (.SourceAddress remote tos) = ok s' ∧
      Rel bytes s' (UdpSpec.querySource a (addr remote) (octet tos)) := by
  obtain ⟨o, ho, hov⟩ := hip.source remote tos
  refine ⟨_, by simp only [Udp.command, ho, bind_ok]; rfl, ?_⟩
  have := h.answer_only bytes (.Source remote tos o)
  simpa [UdpSpec.querySource, answerOf, hov] using this

/-- GET_MAXSIZES, as the spec's `queryMaxSizes` (RFC 1122 4.1.4, 3.4). -/
theorem command_max_sizes_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M) (a : UdpSpec.State)
    (h : Rel bytes s a) (hip : IpLaw ipI s.ip a.addresses a.ip) (l r : Address) (tos : U8) :
    ∃ s', Udp.command ipI asRef s (.MaxSizes l r tos) = ok s' ∧
      Rel bytes s' (UdpSpec.queryMaxSizes a (addr l) (addr r) (octet tos)) := by
  obtain ⟨x, y, hxy, hm⟩ := hip.max_sizes l r tos
  obtain ⟨px, hpx, hpxv⟩ := max_payload_spec (N := N) (M := M) ipI asRef (addr r).isV4 x
  obtain ⟨py, hpy, hpyv⟩ := max_payload_spec (N := N) (M := M) ipI asRef (addr r).isV4 y
  refine ⟨{ s with answer := some (.MaxSizes l r tos px py) },
    by simp [Udp.command, hxy, is_v4_spec, hpx, hpy], ?_⟩
  have := h.answer_only bytes (.MaxSizes l r tos px py)
  simpa [UdpSpec.queryMaxSizes, answerOf, hm, hpxv, hpyv] using this

/-- ADVISE_DELIVPROB passed on to IP, as the spec's `advise`. -/
theorem command_advise_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M) (a : UdpSpec.State)
    (h : Rel bytes s a) (adv : Advice) :
    ∃ s', Udp.command ipI asRef s (.Advise adv) = ok s' ∧
      Rel bytes s' (UdpSpec.advise a (advice adv)) := by
  refine ⟨_, rfl, ?_⟩
  have := h.reply bytes (.Advised adv) (some (.Advise adv)) _ rfl
  simpa [UdpSpec.advise, answerOf, request] using this

/-! ## Counting a drop, and changing one row -/

theorem RowOk.congr (bytes : B → List UdpSpec.Octet) {a a' : UdpSpec.State}
    (hi : a'.inbox = a.inbox) (o : Option (Binding × Inbox B M)) (h : RowOk bytes a o) :
    RowOk bytes a' o := by
  cases o with
  | none => trivial
  | some kv =>
    obtain ⟨xs, hq, hm, hu, hd⟩ := h
    exact ⟨xs, hq, by rw [hi]; exact hm, by rw [hu]; simp [UdpSpec.used, hi], hd⟩

/-- A drop the engine counts is the spec's `drop`. -/
theorem Rel.drop (bytes : B → List UdpSpec.Octet) {s : Udp P B N M} {a : UdpSpec.State}
    (h : Rel bytes s a) (ipI : Ip P) (asRef : core.convert.AsRef B (Slice U8)) (r : DropReason) :
    ∃ s', Udp.drop ipI asRef s r = ok s' ∧ Rel bytes s' (UdpSpec.drop a (reason r)) := by
  obtain ⟨d, hd, hdv, hdo⟩ := drop_spec ipI asRef s r
  refine ⟨_, hd, ?_⟩
  obtain ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, ha, hip, hdr⟩ := h
  have hused : ∀ b, UdpSpec.used (UdpSpec.drop a (reason r)) b = UdpSpec.used a b := fun _ => rfl
  refine ⟨hb, hn, fun o ho => RowOk.congr bytes rfl o (hr o ho), hu, hc, hbuf, hf,
    fun b hb' => by rw [hused]; exact hw b hb', hlo, hhi, hrep, hch, ha, hip, fun q => ?_⟩
  simp only [UdpSpec.drop]
  by_cases hq : q = reason r
  · subst hq
    rw [hdv, hdr]; simp
  · simp only [hq, ↓reduceIte]
    rw [hdo _ (fun e => hq (slot_inj _ _ e)), hdr]

theorem binding_inj {a b : Binding} (h : binding a = binding b) : a = b :=
  (binding_eq_iff a b).mp h

/-- The spec's inbox with endpoint `b`'s list replaced by `q`. -/
def setInbox (a : UdpSpec.State) (b : UdpSpec.Binding) (q : List UdpSpec.Delivery) :
    UdpSpec.State :=
  { a with inbox := fun x => if x = b then q else a.inbox x }

theorem distinct_of_keys {t t' : List (Option (Binding × Inbox B M))}
    (hk : TableProofs.keys t' = TableProofs.keys t) (hd : TableProofs.Distinct t) :
    TableProofs.Distinct t' := by
  have hl : t'.length = t.length := by
    have := congrArg List.length hk; simpa [TableProofs.keys] using this
  have he : ∀ i (h' : i < t'.length), TableProofs.keyOf t'[i] = TableProofs.keyOf (t[i]'(hl ▸ h')) := by
    intro i h'
    have := congrArg (fun l => l[i]?) hk
    simpa [TableProofs.keys, List.getElem?_map, List.getElem?_eq_getElem h',
      List.getElem?_eq_getElem (hl ▸ h' : i < t.length)] using this
  intro x y hx hy k hkx hky
  rw [he x hx] at hkx
  rw [he y hy] at hky
  exact hd x y _ _ k hkx hky

/-- Changing the row of one endpoint `k` through `get_mut`, with the spec
changing only `k`'s unread deliveries, keeps the relation. This is where
the table's `get_mut_only_its_row` is used: every other endpoint's row
and deliveries are untouched. -/
theorem Rel.set_row (bytes : B → List UdpSpec.Octet) {s : Udp P B N M} {a : UdpSpec.State}
    (h : Rel bytes s a) (i : Usize) (k : Binding) (value : Option (Inbox B M))
    (back : Option (Inbox B M) → fictionet_core.table.Table Binding (Inbox B M) N)
    (hget : fictionet_core.table.Table.get_mut s.bindings i = ok (value, back))
    (hi : i.val < s.bindings.rows.val.length)
    (hk : TableProofs.keyOf s.bindings.rows.val[i.val] = some k)
    (q : List UdpSpec.Delivery) (v' : Inbox B M)
    (hrow : RowOk bytes (setInbox a (binding k) q) (some (k, v')))
    (hwithin : UdpSpec.used (setInbox a (binding k) q) (binding k) ≤ a.receiveBuffer) :
    Rel bytes { s with bindings := back (some v') } (setInbox a (binding k) q) := by
  obtain ⟨hother, hkeys, _⟩ := TableProofs.get_mut_only_its_row (M := Exact) s.bindings i
    (some v') value back hget
  obtain ⟨back', hget', hb'⟩ := TableProofs.get_mut_spec s.bindings i
  rw [hget] at hget'
  have hbb : back = back' := by simp at hget'; exact hget'.2
  subst hbb
  obtain ⟨⟨hmem, hdist⟩, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, ha, hip, hdr⟩ := h
  have hkb : binding k ∈ a.bound := (hmem k).mp ⟨i.val, hi, hk⟩
  have hl : (back (some v')).rows.val.length = s.bindings.rows.val.length := by
    rw [hb']; simp
  have hkey' : ∀ j (hj : j < (back (some v')).rows.val.length),
      TableProofs.keyOf (back (some v')).rows.val[j] = TableProofs.keyOf (s.bindings.rows.val[j]'(hl ▸ hj)) := by
    intro j hj
    have := congrArg (fun l => l[j]?) hkeys
    simpa [TableProofs.keys, List.getElem?_map, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (hl ▸ hj : j < s.bindings.rows.val.length)] using this
  have hothers : ∀ b, b ≠ binding k → (setInbox a (binding k) q).inbox b = a.inbox b := by
    intro b hb; simp [setInbox, hb]
  have hused : ∀ b, b ≠ binding k → UdpSpec.used (setInbox a (binding k) q) b = UdpSpec.used a b := by
    intro b hb; simp [UdpSpec.used, hothers b hb]
  refine ⟨⟨fun b => ?_, distinct_of_keys hkeys hdist⟩, hn, fun o ho => ?_, fun b hb => ?_, hc,
    hbuf, hf, fun b hb => ?_, hlo, hhi, hrep, hch, ha, hip, hdr⟩
  · change _ ↔ binding b ∈ a.bound
    rw [← hmem b]
    constructor
    · rintro ⟨j, hj, hkj⟩; exact ⟨j, hl ▸ hj, by rw [← hkey' j hj]; exact hkj⟩
    · rintro ⟨j, hj, hkj⟩; exact ⟨j, hl.symm ▸ hj, by rw [hkey' j _]; exact hkj⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
    by_cases hji : j = i.val
    · subst hji
      have : (back (some v')).rows.val[i.val] = some (k, v') := by
        simp only [hb', List.getElem_modify, ↓reduceIte]
        cases hrw : s.bindings.rows.val[i.val] with
        | none => rw [hrw] at hk; cases hk
        | some e => rw [hrw] at hk; simp only [TableProofs.keyOf, Option.some.injEq] at hk
                    subst hk; rfl
      rw [this]; exact hrow
    · have hsame : (back (some v')).rows.val[j] = s.bindings.rows.val[j]'(hl ▸ hj) := by
        have := hother j hji
        rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (hl ▸ hj)] at this
        exact Option.some.inj this
      rw [hsame]
      have hro := hr _ (List.getElem_mem (hl ▸ hj))
      cases hrw : s.bindings.rows.val[j]'(hl ▸ hj) with
      | none => trivial
      | some e =>
        rw [hrw] at hro
        obtain ⟨xs, hq, hm, huv, hd⟩ := hro
        have hne : binding e.1 ≠ binding k := by
          intro he
          have := hdist j i.val (hl ▸ hj) hi k (by rw [hrw, ← binding_inj he]; rfl) hk
          exact hji this
        exact ⟨xs, hq, by rw [hothers _ hne]; exact hm, by rw [hused _ hne]; exact huv, hd⟩
  · have hne : b ≠ binding k := fun e => hb (e ▸ hkb)
    rw [hothers b hne]; exact hu b hb
  · by_cases hbk : b = binding k
    · subst hbk; exact hwithin
    · rw [hused b hbk]; exact hw b hb

/-! ## drainUser -/

/-- What the spec charges a delivery against the receive buffer. -/
def specCost : UdpSpec.Delivery → Nat
  | .datagram r => r.payload.length + 8
  | .icmpError _ => UdpSpec.icmpReportCharge

theorem used_eq (a : UdpSpec.State) (b : UdpSpec.Binding) :
    UdpSpec.used a b = ((a.inbox b).map specCost).sum := by
  unfold UdpSpec.used
  congr 1

/-- A queued delivery's charge, as the engine counts it. -/
theorem cost_delivery (bytes : B → List UdpSpec.Octet) (d : Delivery B) (hd : DeliveryOk bytes d) :
    specCost (delivery bytes d) = match d with
      | .Datagram r => r.data.«end».val
      | .IcmpError _ => 8 := by
  cases d with
  | Datagram r =>
    obtain ⟨h1, h2, h3⟩ := hd
    simp only [delivery, specCost, received, List.length_drop, List.length_take]
    omega
  | IcmpError e => rfl

theorem setInbox_self (a : UdpSpec.State) (b : UdpSpec.Binding) :
    setInbox a b (a.inbox b) = a := by
  cases a
  simp only [setInbox, UdpSpec.State.mk.injEq, and_true, true_and]
  funext x
  split <;> simp_all

/-- `drainUser`, for every state and endpoint: the engine gives the oldest
unread delivery of that endpoint, as the spec's `userOutput` does, and is
left as the spec is left. -/
theorem read_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M) (a : UdpSpec.State)
    (h : Rel bytes s a) (b : Binding) :
    ∃ o s', Udp.read ipI asRef s b = ok (o, s') ∧
      o.map (delivery bytes) = (UdpSpec.userOutput a (binding b)).1 ∧
      Rel bytes s' (UdpSpec.userOutput a (binding b)).2 := by
  obtain ⟨r, hr, hs, hn⟩ := find_exact s.bindings b
  unfold Udp.read
  simp only [hr, bind_ok]
  cases r with
  | none =>
    have hnb : binding b ∉ a.bound := by
      intro hm
      obtain ⟨i, hi, hk⟩ := (h.bound.1 b).mpr hm
      exact hn rfl i hi hk
    have he := h.unbound _ hnb
    refine ⟨none, s, rfl, by simp [UdpSpec.userOutput, he], ?_⟩
    simp only [UdpSpec.userOutput, he]
    exact h
  | some i =>
    obtain ⟨hi, hk⟩ := hs i rfl
    obtain ⟨back, hget, hb'⟩ := TableProofs.get_mut_spec s.bindings i
    cases hrow : s.bindings.rows.val[i.val] with
    | none => rw [hrow] at hk; cases hk
    | some e =>
      rcases e with ⟨k, v⟩
      rw [hrow] at hk
      simp only [TableProofs.keyOf, Option.some.injEq] at hk
      subst hk
      have hval : (s.bindings.rows.val[i.val]?).bind TableProofs.valueOf = some v := by
        rw [List.getElem?_eq_getElem hi, hrow]; rfl
      rw [hval] at hget
      obtain ⟨xs, hq, hm, huv, hd⟩ := h.rows _ (hrow ▸ List.getElem_mem hi)
      obtain ⟨q, hpop, hq'⟩ := QueueProofs.pop_spec v.deliveries xs hq
      cases xs with
      | nil =>
        have he : a.inbox (binding k) = [] := by rw [← hm]; rfl
        refine ⟨none, { s with bindings := back (some { v with deliveries := q }) },
          by simp [hget, hpop], by simp [UdpSpec.userOutput, he], ?_⟩
        simp only [UdpSpec.userOutput, he]
        have := h.set_row bytes i k _ back hget hi (by rw [hrow]; rfl) [] { v with deliveries := q }
          ⟨[], hq', by simp [setInbox], by rw [huv, used_eq, used_eq]; simp [setInbox, he],
            by simp⟩ (by rw [used_eq]; simp [setInbox])
        rwa [← he, setInbox_self] at this
      | cons d rest =>
        have he : a.inbox (binding k) = delivery bytes d :: rest.map (delivery bytes) := by
          rw [← hm]; rfl
        have hdd := hd d (List.mem_cons_self ..)
        have husum : v.used.val = specCost (delivery bytes d) +
            ((rest.map (delivery bytes)).map specCost).sum := by
          rw [huv, used_eq, he]; simp
        have hused' : UdpSpec.used (setInbox a (binding k) (rest.map (delivery bytes))) (binding k)
            = ((rest.map (delivery bytes)).map specCost).sum := by
          rw [used_eq]; simp [setInbox]
        have finish : ∀ u : Usize, u.val = v.used.val - specCost (delivery bytes d) →
            Rel bytes { s with bindings := back (some { deliveries := q, used := u }) }
              (UdpSpec.userOutput a (binding k)).2 := by
          intro u huv'
          simp only [UdpSpec.userOutput, he]
          exact h.set_row bytes i k _ back hget hi (by rw [hrow]; rfl) _
            { deliveries := q, used := u }
            ⟨rest, hq', by simp [setInbox], by rw [hused', huv']; omega,
              fun x hx => hd x (List.mem_cons_of_mem _ hx)⟩
            (by rw [hused']; have := h.within _ ((h.bound.1 k).mp ⟨i.val, hi, by rw [hrow]; rfl⟩)
                rw [used_eq, he, List.map_cons, List.sum_cons] at this; omega)
        have hout : (some d).map (delivery bytes) = (UdpSpec.userOutput a (binding k)).1 := by
          simp [UdpSpec.userOutput, he]
        cases d with
        | Datagram rr =>
          obtain ⟨h1, h2, h3⟩ := hdd
          have hc : specCost (delivery bytes (.Datagram rr)) = rr.data.«end».val := cost_delivery bytes (.Datagram rr) ⟨h1, h2, h3⟩
          obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Usize.sub_spec (x := rr.data.«end»)
            (y := rr.data.start) (by omega))
          obtain ⟨y, hy, hyv⟩ := Library.ok_of_spec (Usize.add_spec (x := x)
            (y := fictionet_proto_udp.udp.HEADER_LEN) (by rw [header_len_val]; scalar_tac))
          have hyv' : y.val = rr.data.«end».val := by rw [hyv, hxv.1, header_len_val]; omega
          obtain ⟨u, hu, huv'⟩ := Library.ok_of_spec (Usize.sub_spec (x := v.used) (y := y)
            (by rw [hyv', husum, hc]; omega))
          exact ⟨some (.Datagram rr), _, by simp [hget, hpop, hx, hy, hu], hout,
            finish u (by rw [huv'.1, hyv', hc])⟩
        | IcmpError ee =>
          have hc : specCost (delivery bytes (.IcmpError ee)) = 8 := rfl
          obtain ⟨u, hu, huv'⟩ := Library.ok_of_spec (Usize.sub_spec (x := v.used)
            (y := fictionet_proto_udp.udp.HEADER_LEN) (by rw [header_len_val, husum, hc]; omega))
          exact ⟨some (.IcmpError ee), _, by simp [hget, hpop, hu], hout,
            finish u (by rw [huv'.1, header_len_val, hc])⟩

/-! ## unbind -/

/-- Unbinding, as the spec's `unbind`: the endpoint's row is emptied and
what it held is discarded; an endpoint that is not bound changes nothing. -/
theorem unbind_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M) (a : UdpSpec.State)
    (h : Rel bytes s a) (b : Binding) :
    ∃ s', Udp.unbind ipI asRef s b = ok s' ∧ Rel bytes s' (UdpSpec.unbind a (binding b)) := by
  obtain ⟨r, hr, hs, hn⟩ := find_exact s.bindings b
  unfold Udp.unbind
  simp only [hr, bind_ok]
  obtain ⟨⟨hmem, hdist⟩, hnd, hrows, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, ha, hip, hdr⟩ := h
  cases r with
  | none =>
    have hnb : binding b ∉ a.bound := by
      intro hm
      obtain ⟨i, hi, hk⟩ := (hmem b).mpr hm
      exact hn rfl i hi hk
    have hsame : UdpSpec.unbind a (binding b) = a := by
      have hf' : a.bound.filter (fun x => x != binding b) = a.bound := by
        rw [List.filter_eq_self]
        intro x hx
        simp only [bne_iff_ne, ne_eq]
        intro e; exact hnb (e ▸ hx)
      have hi' : (fun x => if x = binding b then [] else a.inbox x) = a.inbox := by
        funext x; split <;> simp_all
      unfold UdpSpec.unbind
      rw [hf', hi']
    refine ⟨s, rfl, ?_⟩
    rw [hsame]
    exact ⟨⟨hmem, hdist⟩, hnd, hrows, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, ha, hip, hdr⟩
  | some i =>
    obtain ⟨hi, hk⟩ := hs i rfl
    obtain ⟨t', hrem, ht'⟩ := TableProofs.remove_spec s.bindings i
    refine ⟨{ s with bindings := t' }, by simp [hrem], ?_⟩
    have hkb : binding b ∈ a.bound := (hmem b).mp ⟨i.val, hi, hk⟩
    have hl : t'.rows.val.length = s.bindings.rows.val.length := by rw [ht']; simp
    have hrow' : ∀ j (hj : j < t'.rows.val.length), t'.rows.val[j] =
        if i.val = j then none else s.bindings.rows.val[j]'(hl ▸ hj) := by
      intro j hj; simp only [ht', List.getElem_set]
    have hothers : ∀ x, x ≠ binding b → (UdpSpec.unbind a (binding b)).inbox x = a.inbox x := by
      intro x hx; simp [UdpSpec.unbind, hx]
    have hused : ∀ x, x ≠ binding b →
        UdpSpec.used (UdpSpec.unbind a (binding b)) x = UdpSpec.used a x := by
      intro x hx; simp [UdpSpec.used, hothers x hx]
    have hbound : (UdpSpec.unbind a (binding b)).bound = a.bound.filter (fun x => x != binding b) :=
      rfl
    refine ⟨⟨fun x => ?_, ?_⟩, ?_, fun o ho => ?_, fun x hx => ?_, hc, hbuf, hf,
      fun x hx => ?_, hlo, hhi, hrep, hch, ha, hip, hdr⟩
    · rw [hbound, List.mem_filter, ← hmem x]
      simp only [bne_iff_ne, ne_eq]
      constructor
      · rintro ⟨j, hj, hkj⟩
        rw [hrow' j hj] at hkj
        split at hkj
        · cases hkj
        · refine ⟨⟨j, hl ▸ hj, hkj⟩, fun e => ?_⟩
          have := hdist j i.val (hl ▸ hj) hi x hkj (by rw [binding_inj e]; exact hk)
          omega
      · rintro ⟨⟨j, hj, hkj⟩, hne⟩
        refine ⟨j, hl.symm ▸ hj, ?_⟩
        rw [hrow' j _]
        split
        · rename_i hij
          subst hij
          rw [hk] at hkj
          exact absurd (congrArg binding (Option.some.inj hkj)).symm hne
        · exact hkj
    · rw [ht']; exact TableProofs.distinct_remove _ hdist _
    · exact hnd.filter _
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
      rw [hrow' j hj]
      split
      · trivial
      · rename_i hij
        have hro := hrows _ (List.getElem_mem (hl ▸ hj))
        cases hrw : s.bindings.rows.val[j]'(hl ▸ hj) with
        | none => trivial
        | some e =>
          rw [hrw] at hro
          obtain ⟨xs, hq, hm, huv, hd⟩ := hro
          have hne : binding e.1 ≠ binding b := by
            intro he
            have := hdist j i.val (hl ▸ hj) hi b (by rw [hrw, ← binding_inj he]; rfl) hk
            exact hij this.symm
          exact ⟨xs, hq, by rw [hothers _ hne]; exact hm, by rw [hused _ hne]; exact huv, hd⟩
    · by_cases hxb : x = binding b
      · subst hxb; simp [UdpSpec.unbind]
      · rw [hothers x hxb]
        apply hu
        intro hm
        apply hx
        rw [hbound, List.mem_filter]
        exact ⟨hm, by simpa using hxb⟩
    · rw [hbound, List.mem_filter] at hx
      have hxb : x ≠ binding b := by simpa using hx.2
      rw [hused x hxb]
      exact hw x hx.1

/-! ## ICMP errors -/

/-- A 16-bit field from its two octets, as the spec's `word`. -/
theorem word_spec (hi lo : U8) :
    ∃ w : U16, word hi lo = ok w ∧ w.val = UdpSpec.word (octet hi) (octet lo) := by
  unfold word
  have h1 : (core.convert.num.FromU16U8.from hi).val = hi.val := core.convert.num.FromU16U8.from_val_eq hi
  have h2 : (core.convert.num.FromU16U8.from lo).val = lo.val := core.convert.num.FromU16U8.from_val_eq lo
  have hh := hi.hmax
  have hl := lo.hmax
  obtain ⟨m, hm, hmv⟩ := Library.ok_of_spec (U16.mul_spec
    (x := core.convert.num.FromU16U8.from hi) (y := 256#u16) (by rw [h1]; scalar_tac))
  obtain ⟨w, hw, hwv⟩ := Library.ok_of_spec (U16.add_spec (x := m)
    (y := core.convert.num.FromU16U8.from lo) (by rw [hmv, h2]; scalar_tac))
  refine ⟨w, by simp [lift, hm, hw], ?_⟩
  rw [hwv, hmv, h1, h2]
  simp [UdpSpec.word, octet]
  ring

theorem slice_index (sl : Slice U8) (i : Usize) (h : i.val < sl.val.length) :
    Slice.index_usize sl i = ok sl.val[i.val] := by
  obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Slice.index_usize_spec sl i h)
  rw [hx, hxv]

theorem enqueue_eq (a : UdpSpec.State) (b : UdpSpec.Binding) (d : UdpSpec.Delivery) :
    UdpSpec.enqueue a b d = setInbox a b (a.inbox b ++ [d]) := by
  unfold UdpSpec.enqueue setInbox
  congr 1
  funext x
  split <;> simp_all

theorem get_mut_same (s : Udp P B N M) (i : Usize) (k : Binding) (v : Inbox B M)
    (hi : i.val < s.bindings.rows.val.length) (hrow : s.bindings.rows.val[i.val] = some (k, v))
    (back : Option (Inbox B M) → fictionet_core.table.Table Binding (Inbox B M) N)
    (hb' : ∀ x, (back x).rows.val = s.bindings.rows.val.modify i.val (TableProofs.putValue x)) :
    back (some v) = s.bindings := by
  have hrows : (back (some v)).rows.val = s.bindings.rows.val := by
    rw [hb']
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      rw [List.getElem_modify]
      split
      · rename_i hij; subst hij; rw [hrow]; rfl
      · rfl
  cases hb : back (some v) with
  | mk rows =>
    cases ht : s.bindings with
    | mk rows' =>
      rw [hb] at hrows; rw [ht] at hrows
      simp only [fictionet_core.table.Table.mk.injEq]
      rw [Array.eq_iff]; exact hrows

/-- An ICMP error from IP, as the spec's `receiveIcmp` (RFC 1122 4.1.3.3):
the report goes, whole, to the endpoint that sent the original datagram
when its receive buffer has room for the report's charge; otherwise it is
dropped and counted under its reason. -/
theorem receive_icmp_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (s : Udp P B N M) (a : UdpSpec.State) (h : Rel bytes s a) (e : IcmpError B) :
    ∃ s', Udp.receive_icmp ipI asRef s e = ok s' ∧
      Rel bytes s' (UdpSpec.receiveIcmp a (icmpError bytes e)) := by
  obtain ⟨sl, hsl, hslv⟩ := hasRef e.quoted
  unfold Udp.receive_icmp UdpSpec.receiveIcmp
  simp only [hsl, bind_ok]
  have hq : (icmpError bytes e).quoted = sl.val.map octet := by simp [icmpError, hslv]
  rw [hq]
  by_cases hshort : sl.val.length < 4
  · have hlt : Slice.len sl < 4#usize := (UScalar.lt_equiv _ _).mpr (by rw [Slice.len_val]; exact hshort)
    simp only [hlt, ↓reduceIte]
    have hm : ∀ x0 x1 x2 x3 rest, sl.val.map octet ≠ x0 :: x1 :: x2 :: x3 :: rest := by
      intro x0 x1 x2 x3 rest he
      have := congrArg List.length he
      simp at this; omega
    obtain ⟨s', hd, hr⟩ := h.drop bytes ipI asRef .IcmpShort
    refine ⟨s', hd, ?_⟩
    split
    · rename_i x0 x1 x2 x3 rest he; exact absurd he (hm x0 x1 x2 x3 rest)
    · exact hr
  · have hlt : ¬ Slice.len sl < 4#usize := fun h' => hshort (by
      have := (UScalar.lt_equiv _ _).mp h'; rwa [Slice.len_val] at this)
    simp only [hlt, ↓reduceIte]
    have h0 : 0 < sl.val.length := by omega
    have h1 : 1 < sl.val.length := by omega
    have h2 : 2 < sl.val.length := by omega
    have h3 : 3 < sl.val.length := by omega
    obtain ⟨x0, x1, x2, x3, rest, hl⟩ : ∃ x0 x1 x2 x3 rest, sl.val = x0 :: x1 :: x2 :: x3 :: rest := by
      match hm : sl.val with
      | x0 :: x1 :: x2 :: x3 :: rest => exact ⟨_, _, _, _, _, rfl⟩
      | [] => rw [hm] at h3; simp at h3
      | [_] => rw [hm] at h3; simp at h3
      | [_, _] => rw [hm] at h3; simp at h3
      | [_, _, _] => rw [hm] at h3; simp at h3
    have e0 : sl.val[0] = x0 := by simp [hl]
    have e1 : sl.val[1] = x1 := by simp [hl]
    have e2 : sl.val[2] = x2 := by simp [hl]
    have e3 : sl.val[3] = x3 := by simp [hl]
    obtain ⟨lp, hlp, hlpv⟩ := word_spec x0 x1
    obtain ⟨rp, hrp, hrpv⟩ := word_spec x2 x3
    have i0 : Slice.index_usize sl 0#usize = ok x0 := by rw [slice_index sl 0#usize h0]; exact congrArg ok e0
    have i1 : Slice.index_usize sl 1#usize = ok x1 := by rw [slice_index sl 1#usize h1]; exact congrArg ok e1
    have i2 : Slice.index_usize sl 2#usize = ok x2 := by rw [slice_index sl 2#usize h2]; exact congrArg ok e2
    have i3 : Slice.index_usize sl 3#usize = ok x3 := by rw [slice_index sl 3#usize h3]; exact congrArg ok e3
    simp only [i0, i1, i2, i3, hlp, hrp, bind_ok, hl, List.map_cons]
    obtain ⟨r, hr, hrb, hro⟩ := lookup_refines ipI asRef s a h.bound e.local_address lp
    have hla : (icmpError bytes e).localAddress = addr e.local_address := rfl
    rw [hla, ← hlpv, hr, bind_ok, ← hrb]
    cases r with
    | none =>
      obtain ⟨s', hd, hrel⟩ := h.drop bytes ipI asRef .IcmpNoPort
      exact ⟨s', hd, hrel⟩
    | some i =>
      obtain ⟨hi, k, hk⟩ := hro i rfl
      cases hrow : s.bindings.rows.val[i.val] with
      | none => rw [hrow] at hk; cases hk
      | some kv =>
        rcases kv with ⟨k', v⟩
        rw [hrow] at hk
        simp only [TableProofs.keyOf, Option.some.injEq] at hk
        subst hk
        have hrb' : rowBinding s.bindings (some i) = some (binding k') := by
          simp [rowBinding, List.getElem?_eq_getElem hi, hrow, TableProofs.keyOf]
        rw [hrb']
        simp only
        obtain ⟨back, hget, hb'⟩ := TableProofs.get_mut_spec s.bindings i
        have hval : (s.bindings.rows.val[i.val]?).bind TableProofs.valueOf = some v := by
          rw [List.getElem?_eq_getElem hi, hrow]; rfl
        rw [hval] at hget
        obtain ⟨xs, hq, hm, huv, hd⟩ := h.rows _ (hrow ▸ List.getElem_mem hi)
        have hkb : binding k' ∈ a.bound := (h.bound.1 k').mp ⟨i.val, hi, by rw [hrow]; rfl⟩
        have hwithin := h.within _ hkb
        have hbuf := h.buffer
        obtain ⟨room, hroom, hroomv⟩ := Library.ok_of_spec (Usize.sub_spec
          (x := s.config.receive_buffer) (y := v.used) (by rw [huv, ← hbuf]; exact hwithin))
        by_cases hfull : a.receiveBuffer < UdpSpec.used a (binding k') + UdpSpec.icmpReportCharge
        · have hlt : room < fictionet_proto_udp.udp.HEADER_LEN := (UScalar.lt_equiv _ _).mpr (by
            rw [hroomv.1, header_len_val, huv, ← hbuf]; simp [UdpSpec.icmpReportCharge] at hfull; omega)
          simp only [hfull, ↓reduceIte]
          have hsame := get_mut_same s i k' v hi hrow back hb'
          obtain ⟨s', hd', hrel⟩ := h.drop bytes ipI asRef .Full
          refine ⟨s', ?_, hrel⟩
          have : ({ s with bindings := back (some v) } : Udp P B N M) = s := by rw [hsame]
          have hltv : room.val < 8 := by rw [← header_len_val]; exact (UScalar.lt_equiv _ _).mp hlt
          simp [hget, hroom, hltv, header_len_val, this, hd']
        · have hge : ¬ room < fictionet_proto_udp.udp.HEADER_LEN := fun h' => hfull (by
            have := (UScalar.lt_equiv _ _).mp h'
            rw [hroomv.1, header_len_val, huv, ← hbuf] at this
            simp [UdpSpec.icmpReportCharge]; omega)
          simp only [hfull, ↓reduceIte]
          have hlen : xs.length = (a.inbox (binding k')).length := by rw [← hm]; simp
          have hcount := UdpSpec.used_bounds_deliveries a (binding k')
          have hroomM : xs.length < M.val := by
            have := h.fits
            simp [UdpSpec.icmpReportCharge] at hfull
            omega
          let rep : IcmpReport B := { error := e, local_port := lp, remote_port := rp }
          obtain ⟨res, q, hpush, hcase⟩ := QueueProofs.push_spec v.deliveries xs hq (.IcmpError rep)
          rcases hcase with ⟨_, hok, hq'⟩ | ⟨hbad, _, _⟩
          swap
          · omega
          subst hok
          obtain ⟨u, hu, huv'⟩ := Library.ok_of_spec (Usize.add_spec (x := v.used)
            (y := fictionet_proto_udp.udp.HEADER_LEN) (by
              rw [header_len_val]; have := s.config.receive_buffer.hmax
              simp [UdpSpec.icmpReportCharge] at hfull; scalar_tac))
          have hdel : delivery bytes (.IcmpError rep) = .icmpError { error := icmpError bytes e, localPort := lp.val, remotePort := UdpSpec.word (octet x2) (octet x3) } := by
            simp [delivery, rep, hrpv]
          refine ⟨{ s with bindings := back (some { deliveries := q, used := u }) },
            by
              have hgev : ¬ room.val < 8 := fun h' => hge ((UScalar.lt_equiv _ _).mpr (by rw [header_len_val]; exact h'))
              have hpush' := hpush
              simp only [rep] at hpush'
              simp [hget, hroom, hgev, header_len_val, hpush', hu], ?_⟩
          rw [enqueue_eq]
          have hused' : ∀ d, specCost d = 8 →
              UdpSpec.used (setInbox a (binding k') (a.inbox (binding k') ++ [d])) (binding k') =
                UdpSpec.used a (binding k') + 8 := by
            intro d hd8
            rw [used_eq, used_eq]; simp [setInbox, hd8]
          exact h.set_row bytes i k' _ back hget hi (by rw [hrow]; rfl) _ _
            ⟨xs ++ [.IcmpError rep], hq', by simp [setInbox, hm, hdel],
              by rw [hused' _ rfl]; show u.val = _; rw [huv', header_len_val, huv],
              fun d hd' => by
                rcases List.mem_append.mp hd' with hx | hx
                · exact hd d hx
                · simp at hx; subst hx; trivial⟩
            (by rw [hused' _ rfl]; simp [UdpSpec.icmpReportCharge] at hfull; omega)

end UdpEngine
