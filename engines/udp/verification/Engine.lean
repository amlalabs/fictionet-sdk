import UdpRefines
import Queue
import PortHash

/-! # The engine's state as the spec's state

`Rel bytes s a` says the translated engine state `s` is the spec state `a`:
the binding table holds the spec's bound endpoints, the queue at each
row's position (kept outside the table) holds that endpoint's unread
deliveries in order and the row's counts charge them as the spec's `used`
does, a vacant row's queue is empty, endpoints that are not bound have
nothing waiting, and the settings, the answer, what waits for IP and the
diagnostic drop counts agree exactly.

The environment is stated, not assumed to be anything in particular:
`AsRefLaw` says what the caller's buffers hold (their meaning is `bytes`),
and `IpLaw` says the engine's `Ip` calls are the spec's `addresses` and
`IpServices`. Every theorem holds for every such environment.

Transitions proved for every related state and every input, as spec
`Transition` steps: `read_refines` (drainUser), `bind_refines`,
`unbind_refines` (the queue is emptied in place), the queries and advice
(`command_*_refines`), `receive_icmp_refines`, and a new host view
(`set_ip_refines`).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_udp
open fictionet_core.net.header fictionet_core.endpoints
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
    rest_four := by simp,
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
  | .IcmpShort => .icmpShort
  | .IcmpNoPort => .icmpNoPort
  | .SourceQuench => .sourceQuench
  | .SourceWithdrawn => .sourceWithdrawn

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
  | .icmpShort => 9
  | .icmpNoPort => 10
  | .sourceQuench => 11
  | .sourceWithdrawn => 12

theorem slot_lt (r : UdpSpec.DropReason) : slot r < 13 := by cases r <;> decide

theorem slot_inj (r q : UdpSpec.DropReason) (h : slot r = slot q) : r = q := by
  cases r <;> cases q <;> first | rfl | (simp [slot] at h)

/-! ## The relation -/

/-- Row `i`: its table entry and its queue, which sits outside the table at
the same position. A vacant row's queue is empty. A bound endpoint's queue
holds, in order, the unread deliveries the spec holds for it, its count of
octets is the spec's `used`, and its count of reports is the spec's
`reports`. -/
def RowOk (bytes : B → List UdpSpec.Octet) (a : UdpSpec.State) :
    Option (Binding × Counts) → fictionet_core.queue.Queue (Delivery B) M → Prop
  | none, q => QueueProofs.Holds q []
  | some (k, v), q => ∃ xs, QueueProofs.Holds q xs ∧
      xs.map (delivery bytes) = a.inbox (binding k) ∧
      v.used.val = UdpSpec.used a (binding k) ∧
      v.reports.val = UdpSpec.reports a (binding k) ∧ ∀ d ∈ xs, DeliveryOk bytes d

/-- Endpoint `b` holds `reportCapacity` unread ICMP error reports. -/
def isFull (a : UdpSpec.State) (b : UdpSpec.Binding) : Bool :=
  decide (a.reportCapacity ≤ UdpSpec.reports a b)

/-- How many bound endpoints hold `reportCapacity` unread reports: the
engine's `full`. -/
def fullCount (a : UdpSpec.State) : Nat := a.bound.countP (isFull a)

structure Rel (bytes : B → List UdpSpec.Octet) (s : Udp P B N M) (a : UdpSpec.State) :
    Prop where
  bound : BoundRel s.bindings.table a.bound
  nodup : a.bound.Nodup
  rows : ∀ (i : Nat) (o : Option (Binding × Counts)) (q : fictionet_core.queue.Queue (Delivery B) M),
    s.bindings.table.rows.val[i]? = some o → s.inboxes.val[i]? = some q → RowOk bytes a o q
  unbound : ∀ b, b ∉ a.bound → a.inbox b = []
  capacity : a.socketCapacity = N.val
  buffer : a.receiveBuffer = s.config.receive_buffer.val
  fits : a.receiveBuffer / 8 + a.reportCapacity ≤ M.val
  within : ∀ b ∈ a.bound, UdpSpec.used a b ≤ a.receiveBuffer
  low : a.ephemeralPorts.low.val = s.config.ephemeral_low.val
  high : a.ephemeralPorts.high.val = s.config.ephemeral_high.val
  report : a.reportUnreachable = s.config.report_unreachable
  checksum : a.requireChecksum = s.config.require_checksum
  answer : s.answer.map answerOf = a.answer
  ip : IpRel bytes s a
  drops : ∀ r, (s.drops.val[slot r]!).val = a.drops r
  reportCapacity : a.reportCapacity = s.config.report_capacity.val
  reportsWithin : ∀ b ∈ a.bound, UdpSpec.reports a b ≤ a.reportCapacity
  reportsPositive : 0 < a.reportCapacity
  full : s.full.val = fullCount a

/-! ## Full endpoints -/

/-- No endpoint is full exactly when the count of full ones is zero. -/
theorem fullCount_eq_zero (a : UdpSpec.State) :
    fullCount a = 0 ↔ UdpSpec.reportsFull a = false := by
  simp [fullCount, isFull, UdpSpec.reportsFull, List.countP_eq_zero, List.any_eq_false]

/-- Whether an endpoint is full depends only on the capacity and its
deliveries. -/
theorem isFull_congr (a a' : UdpSpec.State) (x : UdpSpec.Binding)
    (hc : a'.reportCapacity = a.reportCapacity) (hi : a'.inbox x = a.inbox x) :
    isFull a' x = isFull a x := by
  unfold isFull UdpSpec.reports
  rw [hc, hi]

/-- Changing a predicate at one member `k` of a list without duplicates
changes its count by what the predicate says at `k`. -/
theorem countP_change {α : Type} (l : List α) (k : α) (f g : α → Bool) (hn : l.Nodup)
    (hk : k ∈ l) (same : ∀ x ∈ l, x ≠ k → f x = g x) :
    l.countP g + (if f k then 1 else 0) = l.countP f + (if g k then 1 else 0) := by
  induction l with
  | nil => cases hk
  | cons y ys ih =>
    rw [List.nodup_cons] at hn
    simp only [List.countP_cons]
    by_cases hy : y = k
    · subst hy
      have hys : ys.countP f = ys.countP g := List.countP_congr (fun x hx => by
        rw [same x (List.mem_cons_of_mem _ hx) (fun e => hn.1 (e ▸ hx))])
      rw [hys]
      omega
    · have hk' : k ∈ ys := by
        rcases List.mem_cons.mp hk with e | e
        · exact absurd e.symm hy
        · exact e
      have := ih hn.2 hk' (fun x hx hne => same x (List.mem_cons_of_mem _ hx) hne)
      rw [same y List.mem_cons_self hy]
      omega

/-- The count of full endpoints is at most the count of bound ones. -/
theorem fullCount_le (a : UdpSpec.State) : fullCount a ≤ a.bound.length :=
  List.countP_le_length

/-- An endpoint full exactly when its count equals the capacity, for a count
within the capacity. -/
theorem full_decide (x c : Usize) (n m : Nat) (hx : x.val = n) (hc : c.val = m) (hle : n ≤ m) :
    decide (x = c) = decide (m ≤ n) := by
  by_cases h : m ≤ n
  · have : x = c := UScalar.eq_of_val_eq (by omega)
    simp [this, h]
  · have : x ≠ c := fun e => h (by subst e; omega)
    simp [this, h]

theorem inboxes_length (s : Udp P B N M) :
    s.inboxes.val.length = s.bindings.table.rows.val.length := by
  rw [s.inboxes.property, TableProofs.rows_length]

/-- Row `i` of a related state, with its queue. -/
theorem Rel.row {bytes : B → List UdpSpec.Octet} {s : Udp P B N M} {a : UdpSpec.State}
    (h : Rel bytes s a) (i : Nat) (hi : i < s.bindings.table.rows.val.length) :
    RowOk bytes a s.bindings.table.rows.val[i] (s.inboxes.val[i]'(by rw [inboxes_length]; exact hi)) :=
  h.rows i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem _)

/-- Canonical binding enumeration preserves every part of the relation. -/
theorem Rel.ordered (bytes : B → List UdpSpec.Octet) {s : Udp P B N M} {a : UdpSpec.State}
    (h : Rel bytes s a) : Rel bytes s { a with bound := UdpSpec.orderedBindings a.bound } := by
  obtain ⟨⟨hb, hd, hi⟩, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, ha, hip,
    hdrop, hrc, hrw, hpos, hfu⟩ := h
  refine ⟨⟨?_, hd, ?_⟩, (UdpSpec.orderedBindings_perm a.bound).nodup_iff.mpr hn,
    hr, ?_, hc, hbuf, hf, ?_, hlo, hhi, hrep, hch, ha, hip, hdrop, hrc, ?_, hpos, ?_⟩
  · intro b; simpa using hb b
  · intro b hm; exact hi b (by simpa using hm)
  · intro b hm; exact hu b (by simpa using hm)
  · intro b hm; exact hw b (by simpa using hm)
  · intro b hm; exact hrw b (by simpa using hm)
  · rw [hfu]
    exact ((UdpSpec.orderedBindings_perm a.bound).countP_eq _).symm

/-- With the host fixed and bindings canonically ordered, one runtime
state represents exactly one specification state. -/
theorem Rel.unique (bytes : B → List UdpSpec.Octet) {s : Udp P B N M}
    {a b : UdpSpec.State} (ha : Rel bytes s a) (hb : Rel bytes s b)
    (addresses : a.addresses = b.addresses) (services : a.ip = b.ip)
    (oa : UdpSpec.orderedBindings a.bound = a.bound)
    (ob : UdpSpec.orderedBindings b.bound = b.bound) : a = b := by
  have members : ∀ k, k ∈ a.bound ↔ k ∈ b.bound := by
    intro k
    constructor
    · intro hk
      obtain ⟨raw, rfl⟩ := ha.bound.2.2 k hk
      exact (hb.bound.1 raw).mp ((ha.bound.1 raw).mpr hk)
    · intro hk
      obtain ⟨raw, rfl⟩ := hb.bound.2.2 k hk
      exact (ha.bound.1 raw).mp ((hb.bound.1 raw).mpr hk)
  have bound : a.bound = b.bound := by
    rw [← oa, ← ob]
    exact UdpSpec.orderedBindings_eq_of_perm
      ((List.perm_ext_iff_of_nodup ha.nodup hb.nodup).mpr members)
  have inbox : a.inbox = b.inbox := by
    funext k
    by_cases hk : k ∈ a.bound
    · obtain ⟨raw, hr⟩ := ha.bound.2.2 k hk
      obtain ⟨i, hi, he⟩ := (ha.bound.1 raw).mpr (by rw [hr]; exact hk)
      have hrowa := ha.row i hi
      have hrowb := hb.row i hi
      cases row : s.bindings.table.rows.val[i] with
      | none => simp [row, TableProofs.keyOf] at he
      | some entry =>
        rcases entry with ⟨key, c⟩
        have key_eq : key = raw := by simpa [row, TableProofs.keyOf] using he
        have meaning : binding key = k := key_eq ▸ hr
        rw [row] at hrowa hrowb
        obtain ⟨xs, hxs, hxa, -, -, -⟩ := hrowa
        obtain ⟨ys, hys, hya, -, -, -⟩ := hrowb
        have same := QueueProofs.holds_unique _ xs ys hxs hys
        rw [← meaning, ← hxa, ← hya, same]
    · rw [ha.unbound k hk, hb.unbound k (fun hm => hk ((members k).mpr hm))]
  have capacity := ha.capacity.trans hb.capacity.symm
  have buffer := ha.buffer.trans hb.buffer.symm
  have reportCapacity := ha.reportCapacity.trans hb.reportCapacity.symm
  have low : a.ephemeralPorts.low = b.ephemeralPorts.low :=
    Fin.eq_of_val_eq (ha.low.trans hb.low.symm)
  have high : a.ephemeralPorts.high = b.ephemeralPorts.high :=
    Fin.eq_of_val_eq (ha.high.trans hb.high.symm)
  have range : a.ephemeralPorts = b.ephemeralPorts := by
    cases ea : a.ephemeralPorts
    cases eb : b.ephemeralPorts
    simp only [ea, eb] at low high
    simp only [UdpSpec.PortRange.mk.injEq]
    exact ⟨low, high⟩
  have report := ha.report.trans hb.report.symm
  have checksum := ha.checksum.trans hb.checksum.symm
  have answer := ha.answer.symm.trans hb.answer
  have pending := ha.ip.1.symm.trans hb.ip.1
  have waiting := ha.ip.2.1.symm.trans hb.ip.2.1
  have turn : a.ipTurn = b.ipTurn := by
    have ht := ha.ip.2.2.symm.trans hb.ip.2.2
    cases hta : a.ipTurn <;> cases htb : b.ipTurn <;>
      first | rfl | simp [hta, htb] at ht
  have drops : a.drops = b.drops := funext (fun r => (ha.drops r).symm.trans (hb.drops r))
  cases a
  cases b
  simp_all

#print axioms Rel.unique

/-- The unique canonical projection of a runtime state on a fixed host.
The fallback only makes the projection total on malformed runtime states;
every state related by the refinement contracts uses the first branch. -/
noncomputable def fixedView (bytes : B → List UdpSpec.Octet)
    (addresses : List UdpSpec.Address) (services : UdpSpec.IpServices)
    (s : Udp P B N M) : UdpSpec.State := by
  classical
  exact if h : ∃ a, Rel bytes s a ∧ a.addresses = addresses ∧ a.ip = services ∧
      UdpSpec.orderedBindings a.bound = a.bound then Classical.choose h
  else UdpSpec.initial addresses services s.config.receive_buffer.val s.config.report_capacity.val
    ⟨1024, 65535, by decide, by decide⟩ s.config.report_unreachable s.config.require_checksum N.val

/-- The fixed projection agrees exactly with every canonical related state. -/
theorem fixedView_eq (bytes : B → List UdpSpec.Octet) (s : Udp P B N M)
    (a : UdpSpec.State) (h : Rel bytes s a)
    (ordered : UdpSpec.orderedBindings a.bound = a.bound) :
    fixedView bytes a.addresses a.ip s = a := by
  have exists_ : ∃ b, Rel bytes s b ∧ b.addresses = a.addresses ∧ b.ip = a.ip ∧
      UdpSpec.orderedBindings b.bound = b.bound := ⟨a, h, rfl, rfl, ordered⟩
  rw [fixedView, dite_eq_left exists_]
  obtain ⟨rel, addresses, services, canonical⟩ := Classical.choose_spec exists_
  exact rel.unique bytes h addresses services canonical ordered

#print axioms fixedView_eq

/-! ## Counting a drop -/

/-- A reason's count sits at its place in the enum: its discriminant. -/
theorem index_spec (r : DropReason) :
    ∃ i, IScalar.hcast .Usize (read_discriminant r) = i ∧ i.val = slot (reason r) := by
  refine ⟨_, rfl, ?_⟩
  rcases System.Platform.numBits_eq with h | h <;> cases r <;>
    simp [slot, reason, read_discriminant, DropReason.read_discriminant, h]

theorem drop_spec (ipI : Ip P) (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M)
    (r : DropReason) :
    ∃ d : Array U64 13#usize, Udp.drop ipI asRef s r = ok { s with drops := d } ∧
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
  obtain ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, _, ⟨_, hrr, ht⟩, hd, hrc, hrw, hpos, hfu⟩ := h
  exact ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, by simp [hx], ⟨rfl, hrr, ht⟩, hd, hrc, hrw, hpos, hfu⟩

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
  refine ⟨_, rfl, ?_⟩
  have hval :
      (core.num.Usize.saturating_sub c fictionet_proto_udp.udp.HEADER_LEN).val =
        c.val - fictionet_proto_udp.udp.HEADER_LEN.val := by
    simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val,
      BitVec.toNat_ofNat, Nat.zero_max]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.bv.isLt)
  rw [hval, header_len_val, hcv]
  split <;> omega

theorem Rel.answer_only (bytes : B → List UdpSpec.Octet) {s : Udp P B N M}
    {a : UdpSpec.State} (h : Rel bytes s a) (x : Answer) :
    Rel bytes { s with answer := some x } { a with answer := some (answerOf x) } := by
  obtain ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, _, hip, hd, hrc, hrw, hpos, hfu⟩ := h
  exact ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, rfl, hip, hd, hrc, hrw, hpos, hfu⟩

/-- GET_SRCADDR, as the spec's `querySource` (RFC 1122 4.1.4, 3.4). -/
theorem command_source_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M) (a : UdpSpec.State)
    (h : Rel bytes s a) (hip : IpLaw ipI s.ip a.addresses a.ip) (remote : Address) (tos : U8) :
    ∃ s', Udp.command ipI asRef s (.SourceAddress remote tos) = ok s' ∧
      Rel bytes s' (UdpSpec.querySource a (addr remote) (octet tos)) ∧ s'.ip = s.ip := by
  obtain ⟨o, ho, hov⟩ := hip.source remote tos
  refine ⟨{ s with answer := some (.Source remote tos o) }, by simp only [Udp.command, ho, bind_ok], ?_, rfl⟩
  have := h.answer_only bytes (.Source remote tos o)
  simpa [UdpSpec.querySource, answerOf, hov] using this

/-- GET_MAXSIZES, as the spec's `queryMaxSizes` (RFC 1122 4.1.4, 3.4). -/
theorem command_max_sizes_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M) (a : UdpSpec.State)
    (h : Rel bytes s a) (hip : IpLaw ipI s.ip a.addresses a.ip) (l r : Address) (tos : U8) :
    ∃ s', Udp.command ipI asRef s (.MaxSizes l r tos) = ok s' ∧
      Rel bytes s' (UdpSpec.queryMaxSizes a (addr l) (addr r) (octet tos)) ∧ s'.ip = s.ip := by
  obtain ⟨x, y, hxy, hm⟩ := hip.max_sizes l r tos
  obtain ⟨px, hpx, hpxv⟩ := max_payload_spec (N := N) (M := M) ipI asRef (addr r).isV4 x
  obtain ⟨py, hpy, hpyv⟩ := max_payload_spec (N := N) (M := M) ipI asRef (addr r).isV4 y
  refine ⟨{ s with answer := some (.MaxSizes l r tos px py) },
    by simp [Udp.command, hxy, is_v4_spec, hpx, hpy], ?_, rfl⟩
  have := h.answer_only bytes (.MaxSizes l r tos px py)
  simpa [UdpSpec.queryMaxSizes, answerOf, hm, hpxv, hpyv] using this

/-- ADVISE_DELIVPROB passed on to IP, as the spec's `advise`. -/
theorem command_advise_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M) (a : UdpSpec.State)
    (h : Rel bytes s a) (adv : Advice) :
    ∃ s', Udp.command ipI asRef s (.Advise adv) = ok s' ∧
      Rel bytes s' (UdpSpec.advise a (advice adv)) ∧ s'.ip = s.ip := by
  refine ⟨_, rfl, ?_, rfl⟩
  have := h.reply bytes (.Advised adv) (some (.Advise adv)) _ rfl
  simpa [UdpSpec.advise, answerOf, request] using this

/-! ## Counting a drop, and changing one row -/

theorem RowOk.congr (bytes : B → List UdpSpec.Octet) {a a' : UdpSpec.State}
    (hi : a'.inbox = a.inbox) (o : Option (Binding × Counts))
    (q : fictionet_core.queue.Queue (Delivery B) M) (h : RowOk bytes a o q) :
    RowOk bytes a' o q := by
  cases o with
  | none => exact h
  | some kv =>
    obtain ⟨xs, hq, hm, hu, hrp, hd⟩ := h
    exact ⟨xs, hq, by rw [hi]; exact hm, by rw [hu]; simp [UdpSpec.used, hi],
      by rw [hrp]; simp [UdpSpec.reports, hi], hd⟩

/-- A drop the engine counts is the spec's `drop`. -/
theorem Rel.drop (bytes : B → List UdpSpec.Octet) {s : Udp P B N M} {a : UdpSpec.State}
    (h : Rel bytes s a) (ipI : Ip P) (asRef : core.convert.AsRef B (Slice U8)) (r : DropReason) :
    ∃ s', Udp.drop ipI asRef s r = ok s' ∧ Rel bytes s' (UdpSpec.drop a (reason r)) ∧
      s'.ip = s.ip := by
  obtain ⟨d, hd, hdv, hdo⟩ := drop_spec ipI asRef s r
  refine ⟨_, hd, ?_, rfl⟩
  obtain ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, ha, hip, hdr, hrc, hrw, hpos, hfu⟩ := h
  have hused : ∀ b, UdpSpec.used (UdpSpec.drop a (reason r)) b = UdpSpec.used a b := fun _ => rfl
  refine ⟨hb, hn, fun i o q h1 h2 => RowOk.congr bytes rfl o q (hr i o q h1 h2), hu, hc, hbuf, hf,
    fun b hb' => by rw [hused]; exact hw b hb', hlo, hhi, hrep, hch, ha, hip, fun q => ?_,
    hrc, fun b hb' => hrw b hb', hpos, hfu⟩
  simp only [UdpSpec.drop]
  by_cases hq : q = reason r
  · subst hq
    rw [hdv, hdr]; simp
  · simp only [hq, ↓reduceIte]
    rw [hdo _ (fun e => hq (slot_inj _ _ e)), hdr]

/-- A verdict the engine leaves for IP is the spec's. -/
theorem Rel.setVerdict (bytes : B → List UdpSpec.Octet) {s : Udp P B N M} {a : UdpSpec.State}
    (h : Rel bytes s a) (v : Verdict B) :
    Rel bytes { s with verdict := some v } { a with verdict := some (verdict bytes v) } := by
  obtain ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, ha, ⟨hp, -, ht⟩, hdr, hrc,
    hrw, hpos, hfu⟩ := h
  exact ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, ha, ⟨hp, rfl, ht⟩, hdr, hrc, hrw, hpos, hfu⟩

/-- A datagram the engine discards: the drop is counted and the verdict is
a release, as the spec's `release (drop a r)`. -/
theorem Rel.release (bytes : B → List UdpSpec.Octet) {s : Udp P B N M} {a : UdpSpec.State}
    (h : Rel bytes s a) (ipI : Ip P) (asRef : core.convert.AsRef B (Slice U8)) (r : DropReason) :
    ∃ v s', Udp.release ipI asRef s r = ok (v, s') ∧
      Rel bytes { s' with verdict := some v } (UdpSpec.release (UdpSpec.drop a (reason r))) ∧
      s'.ip = s.ip := by
  obtain ⟨s', hd, hrel, hip⟩ := h.drop bytes ipI asRef r
  exact ⟨.Release, s', by simp [Udp.release, hd], hrel.setVerdict bytes .Release, hip⟩

theorem binding_inj {a b : Binding} (h : binding a = binding b) : a = b :=
  (binding_eq_iff a b).mp h

/-- The spec's inbox with endpoint `b`'s list replaced by `q`. -/
def setInbox (a : UdpSpec.State) (b : UdpSpec.Binding) (q : List UdpSpec.Delivery) :
    UdpSpec.State :=
  { a with inbox := fun x => if x = b then q else a.inbox x }

/-- Endpoint `k`'s deliveries replaced: the count of full endpoints changes
by whether `k` was full and whether it is now. -/
theorem fullCount_setInbox (a : UdpSpec.State) (k : UdpSpec.Binding) (q : List UdpSpec.Delivery)
    (hn : a.bound.Nodup) (hk : k ∈ a.bound) :
    fullCount (setInbox a k q) + (if isFull a k then 1 else 0) =
      fullCount a + (if isFull (setInbox a k q) k then 1 else 0) :=
  countP_change a.bound k (isFull a) (isFull (setInbox a k q)) hn hk (fun x _ hx =>
    (isFull_congr a (setInbox a k q) x rfl (by simp [setInbox, hx])).symm)

/-- Endpoint `k`'s deliveries replaced by ones with as many reports: the
count of full endpoints is unchanged. -/
theorem fullCount_setInbox_same (a : UdpSpec.State) (k : UdpSpec.Binding)
    (q : List UdpSpec.Delivery) (hn : a.bound.Nodup) (hk : k ∈ a.bound)
    (same : UdpSpec.reports (setInbox a k q) k = UdpSpec.reports a k) :
    fullCount (setInbox a k q) = fullCount a := by
  have := fullCount_setInbox a k q hn hk
  have e : isFull (setInbox a k q) k = isFull a k := by
    simp only [isFull, same]; rfl
  rw [e] at this
  omega

theorem distinct_of_keys {V : Type} {t t' : List (Option (Binding × V))}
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

/-- Writing back a row's counts through `get_mut` sets that row. -/
theorem modify_put (rows : List (Option (Binding × Counts))) (i : Nat) (hi : i < rows.length)
    (k : Binding) (c c' : Counts) (hrow : rows[i] = some (k, c)) :
    rows.modify i (TableProofs.putValue (some c')) = rows.set i (some (k, c')) := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    rw [List.getElem_modify, List.getElem_set]
    split
    · rename_i hij
      subst hij
      simp [hrow, TableProofs.putValue]
    · rfl

/-- A row that holds endpoint `k2`, other than `k`, is as related after the
spec changes only `k`'s deliveries. -/
theorem RowOk.other (bytes : B → List UdpSpec.Octet) {a : UdpSpec.State} (k : Binding)
    (q : List UdpSpec.Delivery) (o : Option (Binding × Counts))
    (x : fictionet_core.queue.Queue (Delivery B) M) (h : RowOk bytes a o x)
    (hne : ∀ k2 v, o = some (k2, v) → binding k2 ≠ binding k) :
    RowOk bytes (setInbox a (binding k) q) o x := by
  cases o with
  | none => exact h
  | some e =>
    rcases e with ⟨k2, v⟩
    have hk := hne k2 v rfl
    obtain ⟨xs, hq, hm, huv, hrp, hd⟩ := h
    have hin : (setInbox a (binding k) q).inbox (binding k2) = a.inbox (binding k2) := by
      simp [setInbox, hk]
    exact ⟨xs, hq, by rw [hin]; exact hm, by rw [huv]; simp [UdpSpec.used, hin],
      by rw [hrp]; simp [UdpSpec.reports, hin], hd⟩

/-- Changing row `i`, which holds endpoint `k`, to new counts and a new queue,
with the spec changing only `k`'s unread deliveries, keeps the relation:
every other row, its queue and its endpoint's deliveries are untouched. -/
theorem Rel.set_row (bytes : B → List UdpSpec.Octet) {s : Udp P B N M} {a : UdpSpec.State}
    (h : Rel bytes s a) (i : Usize) (hi : i.val < s.bindings.table.rows.val.length) (k : Binding)
    (c : Counts) (hrow : s.bindings.table.rows.val[i.val] = some (k, c))
    (q : List UdpSpec.Delivery) (c' : Counts) (box : fictionet_core.queue.Queue (Delivery B) M)
    (t' : Endpoints Counts N)
    (ht' : t'.table.rows.val = s.bindings.table.rows.val.set i.val (some (k, c')))
    (hok : RowOk bytes (setInbox a (binding k) q) (some (k, c')) box)
    (hwithin : UdpSpec.used (setInbox a (binding k) q) (binding k) ≤ a.receiveBuffer)
    (hreports : UdpSpec.reports (setInbox a (binding k) q) (binding k) ≤ a.reportCapacity)
    (f : Usize) (hfull : f.val = fullCount (setInbox a (binding k) q)) :
    Rel bytes { s with bindings := t', inboxes := s.inboxes.set i box, full := f }
      (setInbox a (binding k) q) := by
  obtain ⟨⟨hmem, hdist, himg⟩, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, ha, hip, hdr,
    hrc, hrwi, hpos, hfu⟩ := h
  have hkb : binding k ∈ a.bound := (hmem k).mp ⟨i.val, hi, by rw [hrow]; rfl⟩
  have hl : t'.table.rows.val.length = s.bindings.table.rows.val.length := by rw [ht']; simp
  have hii : i.val < s.inboxes.val.length := by rw [inboxes_length]; exact hi
  have hkeys : TableProofs.keys t'.table.rows.val = TableProofs.keys s.bindings.table.rows.val := by
    rw [ht']
    apply List.ext_getElem
    · simp [TableProofs.keys]
    · intro j h1 h2
      simp only [TableProofs.keys, List.getElem_map, List.getElem_set]
      split
      · rename_i hij
        subst hij
        rw [hrow]
        rfl
      · rfl
  have hkey' : ∀ j (hj : j < t'.table.rows.val.length),
      TableProofs.keyOf t'.table.rows.val[j] = TableProofs.keyOf (s.bindings.table.rows.val[j]'(hl ▸ hj)) := by
    intro j hj
    have := congrArg (fun l => l[j]?) hkeys
    simpa [TableProofs.keys, List.getElem?_map, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (hl ▸ hj : j < s.bindings.table.rows.val.length)] using this
  have hothers : ∀ b, b ≠ binding k → (setInbox a (binding k) q).inbox b = a.inbox b := by
    intro b hb; simp [setInbox, hb]
  have hused : ∀ b, b ≠ binding k → UdpSpec.used (setInbox a (binding k) q) b = UdpSpec.used a b := by
    intro b hb; simp [UdpSpec.used, hothers b hb]
  have hcount : ∀ b, b ≠ binding k →
      UdpSpec.reports (setInbox a (binding k) q) b = UdpSpec.reports a b := by
    intro b hb; simp [UdpSpec.reports, hothers b hb]
  refine ⟨⟨fun b => ?_, distinct_of_keys hkeys hdist, himg⟩, hn, fun j o x hj1 hj2 => ?_,
    fun b hb => ?_, hc, hbuf, hf, fun b hb => ?_, hlo, hhi, hrep, hch, ha, hip, hdr, hrc,
    fun b hb => ?_, hpos, hfull⟩
  · change _ ↔ binding b ∈ a.bound
    rw [← hmem b]
    constructor
    · rintro ⟨j, hj, hkj⟩; exact ⟨j, hl ▸ hj, by rw [← hkey' j hj]; exact hkj⟩
    · rintro ⟨j, hj, hkj⟩; exact ⟨j, hl.symm ▸ hj, by rw [hkey' j _]; exact hkj⟩
  · have hj2' : (s.inboxes.val.set i.val box)[j]? = some x := by
      simpa [Array.set_val_eq] using hj2
    rw [ht'] at hj1
    by_cases hji : j = i.val
    · subst hji
      rw [List.getElem?_set_self hi] at hj1
      rw [List.getElem?_set_self hii] at hj2'
      cases hj1
      cases hj2'
      exact hok
    · rw [List.getElem?_set_ne (Ne.symm hji)] at hj1
      rw [List.getElem?_set_ne (Ne.symm hji)] at hj2'
      refine RowOk.other bytes k q o x (hr j o x hj1 hj2') (fun k2 v ho he => ?_)
      subst ho
      obtain ⟨hjl, hjv⟩ := List.getElem?_eq_some_iff.mp hj1
      exact hji (hdist j i.val hjl hi k (by rw [hjv, ← binding_inj he]; rfl) (by rw [hrow]; rfl))
  · have hne : b ≠ binding k := fun e => hb (e ▸ hkb)
    rw [hothers b hne]; exact hu b hb
  · by_cases hbk : b = binding k
    · subst hbk; exact hwithin
    · rw [hused b hbk]; exact hw b hb
  · by_cases hbk : b = binding k
    · subst hbk; exact hreports
    · rw [hcount b hbk]; exact hrwi b hb

/-! ## drainUser -/

/-- What the spec charges a delivery against the receive buffer. -/
def specCost : UdpSpec.Delivery → Nat
  | .datagram r => r.payload.length + 8
  | .icmpError _ => 0

/-- What a delivery counts against the report capacity. -/
def specCount : UdpSpec.Delivery → Nat
  | .datagram _ => 0
  | .icmpError _ => 1

theorem used_eq (a : UdpSpec.State) (b : UdpSpec.Binding) :
    UdpSpec.used a b = ((a.inbox b).map specCost).sum := by
  unfold UdpSpec.used
  congr 1

theorem reports_eq (a : UdpSpec.State) (b : UdpSpec.Binding) :
    UdpSpec.reports a b = ((a.inbox b).map specCount).sum := by
  unfold UdpSpec.reports
  congr 1

/-- A queued delivery's charge, as the engine counts it. -/
theorem cost_delivery (bytes : B → List UdpSpec.Octet) (d : Delivery B) (hd : DeliveryOk bytes d) :
    specCost (delivery bytes d) = match d with
      | .Datagram r => r.data.«end».val
      | .IcmpError _ => 0 := by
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

/-- A report read from endpoint `k`: `k` is no longer full, and the count of
full endpoints goes down by one exactly when `k` was full. -/
theorem fullCount_report_read (a : UdpSpec.State) (k : UdpSpec.Binding) (q : List UdpSpec.Delivery)
    (hn : a.bound.Nodup) (hk : k ∈ a.bound) (hle : UdpSpec.reports a k ≤ a.reportCapacity)
    (hnew : UdpSpec.reports (setInbox a k q) k + 1 = UdpSpec.reports a k) :
    fullCount (setInbox a k q) + (if isFull a k then 1 else 0) = fullCount a := by
  have hc := fullCount_setInbox a k q hn hk
  have hnf : isFull (setInbox a k q) k = false := by
    simp only [isFull, decide_eq_false_iff_not]
    show ¬ a.reportCapacity ≤ _
    omega
  rw [hnf] at hc
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc
  exact hc

/-- A report queued at endpoint `k`, which held fewer than `reportCapacity`:
the count of full endpoints goes up by one exactly when `k` is now full. -/
theorem fullCount_report_added (a : UdpSpec.State) (k : UdpSpec.Binding) (q : List UdpSpec.Delivery)
    (hn : a.bound.Nodup) (hk : k ∈ a.bound) (hlt : UdpSpec.reports a k < a.reportCapacity) :
    fullCount (setInbox a k q) = fullCount a + (if isFull (setInbox a k q) k then 1 else 0) := by
  have hc := fullCount_setInbox a k q hn hk
  have hnf : isFull a k = false := by
    simp only [isFull, decide_eq_false_iff_not]
    omega
  rw [hnf] at hc
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc
  exact hc

/-- Whether row `i`, holding `(k, v)`, is full. -/
theorem row_full_spec (ipI : Ip P) (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M)
    (i : Usize) (k : Binding) (v : Counts) (hi : i.val < s.bindings.table.rows.val.length)
    (hrow : s.bindings.table.rows.val[i.val] = some (k, v)) :
    Udp.row_full ipI asRef s i = ok (decide (v.reports = s.config.report_capacity)) := by
  have hgetv : Endpoints.get s.bindings i = ok (some v) := by
    rw [EndpointsProofs.get_spec, List.getElem?_eq_getElem hi, hrow]; rfl
  simp [Udp.row_full, hgetv]

/-- The oldest unread delivery of row `i`, bound to `k`: as the spec's
`userOutput` of that endpoint, and the engine is left as the spec is left. -/
theorem take_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M) (a : UdpSpec.State)
    (h : Rel bytes s a) (i : Usize) (k : Binding) (v : Counts)
    (hi : i.val < s.bindings.table.rows.val.length)
    (hrow : s.bindings.table.rows.val[i.val] = some (k, v)) :
    ∃ o s', Udp.take ipI asRef s i = ok (o, s') ∧
      o.map (delivery bytes) = (UdpSpec.userOutput a (binding k)).1 ∧
      Rel bytes s' (UdpSpec.userOutput a (binding k)).2 ∧ s'.ip = s.ip := by
  unfold Udp.take
  have hii : i.val < s.inboxes.val.length := by rw [inboxes_length]; exact hi
  have hrowok := h.row i.val hi
  rw [hrow] at hrowok
  obtain ⟨⟨sel, ibk⟩, hacc, hsel, hibk⟩ :=
    TableProofs.ok_of_spec (Array.index_mut_usize_spec s.inboxes i hii)
  subst hsel
  subst hibk
  obtain ⟨gback, hget, hgb⟩ := EndpointsProofs.get_mut_spec s.bindings i
  have hval : (s.bindings.table.rows.val[i.val]?).bind TableProofs.valueOf = some v := by
    rw [List.getElem?_eq_getElem hi, hrow]; rfl
  rw [hval] at hget
  obtain ⟨xs, hq, hm, huv, hrp, hd⟩ := hrowok
  obtain ⟨q, hpop, hq'⟩ := QueueProofs.pop_spec _ xs hq
  have hkb : binding k ∈ a.bound := (h.bound.1 k).mp ⟨i.val, hi, by rw [hrow]; rfl⟩
  have hsame : s.bindings.table.rows.val = s.bindings.table.rows.val.set i.val (some (k, v)) := by
    rw [← hrow]; exact (List.set_getElem_self hi).symm
  cases xs with
  | nil =>
    have he : a.inbox (binding k) = [] := by rw [← hm]; rfl
    refine ⟨none, { s with inboxes := s.inboxes.set i q },
      by simp [hacc, hpop], by simp [UdpSpec.userOutput, he], ?_, rfl⟩
    simp only [UdpSpec.userOutput, he]
    have := h.set_row bytes i hi k v hrow [] v q s.bindings hsame
      ⟨[], hq', by simp [setInbox], by rw [huv, used_eq, used_eq]; simp [setInbox, he],
        by rw [hrp, reports_eq, reports_eq]; simp [setInbox, he], by simp⟩
      (by rw [used_eq]; simp [setInbox]) (by rw [reports_eq]; simp [setInbox]) s.full
      (by rw [h.full, fullCount_setInbox_same a _ _ h.nodup hkb
            (by rw [reports_eq, reports_eq]; simp [setInbox, he])])
    rw [← he, setInbox_self] at this
    exact this
  | cons d rest =>
    have he : a.inbox (binding k) = delivery bytes d :: rest.map (delivery bytes) := by
      rw [← hm]; rfl
    have hdd := hd d (List.mem_cons_self ..)
    have husum : v.used.val = specCost (delivery bytes d) +
        ((rest.map (delivery bytes)).map specCost).sum := by
      rw [huv, used_eq, he]; simp
    have hrsum : v.reports.val = specCount (delivery bytes d) +
        ((rest.map (delivery bytes)).map specCount).sum := by
      rw [hrp, reports_eq, he]; simp
    have hused' : UdpSpec.used (setInbox a (binding k) (rest.map (delivery bytes))) (binding k)
        = ((rest.map (delivery bytes)).map specCost).sum := by
      rw [used_eq]; simp [setInbox]
    have hreports' :
        UdpSpec.reports (setInbox a (binding k) (rest.map (delivery bytes))) (binding k)
          = ((rest.map (delivery bytes)).map specCount).sum := by
      rw [reports_eq]; simp [setInbox]
    have hrwk := h.reportsWithin _ hkb
    have finish : ∀ (v' : Counts) (f : Usize),
        v'.used.val = v.used.val - specCost (delivery bytes d) →
        v'.reports.val = v.reports.val - specCount (delivery bytes d) →
        f.val = fullCount (setInbox a (binding k) (rest.map (delivery bytes))) →
        Rel bytes { s with bindings := gback (some v'), inboxes := s.inboxes.set i q, full := f }
          (UdpSpec.userOutput a (binding k)).2 := by
      intro v' f huv' hrp' hf'
      simp only [UdpSpec.userOutput, he]
      exact h.set_row bytes i hi k v hrow _ v' q (gback (some v'))
        (by rw [hgb, modify_put _ _ hi k v v' hrow])
        ⟨rest, hq', by simp [setInbox], by rw [hused', huv']; omega,
          by rw [hreports', hrp']; omega,
          fun x hx => hd x (List.mem_cons_of_mem _ hx)⟩
        (by rw [hused']; have := h.within _ hkb
            rw [used_eq, he, List.map_cons, List.sum_cons] at this; omega)
        (by rw [hreports']; have := h.reportsWithin _ hkb
            rw [reports_eq, he, List.map_cons, List.sum_cons] at this; omega)
        f hf'
    have hout : (some d).map (delivery bytes) = (UdpSpec.userOutput a (binding k)).1 := by
      simp [UdpSpec.userOutput, he]
    have hgetv : Endpoints.get s.bindings i = ok (some v) := by
      rw [EndpointsProofs.get_spec, List.getElem?_eq_getElem hi, hrow]; rfl
    cases d with
    | Datagram rr =>
      obtain ⟨h1, h2, h3⟩ := hdd
      have hc : specCost (delivery bytes (.Datagram rr)) = rr.data.«end».val :=
        cost_delivery bytes (.Datagram rr) ⟨h1, h2, h3⟩
      obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Usize.sub_spec (x := rr.data.«end»)
        (y := rr.data.start) (by omega))
      obtain ⟨y, hy, hyv⟩ := Library.ok_of_spec (Usize.add_spec (x := x)
        (y := fictionet_proto_udp.udp.HEADER_LEN) (by
          clear * - hxv h1 h2
          rw [header_len_val]; scalar_tac))
      have hyv' : y.val = rr.data.«end».val := by rw [hyv, hxv.1, header_len_val]; omega
      obtain ⟨u, hu, huv'⟩ := Library.ok_of_spec (Usize.sub_spec (x := v.used) (y := y)
        (by rw [hyv', husum, hc]; omega))
      exact ⟨some (.Datagram rr), _,
        by simp [hacc, hpop, hget, hx, hy, hu, charge, Udp.refund], hout,
        finish { v with used := u } s.full (by rw [huv'.1, hyv', hc])
          (by simp [delivery, specCount])
          (by rw [h.full, fullCount_setInbox_same a _ _ h.nodup hkb
                (by rw [hreports', ← hrp, hrsum]; simp [delivery, specCount])]), rfl⟩
    | IcmpError ee =>
      have hc : specCount (delivery bytes (.IcmpError ee)) = 1 := rfl
      obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (Usize.sub_spec (x := v.reports)
        (y := 1#usize) (by simp; rw [hrsum, hc]; omega))
      have hcount := fullCount_report_read a (binding k) (rest.map (delivery bytes)) h.nodup hkb
        hrwk (by rw [hreports', ← hrp, hrsum, hc]; omega)
      have hwas := full_decide v.reports s.config.report_capacity _ _ hrp h.reportCapacity.symm hrwk
      by_cases hwf : v.reports = s.config.report_capacity
      · have hfa : isFull a (binding k) = true := by
          rw [isFull, ← hwas]; simp [hwf]
        rw [hfa] at hcount
        simp at hcount
        obtain ⟨f, hf, hfv⟩ := Library.ok_of_spec (Usize.sub_spec (x := s.full)
          (y := 1#usize) (by simp; rw [h.full]; omega))
        exact ⟨some (.IcmpError ee), _,
          by
            have hr' : s.config.report_capacity - 1#usize = ok r := hwf ▸ hr
            simp [hacc, hpop, hget, hr', hgetv, hwf, hf, charge, Udp.refund, Udp.report_read,
              Udp.row_full], hout,
          finish { v with reports := r } f (by simp [delivery, specCost])
            (by rw [hrv.1, hc]; simp)
            (by rw [hfv.1, h.full]; simp; omega), rfl⟩
      · have hfa : isFull a (binding k) = false := by
          rw [isFull, ← hwas]; simp [hwf]
        rw [hfa] at hcount
        simp at hcount
        exact ⟨some (.IcmpError ee), _,
          by simp [hacc, hpop, hget, hr, hgetv, hwf, charge, Udp.refund, Udp.report_read,
            Udp.row_full], hout,
          finish { v with reports := r } s.full (by simp [delivery, specCost])
            (by rw [hrv.1, hc]; simp)
            (by rw [h.full]; omega), rfl⟩

/-- `drainUser`, for every state and endpoint: the engine gives the oldest
unread delivery of that endpoint, as the spec's `userOutput` does, and is
left as the spec is left. -/
theorem read_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M) (a : UdpSpec.State)
    (h : Rel bytes s a) (b : Binding) :
    ∃ o s', Udp.read ipI asRef s b = ok (o, s') ∧
      o.map (delivery bytes) = (UdpSpec.userOutput a (binding b)).1 ∧
      Rel bytes s' (UdpSpec.userOutput a (binding b)).2 ∧ s'.ip = s.ip := by
  obtain ⟨r, hr, hs, hn⟩ := find_exact s.bindings.table b
  unfold Udp.read Endpoints.find
  simp only [hr, bind_ok]
  cases r with
  | none =>
    have hnb : binding b ∉ a.bound := by
      intro hm
      obtain ⟨i, hi, hk⟩ := (h.bound.1 b).mpr hm
      exact hn rfl i hi hk
    have he := h.unbound _ hnb
    refine ⟨none, s, rfl, by simp [UdpSpec.userOutput, he], ?_, rfl⟩
    simp only [UdpSpec.userOutput, he]
    exact h
  | some i =>
    obtain ⟨hi, hk⟩ := hs i rfl
    cases hrow : s.bindings.table.rows.val[i.val] with
    | none => rw [hrow] at hk; cases hk
    | some e =>
      rcases e with ⟨k, v⟩
      rw [hrow] at hk
      simp only [TableProofs.keyOf, Option.some.injEq] at hk
      subst hk
      exact take_refines bytes ipI asRef s a h i k v hi hrow

/-! ## unbind -/

/-- Emptying a queue in place: the loop pops until the queue is empty. -/
theorem clear_loop_spec {T : Type} {L : Usize} :
    ∀ (xs : List T) (q : fictionet_core.queue.Queue T L), QueueProofs.Holds q xs →
      ∃ q', clear_loop q = ok q' ∧ QueueProofs.Holds q' [] := by
  intro xs
  induction xs with
  | nil =>
    intro q hq
    rw [clear_loop]
    simp only [QueueProofs.is_empty_spec q [] hq, decide_true, bind_ok, ↓reduceIte]
    exact ⟨q, rfl, hq⟩
  | cons x rest ih =>
    intro q hq
    obtain ⟨q1, hpop, hq1⟩ := QueueProofs.pop_spec q (x :: rest) hq
    obtain ⟨q', hloop, hq'⟩ := ih q1 hq1
    rw [clear_loop]
    simp only [QueueProofs.is_empty_spec q (x :: rest) hq, reduceCtorEq, decide_false, bind_ok,
      Bool.false_eq_true, ↓reduceIte, hpop]
    exact ⟨q', hloop, hq'⟩

/-- `clear` empties a queue where it is. -/
theorem clear_spec {T : Type} {L : Usize} (xs : List T) (q : fictionet_core.queue.Queue T L)
    (hq : QueueProofs.Holds q xs) : ∃ q', clear q = ok q' ∧ QueueProofs.Holds q' [] :=
  clear_loop_spec xs q hq

/-- Leaving out one member `k` of a list without duplicates takes what the
predicate says at `k` off its count. -/
theorem countP_filter_ne {α : Type} [DecidableEq α] (l : List α) (k : α) (f : α → Bool)
    (hn : l.Nodup) (hk : k ∈ l) :
    (l.filter (fun x => x != k)).countP f + (if f k then 1 else 0) = l.countP f := by
  induction l with
  | nil => cases hk
  | cons y ys ih =>
    rw [List.nodup_cons] at hn
    by_cases hy : y = k
    · subst hy
      have hys : ys.filter (fun x => x != y) = ys := by
        rw [List.filter_eq_self]
        intro x hx
        simp only [bne_iff_ne, ne_eq]
        intro e; exact hn.1 (e ▸ hx)
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hys,
        List.countP_cons]
    · have hk' : k ∈ ys := by
        rcases List.mem_cons.mp hk with e | e
        · exact absurd e.symm hy
        · exact e
      have hyk : (y != k) = true := by simpa using hy
      have := ih hn.2 hk'
      simp only [List.filter_cons, hyk, ↓reduceIte, List.countP_cons]
      omega

/-- Unbinding endpoint `b`: the count of full endpoints goes down by one
exactly when `b` was full. -/
theorem fullCount_unbind (a : UdpSpec.State) (b : UdpSpec.Binding) (hn : a.bound.Nodup)
    (hb : b ∈ a.bound) :
    fullCount (UdpSpec.unbind a b) + (if isFull a b then 1 else 0) = fullCount a := by
  have same : (a.bound.filter (fun x => x != b)).countP (isFull (UdpSpec.unbind a b)) =
      (a.bound.filter (fun x => x != b)).countP (isFull a) := by
    apply List.countP_congr
    intro x hx
    have hxb : x ≠ b := by simpa using (List.mem_filter.mp hx).2
    rw [isFull_congr a (UdpSpec.unbind a b) x rfl (by simp [UdpSpec.unbind, hxb])]
  have := countP_filter_ne a.bound b (isFull a) hn hb
  show (a.bound.filter (fun x => x != b)).countP (isFull (UdpSpec.unbind a b)) + _ = _
  rw [same]
  exact this

/-- Unbinding, as the spec's `unbind`: the endpoint's row is made vacant and
its queue emptied in place, discarding what it held; an endpoint that is not
bound changes nothing. -/
theorem unbind_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M) (a : UdpSpec.State)
    (h : Rel bytes s a) (b : Binding) :
    ∃ s', Udp.unbind ipI asRef s b = ok s' ∧ Rel bytes s' (UdpSpec.unbind a (binding b)) ∧
      s'.ip = s.ip := by
  obtain ⟨r, hr, hs, hn⟩ := find_exact s.bindings.table b
  unfold Udp.unbind Endpoints.find
  simp only [hr, bind_ok]
  have hrowok := h.row
  obtain ⟨⟨hmem, hdist, himg⟩, hnd, hrows, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, ha, hip, hdr,
    hrc, hrwi, hpos, hfu⟩ := h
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
    refine ⟨s, rfl, ?_, rfl⟩
    rw [hsame]
    exact ⟨⟨hmem, hdist, himg⟩, hnd, hrows, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, ha, hip, hdr,
      hrc, hrwi, hpos, hfu⟩
  | some i =>
    obtain ⟨hi, hk⟩ := hs i rfl
    have hii : i.val < s.inboxes.val.length := by rw [inboxes_length]; exact hi
    obtain ⟨t', hrem, ht'⟩ := EndpointsProofs.remove_spec s.bindings i
    obtain ⟨⟨sel, ibk⟩, hacc, hsel, hibk⟩ :=
      TableProofs.ok_of_spec (Array.index_mut_usize_spec s.inboxes i hii)
    subst hsel
    subst hibk
    have hold := hrowok i.val hi
    obtain ⟨v, hrowv⟩ : ∃ v, s.bindings.table.rows.val[i.val] = some (b, v) := by
      cases hrow : s.bindings.table.rows.val[i.val] with
      | none => rw [hrow] at hk; cases hk
      | some e =>
        rcases e with ⟨k', v⟩
        rw [hrow] at hk
        simp only [TableProofs.keyOf, Option.some.injEq] at hk
        subst hk
        exact ⟨v, rfl⟩
    rw [hrowv] at hold
    obtain ⟨xs, hxs, -, -, hrpv, -⟩ := hold
    obtain ⟨q', hclear, hq'⟩ := clear_spec xs _ hxs
    have hkb : binding b ∈ a.bound := (hmem b).mp ⟨i.val, hi, hk⟩
    have hwas := row_full_spec ipI asRef s i b v hi hrowv
    have hdec := full_decide v.reports s.config.report_capacity _ _ hrpv hrc.symm (hrwi _ hkb)
    have hcnt := fullCount_unbind a (binding b) hnd hkb
    suffices main : ∀ f : Usize, f.val = fullCount (UdpSpec.unbind a (binding b)) →
        Rel bytes { s with bindings := t', inboxes := s.inboxes.set i q', full := f }
          (UdpSpec.unbind a (binding b)) by
      by_cases hwf : v.reports = s.config.report_capacity
      · have hfa : isFull a (binding b) = true := by rw [isFull, ← hdec]; simp [hwf]
        rw [hfa] at hcnt
        simp at hcnt
        obtain ⟨f, hf, hfv⟩ := Library.ok_of_spec (Usize.sub_spec (x := s.full) (y := 1#usize)
          (by simp; rw [hfu]; omega))
        exact ⟨_, by simp [hrem, hacc, hclear, hwas, hwf, hf],
          main f (by rw [hfv.1, hfu]; simp; omega), rfl⟩
      · have hfa : isFull a (binding b) = false := by rw [isFull, ← hdec]; simp [hwf]
        rw [hfa] at hcnt
        simp at hcnt
        exact ⟨_, by simp [hrem, hacc, hclear, hwas, hwf], main s.full (by rw [hfu]; omega), rfl⟩
    intro f hfull
    have hl : t'.table.rows.val.length = s.bindings.table.rows.val.length := by rw [ht']; simp
    have hrow' : ∀ j (hj : j < t'.table.rows.val.length), t'.table.rows.val[j] =
        if i.val = j then none else s.bindings.table.rows.val[j]'(hl ▸ hj) := by
      intro j hj; simp only [ht', List.getElem_set]
    have hothers : ∀ x, x ≠ binding b → (UdpSpec.unbind a (binding b)).inbox x = a.inbox x := by
      intro x hx; simp [UdpSpec.unbind, hx]
    have hused : ∀ x, x ≠ binding b →
        UdpSpec.used (UdpSpec.unbind a (binding b)) x = UdpSpec.used a x := by
      intro x hx; simp [UdpSpec.used, hothers x hx]
    have hcount : ∀ x, x ≠ binding b →
        UdpSpec.reports (UdpSpec.unbind a (binding b)) x = UdpSpec.reports a x := by
      intro x hx; simp [UdpSpec.reports, hothers x hx]
    have hbound : (UdpSpec.unbind a (binding b)).bound = a.bound.filter (fun x => x != binding b) :=
      rfl
    refine ⟨⟨fun x => ?_, ?_, fun x hx => himg x (List.mem_of_mem_filter hx)⟩, ?_,
      fun j o x hj1 hj2 => ?_, fun x hx => ?_, hc, hbuf, hf,
      fun x hx => ?_, hlo, hhi, hrep, hch, ha, hip, hdr, hrc, fun x hx => ?_, hpos, hfull⟩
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
    · have hj2' : (s.inboxes.val.set i.val q')[j]? = some x := by
        simpa [Array.set_val_eq] using hj2
      rw [ht'] at hj1
      by_cases hji : j = i.val
      · subst hji
        rw [List.getElem?_set_self hi] at hj1
        rw [List.getElem?_set_self hii] at hj2'
        cases hj1
        cases hj2'
        exact hq'
      · rw [List.getElem?_set_ne (Ne.symm hji)] at hj1
        rw [List.getElem?_set_ne (Ne.symm hji)] at hj2'
        have hro := hrows j o x hj1 hj2'
        cases o with
        | none => exact hro
        | some e =>
          rcases e with ⟨k2, v⟩
          obtain ⟨hjl, hjv⟩ := List.getElem?_eq_some_iff.mp hj1
          obtain ⟨xs2, hq, hm, huv, hrp, hd⟩ := hro
          have hne : binding k2 ≠ binding b := by
            intro he
            have := hdist j i.val hjl hi b (by rw [hjv, ← binding_inj he]; rfl) hk
            exact hji this
          exact ⟨xs2, hq, by rw [hothers _ hne]; exact hm, by rw [hused _ hne]; exact huv,
            by rw [hcount _ hne]; exact hrp, hd⟩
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
    · rw [hbound, List.mem_filter] at hx
      have hxb : x ≠ binding b := by simpa using hx.2
      rw [hcount x hxb]
      exact hrwi x hx.1

/-! ### How many endpoints are bound -/

theorem distinct_tail {o : Option (Binding × Counts)} {l : List (Option (Binding × Counts))}
    (h : TableProofs.Distinct (o :: l)) : TableProofs.Distinct l := by
  intro i j hi hj k hki hkj
  have := h (i + 1) (j + 1) (by simp; omega) (by simp; omega) k (by simpa using hki)
    (by simpa using hkj)
  omega

theorem distinct_head {o : Option (Binding × Counts)} {l : List (Option (Binding × Counts))}
    (h : TableProofs.Distinct (o :: l)) (k : Binding) (hk : TableProofs.keyOf o = some k) :
    k ∉ l.filterMap TableProofs.keyOf := by
  intro hm
  obtain ⟨x, hx, hxk⟩ := List.mem_filterMap.mp hm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have := h 0 (j + 1) (by simp) (by simp; omega) k (by simpa using hk) (by simpa using hxk)
  omega

theorem keys_nodup (l : List (Option (Binding × Counts))) (h : TableProofs.Distinct l) :
    (l.filterMap TableProofs.keyOf).Nodup := by
  induction l with
  | nil => simp
  | cons o l ih =>
    have ht := ih (distinct_tail h)
    cases ho : TableProofs.keyOf o with
    | none => simp [ho, ht]
    | some k =>
      simp only [List.filterMap_cons, ho]
      exact List.nodup_cons.mpr ⟨distinct_head h k ho, ht⟩

theorem bound_perm (t : fictionet_core.table.Table Binding Counts N)
    (bound : List UdpSpec.Binding) (hb : BoundRel t bound) (hn : bound.Nodup) :
    bound.Perm ((t.rows.val.filterMap TableProofs.keyOf).map binding) := by
  rw [List.perm_ext_iff_of_nodup hn ((keys_nodup _ hb.2.1).map (fun _ _ e => binding_inj e))]
  intro x
  constructor
  · intro hx
    obtain ⟨k, rfl⟩ := hb.2.2 x hx
    obtain ⟨i, hi, hk⟩ := (hb.1 k).mpr hx
    exact List.mem_map_of_mem (List.mem_filterMap.mpr ⟨_, List.getElem_mem hi, hk⟩)
  · intro hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    obtain ⟨o, ho, hok⟩ := List.mem_filterMap.mp hk
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    exact (hb.1 k).mp ⟨i, hi, hok⟩

/-- At most `N` endpoints are bound, so at most `N` are full. -/
theorem Rel.bound_le (bytes : B → List UdpSpec.Octet) {s : Udp P B N M} {a : UdpSpec.State}
    (h : Rel bytes s a) : a.bound.length ≤ N.val := by
  have hp := (bound_perm s.bindings.table a.bound h.bound h.nodup).length_eq
  rw [List.length_map] at hp
  have := List.length_filterMap_le TableProofs.keyOf s.bindings.table.rows.val
  rw [TableProofs.rows_length] at this
  omega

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
  simp [UdpSpec.word_val, octet]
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

/-- RFC 6633 5: the engine's Source Quench test is the spec's. -/
theorem is_source_quench_spec (bytes : B → List UdpSpec.Octet) (e : IcmpError B) :
    IcmpError.is_source_quench e = ok (UdpSpec.sourceQuench (icmpError bytes e)) := by
  unfold IcmpError.is_source_quench UdpSpec.sourceQuench
  simp only [is_v4_spec, bind_ok, icmpError]
  cases (addr e.sender).isV4
  · rfl
  · by_cases hk : e.kind = 4#u8
    · simp [hk, octet]
      rfl
    · have hv : e.kind.val ≠ 4 := fun h' => hk (by scalar_tac)
      simp [hk, octet]
      simp only [Udp.Host.sourceQuench, Bool.true_and, beq_eq_false_iff_ne, ne_eq]
      exact fun h => hv (congrArg UInt8.toNat h)

/-- An ICMP error from IP, taken while no endpoint's reports are full (the
spec takes input from IP only then, `ipRoom`), as the spec's `receiveIcmp`:
Source Quench is discarded (RFC 6633 5); any other report goes, whole, to the
endpoint that sent the original datagram (RFC 1122 4.1.3.3), and that
endpoint counts as full when it reaches `reportCapacity`; an error that names
no endpoint is dropped and counted under its reason. -/
theorem receive_icmp_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (s : Udp P B N M) (a : UdpSpec.State) (h : Rel bytes s a)
    (room : UdpSpec.reportsFull a = false) (e : IcmpError B) :
    ∃ s', Udp.receive_icmp ipI asRef s e = ok s' ∧
      Rel bytes s' (UdpSpec.receiveIcmp a (icmpError bytes e)) ∧ s'.ip = s.ip := by
  obtain ⟨sl, hsl, hslv⟩ := hasRef e.quoted
  unfold Udp.receive_icmp UdpSpec.receiveIcmp
  simp only [is_source_quench_spec bytes e, bind_ok]
  cases hsq : UdpSpec.sourceQuench (icmpError bytes e)
  swap
  · simp only [↓reduceIte]
    exact h.drop bytes ipI asRef .SourceQuench
  simp only [Bool.false_eq_true, ↓reduceIte, hsl, bind_ok]
  have hq : (icmpError bytes e).quoted = sl.val.map octet := by simp [icmpError, hslv]
  rw [hq]
  by_cases hshort : sl.val.length < 4
  · have hlt : Slice.len sl < 4#usize := (UScalar.lt_equiv _ _).mpr (by rw [Slice.len_val]; exact hshort)
    simp only [hlt, ↓reduceIte]
    have hm : ∀ x0 x1 x2 x3 rest, sl.val.map octet ≠ x0 :: x1 :: x2 :: x3 :: rest := by
      intro x0 x1 x2 x3 rest he
      have := congrArg List.length he
      simp at this; omega
    obtain ⟨s', hd, hr, hsip⟩ := h.drop bytes ipI asRef .IcmpShort
    refine ⟨s', hd, ?_, hsip⟩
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
      obtain ⟨s', hd, hrel, hsip⟩ := h.drop bytes ipI asRef .IcmpNoPort
      exact ⟨s', hd, hrel, hsip⟩
    | some i =>
      obtain ⟨hi, k, hk⟩ := hro i rfl
      cases hrow : s.bindings.table.rows.val[i.val] with
      | none => rw [hrow] at hk; cases hk
      | some kv =>
        rcases kv with ⟨k', v⟩
        rw [hrow] at hk
        simp only [TableProofs.keyOf, Option.some.injEq] at hk
        subst hk
        have hrb' : rowBinding s.bindings.table (some i) = some (binding k') := by
          simp [rowBinding, List.getElem?_eq_getElem hi, hrow, TableProofs.keyOf]
        rw [hrb']
        simp only
        have hii : i.val < s.inboxes.val.length := by rw [inboxes_length]; exact hi
        have hgetv : Endpoints.get s.bindings i = ok (some v) := by
          rw [EndpointsProofs.get_spec, List.getElem?_eq_getElem hi, hrow]; rfl
        obtain ⟨gback, hget, hgb⟩ := EndpointsProofs.get_mut_spec s.bindings i
        have hval : (s.bindings.table.rows.val[i.val]?).bind TableProofs.valueOf = some v := by
          rw [List.getElem?_eq_getElem hi, hrow]; rfl
        rw [hval] at hget
        obtain ⟨⟨sel, ibk⟩, hacc, hsel, hibk⟩ :=
          TableProofs.ok_of_spec (Array.index_mut_usize_spec s.inboxes i hii)
        subst hsel
        subst hibk
        have hrowok := h.row i.val hi
        rw [hrow] at hrowok
        obtain ⟨xs, hq, hm, huv, hrp, hd⟩ := hrowok
        have hkb : binding k' ∈ a.bound := (h.bound.1 k').mp ⟨i.val, hi, by rw [hrow]; rfl⟩
        have hwithin := h.within _ hkb
        have hcap := h.reportCapacity
        have hrlt : UdpSpec.reports a (binding k') < a.reportCapacity := by
          simp only [UdpSpec.reportsFull, List.any_eq_false, decide_eq_true_eq] at room
          exact Nat.lt_of_not_le (room _ hkb)
        have hlt : v.reports.val < s.config.report_capacity.val := by
          rw [hrp, ← hcap]; omega
        have hlen : xs.length = (a.inbox (binding k')).length := by rw [← hm]; simp
        have hcount := UdpSpec.used_bounds_deliveries a (binding k')
        have hroomM : xs.length < M.val := by
          have := h.fits
          omega
        let rep : IcmpReport B := { error := e, local_port := lp, remote_port := rp }
        obtain ⟨res, q, hpush, hcase⟩ := QueueProofs.push_spec _ xs hq (.IcmpError rep)
        rcases hcase with ⟨_, hok, hq'⟩ | ⟨hbad, _, _⟩
        swap
        · omega
        subst hok
        obtain ⟨u, hu, huv'⟩ := Library.ok_of_spec (Usize.add_spec (x := v.reports)
          (y := 1#usize) (by have := s.config.report_capacity.hmax; scalar_tac))
        have hdel : delivery bytes (.IcmpError rep) = .icmpError { error := icmpError bytes e, localPort := lp.val, remotePort := UdpSpec.word (octet x2) (octet x3) } := by
          simp [delivery, rep, hrpv]
        rw [enqueue_eq]
        have hused' : ∀ d, specCost d = 0 →
            UdpSpec.used (setInbox a (binding k') (a.inbox (binding k') ++ [d])) (binding k') =
              UdpSpec.used a (binding k') := by
          intro d hd0
          rw [used_eq, used_eq]; simp [setInbox, hd0]
        have hreports' : ∀ d, specCount d = 1 →
            UdpSpec.reports (setInbox a (binding k') (a.inbox (binding k') ++ [d])) (binding k') =
              UdpSpec.reports a (binding k') + 1 := by
          intro d hd1
          rw [reports_eq, reports_eq]; simp [setInbox, hd1]
        have finish : ∀ f : Usize,
            f.val = fullCount (setInbox a (binding k')
              (a.inbox (binding k') ++ [delivery bytes (.IcmpError rep)])) →
            Rel bytes
              { s with bindings := gback (some { v with reports := u }), inboxes := s.inboxes.set i q, full := f }
              (setInbox a (binding k')
                (a.inbox (binding k') ++ [delivery bytes (.IcmpError rep)])) := fun f hf =>
          h.set_row bytes i hi k' v hrow _ { v with reports := u } q _
            (by rw [hgb, modify_put _ _ hi k' v _ hrow])
            ⟨xs ++ [.IcmpError rep], hq', by simp [setInbox, hm],
              by rw [hused' _ rfl]; exact huv,
              by rw [hreports' _ rfl]; show u.val = _; rw [huv', hrp]; simp,
              fun d hd' => by
                rcases List.mem_append.mp hd' with hx | hx
                · exact hd d hx
                · simp at hx; subst hx; trivial⟩
            (by rw [hused' _ rfl]; exact hwithin)
            (by rw [hreports' _ rfl]; omega) f hf
        rw [← hdel]
        have hgb' : (gback (some { v with reports := u })).table.rows.val =
            s.bindings.table.rows.val.set i.val (some (k', { v with reports := u })) := by
          rw [hgb, modify_put _ _ hi k' v _ hrow]
        have hi' : i.val < (gback (some { v with reports := u })).table.rows.val.length := by
          rw [hgb', List.length_set]; exact hi
        have hnew : Udp.row_full ipI asRef
          { s with bindings := gback (some { v with reports := u }), inboxes := s.inboxes.set i q }
          i = ok (decide (u = s.config.report_capacity)) := row_full_spec ipI asRef
          { s with bindings := gback (some { v with reports := u }), inboxes := s.inboxes.set i q }
          i k' { v with reports := u } hi' (by simp [hgb'])
        have hadded := fullCount_report_added a (binding k')
          (a.inbox (binding k') ++ [delivery bytes (.IcmpError rep)]) h.nodup hkb hrlt
        have hdec := full_decide u s.config.report_capacity
          (UdpSpec.reports (setInbox a (binding k')
            (a.inbox (binding k') ++ [delivery bytes (.IcmpError rep)])) (binding k'))
          a.reportCapacity
          (by rw [hreports' _ rfl, huv', hrp]; simp) hcap.symm (by rw [hreports' _ rfl]; omega)
        have hpush' := hpush
        simp only [rep] at hpush'
        by_cases hwf : u = s.config.report_capacity
        · have hfa : isFull (setInbox a (binding k')
              (a.inbox (binding k') ++ [delivery bytes (.IcmpError rep)])) (binding k') = true := by
            exact hdec.symm.trans (by simp [hwf])
          rw [hfa] at hadded
          simp at hadded
          have hbl := h.bound_le bytes
          have hle : fullCount (setInbox a (binding k')
              (a.inbox (binding k') ++ [delivery bytes (.IcmpError rep)])) ≤ a.bound.length :=
            fullCount_le _
          obtain ⟨f, hf, hfv⟩ := Library.ok_of_spec (Usize.add_spec (x := s.full) (y := 1#usize)
            (by
              have hN : N.val ≤ Usize.max := by scalar_tac
              rw [h.full]
              simp
              omega))
          have hnew' : Udp.row_full ipI asRef
              { s with bindings := gback (some { v with reports := u }), inboxes := s.inboxes.set i q }
              i = ok true := by rw [hnew]; simp [hwf]
          exact ⟨_, by simp [hacc, hpush', hget, hu, hnew', hf], finish f
            (by rw [hfv, h.full]; simp; omega), rfl⟩
        · have hfa : isFull (setInbox a (binding k')
              (a.inbox (binding k') ++ [delivery bytes (.IcmpError rep)])) (binding k') = false := by
            exact hdec.symm.trans (by simp [hwf])
          rw [hfa] at hadded
          simp at hadded
          have hnew' : Udp.row_full ipI asRef
              { s with bindings := gback (some { v with reports := u }), inboxes := s.inboxes.set i q }
              i = ok false := by rw [hnew]; simp [hwf]
          exact ⟨_, by simp [hacc, hpush', hget, hu, hnew'], finish s.full
            (by rw [h.full]; omega), rfl⟩

/-! ## bind -/

/-- Whether an endpoint overlaps a bound one, as the spec's `conflicts`. -/
theorem conflicts_spec (_ipI : Ip P) (_asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M)
    (a : UdpSpec.State) (hb : BoundRel s.bindings.table a.bound) (b : Binding) :
    Endpoints.conflicts s.bindings b = ok (UdpSpec.conflicts a (binding b)) := by
  rw [EndpointsProofs.conflicts_spec]
  congr 1
  have hover (k : Binding) : EndpointsProofs.overlap k b =
      UdpSpec.overlap (binding k) (binding b) := by
    simpa only [ok.injEq] using
      ((EndpointsProofs.overlaps_spec k b).symm.trans (overlaps_spec k b))
  simp only [EndpointsProofs.conflicts, UdpSpec.conflicts]
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨row, hm, hh⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    rw [TableProofs.hit_eq] at hh
    cases hk : TableProofs.keyOf s.bindings.table.rows.val[i] with
    | none => simp [hk] at hh
    | some k =>
      exact ⟨binding k, (hb.1 k).mp ⟨i, hi, hk⟩, by simpa [hk, hover] using hh⟩
  · rintro ⟨x, hx, hov⟩
    obtain ⟨k, rfl⟩ := hb.2.2 x hx
    obtain ⟨i, hi, hk⟩ := (hb.1 k).mpr hx
    refine ⟨s.bindings.table.rows.val[i], List.getElem_mem hi, ?_⟩
    rw [TableProofs.hit_eq, hk]
    simpa only [Option.any_some, hover] using hov

theorem filterMap_full (l : List (Option (Binding × Counts))) :
    l.findIdx? Option.isNone = none ↔ (l.filterMap TableProofs.keyOf).length = l.length := by
  induction l with
  | nil => simp
  | cons o l ih =>
    cases o with
    | none =>
      simp only [List.findIdx?_cons, Option.isNone_none, ↓reduceIte, reduceCtorEq, false_iff,
        List.filterMap_cons, TableProofs.keyOf, List.length_cons]
      have := List.length_filterMap_le TableProofs.keyOf l
      omega
    | some e =>
      simp only [List.findIdx?_cons, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        List.filterMap_cons, TableProofs.keyOf, List.length_cons, Nat.add_right_cancel_iff]
      rw [← ih]
      cases l.findIdx? Option.isNone <;> simp

/-- The binding table has no vacant row exactly when the spec's table is at
its capacity. -/
theorem full_iff (bytes : B → List UdpSpec.Octet) (s : Udp P B N M) (a : UdpSpec.State)
    (h : Rel bytes s a) :
    s.bindings.table.rows.val.findIdx? Option.isNone = none ↔ a.socketCapacity ≤ a.bound.length := by
  have hp := (bound_perm s.bindings.table a.bound h.bound h.nodup).length_eq
  rw [List.length_map] at hp
  rw [filterMap_full, h.capacity, hp, TableProofs.rows_length]
  have := List.length_filterMap_le TableProofs.keyOf s.bindings.table.rows.val
  rw [TableProofs.rows_length] at this
  omega

/-! ### The answer to a bind -/

/-- The engine's port key and `next_ephemeral` are not part of the spec
state: a related state stays related whatever `next_ephemeral` holds. -/
theorem Rel.next (bytes : B → List UdpSpec.Octet) {s : Udp P B N M} {a : UdpSpec.State}
    (h : Rel bytes s a) (n : U32) : Rel bytes { s with next_ephemeral := n } a := by
  obtain ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, ha, hip, hd, hrc, hrw, hpos, hfu⟩ := h
  exact ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, ha, hip, hd, hrc, hrw, hpos, hfu⟩

/-- RFC 6056 Algorithm 3 run for `c` steps from `next` with `offset`, where
the 32-bit counter never wraps: when it finds no port, none of the `c` ports
it looked at is suitable. -/
theorem alg3_none_visited (r : EntropySpec.PortRange) (q : Nat → Bool) (offset : Nat) :
    ∀ c next after, next + offset + c ≤ 2 ^ 32 →
      EntropySpec.alg3 r q offset c next = (none, after) →
      ∀ i, i < c → q (r.low + (next + offset + i) % r.count) = false := by
  intro c
  induction c with
  | zero => intro next after _ _ i hi; omega
  | succ c ih =>
    intro next after hn he i hi
    have hw : next + offset < 2 ^ 32 := by omega
    simp only [EntropySpec.alg3, Nat.mod_eq_of_lt hw] at he
    cases hq : q (r.low + (next + offset) % r.count) with
    | true => simp [hq] at he
    | false =>
      simp only [hq, Bool.false_eq_true, ↓reduceIte] at he
      cases i with
      | zero => simpa using hq
      | succ i =>
        have hw1 : next + 1 < 2 ^ 32 := by omega
        rw [Nat.mod_eq_of_lt hw1] at he
        have := ih (next + 1) after (by omega) he i (by omega)
        rwa [show next + 1 + offset + i = next + offset + (i + 1) by omega] at this

/-- `count` steps from any start look at every port of the range. -/
theorem visits_every_port (r : EntropySpec.PortRange) (s p : Nat) (hlo : r.low ≤ p)
    (hhi : p ≤ r.high) : ∃ i, i < r.count ∧ r.low + (s + i) % r.count = p := by
  have hc := r.count_pos
  have hd : p - r.low < r.count := by unfold EntropySpec.PortRange.count; omega
  have hs : s % r.count < r.count := Nat.mod_lt _ hc
  refine ⟨(p - r.low + (r.count - s % r.count)) % r.count, Nat.mod_lt _ hc, ?_⟩
  rw [Nat.add_mod_mod, Nat.add_mod, Nat.add_mod_mod,
    show s % r.count + (p - r.low + (r.count - s % r.count)) = (p - r.low) + r.count by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  omega

/-- The search a port-0 bind makes: its offset (`F()` reduced modulo the
range's size) and its start (`next_ephemeral` reduced the same way), both
below the size. -/
theorem bind_result_eq (ipI : Ip P) (asRef : core.convert.AsRef B (Slice U8))
    (s : Udp P B N M) (address : Option Address) (p : U16) (fr : Bool)
    (hfr : Udp.foreign ipI asRef s address = ok fr)
    (hrange : s.config.ephemeral_low.val ≤ s.config.ephemeral_high.val) :
    ∃ off next : U32,
      (p = 0#u16 → off.val < s.config.ephemeral_high.val + 1 - s.config.ephemeral_low.val ∧
        next.val < s.config.ephemeral_high.val + 1 - s.config.ephemeral_low.val) ∧
      Udp.bind_result ipI asRef s address p =
        (do
          let (result, after) ← Endpoints.bind_result s.bindings address p fr
            ⟨s.config.ephemeral_low, s.config.ephemeral_high⟩ off next
          ok (result, { s with next_ephemeral := after })) := by
  unfold Udp.bind_result
  simp only [hfr, Udp.ephemeral_ports, bind_ok]
  by_cases hp : p = 0#u16
  · subst hp
    simp only [↓reduceIte]
    obtain ⟨d, hd, vd⟩ := TableProofs.ok_of_spec (U16.sub_spec
      (x := s.config.ephemeral_high) (y := s.config.ephemeral_low) hrange)
    have hcast : (core.convert.num.FromU32U16.from d).val = d.val :=
      core.convert.num.FromU32U16.from_val_eq _
    obtain ⟨count, hcount, vcount⟩ := TableProofs.ok_of_spec (U32.add_spec
      (x := core.convert.num.FromU32U16.from d) (y := 1#u32) (by scalar_tac))
    have hcv : count.val = s.config.ephemeral_high.val + 1 - s.config.ephemeral_low.val := by
      rw [vcount, hcast]; simp only [show (1#u32).val = 1 from rfl]; omega
    have hpos : 0 < count.val := by omega
    have hcz : count.val ≠ 0 := by omega
    have key : ∀ loc rem : Address, ∃ hash i2 i3 : U32,
        fictionet_core.endpoints.port_hash fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator
          () s.port_key loc rem 0#u16 = ok hash ∧ hash % count = ok i2 ∧
        s.next_ephemeral % count = ok i3 ∧
        i2.val < s.config.ephemeral_high.val + 1 - s.config.ephemeral_low.val ∧
        i3.val < s.config.ephemeral_high.val + 1 - s.config.ephemeral_low.val := by
      intro loc rem
      obtain ⟨hash, hh⟩ := UdpPortHash.port_hash_ok s.port_key loc rem 0#u16
      obtain ⟨i2, h2, v2⟩ := TableProofs.ok_of_spec (U32.rem_spec hash (y := count) hcz)
      obtain ⟨i3, h3, v3⟩ := TableProofs.ok_of_spec (U32.rem_spec s.next_ephemeral (y := count) hcz)
      refine ⟨hash, i2, i3, hh, h2, h3, ?_, ?_⟩
      · rw [← hcv, v2]; exact Nat.mod_lt _ hpos
      · rw [← hcv, v3]; exact Nat.mod_lt _ hpos
    cases address with
    | none =>
      obtain ⟨hash, i2, i3, h1, h2, h3, l2, l3⟩ := key (.V4 0#u32) (.V4 0#u32)
      exact ⟨i2, i3, fun _ => ⟨l2, l3⟩, by simp [hd, lift, hcount, h1, h2, h3]⟩
    | some x =>
      cases x with
      | V4 y =>
        obtain ⟨hash, i2, i3, h1, h2, h3, l2, l3⟩ := key (.V4 y) (.V4 0#u32)
        exact ⟨i2, i3, fun _ => ⟨l2, l3⟩, by simp [hd, lift, hcount, h1, h2, h3]⟩
      | V6 y =>
        obtain ⟨hash, i2, i3, h1, h2, h3, l2, l3⟩ := key (.V6 y) (.V6 0#u128)
        exact ⟨i2, i3, fun _ => ⟨l2, l3⟩, by simp [hd, lift, hcount, h1, h2, h3]⟩
  · exact ⟨0#u32, s.next_ephemeral, fun h => absurd h hp, by simp [hp]⟩

/-- What `bind_result` decides, before the table is asked for a row: a
foreign address is refused, a named port is granted exactly when free, and
port 0 gets a free port of the configured range, or none when all conflict.
Only `next_ephemeral` changes. -/
theorem bind_result_spec (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M) (a : UdpSpec.State)
    (h : Rel bytes s a) (hip : IpLaw ipI s.ip a.addresses a.ip) (address : Option Address)
    (p : U16) :
    ∃ r n, Udp.bind_result ipI asRef s address p = ok (r, { s with next_ephemeral := n }) ∧
      (UdpSpec.foreign a (address.map addr) = true → r = .Err .AddressNotLocal) ∧
      (UdpSpec.foreign a (address.map addr) = false → p.val ≠ 0 →
        r = if UdpSpec.conflicts a (binding ⟨address, p⟩) then .Err .InUse else .Ok ⟨address, p⟩) ∧
      (UdpSpec.foreign a (address.map addr) = false → p.val = 0 →
        (∃ q : U16, r = .Ok ⟨address, q⟩ ∧ UdpSpec.ephemeral a.ephemeralPorts (port q) ∧
          UdpSpec.conflicts a (binding ⟨address, q⟩) = false) ∨
        (r = .Err .NoEphemeral ∧ ∀ q : U16, UdpSpec.ephemeral a.ephemeralPorts (port q) →
          UdpSpec.conflicts a (binding ⟨address, q⟩) = true)) := by
  obtain ⟨fr, hfr, hfrv⟩ : ∃ fr, Udp.foreign ipI asRef s address = ok fr ∧
      fr = UdpSpec.foreign a (address.map addr) := by
    cases address with
    | none => exact ⟨false, rfl, rfl⟩
    | some x => exact ⟨!decide (addr x ∈ a.addresses), by simp [Udp.foreign, hip.is_local x],
        by simp [UdpSpec.foreign]⟩
  have hrange : s.config.ephemeral_low.val ≤ s.config.ephemeral_high.val := by
    rw [← h.low, ← h.high]; exact a.ephemeralPorts.ordered
  obtain ⟨off, next, hsmall, heq⟩ := bind_result_eq ipI asRef s address p fr hfr hrange
  rw [heq]
  cases fr with
  | true =>
    refine ⟨_, next, by simp [EndpointsProofs.bind_result_foreign_spec], fun _ => rfl, ?_, ?_⟩
    · intro hf; rw [← hfrv] at hf; cases hf
    · intro hf; rw [← hfrv] at hf; cases hf
  | false =>
    have hc (q : U16) : EndpointsProofs.conflicts s.bindings ⟨address, q⟩ =
        UdpSpec.conflicts a (binding ⟨address, q⟩) := by
      simpa only [ok.injEq] using ((EndpointsProofs.conflicts_spec _ _).symm.trans
        (conflicts_spec ipI asRef s a h.bound ⟨address, q⟩))
    have hnf : UdpSpec.foreign a (address.map addr) = true → False := by
      intro hf; rw [← hfrv] at hf; cases hf
    by_cases hp : p = 0#u16
    · let range : PortRange := ⟨s.config.ephemeral_low, s.config.ephemeral_high⟩
      obtain ⟨ho, hn⟩ := hsmall hp
      obtain ⟨r, after, hr, hv1, hv2, hs⟩ := EndpointsProofs.bind_result_zero_spec
        s.bindings address range hrange off next
      rw [hp, hr]
      simp only [bind_ok]
      cases r with
      | some q =>
        obtain ⟨q3, q1, q2⟩ := hs q rfl
        rw [hc] at q3
        exact ⟨_, _, rfl, fun hf => (hnf hf).elim, fun _ h0 => (h0 rfl).elim, fun _ _ =>
          Or.inl ⟨q, rfl, ⟨by rw [h.low]; exact q1, by rw [h.high]; exact q2⟩, q3⟩⟩
      | none =>
        set er := EndpointsProofs.range range hrange with her
        have hcount : er.count = s.config.ephemeral_high.val + 1 - s.config.ephemeral_low.val := by
          simp [her, EndpointsProofs.range, EntropySpec.PortRange.count, range]
        have hex : EntropySpec.alg3 er (EndpointsProofs.suitable s.bindings address) off.val
            er.count next.val = (none, after.val) := by
          apply Prod.ext
          · simpa using hv1.symm
          · exact hv2.symm
        have hhigh : s.config.ephemeral_high.val < 65536 := s.config.ephemeral_high.hmax
        have hall := alg3_none_visited er (EndpointsProofs.suitable s.bindings address) off.val
          er.count next.val after.val (by rw [hcount]; omega) hex
        refine ⟨_, _, rfl, fun hf => (hnf hf).elim, fun _ h0 => (h0 rfl).elim, fun _ _ =>
          Or.inr ⟨rfl, fun w ⟨hw1, hw2⟩ => ?_⟩⟩
        have hlo : er.low ≤ w.val := by
          simp [her, EndpointsProofs.range, range]; rw [← h.low]; exact hw1
        have hhi : w.val ≤ er.high := by
          simp [her, EndpointsProofs.range, range]; rw [← h.high]; exact hw2
        obtain ⟨i, hi, hpi⟩ := visits_every_port er (next.val + off.val) w.val hlo hhi
        have hq := hall i hi
        rw [hpi, EndpointsProofs.suitable_port] at hq
        rw [← hc]
        simpa using hq
    · have hpv : p.val ≠ 0 := fun e => hp (UScalar.eq_of_val_eq (by rw [e]; rfl))
      rw [EndpointsProofs.bind_result_named_spec _ _ _ hp, hc]
      simp only [bind_ok]
      cases hc : UdpSpec.conflicts a (binding ⟨address, p⟩) with
      | true => exact ⟨.Err .InUse, next, by simp, fun hf => (hnf hf).elim, fun _ _ => by simp,
          fun _ h0 => absurd h0 hpv⟩
      | false => exact ⟨.Ok ⟨address, p⟩, next, by simp, fun hf => (hnf hf).elim, fun _ _ => by simp,
          fun _ h0 => absurd h0 hpv⟩

/-! ### Admitting an endpoint -/

theorem overlap_self (x : UdpSpec.Binding) : UdpSpec.overlap x x = true := by
  simp [UdpSpec.overlap]

theorem not_bound_of_free (a : UdpSpec.State) (b : UdpSpec.Binding)
    (hc : UdpSpec.conflicts a b = false) : b ∉ a.bound := by
  intro hm
  have : UdpSpec.conflicts a b = true := List.any_eq_true.mpr ⟨b, hm, overlap_self b⟩
  rw [hc] at this; cases this

/-- Putting a free endpoint `b` with zero counts in a vacant row, whose queue
is already empty, is the spec's admission of `b`: it joins the bound
endpoints with nothing waiting. No queue moves. -/
theorem Rel.insert (bytes : B → List UdpSpec.Octet) {s : Udp P B N M} {a : UdpSpec.State}
    (h : Rel bytes s a) (b : Binding) (hfree : UdpSpec.conflicts a (binding b) = false)
    (j : Nat) (hj : s.bindings.table.rows.val.findIdx? Option.isNone = some j)
    (t : Endpoints Counts N)
    (ht : t.table.rows.val = s.bindings.table.rows.val.set j (some (b, { used := 0#usize, reports := 0#usize })))
    (x : Answer) :
    Rel bytes { s with bindings := t, answer := some x }
      { a with bound := binding b :: a.bound, answer := some (answerOf x) } := by
  obtain ⟨⟨hmem, hdist, himg⟩, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, ha, hip, hdr,
    hrc, hrwi, hpos, hfu⟩ := h
  have hnb := not_bound_of_free a _ hfree
  obtain ⟨hjl, hjv, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
  have hjn : s.bindings.table.rows.val[j] = none := by simpa using hjv
  have hl : t.table.rows.val.length = s.bindings.table.rows.val.length := by rw [ht]; simp
  have hrow : ∀ i (hi : i < t.table.rows.val.length), t.table.rows.val[i] =
      if j = i then some (b, { used := 0#usize, reports := 0#usize }) else s.bindings.table.rows.val[i]'(hl ▸ hi) := by
    intro i hi; simp only [ht, List.getElem_set]
  have hnokey : ∀ i (hi : i < s.bindings.table.rows.val.length), TableProofs.keyOf s.bindings.table.rows.val[i] ≠ some b :=
    fun i hi hk => hnb ((hmem b).mp ⟨i, hi, hk⟩)
  have hused : ∀ y, UdpSpec.used { a with bound := binding b :: a.bound, answer := some (answerOf x) } y =
      UdpSpec.used a y := fun _ => rfl
  have hinb : a.inbox (binding b) = [] := hu _ hnb
  refine ⟨⟨fun k => ?_, ?_, ?_⟩, List.nodup_cons.mpr ⟨hnb, hn⟩, fun i o qq h1 h2 => ?_,
    fun y hy => ?_, hc, hbuf, hf, fun y hy => ?_, hlo, hhi, hrep, hch, rfl, hip, hdr, hrc,
    fun y hy => ?_, hpos, ?_⟩
  · show _ ↔ binding k ∈ binding b :: a.bound
    rw [List.mem_cons, ← hmem k]
    constructor
    · rintro ⟨i, hi, hk⟩
      rw [hrow i hi] at hk
      split at hk
      · simp only [TableProofs.keyOf, Option.some.injEq] at hk; exact Or.inl (by rw [hk])
      · exact Or.inr ⟨i, hl ▸ hi, hk⟩
    · rintro (he | ⟨i, hi, hk⟩)
      · refine ⟨j, hl.symm ▸ hjl, ?_⟩
        rw [hrow j _]
        simp only [↓reduceIte, TableProofs.keyOf]
        rw [binding_inj he]
      · refine ⟨i, hl.symm ▸ hi, ?_⟩
        rw [hrow i _]
        split
        · rename_i hji; subst hji; rw [hjn] at hk; cases hk
        · exact hk
  · rw [ht]
    classical
    exact TableProofs.distinct_insert _ hdist b _ (by
      rw [List.findIdx?_eq_none_iff]
      intro o ho
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
      rw [TableProofs.hit_eq]
      cases hk : TableProofs.keyOf s.bindings.table.rows.val[i] with
      | none => rfl
      | some k =>
        simp only [Option.any_some, decide_eq_false_iff_not]
        intro e; subst e; exact hnokey i hi hk) j
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨b, rfl⟩
    · exact himg y hy
  · rw [ht] at h1
    by_cases hji : i = j
    · subst hji
      rw [List.getElem?_set_self hjl] at h1
      cases h1
      have hq : QueueProofs.Holds qq [] :=
        hr i none qq (by rw [List.getElem?_eq_getElem hjl, hjn]) h2
      exact ⟨[], hq, by simp [hinb], by simp [UdpSpec.used, hinb], by simp [UdpSpec.reports, hinb],
        by simp⟩
    · rw [List.getElem?_set_ne (Ne.symm hji)] at h1
      exact RowOk.congr bytes rfl o qq (hr i o qq h1 h2)
  · exact hu y (fun hm => hy (List.mem_cons_of_mem _ hm))
  · rw [hused]
    rcases List.mem_cons.mp hy with rfl | hy
    · simp [UdpSpec.used, hinb]
    · exact hw y hy
  · rcases List.mem_cons.mp hy with rfl | hy
    · simp [UdpSpec.reports, hinb]
    · exact hrwi y hy
  · rw [hfu]
    show a.bound.countP (isFull a) = (binding b :: a.bound).countP (isFull a)
    have hnf : isFull a (binding b) = false := by
      simp only [isFull, decide_eq_false_iff_not]
      rw [reports_eq, hinb]
      simp only [List.map_nil, List.sum_nil]
      omega
    simp [hnf]

/-- A bind, as the spec's `userBind`: the engine's answer is an answer
`BindResult` allows, and its state is the spec's `bind` with that answer.
A free port is refused as `noRoom` only when every row is taken. -/
theorem bind_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M) (a : UdpSpec.State)
    (h : Rel bytes s a) (hip : IpLaw ipI s.ip a.addresses a.ip) (address : Option Address)
    (p : U16) :
    ∃ s' result, Udp.bind ipI asRef s address p = ok s' ∧
      UdpSpec.BindResult a (address.map addr) (port p) result ∧
      Rel bytes s' (UdpSpec.bind a (address.map addr) (port p) result) ∧ s'.ip = s.ip := by
  obtain ⟨r, n, hr, hA, hB, hC⟩ := bind_result_spec bytes ipI asRef s a h hip address p
  have h1 : Rel bytes { s with next_ephemeral := n } a := h.next bytes n
  generalize hs1 : ({ s with next_ephemeral := n } : Udp P B N M) = s1 at hr h1
  have hip1 : s1.ip = s.ip := by rw [← hs1]
  have hfull := full_iff bytes s1 a h1
  have hpz : (port p).val = p.val := rfl
  -- The answer alone changes, with an error the spec allows.
  have err : ∀ e : BindError,
      UdpSpec.BindResult a (address.map addr) (port p) (.error (bindError e)) →
      ∃ s' result, (ok { s1 with answer := some (.Bound address p (.Err e)) } : Result (Udp P B N M)) =
          ok s' ∧ UdpSpec.BindResult a (address.map addr) (port p) result ∧
        Rel bytes s' (UdpSpec.bind a (address.map addr) (port p) result) ∧ s'.ip = s.ip :=
    fun e he => ⟨_, .error (bindError e), rfl, he, h1.answer_only bytes (.Bound address p (.Err e)), hip1⟩
  unfold Udp.bind
  simp only [hr, bind_ok, uncurry_apply_pair]
  cases hfo : UdpSpec.foreign a (address.map addr) with
  | true =>
    rw [hA hfo]
    apply err
    unfold UdpSpec.BindResult
    simp [hfo, bindError]
  | false =>
    by_cases hp0 : p.val = 0
    · rcases hC hfo hp0 with ⟨q', rfl, heph, hfree⟩ | ⟨rfl, hall⟩
      · obtain ⟨res, t, hins, hcase⟩ := EndpointsProofs.insert_spec s1.bindings ⟨address, q'⟩
          { used := 0#usize, reports := 0#usize }
        simp only [bind_ok, hins]
        cases hv : s1.bindings.table.rows.val.findIdx? Option.isNone with
        | none =>
          rw [hv] at hcase
          obtain ⟨rfl, rfl⟩ := hcase
          have hf' := hfull.mp hv
          refine ⟨_, .error .noRoom, by simp, ?_, h1.answer_only bytes (.Bound address p (.Err .NoRoom)), hip1⟩
          unfold UdpSpec.BindResult
          simp only [hfo, Bool.false_eq_true, ↓reduceIte, hpz, hp0, ne_eq, not_true_eq_false]
          exact Or.inl ⟨port q', heph, hfree, by simp [hf']⟩
        | some jj =>
          rw [hv] at hcase
          obtain ⟨i, hiv, rfl, ht⟩ := hcase
          have hf' : ¬ a.socketCapacity ≤ a.bound.length := fun h' => by
            rw [← hfull] at h'; rw [hv] at h'; cases h'
          refine ⟨{ s1 with bindings := t, answer := some (.Bound address p (.Ok ⟨address, q'⟩)) },
            .ok (binding ⟨address, q'⟩), by simp, ?_, ?_, hip1⟩
          · unfold UdpSpec.BindResult
            simp only [hfo, Bool.false_eq_true, ↓reduceIte, hpz, hp0, ne_eq, not_true_eq_false]
            exact Or.inl ⟨port q', heph, hfree, by simp [hf']; rfl⟩
          · simpa [UdpSpec.bind, answerOf] using
              (h1.insert bytes ⟨address, q'⟩ hfree jj hv t ht
                (.Bound address p (.Ok ⟨address, q'⟩))).ordered bytes
      · apply err
        unfold UdpSpec.BindResult
        simp only [hfo, Bool.false_eq_true, ↓reduceIte, hpz, hp0, ne_eq, not_true_eq_false]
        refine Or.inr ⟨fun w hw => ?_, rfl⟩
        have := hall ⟨w.val, by have := w.isLt; scalar_tac⟩ hw
        exact this
    · have hB' := hB hfo hp0
      cases hcf : UdpSpec.conflicts a (binding ⟨address, p⟩) with
      | true =>
        rw [hcf] at hB'; simp only [↓reduceIte] at hB'; rw [hB']
        apply err
        unfold UdpSpec.BindResult
        simp only [hfo, Bool.false_eq_true, ↓reduceIte, hpz, hp0, ne_eq, not_false_eq_true]
        simp [binding] at hcf ⊢
        simp [hcf, bindError]
      | false =>
        rw [hcf] at hB'; simp only [Bool.false_eq_true, ↓reduceIte] at hB'; rw [hB']
        obtain ⟨res, t, hins, hcase⟩ := EndpointsProofs.insert_spec s1.bindings ⟨address, p⟩
          { used := 0#usize, reports := 0#usize }
        simp only [bind_ok, hins]
        cases hv : s1.bindings.table.rows.val.findIdx? Option.isNone with
        | none =>
          rw [hv] at hcase
          obtain ⟨rfl, rfl⟩ := hcase
          have hf' := hfull.mp hv
          refine ⟨_, .error .noRoom, by simp, ?_, h1.answer_only bytes (.Bound address p (.Err .NoRoom)), hip1⟩
          unfold UdpSpec.BindResult
          simp only [hfo, Bool.false_eq_true, ↓reduceIte, hpz, hp0, ne_eq, not_false_eq_true]
          simp [binding] at hcf ⊢
          simp [hcf, hf']
        | some jj =>
          rw [hv] at hcase
          obtain ⟨i, hiv, rfl, ht⟩ := hcase
          have hf' : ¬ a.socketCapacity ≤ a.bound.length := fun h' => by
            rw [← hfull] at h'; rw [hv] at h'; cases h'
          refine ⟨{ s1 with bindings := t, answer := some (.Bound address p (.Ok ⟨address, p⟩)) },
            .ok (binding ⟨address, p⟩), by simp, ?_,
            ?_, hip1⟩
          swap
          · simpa [UdpSpec.bind, answerOf] using
              (h1.insert bytes ⟨address, p⟩ hcf jj hv t ht
                (.Bound address p (.Ok ⟨address, p⟩))).ordered bytes
          unfold UdpSpec.BindResult
          simp only [hfo, Bool.false_eq_true, ↓reduceIte, hpz, hp0, ne_eq, not_false_eq_true]
          simp [binding] at hcf ⊢
          simp [hcf, hf']

/-! ## The answer to a send -/

/-- A send command as the spec's `Send`. -/
def sendOf (bytes : B → List UdpSpec.Octet) (c : Send B) : UdpSpec.Send :=
  { binding := binding c.binding, source := c.source.map addr, destination := addr c.destination,
    destinationPort := port c.destination_port, payload := bytes c.payload,
    options := bytes c.options, ttl := c.ttl.map octet, tos := c.tos.map octet,
    dontFragment := c.dont_fragment, checksum := c.checksum }

def sendRes : core.result.Result Address SendError → Except UdpSpec.SendError UdpSpec.Address
  | .Ok a => .ok (addr a)
  | .Err e => .error (sendError e)

theorem named_source_spec (ipI : Ip P) (asRef : core.convert.AsRef B (Slice U8)) (c : Send B)
    (bytes : B → List UdpSpec.Octet) :
    ∃ r, Udp.named_source N M ipI asRef c = ok r ∧
      (match r with
       | .Ok o => .ok (o.map addr)
       | .Err e => .error (sendError e)) = UdpSpec.namedSource (sendOf bytes c) := by
  unfold Udp.named_source UdpSpec.namedSource
  rcases c with ⟨⟨ba, bp⟩, src, dst, dp, pl, op, ttl, tos, df, ck⟩
  simp only [sendOf, binding]
  cases ba with
  | none => exact ⟨_, rfl, rfl⟩
  | some x =>
    cases src with
    | none => exact ⟨_, rfl, rfl⟩
    | some y =>
      simp only [same_spec, bind_ok, Option.map_some]
      by_cases he : addr x = addr y
      · have : x = y := addr_inj _ _ he
        subst this
        exact ⟨.Ok (some x), by simp, by simp⟩
      · exact ⟨.Err .SourceMismatch, by simp [he], by simp [he, sendError]⟩

theorem tos_value_spec (ipI : Ip P) (asRef : core.convert.AsRef B (Slice U8)) (c : Send B)
    (bytes : B → List UdpSpec.Octet) :
    ∃ t, Udp.tos_value N M ipI asRef c = ok t ∧ octet t = (sendOf bytes c).tosValue := by
  refine ⟨_, rfl, ?_⟩
  simp only [UdpSpec.Send.tosValue, sendOf, core.option.Option.unwrap_or]
  cases c.tos <;> rfl

theorem choose_source_spec (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M) (a : UdpSpec.State)
    (hip : IpLaw ipI s.ip a.addresses a.ip) (c : Send B) :
    ∃ r, Udp.choose_source ipI asRef s c = ok r ∧
      sendRes r = UdpSpec.chooseSource a (sendOf bytes c) := by
  obtain ⟨r, hr, hrv⟩ := named_source_spec (N := N) (M := M) ipI asRef c bytes
  obtain ⟨t, ht, htv⟩ := tos_value_spec (N := N) (M := M) ipI asRef c bytes
  unfold Udp.choose_source UdpSpec.chooseSource
  rw [← hrv]
  simp only [hr, bind_ok]
  cases r with
  | Err e =>
    exact ⟨.Err e, by simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from], rfl⟩
  | Ok o =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    cases o with
    | none =>
      obtain ⟨so, hso, hsov⟩ := hip.source c.destination t
      simp only [ht, hso, bind_ok, Option.map_none]
      rw [show (sendOf bytes c).destination = addr c.destination from rfl, ← htv, ← hsov]
      cases so with
      | none => exact ⟨_, rfl, rfl⟩
      | some x => exact ⟨_, rfl, rfl⟩
    | some x =>
      simp only [same_family_spec, bind_ok, Option.map_some]
      rw [show (sendOf bytes c).destination = addr c.destination from rfl]
      cases hf : UdpSpec.sameFamily (addr x) (addr c.destination) with
      | false => exact ⟨.Err .FamilyMismatch, by simp, by simp [sendRes, sendError]⟩
      | true =>
        simp only [↓reduceIte, hip.is_local x, bind_ok, Bool.true_eq_false]
        by_cases hm : addr x ∈ a.addresses
        · exact ⟨.Ok x, by simp [hm], by simp [hm, sendRes]⟩
        · exact ⟨.Err .SourceNotLocal, by simp [hm], by simp [hm, sendRes, sendError]⟩

theorem as_ref_len (asRef : core.convert.AsRef B (Slice U8)) (bytes : B → List UdpSpec.Octet)
    (hasRef : AsRefLaw asRef bytes) (b : B) :
    ∃ sl, asRef.as_ref b = ok sl ∧ (Slice.len sl).val = (bytes b).length := by
  obtain ⟨sl, h, hv⟩ := hasRef b
  exact ⟨sl, h, by rw [Slice.len_val, ← hv, List.length_map]⟩

/-- Whether a send fits IP's length fields and MMS_S, as the spec's `fits`. -/
theorem fits_spec (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes) (s : Udp P B N M)
    (a : UdpSpec.State) (hip : IpLaw ipI s.ip a.addresses a.ip) (c : Send B) (source : Address) :
    Udp.fits ipI asRef s c source = ok (UdpSpec.fits a (sendOf bytes c) (addr source)) := by
  obtain ⟨sp, hsp, hspv⟩ := as_ref_len asRef bytes hasRef c.payload
  obtain ⟨so, hso, hsov⟩ := as_ref_len asRef bytes hasRef c.options
  obtain ⟨t, ht, htv⟩ := tos_value_spec (N := N) (M := M) ipI asRef c bytes
  obtain ⟨x, y, hxy, hm⟩ := hip.max_sizes source c.destination t
  have hf : ∃ f : Usize, (if (addr c.destination).isV4 then 65535#usize - 20#usize
      else ok 65535#usize) = ok f ∧ f.val = (if (addr c.destination).isV4 then 65535 - 20 else 65535) := by
    cases (addr c.destination).isV4
    · exact ⟨_, rfl, rfl⟩
    · obtain ⟨f, hf, hfv⟩ := Library.ok_of_spec (Usize.sub_spec (x := 65535#usize)
        (y := 20#usize) (by simp))
      exact ⟨f, by simpa using hf, by simp [hfv.1]⟩
  obtain ⟨f, hff, hfv⟩ := hf
  obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.sub_spec (x := f)
    (y := fictionet_proto_udp.udp.HEADER_LEN) (by rw [header_len_val, hfv]; split <;> omega))
  unfold Udp.fits UdpSpec.fits UdpSpec.lengthLimit
  simp only [hsp, hso, bind_ok, is_v4_spec, hff, hi]
  have hpl : (sendOf bytes c).payload.length = (Slice.len sp).val := by rw [hspv]; rfl
  have hol : (sendOf bytes c).options.length = (Slice.len so).val := by rw [hsov]; rfl
  have hdst : (sendOf bytes c).destination = addr c.destination := rfl
  rw [hpl, hol, hdst, show (sendOf bytes c).tosValue = octet t from htv.symm, hm]
  generalize hL : (if (addr c.destination).isV4 = true then 65535 - 20 else 65535) = L at hfv ⊢
  have hL8 : 8 ≤ L ∧ L ≤ 65535 := by rw [← hL]; split <;> omega
  have hiv' : i.val = f.val - 8 := by rw [hiv.1, header_len_val]
  generalize (Slice.len sp) = lp at *
  generalize (Slice.len so) = lo at *
  have hlpv := lp.hmax
  by_cases h1 : i < lp
  · have h1v := (UScalar.lt_equiv _ _).mp h1
    simp only [h1, ↓reduceIte]
    congr 1; symm
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left; omega
  · have h1v : ¬ i.val < lp.val := fun h' => h1 ((UScalar.lt_equiv _ _).mpr h')
    simp only [h1, ↓reduceIte]
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := i) (y := lp) (by omega))
    simp only [hi1, bind_ok]
    by_cases h2 : i1 < lo
    · have h2v := (UScalar.lt_equiv _ _).mp h2
      simp only [h2, ↓reduceIte]
      congr 1; symm
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left; omega
    · have h2v : ¬ i1.val < lo.val := fun h' => h2 ((UScalar.lt_equiv _ _).mpr h')
      have hfirst : decide (lp.val + 8 ≤ L - lo.val) = true := by simp; omega
      simp only [h2, ↓reduceIte, ht, hxy, bind_ok, hfirst, Bool.true_and]
      change (if y < fictionet_proto_udp.udp.HEADER_LEN then ok false else do
          let i3 ← y - fictionet_proto_udp.udp.HEADER_LEN
          if i3 < lp then ok false else do
            let i4 ← i3 - lp
            ok (decide (i4 ≥ lo))) = _
      by_cases h3 : y < fictionet_proto_udp.udp.HEADER_LEN
      · have h3v : y.val < 8 := by rw [← header_len_val]; exact (UScalar.lt_equiv _ _).mp h3
        have : decide (lp.val + 8 + lo.val ≤ y.val) = false := by simp; omega
        simp only [h3, ↓reduceIte, this]
      · have h3v : ¬ y.val < 8 := fun h' => h3 ((UScalar.lt_equiv _ _).mpr (by rw [header_len_val]; exact h'))
        obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (Usize.sub_spec (x := y)
          (y := fictionet_proto_udp.udp.HEADER_LEN) (by rw [header_len_val]; omega))
        rw [header_len_val] at hi3v
        simp only [h3, ↓reduceIte, hi3, bind_ok]
        by_cases h4 : i3 < lp
        · have h4v := (UScalar.lt_equiv _ _).mp h4
          simp only [h4, ↓reduceIte]
          congr 1; symm; simp; omega
        · have h4v : ¬ i3.val < lp.val := fun h' => h4 ((UScalar.lt_equiv _ _).mpr h')
          obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (Usize.sub_spec (x := i3) (y := lp)
            (by omega))
          simp only [h4, ↓reduceIte, hi4, bind_ok]
          congr 1
          apply decide_eq_decide.mpr
          constructor
          · intro hg; have := (UScalar.le_equiv _ _).mp hg; omega
          · intro hg; exact (UScalar.le_equiv _ _).mpr (by omega)

/-- The answer to a send, as the spec's `sendResult`, errors in its order. -/
theorem send_result_spec (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes) (s : Udp P B N M)
    (a : UdpSpec.State) (h : Rel bytes s a) (hip : IpLaw ipI s.ip a.addresses a.ip) (c : Send B) :
    ∃ r, Udp.send_result ipI asRef s c = ok r ∧ sendRes r = UdpSpec.sendResult a (sendOf bytes c) := by
  obtain ⟨r, hr, hs, hn⟩ := find_exact s.bindings.table c.binding
  unfold Udp.send_result Endpoints.find UdpSpec.sendResult
  simp only [hr, bind_ok]
  have hbind : (sendOf bytes c).binding = binding c.binding := rfl
  rw [hbind]
  cases r with
  | none =>
    have hnb : binding c.binding ∉ a.bound := by
      intro hm
      obtain ⟨i, hi, hk⟩ := (h.bound.1 _).mpr hm
      exact hn rfl i hi hk
    exact ⟨.Err .NotBound, by simp [core.option.Option.is_none], by simp [hnb, sendRes, sendError]⟩
  | some i =>
    obtain ⟨hi, hk⟩ := hs i rfl
    have hm : binding c.binding ∈ a.bound := (h.bound.1 _).mp ⟨i.val, hi, hk⟩
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      is_v4_spec, bind_ok, hm, not_true_eq_false]
    have hck : (sendOf bytes c).checksum = c.checksum := rfl
    have hdst : (sendOf bytes c).destination = addr c.destination := rfl
    rw [hck, hdst]
    by_cases hc : c.checksum = false ∧ (addr c.destination).isV4 = false
    · obtain ⟨h1, h2⟩ := hc
      exact ⟨.Err .ChecksumRequired, by simp [h1, h2], by simp [h1, h2, sendRes, sendError]⟩
    · have hc' : ((!c.checksum) && !(addr c.destination).isV4) = false := by
        cases h1 : c.checksum <;> cases h2 : (addr c.destination).isV4 <;> simp_all
      obtain ⟨cs, hcs, hcsv⟩ := choose_source_spec bytes ipI asRef s a hip c
      simp only [hc, ↓reduceIte, hcs, bind_ok]
      rw [← hcsv]
      cases cs with
      | Err e =>
        refine ⟨.Err e, ?_, rfl⟩
        simp [hc', core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok x =>
        have hft := fits_spec bytes ipI asRef hasRef s a hip c x
        cases hfv : UdpSpec.fits a (sendOf bytes c) (addr x) with
        | true =>
          refine ⟨.Ok x, ?_, by simp [sendRes, hfv]⟩
          simp [hc', core.result.Result.Insts.CoreOpsTry.branch, hft, hfv]
        | false =>
          refine ⟨.Err .TooLong, ?_, by simp [sendRes, hfv, sendError]⟩
          simp [hc', core.result.Result.Insts.CoreOpsTry.branch, hft, hfv]

/-! ## A new host view -/

/-- The relation does not mention the host's view: a state related to `a` is
related to `a` with any other addresses and IP services. -/
theorem Rel.view (bytes : B → List UdpSpec.Octet) {s : Udp P B N M} {a : UdpSpec.State}
    (h : Rel bytes s a) (p : P) (v : UdpSpec.HostView) :
    Rel bytes { s with ip := p } { a with addresses := v.addresses, ip := v.services } :=
  ⟨h.bound, h.nodup, h.rows, h.unbound, h.capacity, h.buffer, h.fits, h.within, h.low, h.high,
    h.report, h.checksum, h.answer, h.ip, h.drops, h.reportCapacity, h.reportsWithin,
    h.reportsPositive, h.full⟩

/-- A new host view, as the spec's `setHost` (RFC 2131 4.4.5): the engine
asks the new `Ip` value from now on, and a send waiting for IP from an
address the new view does not list is discarded and counted. -/
theorem set_ip_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M) (a : UdpSpec.State)
    (h : Rel bytes s a) (p : P) (v : UdpSpec.HostView)
    (hip : IpLaw ipI p v.addresses v.services) :
    ∃ s', Udp.set_ip ipI asRef s p = ok s' ∧ Rel bytes s' (UdpSpec.setHost a v) ∧ s'.ip = p := by
  rcases s with ⟨ip0, config, bindings, key, nextp, inboxes, full, answer, pending, vd, turn, row, drops⟩
  have hv := h.view bytes p v
  let kept : Udp P B N M :=
    { ip := p, config, bindings, port_key := key, next_ephemeral := nextp, inboxes, full, answer,
      pending, verdict := vd, verdict_turn := turn,
      next_row := row, drops }
  have hpend : pending.map (request bytes) = a.pending := h.ip.1
  have same : ∀ x, a.pending = x → (∀ r, x = some r → r.withdrawn v = false) →
      UdpSpec.setHost a v = { a with addresses := v.addresses, ip := v.services } := by
    intro x hx hk
    unfold UdpSpec.setHost
    rw [hx]
    cases x with
    | none => rfl
    | some r => simp [hk r rfl]
  unfold Udp.set_ip
  cases pending with
  | none =>
    rw [same none (by rw [← hpend]; rfl) (fun r e => by cases e)]
    exact ⟨kept, by simp [kept], hv, rfl⟩
  | some r =>
    have ha : a.pending = some (request bytes r) := by rw [← hpend]; rfl
    cases r with
    | Advise adv =>
      rw [same _ ha (fun r e => by cases e; rfl)]
      exact ⟨kept, by simp [kept], hv, rfl⟩
    | Send o =>
      have hloc := hip.is_local o.source
      have hk : (request bytes (.Send o)).withdrawn v =
          !decide (addr o.source ∈ v.addresses) := by
        simp [request, outgoing, UdpSpec.Request.withdrawn]
      cases hm : decide (addr o.source ∈ v.addresses) with
      | true =>
        rw [same _ ha (fun r e => by cases e; rw [hk, hm]; rfl)]
        exact ⟨kept, by simp [kept, hloc, hm], hv, rfl⟩
      | false =>
        have hgo : UdpSpec.setHost a v = UdpSpec.drop
            { a with addresses := v.addresses, ip := v.services, pending := none }
            (reason .SourceWithdrawn) := by
          unfold UdpSpec.setHost
          rw [ha]
          simp only [hk, hm, Bool.not_false, ↓reduceIte]
          rfl
        rw [hgo]
        let gone : Udp P B N M :=
          { ip := p, config, bindings, port_key := key, next_ephemeral := nextp, inboxes, full, answer,
            pending := none, verdict := vd,
            verdict_turn := turn, next_row := row, drops }
        have hrel : Rel bytes gone
            { a with addresses := v.addresses, ip := v.services, pending := none } := by
          obtain ⟨-, hr, ht⟩ := h.ip
          exact ⟨h.bound, h.nodup, h.rows, h.unbound, h.capacity, h.buffer, h.fits, h.within,
            h.low, h.high, h.report, h.checksum, h.answer, ⟨rfl, hr, ht⟩, h.drops,
            h.reportCapacity, h.reportsWithin, h.reportsPositive, h.full⟩
        obtain ⟨s', hd, hrel', hsip⟩ := hrel.drop bytes ipI asRef .SourceWithdrawn
        exact ⟨s', by simp [hloc, hm]; exact hd, hrel', hsip⟩

/-! ## The memory bound -/

/-- What the engine holds is bounded by its settings: `N` rows, and in each
bound endpoint's row datagrams charged at most `receive_buffer` octets and
at most `report_capacity` ICMP reports: at most `receive_buffer / 8 +
report_capacity` unread deliveries, which fits the row's `M` slots.
Nothing in the state grows: the table and the queues are fixed arrays. -/
theorem memory_bound (bytes : B → List UdpSpec.Octet) (s : Udp P B N M) (a : UdpSpec.State)
    (h : Rel bytes s a) :
    s.bindings.table.rows.val.length = N.val ∧ s.inboxes.val.length = N.val ∧
    (∀ (i : Nat) (q : fictionet_core.queue.Queue (Delivery B) M), s.inboxes.val[i]? = some q →
      q.len.val ≤ s.config.receive_buffer.val / 8 + s.config.report_capacity.val) ∧
    (∀ (i : Nat) (k : Binding) (v : Counts), s.bindings.table.rows.val[i]? = some (some (k, v)) →
      v.used.val ≤ s.config.receive_buffer.val ∧
      v.reports.val ≤ s.config.report_capacity.val) ∧
    s.config.receive_buffer.val / 8 + s.config.report_capacity.val ≤ M.val := by
  refine ⟨TableProofs.rows_length _, s.inboxes.property, fun i q hq => ?_, fun i k v hm => ?_,
    by rw [← h.buffer, ← h.reportCapacity]; exact h.fits⟩
  · have hil : i < s.inboxes.val.length := (List.getElem?_eq_some_iff.mp hq).1
    have hi : i < s.bindings.table.rows.val.length := by rw [← inboxes_length]; exact hil
    have hrow := h.rows i _ q (List.getElem?_eq_getElem hi) hq
    cases ho : s.bindings.table.rows.val[i] with
    | none =>
      rw [ho] at hrow
      rw [hrow.1]
      simp
    | some e =>
      rcases e with ⟨k, v⟩
      rw [ho] at hrow
      obtain ⟨xs, hxs, hmap, -, -, -⟩ := hrow
      have hkb : binding k ∈ a.bound := (h.bound.1 k).mp ⟨i, hi, by rw [ho]; rfl⟩
      have hw := h.within _ hkb
      have hr := h.reportsWithin _ hkb
      have hc := UdpSpec.used_bounds_deliveries a (binding k)
      have hlen : xs.length = (a.inbox (binding k)).length := by rw [← hmap, List.length_map]
      rw [hxs.1, hlen, ← h.buffer, ← h.reportCapacity]
      omega
  · have hi : i < s.bindings.table.rows.val.length := (List.getElem?_eq_some_iff.mp hm).1
    have hrow := h.row i hi
    rw [(List.getElem?_eq_some_iff.mp hm).2] at hrow
    obtain ⟨xs, -, -, huv, hrp, -⟩ := hrow
    have hkb : binding k ∈ a.bound :=
      (h.bound.1 k).mp ⟨i, hi, by rw [(List.getElem?_eq_some_iff.mp hm).2]; rfl⟩
    rw [← h.buffer, ← h.reportCapacity]
    exact ⟨by rw [huv]; exact h.within _ hkb, by rw [hrp]; exact h.reportsWithin _ hkb⟩

/-! ## Isolation between endpoints

What an endpoint will read is the list of deliveries its row holds. Under
`Rel` that list is the spec's `inbox` for the endpoint, whatever row the
endpoint sits in. An input the engine routes to one endpoint, or a read of
one endpoint, leaves every other endpoint's list as it was. What endpoints
share is declared by the spec state's other fields: the bound endpoints, the
drop counts, the waiting answer, request and report. -/

/-- The deliveries the engine holds for endpoint `c`, as the spec's: `xs`
when `c` is bound with a row holding them, and nothing when it is not. -/
def Holding (bytes : B → List UdpSpec.Octet) (s : Udp P B N M) (c : Binding)
    (xs : List UdpSpec.Delivery) : Prop :=
  (∀ (i : Nat) (v : Counts) (q : fictionet_core.queue.Queue (Delivery B) M),
    s.bindings.table.rows.val[i]? = some (some (c, v)) → s.inboxes.val[i]? = some q →
    ∀ ys, QueueProofs.Holds q ys → ys.map (delivery bytes) = xs) ∧
  ((∀ (i : Nat) (v : Counts), s.bindings.table.rows.val[i]? ≠ some (some (c, v))) → xs = [])

theorem holding_of_rel (bytes : B → List UdpSpec.Octet) (s : Udp P B N M) (a : UdpSpec.State)
    (h : Rel bytes s a) (c : Binding) : Holding bytes s c (a.inbox (binding c)) := by
  refine ⟨fun i v q h1 h2 ys hys => ?_, fun hno => ?_⟩
  · obtain ⟨xs, hq, hmap, _, _, _⟩ := h.rows i _ q h1 h2
    rw [QueueProofs.holds_unique _ _ _ hys hq, hmap]
  · apply h.unbound
    intro hb
    obtain ⟨i, hi, hk⟩ := (h.bound.1 c).mpr hb
    cases hrow : s.bindings.table.rows.val[i] with
    | none => rw [hrow] at hk; cases hk
    | some kv =>
      rcases kv with ⟨k, v⟩
      rw [hrow] at hk
      simp only [TableProofs.keyOf, Option.some.injEq] at hk
      subst hk
      exact hno i v (by rw [List.getElem?_eq_getElem hi, hrow])

/-- An ICMP error is routed to at most one endpoint, the one the spec's
`lookup` names for its quoted port; every other endpoint's deliveries are
unchanged. -/
theorem receive_icmp_isolation (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (s : Udp P B N M) (a : UdpSpec.State) (h : Rel bytes s a)
    (room : UdpSpec.reportsFull a = false) (e : IcmpError B) (c : Binding)
    (hc : ∀ x0 x1 rest, (icmpError bytes e).quoted = x0 :: x1 :: rest →
      UdpSpec.lookup a (addr e.local_address) (UdpSpec.word x0 x1) ≠ some (binding c)) :
    ∃ s', Udp.receive_icmp ipI asRef s e = ok s' ∧
      Holding bytes s' c (a.inbox (binding c)) := by
  obtain ⟨s', hs', hrel, -⟩ := receive_icmp_refines bytes ipI asRef hasRef s a h room e
  refine ⟨s', hs', ?_⟩
  have := holding_of_rel bytes s' _ hrel c
  suffices he : (UdpSpec.receiveIcmp a (icmpError bytes e)).inbox (binding c) = a.inbox (binding c) by
    rwa [he] at this
  unfold UdpSpec.receiveIcmp
  split
  · rfl
  split
  · rename_i x0 x1 x2 x3 rest hq
    have hl := hc x0 x1 (x2 :: x3 :: rest) hq
    simp only
    split
    · rename_i k hk
      simp only [UdpSpec.enqueue]
      have : binding c ≠ k := fun e' => hl (by
        have hk' : UdpSpec.lookup a (addr e.local_address) (UdpSpec.word x0 x1) = some k := hk
        rw [hk', e'])
      simp [this]
    · rfl
  · rfl

/-- Reading endpoint `b` leaves every other endpoint's deliveries as they
were. -/
theorem read_isolation (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M) (a : UdpSpec.State)
    (h : Rel bytes s a) (b c : Binding) (hbc : c ≠ b) :
    ∃ o s', Udp.read ipI asRef s b = ok (o, s') ∧ Holding bytes s' c (a.inbox (binding c)) := by
  obtain ⟨o, s', hs', _, hrel, -⟩ := read_refines bytes ipI asRef s a h b
  refine ⟨o, s', hs', ?_⟩
  have := holding_of_rel bytes s' _ hrel c
  suffices he : (UdpSpec.userOutput a (binding b)).2.inbox (binding c) = a.inbox (binding c) by
    rwa [he] at this
  have hne : binding c ≠ binding b := fun e => hbc (binding_inj e)
  unfold UdpSpec.userOutput
  split <;> simp [hne]

#print axioms Rel.drop

end UdpEngine
