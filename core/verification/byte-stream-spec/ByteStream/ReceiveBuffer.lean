module

@[expose] public section

/-!
# The reassembly buffer

A receiver of a byte stream gets pieces of it, each tagged with the stream
offset of its first byte, in any order and possibly more than once. It holds
what arrives, and hands the reader the bytes from the first one not yet read
up to the first gap, in stream order.

The buffer has a fixed number of slots. Slot `j` holds the byte at stream
offset `base + j`, once it has arrived; `base` is the offset of the first byte
the reader has not taken. So the buffer can hold exactly the offsets in
`[base, base + capacity)`, and `base + capacity` (`rightEdge`) is the right edge
of what it can accept. Taking bytes moves `base` forward and frees as many
slots at the far end, so the right edge never moves left.

Everything here is generic in the byte type `α`: the specs that import this
use `UInt8` or `Wire.Byte`.
-/

namespace ByteStream

variable {α : Type}

/-! ## Data at an offset -/

/-- Bytes said to sit at consecutive stream offsets, the first at `offset`.
RFC 9293 section 3.4: SEG.SEQ and the data octets that follow it. RFC 9000
sections 19.6 and 19.8: the Offset and Stream Data of a CRYPTO or STREAM
frame. RFC 8684 section 3.3.1: the data sequence number a mapping gives the
first octet. -/
structure OffsetData (α : Type) where
  offset : Nat
  data : List α
  deriving DecidableEq, Repr

namespace OffsetData

/-- One past the offset of the last byte. RFC 9293 section 3.4:
SEG.SEQ+SEG.LEN for a segment without SYN or FIN. RFC 9000 section 4.5: for a
STREAM frame with FIN, the final size (Offset plus Length). -/
def stop (s : OffsetData α) : Nat := s.offset + s.data.length

/-- The byte the segment carries at stream offset `p`, if any. -/
def get (s : OffsetData α) (p : Nat) : Option α :=
  if s.offset ≤ p then s.data[p - s.offset]? else none

/-- The part of the segment at offsets in `[lo, hi)`. RFC 9293 section
3.10.7.4, first check: "trimming off any portions that lie outside the
window"; "If a segment's contents straddle the boundary between old and new,
only the new parts are processed." -/
def trim (s : OffsetData α) (lo hi : Nat) : OffsetData α :=
  ⟨max s.offset lo, (s.data.drop (max s.offset lo - s.offset)).take (hi - max s.offset lo)⟩

theorem get_some {s : OffsetData α} {p : Nat} {x : α} (h : s.get p = some x) :
    s.offset ≤ p ∧ p < s.stop := by
  unfold get at h
  split at h
  · have := (List.getElem?_eq_some_iff.mp h).1
    unfold stop
    omega
  · cases h

theorem get_isSome {s : OffsetData α} {p : Nat} :
    (s.get p).isSome ↔ s.offset ≤ p ∧ p < s.stop := by
  unfold get stop
  split
  · rw [Option.isSome_iff_ne_none, ne_eq, List.getElem?_eq_none_iff]
    omega
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    omega

/-- The clipped segment carries exactly the bytes of the segment that lie in
`[lo, hi)`. -/
theorem get_trim (s : OffsetData α) (lo hi p : Nat) :
    (s.trim lo hi).get p = if lo ≤ p ∧ p < hi then s.get p else none := by
  unfold trim get
  simp only [List.getElem?_take, List.getElem?_drop]
  by_cases h1 : max s.offset lo ≤ p
  · rw [ite_eq_left h1]
    have h2 : max s.offset lo - s.offset + (p - max s.offset lo) = p - s.offset := by omega
    rw [h2]
    by_cases h3 : lo ≤ p ∧ p < hi
    · rw [ite_eq_left h3, ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right h3]
      by_cases h4 : p - max s.offset lo < hi - max s.offset lo
      · omega
      · rw [ite_eq_right h4]
  · rw [ite_eq_right h1]
    by_cases h3 : lo ≤ p ∧ p < hi
    · rw [ite_eq_left h3, ite_eq_right (by omega)]
    · rw [ite_eq_right h3]

end OffsetData

/-! ## The buffer -/

/-- The receive buffer. `base` is the stream offset of the first byte the
reader has not taken; slot `j` holds the byte at offset `base + j` once it has
arrived. RFC 9000 section 2.2: an endpoint "buffer[s] any data that is
received out of order". RFC 9293 section 3.10.7.4 (SHLD-31): segments with
higher beginning sequence numbers are held for later processing. RFC 8684
section 3.3.4: the connection-level in-order and out-of-order queues. -/
structure ReceiveBuffer (α : Type) where
  base : Nat
  slots : List (Option α)
  deriving DecidableEq, Repr

namespace ReceiveBuffer

/-- A buffer of `capacity` slots whose reader starts at offset `base`. -/
def empty (capacity base : Nat) : ReceiveBuffer α := ⟨base, List.replicate capacity none⟩

/-- The number of slots. Fixed for the life of the buffer. -/
def capacity (b : ReceiveBuffer α) : Nat := b.slots.length

/-- The first offset the buffer cannot hold: its right edge. For TCP this is
RCV.NXT + RCV.WND when the window offered is the free space (RFC 9293 section
3.8.6); for MPTCP, DATA_ACK plus the receive window (RFC 8684 section 3.3.4). -/
def rightEdge (b : ReceiveBuffer α) : Nat := b.base + b.capacity

/-- The byte held at stream offset `p`. Offsets below `base` were taken and
are no longer held; offsets at or past `rightEdge` have no slot. -/
def get (b : ReceiveBuffer α) (p : Nat) : Option α :=
  if b.base ≤ p then (b.slots[p - b.base]?).getD none else none

/-- The bytes of the leading run of filled slots. -/
def leadingRun : List (Option α) → List α
  | some x :: rest => x :: leadingRun rest
  | _ => []

/-- The bytes the reader can take now, in stream order: from `base` up to the
first offset not yet received. -/
def readable (b : ReceiveBuffer α) : List α := leadingRun b.slots

/-- How many bytes the reader can take now. -/
def readableLength (b : ReceiveBuffer α) : Nat := b.readable.length

/-- The first offset not yet received at or after `base`. For TCP this is
RCV.NXT: the data below it is the data the endpoint has taken responsibility
for (RFC 9293 section 3.10.7.4, seventh step). For QUIC it is where a gap
begins (RFC 9000 section 2.2); for MPTCP, the DATA_ACK (RFC 8684 section
3.3.2). -/
def frontier (b : ReceiveBuffer α) : Nat := b.base + b.readableLength

/-- The free space past the frontier. RFC 9293 section 3.8.6: the window
sent is "related to the data buffer space currently available"; with this
window RCV.NXT + RCV.WND is `rightEdge`. -/
def window (b : ReceiveBuffer α) : Nat := b.rightEdge - b.frontier

/-- Every offset from `base` to `n` has been received or taken. RFC 9000
section 3.2: "all data has been received" for a stream of final size `n` once
the bytes up to `n` are buffered or read. -/
def Covers (b : ReceiveBuffer α) (n : Nat) : Prop := n ≤ b.frontier

instance (b : ReceiveBuffer α) (n : Nat) : Decidable (b.Covers n) :=
  inferInstanceAs (Decidable (n ≤ b.frontier))

/-- A segment written into the buffer. Every slot already filled keeps its
byte; every empty slot whose offset the segment carries gets the segment's
byte. Bytes below `base` were already taken and are discarded; bytes at or
past `rightEdge` have no slot and are discarded.
RFC 9000 section 2.2: "Data that has already been received can be
discarded." RFC 9293 section 3.10.7.4: "only the new parts are processed".
RFC 8684 section 3.3.6: "a receiver will ignore these retransmissions". -/
def store (b : ReceiveBuffer α) (s : OffsetData α) : ReceiveBuffer α :=
  { b with slots := b.slots.mapIdx fun j old =>
      match old with
      | some x => some x
      | none => s.get (b.base + j) }

/-- The segment carries a byte the buffer holds, with a different value.
Only held bytes are compared: a byte already taken is gone, and RFC 9000
section 2.2 makes the check optional ("MAY"), so checking part of the stream
is allowed. -/
def Conflicts (b : ReceiveBuffer α) (s : OffsetData α) : Prop :=
  ∃ p x y, b.get p = some x ∧ s.get p = some y ∧ x ≠ y

/-- Whether a slot's byte and the segment's byte for it differ. -/
def differs [DecidableEq α] : Option α → Option α → Bool
  | some x, some y => decide (x ≠ y)
  | _, _ => false

/-- The check for `Conflicts`, one pass over the slots. -/
def conflicts [DecidableEq α] (b : ReceiveBuffer α) (s : OffsetData α) : Bool :=
  (b.slots.mapIdx fun j old => differs old (s.get (b.base + j))).any id

/-- The segment carries a byte at or past the right edge. -/
def Overflows (b : ReceiveBuffer α) (s : OffsetData α) : Prop := s.data ≠ [] ∧ b.rightEdge < s.stop

instance (b : ReceiveBuffer α) (s : OffsetData α) : Decidable (b.Overflows s) :=
  inferInstanceAs (Decidable (s.data ≠ [] ∧ b.rightEdge < s.stop))

/-- A held byte lies in `[base, rightEdge)`. -/
theorem get_some {b : ReceiveBuffer α} {p : Nat} {x : α} (h : b.get p = some x) :
    b.base ≤ p ∧ p < b.rightEdge := by
  unfold get at h
  split at h
  · refine ⟨by assumption, ?_⟩
    unfold rightEdge ReceiveBuffer.capacity
    cases hs : b.slots[p - b.base]? with
    | none => rw [hs] at h; cases h
    | some o =>
      have := (List.getElem?_eq_some_iff.mp hs).1
      omega
  · cases h

/-- The one-pass check decides `Conflicts`. -/
theorem conflicts_iff [DecidableEq α] (b : ReceiveBuffer α) (s : OffsetData α) :
    b.conflicts s = true ↔ b.Conflicts s := by
  unfold conflicts Conflicts
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e, he, he'⟩
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
    simp only [List.getElem_mapIdx, List.length_mapIdx] at hje hj
    subst hje
    simp only [id] at he'
    cases hslot : b.slots[j] with
    | none => rw [hslot] at he'; simp [differs] at he'
    | some x =>
      rw [hslot] at he'
      cases hseg : s.get (b.base + j) with
      | none => rw [hseg] at he'; simp [differs] at he'
      | some y =>
        rw [hseg] at he'
        refine ⟨b.base + j, x, y, ?_, hseg, by simpa [differs] using he'⟩
        unfold get
        rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, hslot]
        rfl
  · rintro ⟨p, x, y, hb, hs, hne⟩
    have ⟨lo, hi⟩ := get_some hb
    have hj : p - b.base < b.slots.length := by unfold rightEdge ReceiveBuffer.capacity at hi; omega
    refine ⟨_, List.mem_iff_getElem.mpr ⟨p - b.base, by simpa using hj, rfl⟩, ?_⟩
    simp only [List.getElem_mapIdx, id, Nat.add_sub_cancel' lo, hs]
    unfold get at hb
    rw [ite_eq_left lo, List.getElem?_eq_getElem hj] at hb
    cases hslot : b.slots[p - b.base] with
    | none => rw [hslot] at hb; cases hb
    | some x' =>
      rw [hslot] at hb
      simp only [Option.getD_some, Option.some.injEq] at hb
      subst hb
      simpa [differs] using hne

instance [DecidableEq α] (b : ReceiveBuffer α) (s : OffsetData α) : Decidable (b.Conflicts s) :=
  decidable_of_iff _ (conflicts_iff b s)

/-- What the receiver does with a segment that carries a byte different
from one it holds. -/
inductive OnConflict where
  /-- Keep the first copy. RFC 9000 section 2.2: "Data that has already been
  received can be discarded." -/
  | keepFirst
  /-- Refuse the segment; the caller closes the connection. RFC 9000 section
  2.2: "an endpoint MAY treat receipt of different data at the same offset
  within a stream as a connection error of type PROTOCOL_VIOLATION". -/
  | refuse
  deriving DecidableEq, Repr

/-- What the receiver does with a segment that reaches past the right edge. -/
inductive OnOverflow where
  /-- Keep the part that fits. RFC 9293 section 3.10.7.4: "trimming off any
  portions that lie outside the window". -/
  | trim
  /-- Refuse the whole segment. The QUIC connection handles RFC 9000 section
  7.5: expand or close during the handshake; afterwards it may instead enter
  a sticky state discarding this and all future CRYPTO frames. -/
  | refuse
  deriving DecidableEq, Repr

/-- The receiver's choices. Each RFC that uses the buffer allows the choices
named in the constructors' notes. -/
structure Choice where
  conflict : OnConflict
  overflow : OnOverflow
  deriving DecidableEq, Repr

/-- Why a segment was refused. The buffer is unchanged. -/
inductive Refusal where
  | overflow
  | conflict
  deriving DecidableEq, Repr

/-- A segment arrives. With `refuse` choices a segment that reaches past the
right edge, or that changes a held byte, is refused and the buffer is
unchanged; the overflow check comes first. Otherwise the segment is stored.
-/
def insert [DecidableEq α] (c : Choice) (b : ReceiveBuffer α) (s : OffsetData α) : Except Refusal (ReceiveBuffer α) :=
  if c.overflow = .refuse ∧ b.Overflows s then .error .overflow
  else if c.conflict = .refuse ∧ b.Conflicts s then .error .conflict
  else .ok (b.store s)

/-- The reader takes up to `n` bytes from the front: the first `min n readableLength`
readable bytes, in stream order. `base` moves past them and their slots are
freed at the far end. RFC 9000 section 2.2: "Endpoints MUST be able to
deliver stream data to an application as an ordered byte stream." RFC 9293
section 3.10.7.4: "Data from segments can be moved into buffers until either
the buffer is full or the segment is empty." RFC 9001 section 4.1.3: "new data
... is delivered to TLS in order". -/
def take (b : ReceiveBuffer α) (n : Nat) : List α × ReceiveBuffer α :=
  (b.readable.take (min n b.readableLength),
    ⟨b.base + min n b.readableLength, b.slots.drop (min n b.readableLength) ++ List.replicate (min n b.readableLength) none⟩)

/-! ## The leading run of filled slots -/

theorem leadingRun_length_le : ∀ l : List (Option α), (leadingRun l).length ≤ l.length
  | [] => by simp [leadingRun]
  | some x :: rest => by simp [leadingRun, leadingRun_length_le rest]
  | none :: rest => by simp [leadingRun]

theorem getElem?_leadingRun : ∀ (l : List (Option α)) (i : Nat), i < (leadingRun l).length →
    l[i]? = some ((leadingRun l)[i]?)
  | [], _, h => by simp [leadingRun] at h
  | none :: _, _, h => by simp [leadingRun] at h
  | some x :: rest, 0, _ => by simp [leadingRun]
  | some x :: rest, i + 1, h => by
    simp only [leadingRun, List.length_cons] at h
    simp only [leadingRun, List.getElem?_cons_succ]
    exact getElem?_leadingRun rest i (by omega)

theorem getElem?_leadingRun_length : ∀ (l : List (Option α)), (leadingRun l).length < l.length →
    l[(leadingRun l).length]? = some none
  | [], h => by simp [leadingRun] at h
  | none :: _, _ => by simp [leadingRun]
  | some x :: rest, h => by
    simp only [leadingRun, List.length_cons] at h ⊢
    simp only [List.getElem?_cons_succ]
    exact getElem?_leadingRun_length rest (by omega)

theorem leadingRun_append_of_lt : ∀ (l r : List (Option α)), (leadingRun l).length < l.length →
    leadingRun (l ++ r) = leadingRun l
  | [], _, h => by simp [leadingRun] at h
  | none :: _, _, _ => by simp [leadingRun]
  | some x :: rest, r, h => by
    simp only [leadingRun, List.length_cons] at h
    simp only [List.cons_append, leadingRun]
    rw [leadingRun_append_of_lt rest r (by omega)]

theorem leadingRun_drop : ∀ (l : List (Option α)) (k : Nat), k ≤ (leadingRun l).length →
    leadingRun (l.drop k) = (leadingRun l).drop k
  | _, 0, _ => by simp
  | [], _ + 1, h => by simp [leadingRun] at h
  | none :: _, _ + 1, h => by simp [leadingRun] at h
  | some x :: rest, k + 1, h => by
    simp only [leadingRun, List.length_cons] at h
    simp only [List.drop_succ_cons, leadingRun]
    exact leadingRun_drop rest k (by omega)

theorem leadingRun_append_full : ∀ (l r : List (Option α)), (leadingRun l).length = l.length →
    leadingRun (l ++ r) = leadingRun l ++ leadingRun r
  | [], _, _ => by simp [leadingRun]
  | none :: _, _, h => by simp [leadingRun] at h
  | some x :: rest, r, h => by
    simp only [leadingRun, List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, leadingRun]
    rw [leadingRun_append_full rest r h]

theorem leadingRun_replicate_none : ∀ k : Nat, leadingRun (List.replicate k (none : Option α)) = []
  | 0 => rfl
  | _ + 1 => rfl

/-! ## Facts about each operation -/

theorem capacity_empty (capacity base : Nat) : (empty capacity base : ReceiveBuffer α).capacity = capacity := by
  simp [empty, ReceiveBuffer.capacity]

theorem rightEdge_empty (capacity base : Nat) : (empty capacity base : ReceiveBuffer α).rightEdge = base + capacity := by
  unfold rightEdge; rw [capacity_empty]; rfl

theorem get_empty (capacity base p : Nat) : (empty capacity base : ReceiveBuffer α).get p = none := by
  unfold get empty
  split
  · simp only [List.getElem?_replicate]
    split <;> rfl
  · rfl

theorem readableLength_le_capacity (b : ReceiveBuffer α) : b.readableLength ≤ b.capacity := leadingRun_length_le b.slots

theorem frontier_le_rightEdge (b : ReceiveBuffer α) : b.frontier ≤ b.rightEdge := by
  have := b.readableLength_le_capacity
  unfold frontier rightEdge
  omega

theorem base_le_frontier (b : ReceiveBuffer α) : b.base ≤ b.frontier := by
  unfold frontier; omega

/-- The frontier plus the window is the right edge. -/
theorem frontier_add_window (b : ReceiveBuffer α) : b.frontier + b.window = b.rightEdge := by
  have := b.frontier_le_rightEdge
  unfold window; omega

/-- Every offset from `base` up to the frontier holds a byte: the readable
bytes, in order. -/
theorem get_readable (b : ReceiveBuffer α) (i : Nat) (h : i < b.readableLength) :
    b.get (b.base + i) = b.readable[i]? := by
  unfold get
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  rw [getElem?_leadingRun b.slots i h]
  rfl

/-- Every offset from `base` up to the frontier holds a byte. -/
theorem get_below_frontier (b : ReceiveBuffer α) (p : Nat) (lo : b.base ≤ p) (hi : p < b.frontier) :
    ∃ x, b.get p = some x := by
  have hr : p - b.base < b.readable.length := by unfold frontier readableLength at hi; omega
  have h := b.get_readable (p - b.base) hr
  rw [Nat.add_sub_cancel' lo] at h
  rw [h]
  exact ⟨_, List.getElem?_eq_getElem hr⟩

/-- The frontier is the first gap: the byte there has not arrived. -/
theorem get_frontier (b : ReceiveBuffer α) : b.get b.frontier = none := by
  unfold get frontier
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  by_cases h : b.readableLength < b.capacity
  · have hs : b.slots[b.readableLength]? = some none := getElem?_leadingRun_length b.slots h
    rw [hs]; rfl
  · have := b.readableLength_le_capacity
    rw [List.getElem?_eq_none (by unfold readableLength readable at *; unfold ReceiveBuffer.capacity at *; omega)]
    rfl

/-- `Covers` says every offset from `base` up to `n` holds a byte. -/
theorem covers_iff (b : ReceiveBuffer α) (n : Nat) :
    b.Covers n ↔ ∀ p, b.base ≤ p → p < n → ∃ x, b.get p = some x := by
  constructor
  · intro hc p lo hi
    exact b.get_below_frontier p lo (by unfold Covers at hc; omega)
  · intro hall
    unfold Covers
    apply Classical.byContradiction
    intro hlt
    obtain ⟨x, hx⟩ := hall b.frontier (b.base_le_frontier) (by omega)
    rw [b.get_frontier] at hx
    cases hx

theorem slots_store (b : ReceiveBuffer α) (s : OffsetData α) (j : Nat) :
    (b.store s).slots[j]? = (b.slots[j]?).map fun old =>
      match old with
      | some x => some x
      | none => s.get (b.base + j) := by
  simp [store, List.getElem?_mapIdx]

theorem capacity_store (b : ReceiveBuffer α) (s : OffsetData α) : (b.store s).capacity = b.capacity := by
  simp [store, ReceiveBuffer.capacity]

theorem base_store (b : ReceiveBuffer α) (s : OffsetData α) : (b.store s).base = b.base := rfl

theorem rightEdge_store (b : ReceiveBuffer α) (s : OffsetData α) : (b.store s).rightEdge = b.rightEdge := by
  unfold rightEdge; rw [capacity_store, base_store]

/-- What the buffer holds after a store, offset by offset: a held byte stays;
an empty slot takes the segment's byte; no byte appears outside
`[base, rightEdge)`. -/
theorem get_store (b : ReceiveBuffer α) (s : OffsetData α) (p : Nat) :
    (b.store s).get p = match b.get p with
      | some x => some x
      | none => if b.base ≤ p ∧ p < b.rightEdge then s.get p else none := by
  unfold get
  rw [base_store]
  by_cases lo : b.base ≤ p
  · rw [ite_eq_left lo, ite_eq_left lo, slots_store, Nat.add_sub_cancel' lo]
    cases hs : b.slots[p - b.base]? with
    | none =>
      have : ¬ p < b.rightEdge := by
        have := List.getElem?_eq_none_iff.mp hs
        unfold rightEdge ReceiveBuffer.capacity; omega
      simp [this]
    | some o =>
      have hlt : p < b.rightEdge := by
        have := (List.getElem?_eq_some_iff.mp hs).1
        unfold rightEdge ReceiveBuffer.capacity; omega
      cases o <;> simp [lo, hlt]
  · rw [ite_eq_right lo, ite_eq_right lo]
    simp [lo]

/-- A held byte is never replaced. -/
theorem get_store_of_get {b : ReceiveBuffer α} {p : Nat} {x : α} (s : OffsetData α) (h : b.get p = some x) :
    (b.store s).get p = some x := by
  rw [get_store, h]

/-- Every byte the segment carries inside `[base, rightEdge)` is held after the
store: the segment's own byte, or the byte held before. -/
theorem get_store_isSome (b : ReceiveBuffer α) (s : OffsetData α) (p : Nat) (lo : b.base ≤ p)
    (hi : p < b.rightEdge) (h : (s.get p).isSome) : ((b.store s).get p).isSome := by
  rw [get_store]
  cases b.get p with
  | some x => rfl
  | none => simpa [lo, hi] using h

/-- `Overflows` says the segment carries a byte at or past the right edge. -/
theorem overflows_iff (b : ReceiveBuffer α) (s : OffsetData α) :
    b.Overflows s ↔ ∃ p, b.rightEdge ≤ p ∧ (s.get p).isSome := by
  unfold Overflows
  constructor
  · rintro ⟨hne, hlt⟩
    refine ⟨s.stop - 1, by omega, OffsetData.get_isSome.mpr ⟨?_, by omega⟩⟩
    have : s.data.length ≠ 0 := by simpa using hne
    unfold OffsetData.stop; omega
  · rintro ⟨p, hp, hs⟩
    have := OffsetData.get_isSome.mp hs
    refine ⟨?_, by omega⟩
    intro h
    unfold OffsetData.stop at this
    simp [h] at this
    omega

/-- A segment that ends at or before the right edge never overflows. With
the right edge at or past the advertised flow-control limit, every segment
the limit allows fits. RFC 9000 section 2.2: buffer out-of-order data "up to
the advertised flow control limit". -/
theorem not_overflows (b : ReceiveBuffer α) (s : OffsetData α) (h : s.stop ≤ b.rightEdge) : ¬ b.Overflows s := by
  unfold Overflows; omega

/-- A segment that fits and changes no held byte is stored, whatever the
choices. -/
theorem insert_fits [DecidableEq α] (c : Choice) (b : ReceiveBuffer α) (s : OffsetData α)
    (fits : s.stop ≤ b.rightEdge) (agrees : ¬ b.Conflicts s) : b.insert c s = .ok (b.store s) := by
  unfold insert
  rw [ite_eq_right (fun h => b.not_overflows s fits h.2), ite_eq_right (fun h => agrees h.2)]

/-- With `trim` and `keepFirst` every segment is stored. -/
theorem insert_trim_keep [DecidableEq α] (b : ReceiveBuffer α) (s : OffsetData α) :
    b.insert ⟨.keepFirst, .trim⟩ s = .ok (b.store s) := by
  unfold insert
  simp

/-- A refused segment leaves nothing behind; a stored one is `store`. -/
theorem insert_cases [DecidableEq α] (c : Choice) (b : ReceiveBuffer α) (s : OffsetData α) :
    (b.insert c s = .error .overflow ∧ c.overflow = .refuse ∧ b.Overflows s) ∨
    (b.insert c s = .error .conflict ∧ c.conflict = .refuse ∧ b.Conflicts s ∧
      ¬ (c.overflow = .refuse ∧ b.Overflows s)) ∨
    (b.insert c s = .ok (b.store s) ∧ ¬ (c.overflow = .refuse ∧ b.Overflows s) ∧
      ¬ (c.conflict = .refuse ∧ b.Conflicts s)) := by
  unfold insert
  by_cases h1 : c.overflow = .refuse ∧ b.Overflows s
  · left; rw [ite_eq_left h1]; exact ⟨rfl, h1⟩
  · by_cases h2 : c.conflict = .refuse ∧ b.Conflicts s
    · right; left; rw [ite_eq_right h1, ite_eq_left h2]; exact ⟨rfl, h2.1, h2.2, h1⟩
    · right; right; rw [ite_eq_right h1, ite_eq_right h2]; exact ⟨rfl, h1, h2⟩

/-- Storing never moves the frontier back. -/
theorem frontier_store_ge (b : ReceiveBuffer α) (s : OffsetData α) : b.frontier ≤ (b.store s).frontier := by
  apply Classical.byContradiction
  intro hlt
  have hlt : (b.store s).frontier < b.frontier := by omega
  have lo : b.base ≤ (b.store s).frontier := by
    have := (b.store s).base_le_frontier; rw [base_store] at this; exact this
  obtain ⟨x, hx⟩ := b.get_below_frontier _ lo hlt
  have := (b.store s).get_frontier
  rw [get_store_of_get s hx] at this
  cases this

/-- A segment that starts at or before the frontier and fits moves the
frontier at least to its end: filling the gap makes the bytes after it
readable. RFC 9293 section 3.10.7.4, seventh step: the endpoint "advances
RCV.NXT over the data accepted". RFC 8446 section 5.1: handshake fragments
arrive in order, each starting at the frontier. -/
theorem frontier_store_of_start (b : ReceiveBuffer α) (s : OffsetData α) (start : s.offset ≤ b.frontier)
    (fits : s.stop ≤ b.rightEdge) : s.stop ≤ (b.store s).frontier := by
  apply Classical.byContradiction
  intro hlt
  have hlt : (b.store s).frontier < s.stop := by omega
  have hf := (b.store s).get_frontier
  have lo : b.base ≤ (b.store s).frontier := by
    have := (b.store s).base_le_frontier; rw [base_store] at this; exact this
  have hge := b.frontier_store_ge s
  have hseg : (s.get (b.store s).frontier).isSome :=
    OffsetData.get_isSome.mpr ⟨by omega, hlt⟩
  have := b.get_store_isSome s _ lo (by omega) hseg
  rw [hf] at this
  cases this

theorem capacity_take (b : ReceiveBuffer α) (n : Nat) : (b.take n).2.capacity = b.capacity := by
  simp only [take, ReceiveBuffer.capacity, List.length_append, List.length_drop, List.length_replicate]
  have := b.readableLength_le_capacity
  unfold ReceiveBuffer.capacity at this
  omega

theorem base_take (b : ReceiveBuffer α) (n : Nat) : (b.take n).2.base = b.base + min n b.readableLength := rfl

/-- Taking moves the right edge right by the bytes taken: it never moves
left. RFC 9293 section 3.10.7.4, seventh step: "The total of RCV.NXT and
RCV.WND should not be reduced" (SHLD-14 in section 3.8.6). RFC 8684 section
3.3.4: "a receiver MUST NOT shrink the right edge of the receive window". -/
theorem rightEdge_take (b : ReceiveBuffer α) (n : Nat) : (b.take n).2.rightEdge = b.rightEdge + min n b.readableLength := by
  unfold rightEdge
  rw [capacity_take, base_take]
  omega

/-- The bytes taken, in order: the bytes held at `base`, `base + 1`, and on.
-/
theorem take_bytes (b : ReceiveBuffer α) (n i : Nat) :
    (b.take n).1[i]? = if i < min n b.readableLength then b.get (b.base + i) else none := by
  unfold take
  simp only [List.getElem?_take]
  split
  · rw [b.get_readable i (by omega)]
  · rfl

theorem length_take (b : ReceiveBuffer α) (n : Nat) : (b.take n).1.length = min n b.readableLength := by
  simp only [take, List.length_take]
  unfold readableLength
  omega

/-- After taking, offsets below the new base are gone and the rest is as
before. -/
theorem get_take (b : ReceiveBuffer α) (n p : Nat) :
    (b.take n).2.get p = if p < b.base + min n b.readableLength then none else b.get p := by
  unfold get
  rw [base_take]
  by_cases hp : p < b.base + min n b.readableLength
  · rw [ite_eq_left hp, ite_eq_right (by omega)]
  · rw [ite_eq_right hp, ite_eq_left (by omega), ite_eq_left (by omega)]
    simp only [take]
    rw [List.getElem?_append]
    have hk := b.readableLength_le_capacity
    unfold ReceiveBuffer.capacity at hk
    split
    · rw [List.getElem?_drop]
      congr 2
      omega
    · rename_i hge
      simp only [List.length_drop] at hge
      rw [List.getElem?_replicate, List.getElem?_eq_none (by omega)]
      split <;> rfl

/-- Reading does not change what has been received: the frontier stays. -/
theorem frontier_take (b : ReceiveBuffer α) (n : Nat) : (b.take n).2.frontier = b.frontier := by
  have hk : min n (leadingRun b.slots).length ≤ (leadingRun b.slots).length := Nat.min_le_right _ _
  have hd := leadingRun_drop b.slots _ hk
  have hle := leadingRun_length_le b.slots
  have key : leadingRun (b.slots.drop (min n (leadingRun b.slots).length) ++
      List.replicate (min n (leadingRun b.slots).length) none) = (leadingRun b.slots).drop (min n (leadingRun b.slots).length) := by
    by_cases hc : (leadingRun b.slots).length < b.slots.length
    · rw [leadingRun_append_of_lt _ _ (by rw [hd]; simp only [List.length_drop]; omega), hd]
    · rw [leadingRun_append_full _ _ (by rw [hd]; simp only [List.length_drop]; omega), leadingRun_replicate_none,
        List.append_nil, hd]
  unfold frontier readableLength readable
  simp only [take, readableLength, readable]
  rw [key, List.length_drop]
  omega

/-! ## Order: the reader gets the stream -/

/-- Every byte the buffer holds is the stream's byte at its offset. -/
def Agrees (f : Nat → α) (b : ReceiveBuffer α) : Prop := ∀ p x, b.get p = some x → x = f p

/-- Every byte the segment carries is the stream's byte at its offset: the
sender sent the stream. RFC 9000 section 2.2: "The data at a given offset
MUST NOT change if it is sent multiple times". -/
def _root_.ByteStream.OffsetData.Agrees (f : Nat → α) (s : OffsetData α) : Prop := ∀ p y, s.get p = some y → y = f p

theorem agrees_empty (f : Nat → α) (capacity base : Nat) : Agrees f (empty capacity base) := by
  intro p x h
  rw [get_empty] at h
  cases h

theorem agrees_store {f : Nat → α} {b : ReceiveBuffer α} {s : OffsetData α} (hb : Agrees f b)
    (hs : s.Agrees f) : Agrees f (b.store s) := by
  intro p x h
  rw [get_store] at h
  cases hg : b.get p with
  | some y =>
    simp only [hg, Option.some.injEq] at h
    subst h
    exact hb p _ hg
  | none =>
    by_cases hr : b.base ≤ p ∧ p < b.rightEdge
    · simp only [hg, hr, and_self, ite_true] at h
      exact hs p x h
    · simp [hg, hr] at h

theorem agrees_take {f : Nat → α} {b : ReceiveBuffer α} (hb : Agrees f b) (n : Nat) :
    Agrees f (b.take n).2 := by
  intro p x h
  rw [get_take] at h
  split at h
  · cases h
  · exact hb p x h

/-- The reader gets the stream in order: when everything held is the
stream's bytes, the bytes taken are the stream's bytes from `base` on.
RFC 9000 section 2.2: "deliver stream data to an application as an ordered
byte stream". RFC 9293 section 3.10.7.4: "further processing is done in
SEG.SEQ order". -/
theorem take_stream {f : Nat → α} {b : ReceiveBuffer α} (hb : Agrees f b) (n : Nat) :
    (b.take n).1 = (List.range (min n b.readableLength)).map fun i => f (b.base + i) := by
  apply List.ext_getElem?
  intro i
  rw [take_bytes, List.getElem?_map]
  by_cases hi : i < min n b.readableLength
  · rw [ite_eq_left hi, List.getElem?_range hi]
    obtain ⟨x, hx⟩ := b.get_below_frontier (b.base + i) (by omega) (by unfold frontier; omega)
    rw [hx, hb _ x hx]
    rfl
  · rw [ite_eq_right hi, List.getElem?_eq_none (by simp only [List.length_range]; omega)]
    rfl

/-! ## Out-of-order CRYPTO data -/

/-- The fewest bytes of out-of-order CRYPTO data a QUIC endpoint holds. RFC
9000 section 7.5: "Implementations MUST support buffering at least 4096 bytes
of data received in out-of-order CRYPTO frames." -/
def cryptoMinimum : Nat := 4096

/-- A buffer whose reader has taken every readable byte accepts every segment
that ends at most `n` bytes past the first missing byte, when it has at least
`n` slots. -/
theorem not_overflows_of_caught_up (b : ReceiveBuffer α) (s : OffsetData α) (n : Nat)
    (caught : b.frontier = b.base) (room : n ≤ b.capacity) (ends : s.stop ≤ b.frontier + n) :
    ¬ b.Overflows s :=
  b.not_overflows s (by unfold rightEdge; omega)

/-- The first missing byte after adding the whole incoming frame, without
trimming it to the buffer's slots. This includes gap-filling bytes and any
previously buffered bytes they make readable. RFC 9001 section 4.1.3 delivers
the resulting contiguous data to TLS in order. -/
def frontierWith (b : ReceiveBuffer α) (s : OffsetData α) : Nat :=
  b.base + (leadingRun ((List.range (max b.rightEdge s.stop - b.base)).map fun j =>
    (b.get (b.base + j)).or (s.get (b.base + j)))).length

/-- Distinct bytes beyond the gap-free prefix after the whole frame arrives,
including bytes outside the current slots. Bytes made readable by filling a
gap are no longer out of order and do not count. This is the byte-count
reading of RFC 9000 section 7.5, with in-order delivery from RFC 9001
section 4.1.3. -/
def outOfOrderWith (b : ReceiveBuffer α) (s : OffsetData α) : Nat :=
  ((List.range (max b.rightEdge s.stop)).filter fun p =>
    decide (b.frontierWith s ≤ p) && ((b.get p).isSome || (s.get p).isSome)).length

private theorem leadingRun_length_of_isSome (l : List (Option α))
    (h : ∀ x ∈ l, x.isSome = true) : (leadingRun l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => have := h none (by simp); contradiction
    | some x =>
      simp only [leadingRun, List.length_cons]
      rw [ih (by intro y hy; exact h y (by simp [hy]))]

/-- If the combined bytes have no gap, RFC 9001 section 4.1.3 permits
delivery of the whole prefix; RFC 9000 section 7.5 then counts none of those
bytes as out of order. This includes incoming bytes beyond the old slots. -/
theorem outOfOrderWith_of_covered (b : ReceiveBuffer α) (s : OffsetData α)
    (covered : ∀ p, b.base ≤ p → p < max b.rightEdge s.stop →
      ((b.get p).or (s.get p)).isSome = true) : b.outOfOrderWith s = 0 := by
  have edge : b.base ≤ max b.rightEdge s.stop := by
    have : b.base ≤ b.rightEdge := by unfold rightEdge; omega
    omega
  have front : b.frontierWith s = max b.rightEdge s.stop := by
    unfold frontierWith
    rw [leadingRun_length_of_isSome]
    · simp only [List.length_map, List.length_range]; omega
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range] at hj
      exact covered _ (by omega) (by omega)
  unfold outOfOrderWith
  rw [front]
  have nil : ((List.range (max b.rightEdge s.stop)).filter fun p =>
      decide (max b.rightEdge s.stop ≤ p) && ((b.get p).isSome || (s.get p).isSome)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    rw [List.mem_range] at hp
    simp [show ¬ max b.rightEdge s.stop ≤ p by omega]
  rw [nil]; rfl

/-- The two readings of RFC 9000 section 7.5: "Implementations MUST support
buffering at least 4096 bytes of data received in out-of-order CRYPTO
frames." The RFC does not say how the 4096 bytes are measured. -/
inductive CryptoReading where
  /-- The 4096 offsets strictly after the first missing byte: every frame
  ending at most 4097 bytes past that byte is held. -/
  | span
  /-- By the bytes held: every frame is held while the out-of-order bytes
  held, with it, number at most 4096, wherever they sit. -/
  | count
  deriving DecidableEq, Repr

/-- The frames a reading says the buffer must hold whole: RFC 9000 section
7.5 for the frame `s` arriving at `b`. -/
def CryptoReading.Requires (r : CryptoReading) (b : ReceiveBuffer α) (s : OffsetData α) : Prop :=
  match r with
  | .span => s.stop ≤ b.frontier + 1 + cryptoMinimum
  | .count => b.outOfOrderWith s ≤ cryptoMinimum

instance (r : CryptoReading) (b : ReceiveBuffer α) (s : OffsetData α) : Decidable (r.Requires b s) :=
  match r with
  | .span => inferInstanceAs (Decidable (s.stop ≤ b.frontier + 1 + cryptoMinimum))
  | .count => inferInstanceAs (Decidable (b.outOfOrderWith s ≤ cryptoMinimum))

/-- Every buffer of `capacity` slots holds whole every frame the reading
requires, when its reader has taken every readable byte. The reader being
caught up is QUIC's to keep: RFC 9001 section 4.1.3, new CRYPTO data "is
delivered to TLS in order", and TLS consumes it. A frame held whole is not
refused and loses nothing to trimming (`Overflows` is false). -/
def MeetsCrypto (α : Type) (r : CryptoReading) (capacity : Nat) : Prop :=
  ∀ (b : ReceiveBuffer α) (s : OffsetData α), b.capacity = capacity → b.frontier = b.base →
    r.Requires b s → ¬ b.Overflows s

/-- The missing byte needs its own slot, besides `cryptoMinimum` slots for
the out-of-order bytes above it. -/
theorem meetsCrypto_span (capacity : Nat) (h : cryptoMinimum + 1 ≤ capacity) : MeetsCrypto α .span capacity := by
  intro b s hc caught req
  exact b.not_overflows_of_caught_up s (cryptoMinimum + 1) caught (by omega) (by
    change s.stop ≤ b.frontier + 1 + cryptoMinimum at req
    omega)

/-- A frame of one byte at offset `capacity`, against an empty buffer of
`capacity` slots at offset 0: it overflows. -/
private theorem overflows_one (capacity : Nat) (x : α) :
    (empty capacity 0 : ReceiveBuffer α).Overflows ⟨capacity, [x]⟩ := by
  unfold Overflows OffsetData.stop; rw [rightEdge_empty]; simp

theorem frontier_empty (capacity base : Nat) : (empty capacity base : ReceiveBuffer α).frontier = base := by
  unfold frontier readableLength readable empty; rw [leadingRun_replicate_none]; rfl

/-- And only then: with fewer slots a one-byte frame within 4096 bytes of the
first missing byte overflows. -/
theorem le_of_meetsCrypto_span [Inhabited α] (capacity : Nat) (h : MeetsCrypto α .span capacity) :
    cryptoMinimum + 1 ≤ capacity := by
  apply Classical.byContradiction; intro hlt
  refine h (empty capacity 0) ⟨capacity, [(default : α)]⟩ (capacity_empty _ _) (frontier_empty _ _) ?_
    (overflows_one capacity default)
  show capacity + 1 ≤ (empty capacity 0 : ReceiveBuffer α).frontier + 1 + cryptoMinimum
  rw [frontier_empty]; omega

/-- No number of slots meets the count reading: a lone byte just past the
right edge contributes at most one out-of-order byte, and it overflows. A
buffer for the count reading needs storage independent of offset distance. -/
theorem not_meetsCrypto_count [Inhabited α] (capacity : Nat) : ¬ MeetsCrypto α .count capacity := by
  intro h
  refine h (empty capacity 0) ⟨capacity, [(default : α)]⟩ (capacity_empty _ _) (frontier_empty _ _) ?_
    (overflows_one capacity default)
  show outOfOrderWith (empty capacity 0) ⟨capacity, [(default : α)]⟩ ≤ cryptoMinimum
  have hmax : max (empty capacity 0 : ReceiveBuffer α).rightEdge (OffsetData.stop ⟨capacity, [(default : α)]⟩) =
      capacity + 1 := by
    rw [rightEdge_empty]; unfold OffsetData.stop; simp
  unfold outOfOrderWith
  rw [hmax, List.range_succ, List.filter_append, List.length_append]
  have hnil : (List.range capacity).filter (fun p =>
      decide ((empty capacity 0 : ReceiveBuffer α).frontierWith ⟨capacity, [default]⟩ ≤ p) &&
        (((empty capacity 0 : ReceiveBuffer α).get p).isSome ||
          ((⟨capacity, [(default : α)]⟩ : OffsetData α).get p).isSome)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    rw [List.mem_range] at hp
    simp only [get_empty, Option.isSome_none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
      not_and]
    intro _ hs
    have := (OffsetData.get_isSome.mp hs).1
    simp only at this
    omega
  rw [hnil]
  simp only [List.length_nil, Nat.zero_add]
  have hone : ([capacity].filter fun p =>
      decide ((empty capacity 0 : ReceiveBuffer α).frontierWith ⟨capacity, [default]⟩ ≤ p) &&
        (((empty capacity 0 : ReceiveBuffer α).get p).isSome ||
          ((⟨capacity, [(default : α)]⟩ : OffsetData α).get p).isSome)).length ≤ 1 :=
    List.length_filter_le _ _
  unfold cryptoMinimum; omega

#print axioms leadingRun_length_of_isSome
#print axioms outOfOrderWith_of_covered
#print axioms meetsCrypto_span
#print axioms le_of_meetsCrypto_span
#print axioms not_meetsCrypto_count

end ReceiveBuffer

end ByteStream
