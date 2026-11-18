import QuicStreamsOwned
import QuicStreamsCapacity

/-!
Bounded live ownership for a QUIC sender. Logical byte histories stay in the
reference machine. Each live owner carries a bitmap bounded by its range;
fragmented acknowledgements cannot grow a list of intervals without limit.
Recovery supplies acknowledged stream ranges after validating packet ACKs.
-/

namespace QuicStreamSpec.Storage

open ByteStream.Ownership
abbrev Range := ByteStream.Service.Range

structure Entry where
  offset : UInt64
  span : Range
  acknowledged : List Bool
deriving DecidableEq, Repr

structure State where
  next : UInt64 := 0
  entries : List Entry := []
  sealed : Bool := false
  exhausted : Bool := false
deriving DecidableEq, Repr

def footprints (s : State) : List Footprint := s.entries.map (·.span.footprint)

/-- Whether a write now takes every range that fits (`Room::room`, "whether a
step now takes an item when its inputs hold one"). RFC 9000 section 19.8:
the offset plus the data length cannot exceed 2^62 - 1, so room also reserves
a maximum segment of offset space. Exact-size admission (`write`) still takes
a smaller range when this is false. -/
def room (c : Limits) (s : State) : Prop :=
  s.sealed = false ∧ s.exhausted = false ∧ ByteStream.Ownership.room c (footprints s) ∧
    s.next.toNat + c.segment < bound

instance (c : Limits) (s : State) : Decidable (room c s) := by
  unfold room ByteStream.Ownership.room
  infer_instance

/-- Admission is core `offer` over the live owners, as `StreamStep.write`'s
`WriteRoom`. A write that would reach the RFC offset ceiling 2^62 is refused
like one without room: ownership stays with the caller and the store is
unchanged. `exhausted` is set only by `abandon`. -/
def write (c : Limits) (s : State) (span : Range) : Option State :=
  if s.sealed = true ∨ s.exhausted = true then none
  else
    match offer c (footprints s) span.footprint with
    | none => none
    | some _ =>
      let next := s.next.toNat + span.bytes.length
      if next < bound then some {
        s with
        next := UInt64.ofNat next
        entries := s.entries ++ [⟨s.next, span, List.replicate span.bytes.length false⟩] }
      else none

/-- Finish is a fixed flag and never needs another data descriptor. -/
def finish (s : State) : State := { s with sealed := true }

/-- Reset or connection failure releases only owners still retained here. -/
def abandon (s : State) : State := { s with entries := [], exhausted := true }

/-- The half-open acknowledged interval is clipped to actual sent data by
the recovery caller. A bitmap supports arbitrary packet fragmentation. -/
def mark (offset lower upper : Nat) : List Bool → List Bool
  | [] => []
  | b :: rest =>
    (b || decide (lower ≤ offset ∧ offset < upper)) :: mark (offset + 1) lower upper rest

def acknowledgeEntry (lower upper : Nat) (entry : Entry) : Option Entry :=
  let bits := mark entry.offset.toNat lower upper entry.acknowledged
  if bits.all id then none else some { entry with acknowledged := bits }

def acknowledge (s : State) (offset length : UInt64) : State :=
  let lower := offset.toNat
  let upper := lower + length.toNat
  { s with entries := s.entries.filterMap (acknowledgeEntry lower upper) }

def Entry.Valid (next : Nat) (e : Entry) : Prop :=
  e.acknowledged.length = e.span.bytes.length ∧
    e.offset.toNat + e.span.bytes.length ≤ next

def Valid (c : Limits) (s : State) : Prop :=
  Fits c (footprints s) ∧ s.next.toNat < bound ∧
    (∀ e ∈ s.entries, e.Valid s.next.toNat) ∧
    (s.exhausted = true → s.entries = [])

theorem initial_valid (c : Limits) : Valid c {} := by
  refine ⟨empty_fits c, ?_, ?_, ?_⟩
  · decide
  · simp
  · simp

/-- The whole transition: room and a fitting range give a taken write. -/
theorem room_accepts {c : Limits} {s : State} {span : Range}
    (available : room c s) (fits : span.footprint.Fits c) :
    ∃ next, write c s span = some next := by
  obtain ⟨unsealed, healthy, free, offsets⟩ := available
  have range : s.next.toNat + span.bytes.length < bound := by
    have := fits.2.1
    simp only [ByteStream.Transfer.Range.footprint] at this
    omega
  have offered := ByteStream.Ownership.room_accepts free fits
  simp only [write, unsealed, healthy, Bool.false_eq_true, or_self, ite_false, offered, range,
    ite_true]
  exact ⟨_, rfl⟩

/-- RFC 9000 section 19.8: a range that would reach the offset ceiling is
refused, and the store is unchanged (`write` returns nothing). -/
theorem ceiling_refuses {c : Limits} {s : State} {span : Range}
    (full : bound ≤ s.next.toNat + span.bytes.length) : write c s span = none := by
  unfold write
  split
  · rfl
  · split
    · rfl
    · simp only [show ¬ (s.next.toNat + span.bytes.length < bound) from by omega, ite_false]

theorem mark_length (offset lower upper : Nat) (bits : List Bool) :
    (mark offset lower upper bits).length = bits.length := by
  induction bits generalizing offset with
  | nil => rfl
  | cons b rest ih => simp [mark, ih]

theorem footprint_acknowledgeEntry {lower upper : Nat} {e next : Entry}
    (kept : acknowledgeEntry lower upper e = some next) :
    next.span = e.span ∧ next.offset = e.offset ∧
      next.acknowledged.length = e.acknowledged.length := by
  unfold acknowledgeEntry at kept
  dsimp only at kept
  split at kept
  · contradiction
  · cases kept
    exact ⟨rfl, rfl, mark_length _ _ _ _⟩

theorem acknowledge_sublist (lower upper : Nat) (entries : List Entry) :
    ((entries.filterMap (acknowledgeEntry lower upper)).map (·.span.footprint)).Sublist
      (entries.map (·.span.footprint)) := by
  induction entries with
  | nil => exact .slnil
  | cons entry rest ih =>
    cases kept : acknowledgeEntry lower upper entry with
    | none => simpa [List.filterMap_cons, kept] using ih.cons entry.span.footprint
    | some next =>
      have same := (footprint_acknowledgeEntry kept).1
      simpa [List.filterMap_cons, kept, same] using ih.cons_cons entry.span.footprint

theorem acknowledge_valid {c : Limits} {s : State} (valid : Valid c s)
    (offset length : UInt64) : Valid c (acknowledge s offset length) := by
  refine ⟨fits_sublist (acknowledge_sublist _ _ _) valid.1, valid.2.1, ?_, ?_⟩
  · intro e member
    obtain ⟨old, member, kept⟩ := List.mem_filterMap.mp member
    obtain ⟨span, start, bits⟩ := footprint_acknowledgeEntry kept
    obtain ⟨size, endBound⟩ := valid.2.2.1 old member
    exact ⟨bits.trans (size.trans (congrArg (fun r : Range => r.bytes.length) span.symm)),
      by simpa [acknowledge, span, start] using endBound⟩
  · intro exhausted
    have empty := valid.2.2.2 exhausted
    simp [acknowledge, empty]

theorem finish_valid {c : Limits} {s : State} (valid : Valid c s) : Valid c (finish s) :=
  valid

theorem abandon_valid {c : Limits} {s : State} (valid : Valid c s) : Valid c (abandon s) := by
  exact ⟨empty_fits c, valid.2.1, by simp [abandon], by simp [abandon]⟩

theorem write_valid {c : Limits} {s next : State} {span : Range}
    (valid : Valid c s) (taken : write c s span = some next) : Valid c next := by
  unfold write at taken
  split at taken
  · contradiction
  · rename_i live
    cases offered : offer c (footprints s) span.footprint with
    | none => simp [offered] at taken
    | some list =>
      simp only [offered] at taken
      split at taken
      · rename_i range
        cases taken
        have exactNext :
            (UInt64.ofNat (s.next.toNat + span.bytes.length)).toNat =
              s.next.toNat + span.bytes.length := by
          apply UInt64.toNat_ofNat_of_lt'
          unfold bound at range
          change s.next.toNat + span.bytes.length < 18446744073709551616
          omega
        have newFits := offer_fits valid.1 offered
        have listEq : list = footprints s ++ [span.footprint] := by
          unfold offer at offered
          split at offered <;> simp_all
        subst list
        refine ⟨?_, by simpa only [exactNext] using range, ?_, ?_⟩
        · simpa [footprints] using newFits
        · intro e member
          simp only [List.mem_append, List.mem_singleton] at member
          rw [exactNext]
          rcases member with old | rfl
          · have previous := valid.2.2.1 e old
            rcases previous with ⟨bits, offsetBound⟩
            exact ⟨bits, by omega⟩
          · simp [Entry.Valid]
        · simp only
          intro exhausted
          exact False.elim (live (Or.inr exhausted))
      · contradiction

/-- Retained payload/backing and bitmap bits are bounded separately.
Bitmap storage is bounded by the configured visible-byte budget, never by
the number of ACK frames or the cumulative stream length. -/
theorem memory {c : Limits} {s : State} (valid : Valid c s) :
    s.entries.length ≤ c.slots ∧
    visible (footprints s) ≤ c.bytes ∧
    pinned (footprints s) ≤ c.slots * c.backing ∧
    (s.entries.map (fun e => e.acknowledged.length)).sum ≤ c.bytes := by
  refine ⟨by simpa [footprints] using valid.1.1, valid.1.2.1, ?_, ?_⟩
  · exact (ByteStream.Ownership.memory valid.1).2.2
  · have same : s.entries.map (fun e => e.acknowledged.length) =
        s.entries.map (fun e => e.span.bytes.length) := by
      apply List.map_congr_left
      intro e member
      exact (valid.2.2.1 e member).1
    rw [same]
    simpa [visible, footprints, ByteStream.Transfer.Range.footprint, List.map_map, Function.comp_def] using valid.1.2.1

theorem mark_get {bits : List Bool} {i : Nat} {old : Bool}
    (present : bits[i]? = some old) (offset lower upper : Nat) :
    (mark offset lower upper bits)[i]? =
      some (old || decide (lower ≤ offset + i ∧ offset + i < upper)) := by
  induction bits generalizing i offset with
  | nil => simp at present
  | cons b rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at present
      subst old
      simp [mark]
    | succ i =>
      simp only [List.getElem?_cons_succ] at present
      simpa only [mark, List.getElem?_cons_succ, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using ih present (offset + 1)

theorem mark_idempotent (bits : List Bool) (offset lower upper : Nat) :
    mark offset lower upper (mark offset lower upper bits) = mark offset lower upper bits := by
  induction bits generalizing offset with
  | nil => rfl
  | cons b rest ih => simp [mark, ih]

/-- Every byte of a retired owner was already acknowledged or is covered
by this recovery report. No interval outside the range can free it. -/
theorem retired_acknowledged {e : Entry} {lower upper i : Nat} {old : Bool}
    (present : e.acknowledged[i]? = some old)
    (retired : acknowledgeEntry lower upper e = none) :
    old = true ∨ lower ≤ e.offset.toNat + i ∧ e.offset.toNat + i < upper := by
  unfold acknowledgeEntry at retired
  dsimp only at retired
  split at retired
  · rename_i all
    have marked := mark_get present e.offset.toNat lower upper
    have member := List.mem_of_getElem? marked
    have markedTrue := List.all_eq_true.mp all _ member
    simpa using markedTrue
  · contradiction

/-- A wholly acknowledged owner is actually removed, so acknowledgements
restore admission room rather than merely setting historical flags. -/
theorem acknowledged_retires (e : Entry) (lower upper : Nat)
    (covered : ∀ i old, e.acknowledged[i]? = some old →
      old = true ∨ lower ≤ e.offset.toNat + i ∧ e.offset.toNat + i < upper) :
    acknowledgeEntry lower upper e = none := by
  unfold acknowledgeEntry
  dsimp only
  have all : (mark e.offset.toNat lower upper e.acknowledged).all id = true := by
    apply List.all_eq_true.mpr
    intro b member
    obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp member
    have inRange : i < e.acknowledged.length := by
      obtain ⟨validIndex, _⟩ := List.getElem?_eq_some_iff.mp found
      simpa only [mark_length] using validIndex
    have present := List.getElem?_eq_getElem inRange
    have marked := mark_get present e.offset.toNat lower upper
    rw [found] at marked
    have equals := Option.some.inj marked
    have yes := covered i _ present
    change b = true
    rw [equals]
    simpa only [Bool.or_eq_true, decide_eq_true_eq] using yes
  simp [all]

/-- A successful write is the protocol's write, at its exact next offset. Its
room is the store's own admission, read on the reference through the owners
the store holds (`owners`, `Represents.owners`). -/
theorem write_refines {c : Limits} {s next : State} {span : Range} {reference : Stream}
    (taken : write c s span = some next)
    (offset : s.next.toNat = reference.sendBytes.length)
    (live : reference.send = .ready ∨ reference.send = .send)
    (unsealed : reference.sendFinal = none)
    (limits : reference.sendLimits = c) (owners : footprints s = sendFootprints reference) :
    let updated := { reference with
      sendBytes := reference.sendBytes ++ span.bytes, writes := reference.writes ++ [span.footprint],
      writeBlockedNotified := false }
    StreamStep reference (.write reference.id span) [] updated ∧
      next.next.toNat = updated.sendBytes.length ∧
      next.entries = s.entries ++ [⟨s.next, span, List.replicate span.bytes.length false⟩] := by
  dsimp only
  unfold write at taken
  split at taken
  · contradiction
  · cases offered : offer c (footprints s) span.footprint with
    | none => simp [offered] at taken
    | some list =>
      simp only [offered] at taken
      split at taken
      · rename_i range
        cases taken
        have room : WriteRoom reference span.footprint := by
          unfold offer at offered
          split at offered
          · rename_i admitted
            rw [owners, ← limits] at admitted
            exact admitted
          · contradiction
        refine ⟨.write live unsealed (by simpa only [offset] using range) room, ?_, rfl⟩
        have exactNext :
            (UInt64.ofNat (s.next.toNat + span.bytes.length)).toNat =
              s.next.toNat + span.bytes.length := by
          apply UInt64.toNat_ofNat_of_lt'
          unfold bound at range
          change s.next.toNat + span.bytes.length < 18446744073709551616
          omega
        change (UInt64.ofNat (s.next.toNat + span.bytes.length)).toNat =
          (reference.sendBytes ++ span.bytes).length
        rw [exactNext, List.length_append, offset]
      · contradiction

inductive Reachable (c : Limits) : State → Prop where
  | initial : Reachable c {}
  | write {s next : State} {span : Range} :
      Reachable c s → write c s span = some next → Reachable c next
  | acknowledge {s : State} (offset length : UInt64) :
      Reachable c s → Reachable c (acknowledge s offset length)
  | finish {s : State} : Reachable c s → Reachable c (finish s)
  | abandon {s : State} : Reachable c s → Reachable c (abandon s)

theorem Reachable.valid {c : Limits} {s : State} (reach : Reachable c s) : Valid c s := by
  induction reach with
  | initial => exact initial_valid c
  | write _ taken ih => exact write_valid ih taken
  | acknowledge offset length _ ih => exact acknowledge_valid ih offset length
  | finish _ ih => exact finish_valid ih
  | abandon _ ih => exact abandon_valid ih

theorem Reachable.memory {c : Limits} {s : State} (reach : Reachable c s) :
    s.entries.length ≤ c.slots ∧
    visible (footprints s) ≤ c.bytes ∧
    pinned (footprints s) ≤ c.slots * c.backing ∧
    (s.entries.map (fun e => e.acknowledged.length)).sum ≤ c.bytes :=
  Storage.memory reach.valid

/-- Once recovery reports the full accepted prefix acknowledged, every
live range is retired. This is a storage theorem; recovery must justify
that report from actual packet acknowledgements. -/
theorem acknowledge_all {c : Limits} {s : State} (valid : Valid c s) :
    (acknowledge s 0 s.next).entries = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro entry member
  apply acknowledged_retires
  intro i old present
  obtain ⟨inRange, _⟩ := List.getElem?_eq_some_iff.mp present
  obtain ⟨size, limit⟩ := valid.2.2.1 entry member
  right
  change 0 ≤ entry.offset.toNat + i ∧ entry.offset.toNat + i < 0 + s.next.toNat
  rw [size] at inRange
  omega

/-- Full acknowledgement frees every owner. It does not move the offset
ceiling (RFC 9000 section 19.8: offsets stay below 2^62), so room also needs
a segment of offset space left (`ceiling`; `ceiling_refuses` shows the room
is gone without it). -/
theorem acknowledged_restores_room {c : Limits} {s : State}
    (configured : c.Valid) (valid : Valid c s)
    (unsealed : s.sealed = false) (healthy : s.exhausted = false)
    (ceiling : s.next.toNat + c.segment < bound) :
    room c (acknowledge s 0 s.next) := by
  refine ⟨unsealed, healthy, ?_, ceiling⟩
  have empty := acknowledge_all valid
  simpa only [footprints, empty, List.map_nil] using empty_room configured

/-- Acknowledgement does not change cumulative accepted offsets. Removing
owners cannot permit an offset to be assigned a second time. -/
theorem acknowledgement_keeps_offset (s : State) (offset length : UInt64) :
    (acknowledge s offset length).next = s.next := rfl

/-- Select new bytes at the sender's next offset. The returned range is a
view with the original backing charge. Packet, stream and connection room
can each cut a write; none of these limits is an application write grant.
Retransmissions use their already charged offsets and a separate selector. -/
def newPiece (entry : Entry) (cursor budget streamLimit connectionRoom : UInt64) : Option Range :=
  let start := entry.offset.toNat
  let position := cursor.toNat
  if start ≤ position ∧ position < start + entry.span.bytes.length then
    let count := min budget.toNat (min (start + entry.span.bytes.length - position)
      (min (streamLimit.toNat - position) connectionRoom.toNat))
    if count = 0 then none
    else some ⟨(entry.span.bytes.drop (position - start)).take count, entry.span.backing⟩
  else none

theorem newPiece_bounds {entry : Entry} {cursor budget streamLimit connectionRoom : UInt64}
    {piece : Range} (selected : newPiece entry cursor budget streamLimit connectionRoom = some piece) :
    0 < piece.bytes.length ∧ piece.bytes.length ≤ budget.toNat ∧
      cursor.toNat + piece.bytes.length ≤ streamLimit.toNat ∧
      piece.bytes.length ≤ connectionRoom.toNat ∧
      piece.backing = entry.span.backing ∧
      entry.offset.toNat ≤ cursor.toNat ∧
      cursor.toNat + piece.bytes.length ≤ entry.offset.toNat + entry.span.bytes.length := by
  unfold newPiece at selected
  dsimp only at selected
  split at selected
  · rename_i inside
    split at selected
    · contradiction
    · rename_i positive
      cases selected
      let count := min budget.toNat (min
        (entry.offset.toNat + entry.span.bytes.length - cursor.toNat)
        (min (streamLimit.toNat - cursor.toNat) connectionRoom.toNat))
      have packet : count ≤ budget.toNat := Nat.min_le_left _ _
      have rest : count ≤ entry.offset.toNat + entry.span.bytes.length - cursor.toNat :=
        (Nat.min_le_right _ _).trans (Nat.min_le_left _ _)
      have credit : count ≤ streamLimit.toNat - cursor.toNat :=
        (Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans (Nat.min_le_left _ _))
      have connection : count ≤ connectionRoom.toNat :=
        (Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans (Nat.min_le_right _ _))
      have nonzero : count ≠ 0 := positive
      have fits : count ≤ entry.span.bytes.length - (cursor.toNat - entry.offset.toNat) := by
        omega
      have length : ((entry.span.bytes.drop (cursor.toNat - entry.offset.toNat)).take count).length =
          count := by simp only [List.length_take, List.length_drop, Nat.min_eq_left fits]
      change 0 < ((entry.span.bytes.drop (cursor.toNat - entry.offset.toNat)).take count).length ∧ _
      rw [length]
      exact ⟨by omega, packet, by omega, connection, rfl, inside.1, by omega⟩
  · contradiction

/-- Any positive remaining credit can advance a write, even when it is
smaller than the maximum application range. -/
theorem newPiece_progress (entry : Entry) (cursor budget streamLimit connectionRoom : UInt64)
    (inside : entry.offset.toNat ≤ cursor.toNat ∧
      cursor.toNat < entry.offset.toNat + entry.span.bytes.length)
    (packet : 0 < budget.toNat) (stream : cursor.toNat < streamLimit.toNat)
    (connection : 0 < connectionRoom.toNat) :
    ∃ piece, newPiece entry cursor budget streamLimit connectionRoom = some piece := by
  unfold newPiece
  dsimp only
  rw [ite_eq_left inside]
  have positive : min budget.toNat
      (min (entry.offset.toNat + entry.span.bytes.length - cursor.toNat)
        (min (streamLimit.toNat - cursor.toNat) connectionRoom.toNat)) ≠ 0 := by omega
  rw [ite_eq_right positive]
  exact ⟨_, rfl⟩

/-- Selection preserves the reference stream's exact bytes and offset. -/
theorem newPiece_content {entry : Entry} {reference : Stream}
    (content : Content reference entry.offset.toNat entry.span.bytes)
    {cursor budget streamLimit connectionRoom : UInt64} {piece : Range}
    (selected : newPiece entry cursor budget streamLimit connectionRoom = some piece) :
    Content reference cursor.toNat piece.bytes := by
  have bounds := newPiece_bounds selected
  constructor
  · exact bounds.2.2.2.2.2.2.trans content.1
  · intro i byte present
    unfold newPiece at selected
    dsimp only at selected
    split at selected
    · rename_i inside
      split at selected
      · contradiction
      · cases selected
        have index := (List.getElem?_eq_some_iff.mp present).choose
        have small : i < min budget.toNat
            (min (entry.offset.toNat + entry.span.bytes.length - cursor.toNat)
              (min (streamLimit.toNat - cursor.toNat) connectionRoom.toNat)) := by
          simp only [List.length_take, List.length_drop] at index
          omega
        rw [List.getElem?_take_of_lt small, List.getElem?_drop] at present
        have source := content.2 _ byte present
        have same : entry.offset.toNat + (cursor.toNat - entry.offset.toNat + i) = cursor.toNat + i := by
          omega
        simpa only [same] using source
    · contradiction

/-- A selected range's next offset is representable without modular wrap. -/
theorem newPiece_next_exact {entry : Entry} {next : Nat} (valid : entry.Valid next)
    (limit : next < bound) {cursor budget streamLimit connectionRoom : UInt64} {piece : Range}
    (selected : newPiece entry cursor budget streamLimit connectionRoom = some piece) :
    (UInt64.ofNat (cursor.toNat + piece.bytes.length)).toNat = cursor.toNat + piece.bytes.length := by
  apply UInt64.toNat_ofNat_of_lt'
  have range := (newPiece_bounds selected).2.2.2.2.2.2
  have top := valid.2
  unfold bound at limit
  change cursor.toNat + piece.bytes.length < 18446744073709551616
  omega

/-- Set bits correspond to actual acknowledged offsets in the protocol
reference. Recovery provides the real sent-range premise below. -/
def Entry.AckSound (entry : Entry) (reference : Stream) : Prop :=
  ∀ i, entry.acknowledged[i]? = some true →
    reference.acknowledged (entry.offset.toNat + i)

/-- Retiring an owner after a valid recovery report loses no byte still
owed by the actual protocol acknowledgement transition. -/
theorem retired_reference {entry : Entry} {reference : Stream} {offset : Nat}
    {bytes : List UInt8} {fin : Bool} (valid : entry.acknowledged.length = entry.span.bytes.length)
    (sound : entry.AckSound reference)
    (sent : ∀ i, offset ≤ i → i < offset + bytes.length → reference.sent i)
    (retired : acknowledgeEntry offset (offset + bytes.length) entry = none) :
    ∀ i, i < entry.span.bytes.length →
      (acknowledgeStream reference offset bytes fin).acknowledged (entry.offset.toNat + i) := by
  intro i inside
  have index : i < entry.acknowledged.length := by omega
  have present := List.getElem?_eq_getElem index
  have covered := retired_acknowledged present retired
  simp only [acknowledgeStream, ite_eq_left sent]
  rcases covered with old | current
  · left
    apply sound
    simpa only [old] using present
  · exact Or.inr current

/-- A surviving owner's updated bitmap still means the actual reference
acknowledgements, including ACKs received after a loss report. -/
theorem acknowledgeEntry_sound {entry next : Entry} {reference : Stream} {offset : Nat}
    {bytes : List UInt8} {fin : Bool} (sound : entry.AckSound reference)
    (sent : ∀ i, offset ≤ i → i < offset + bytes.length → reference.sent i)
    (kept : acknowledgeEntry offset (offset + bytes.length) entry = some next) :
    next.AckSound (acknowledgeStream reference offset bytes fin) := by
  unfold acknowledgeEntry at kept
  dsimp only at kept
  split at kept
  · contradiction
  · cases kept
    intro i marked
    obtain ⟨index, _⟩ := List.getElem?_eq_some_iff.mp marked
    have inside : i < entry.acknowledged.length := by simpa only [mark_length] using index
    have present := List.getElem?_eq_getElem inside
    have value := mark_get present entry.offset.toNat offset (offset + bytes.length)
    rw [marked] at value
    have yes : entry.acknowledged[i] = true ∨
        offset ≤ entry.offset.toNat + i ∧ entry.offset.toNat + i < offset + bytes.length := by
      simpa only [Option.some.injEq, eq_comm (a := true), Bool.or_eq_true,
        decide_eq_true_eq] using value
    simp only [acknowledgeStream, ite_eq_left sent]
    rcases yes with old | current
    · left
      apply sound
      simpa only [old] using present
    · exact Or.inr current

/-- A one-byte connection allowance makes real progress on an arbitrarily
larger retained range. Admission does not have to manufacture a smaller
write grant first. -/
theorem one_byte_credit (entry : Entry) (cursor budget streamLimit : UInt64)
    (inside : entry.offset.toNat ≤ cursor.toNat ∧
      cursor.toNat < entry.offset.toNat + entry.span.bytes.length)
    (packet : 0 < budget.toNat) (stream : cursor.toNat < streamLimit.toNat) :
    ∃ piece, newPiece entry cursor budget streamLimit 1 = some piece ∧ piece.bytes.length = 1 := by
  obtain ⟨piece, selected⟩ := newPiece_progress entry cursor budget streamLimit 1
    inside packet stream (by decide)
  have bounded := newPiece_bounds selected
  refine ⟨piece, selected, ?_⟩
  have low := bounded.1
  have high : piece.bytes.length ≤ 1 := bounded.2.2.2.1
  omega

#print axioms retired_reference
#print axioms acknowledgeEntry_sound
#print axioms one_byte_credit

#print axioms newPiece_bounds
#print axioms newPiece_progress
#print axioms newPiece_content
#print axioms newPiece_next_exact

#print axioms acknowledge_all
#print axioms acknowledged_restores_room

#print axioms retired_acknowledged
#print axioms acknowledged_retires
#print axioms write_refines
#print axioms Reachable.memory

#print axioms room_accepts
#print axioms write_valid
#print axioms acknowledge_valid
#print axioms memory
#print axioms ceiling_refuses

/-! ## Room near the offset ceiling (review S11)

Limits with a 4-byte segment; every earlier owner acknowledged, so the store
holds no entries and the ownership room is free. -/

def ceilingLimits : Limits := ⟨4, 16, 4, 8⟩

def ceilingStore (next : Nat) : State := { next := UInt64.ofNat next }

def span (n : Nat) : Range := ⟨List.replicate n 0, 0⟩

theorem span_fits (n : Nat) (pos : 0 < n) (le : n ≤ 4) : (span n).footprint.Fits ceilingLimits := by
  simp [ByteStream.Transfer.Range.footprint, Footprint.Fits, span, ceilingLimits]
  omega

/-- One byte of offset space left: no room, a 1-byte write is taken and
reaches 2^62 - 1, a 2-byte write is refused. -/
theorem one_left :
    ¬ room ceilingLimits (ceilingStore (2 ^ 62 - 2)) ∧
      (write ceilingLimits (ceilingStore (2 ^ 62 - 2)) (span 1)).map (·.next.toNat) = some (2 ^ 62 - 1) ∧
      write ceilingLimits (ceilingStore (2 ^ 62 - 2)) (span 2) = none := by
  refine ⟨fun ⟨_, _, _, offsets⟩ => ?_, ?_, ?_⟩
  · simp [ceilingStore, ceilingLimits, bound] at offsets
  · simp [write, ceilingStore, footprints, offer, ByteStream.Transfer.Range.footprint, span,
      Footprint.Fits, ceilingLimits, visible, bound]
  · simp [write, ceilingStore, footprints, offer, ByteStream.Transfer.Range.footprint, span,
      Footprint.Fits, ceilingLimits, visible, bound]

/-- No offset space left: no room, and a 1-byte write is refused, leaving the
store as it was. -/
theorem none_left :
    ¬ room ceilingLimits (ceilingStore (2 ^ 62 - 1)) ∧
      write ceilingLimits (ceilingStore (2 ^ 62 - 1)) (span 1) = none := by
  refine ⟨fun ⟨_, _, _, offsets⟩ => ?_, ?_⟩
  · simp [ceilingStore, ceilingLimits, bound] at offsets
  · simp [write, ceilingStore, footprints, offer, ByteStream.Transfer.Range.footprint, span,
      Footprint.Fits, ceilingLimits, visible, bound]

/-- A full segment of offset space left: room holds and a 4-byte write is
taken (`room_accepts`). -/
theorem segment_left :
    room ceilingLimits (ceilingStore (2 ^ 62 - 5)) ∧
      ∃ next, write ceilingLimits (ceilingStore (2 ^ 62 - 5)) (span 4) = some next := by
  have r : room ceilingLimits (ceilingStore (2 ^ 62 - 5)) := by
    simp [room, ceilingStore, ceilingLimits, footprints, ByteStream.Ownership.room, visible, bound]
  exact ⟨r, room_accepts r (span_fits 4 (by decide) (by decide))⟩

/-- The old definition's failure: without the offset reserve, room holds at
2^62 - 1, yet the 1-byte write it promises to take is refused. -/
theorem old_room_fails :
    (let s := ceilingStore (2 ^ 62 - 1)
     s.sealed = false ∧ s.exhausted = false ∧ ByteStream.Ownership.room ceilingLimits (footprints s)) ∧
      (span 1).footprint.Fits ceilingLimits ∧
      write ceilingLimits (ceilingStore (2 ^ 62 - 1)) (span 1) = none := by
  refine ⟨?_, span_fits 1 (by decide) (by decide), none_left.2⟩
  simp [ceilingStore, ceilingLimits, footprints, ByteStream.Ownership.room, visible]

#print axioms one_left
#print axioms none_left
#print axioms segment_left
#print axioms old_room_fails

end QuicStreamSpec.Storage

