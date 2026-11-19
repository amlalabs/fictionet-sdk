module
public import QuicStreamSend
import QuicStreamRepair
import QuicPacketRepair
import Table
import all Aeneas.Std.Scalar.SaturatingOps
@[expose] public section

open Aeneas Aeneas.Std Result
open alloc.vec (Vec)
open fictionet_engine_quic_shape.stream.send
open fictionet_engine_quic_shape.stream.control (SendLimits)
open QuicStreamSend

namespace QuicStreamSendWitness

def sourceBytes : Slice U8 := Slice.from [17#u8, 34#u8, 51#u8, 68#u8] (by scalar_tac)
def buffer : core.convert.AsRef Unit (Slice U8) := ⟨fun _ => ok sourceBytes⟩
def payload : Piece Unit := ⟨(), 0#usize, 4#usize⟩
def settings : SendLimits := ⟨1#usize, 8#usize, 4#usize, 4#usize⟩
def zeros : Vec U64 := Vec.from [0#u64] (by simp; scalar_tac)
def vacant : Slot Unit := ⟨none, zeros⟩

def fresh : SendBuffer Unit where
  slots := Vec.from [vacant] (by simp; scalar_tac)
  order := Vec.from [0#usize] (by simp; scalar_tac)
  live := 0#usize
  charged := 0#usize
  next := 0#u64
  limits := settings
  sealed := false
  abandoned := false

private theorem push_first {A : Type} (x : A) (n : Usize) :
    Vec.push (Vec.with_capacity A n) x = ok (Vec.from [x] (by simp; scalar_tac)) := by
  obtain ⟨out, ran, value⟩ := TableProofs.ok_of_spec
    (Vec.push_spec (Vec.with_capacity A n) x (by change 0 < Usize.max; scalar_tac))
  rw [ran]
  congr 1
  apply Vec.ext
  exact value

private theorem advance : (0#usize : Usize) + 1#usize = ok 1#usize := by
  obtain ⟨out, ran, value⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  rw [ran, UScalar.eq_of_val_eq (by simpa using value : out.val = (1#usize : Usize).val)]

private theorem bitmap : Slot.new Unit 1#usize = ok vacant := by
  unfold Slot.new
  dsimp only
  rw [Slot.new_loop.eq_1]
  have first : (0#usize : Usize) < 1#usize := by scalar_tac
  simp only [first, ↓reduceIte, push_first, advance, bind_ok]
  rw [Slot.new_loop.eq_1]
  simp [vacant, zeros]

private theorem one_word : words_for 4#usize = ok 1#usize := by
  obtain ⟨quotient, ran, value⟩ := TableProofs.ok_of_spec
    (Usize.div_spec (x := 4#usize) (y := 64#usize) (by scalar_tac))
  have zero : quotient = 0#usize := UScalar.eq_of_val_eq (by simpa using value)
  have low : ((4#usize : Usize) &&& 63#usize) = 4#usize := by
    apply UScalar.eq_of_val_eq
    simp [UScalar.val_and]
  have nonzero : ((4#usize : Usize) != 0#usize) = true := by
    simp
  have one : UScalar.cast_fromBool .Usize true = 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_fromBool_val_eq]
    scalar_tac
  simp only [words_for, ran, zero, lift, bind_ok, low, nonzero, one, advance]

theorem constructed : SendBuffer.new buffer settings = ok (some fresh) := by
  have valid : SendLimits.valid settings = ok true := by
    rw [SendLimits.valid]
    simp only [settings, Result.ok.injEq, Bool.and_eq_true]
    exact ⟨⟨by scalar_tac, by scalar_tac⟩, by scalar_tac⟩
  unfold SendBuffer.new
  simp only [valid, bind_ok, ↓reduceIte, show settings.segment = 4#usize from rfl, one_word]
  rw [SendBuffer.new_loop.eq_1]
  have first : (0#usize : Usize) < settings.slots := by unfold settings; scalar_tac
  simp only [first, ↓reduceIte, bitmap, push_first, advance, bind_ok]
  rw [SendBuffer.new_loop.eq_1]
  simp [fresh, settings]

theorem usable : Layout fresh := by
  refine ⟨rfl, ?_, by simp [fresh], ?_, ?_⟩
  · intro i hi
    change i ∈ [0#usize] at hi
    rw [List.mem_singleton] at hi
    subst i
    change (0#usize : Usize).val < 1
    scalar_tac
  · unfold fresh settings
    scalar_tac
  · decide

theorem piece_valid : RangeValid (fun _ => sourceBytes) payload := by
  change (0#usize : Usize).val ≤ (4#usize : Usize).val ∧ (4#usize : Usize).val ≤ 4
  constructor <;> scalar_tac

theorem buffer_law : OctetsProofs.BufferView buffer (fun _ => sourceBytes) := fun _ => rfl

private theorem initially_admitted : Admits (fun _ => sourceBytes) fresh payload := by
  rw [Admits]
  simp only [fresh, settings, QuicStreamControl.sendLimits, QuicStreamAdmission.owned,
    backingBytes, ByteStream.Transfer.Range.footprint, ByteStream.Ownership.Footprint.Fits,
    List.length_map]
  repeat' apply And.intro <;> decide

/-- A full descriptor table refuses a valid second write even though the byte
budget has room. The returned value is the original owned range. -/
theorem one_slot_run :
    SendBuffer.new buffer settings = ok (some fresh) ∧
    ∃ full, SendBuffer.write buffer fresh payload = ok (.Ok (), full) ∧
      entries full = [⟨0#u64, payload, 4#usize⟩] ∧
      SendBuffer.write buffer full payload = ok (.Err payload, full) ∧
      ¬ Admits (fun _ => sourceBytes) full payload := by
  obtain ⟨⟨result, full⟩, wrote, post⟩ :=
    TableProofs.ok_of_spec (write_storage_spec buffer _ buffer_law fresh usable payload piece_valid)
  cases result with
  | Err returned => exact False.elim (post.2.2 initially_admitted)
  | Ok u =>
    cases u
    obtain ⟨_, _, _, count, added, limits, _, _, layout⟩ := post
    have reject : ¬ Admits (fun _ => sourceBytes) full payload := by
      rintro ⟨_, _, available, _⟩
      rw [count, limits] at available
      change (0#usize : Usize).val + 1 < (1#usize : Usize).val at available
      scalar_tac
    obtain ⟨⟨result, after⟩, ran, out⟩ :=
      TableProofs.ok_of_spec (write_storage_spec buffer _ buffer_law full layout payload piece_valid)
    cases result with
    | Ok _ => exact False.elim (reject out.1)
    | Err returned =>
      obtain ⟨sameOwner, unchanged, _⟩ := out
      rw [sameOwner, unchanged] at ran
      refine ⟨constructed, full, wrote, ?_, ran, reject⟩
      rw [added]
      have marked : core.num.Usize.saturating_sub payload.end payload.start = 4#usize := by
        apply UScalar.eq_of_val_eq
        rw [saturatingSize]
        change (4#usize : Usize).val - (0#usize : Usize).val = (4#usize : Usize).val
        scalar_tac
      simp [entries, fresh, marked]

def atOffset (next : U64) : SendBuffer Unit := { fresh with next }

def oneByte : Piece Unit := ⟨(), 0#usize, 1#usize⟩
def twoBytes : Piece Unit := ⟨(), 0#usize, 2#usize⟩

private theorem room_at (next : U64) (within : next.val < QuicStreamSpec.bound) :
    SendBuffer.room buffer (atOffset next) = ok (decide (next.val + 4 < QuicStreamSpec.bound)) := by
  obtain ⟨out, ran, room⟩ := TableProofs.ok_of_spec
    (room_spec buffer (atOffset next) usable.charge within)
  have free : (0#usize : Usize).val < (1#usize : Usize).val := by scalar_tac
  have bytes : (0#usize : Usize).val + (4#usize : Usize).val ≤ (8#usize : Usize).val := by scalar_tac
  have offset : out = true ↔ next.val + 4 < QuicStreamSpec.bound := by
    simpa [atOffset, fresh, settings, free, bytes] using room
  rw [ran]
  by_cases h : next.val + 4 < QuicStreamSpec.bound
  · simp [h, offset.mpr h]
  · have no : out = false := Bool.eq_false_of_not_eq_true (fun yes => h (offset.mp yes))
    simp [h, no]

private theorem write_at (next : U64) (p : Piece Unit)
    (within : next.val < QuicStreamSpec.bound)
    (range : RangeValid (fun _ => sourceBytes) p)
    (fits : (QuicStreamAdmission.owned (backingBytes (fun _ => sourceBytes)) p).footprint.Fits
      (QuicStreamControl.sendLimits settings)) :
    let size := (QuicStreamAdmission.owned (backingBytes (fun _ => sourceBytes)) p).bytes.length
    if next.val + size < QuicStreamSpec.bound then
      ∃ after, SendBuffer.write buffer (atOffset next) p = ok (.Ok (), after) ∧
        after.next.val = next.val + size
    else SendBuffer.write buffer (atOffset next) p = ok (.Err p, atOffset next) := by
  have layout : Layout (atOffset next) :=
    ⟨usable.orderSize, usable.indices, usable.distinct, usable.charge, within⟩
  obtain ⟨⟨result, after⟩, ran, post⟩ :=
    TableProofs.ok_of_spec (write_storage_spec buffer _ buffer_law _ layout p range)
  have bytes := fits.2.1
  change (QuicStreamAdmission.owned (backingBytes (fun _ => sourceBytes)) p).bytes.length ≤
    (4#usize : Usize).val at bytes
  have admits : Admits (fun _ => sourceBytes) (atOffset next) p ↔
      next.val + (QuicStreamAdmission.owned (backingBytes (fun _ => sourceBytes)) p).bytes.length <
        QuicStreamSpec.bound := by
    have free : (0#usize : Usize).val < (1#usize : Usize).val := by scalar_tac
    have budget : (0#usize : Usize).val +
        (QuicStreamAdmission.owned (backingBytes (fun _ => sourceBytes)) p).bytes.length ≤
        (8#usize : Usize).val := by scalar_tac
    simp only [Admits, atOffset, fresh, settings, free, true_and]
    change (QuicStreamAdmission.owned (backingBytes (fun _ => sourceBytes)) p).footprint.Fits
      (QuicStreamControl.sendLimits settings) ∧
      (0#usize : Usize).val +
          (QuicStreamAdmission.owned (backingBytes (fun _ => sourceBytes)) p).bytes.length ≤
        (8#usize : Usize).val ∧ _ ↔ _
    simp only [fits, budget, true_and]
    rfl
  dsimp only
  cases result with
  | Err returned =>
    have refused := fun h => post.2.2 (admits.mpr h)
    simpa only [ite_eq_right refused, post.1, post.2.1] using ran
  | Ok u =>
    cases u
    rw [ite_eq_left (admits.mp post.1)]
    exact ⟨after, ran, post.2.1⟩

/-- The translated store can still accept a small write after full-sized
Room becomes false. The two distinct ceiling refusals retain the owner. -/
theorem offset_room_run :
    let oneLeft := 4611686018427387902#u64
    let full := 4611686018427387903#u64
    let fourLeft := 4611686018427387899#u64
    SendBuffer.room buffer (atOffset oneLeft) = ok false ∧
    (∃ after, SendBuffer.write buffer (atOffset oneLeft) oneByte = ok (.Ok (), after) ∧
      after.next.val = full.val) ∧
    SendBuffer.write buffer (atOffset oneLeft) twoBytes = ok (.Err twoBytes, atOffset oneLeft) ∧
    SendBuffer.room buffer (atOffset full) = ok false ∧
    SendBuffer.write buffer (atOffset full) oneByte = ok (.Err oneByte, atOffset full) ∧
    SendBuffer.room buffer (atOffset fourLeft) = ok true ∧
    ∃ after, SendBuffer.write buffer (atOffset fourLeft) payload = ok (.Ok (), after) ∧
      after.next.val = full.val := by
  dsimp only
  have oneRange : RangeValid (fun _ => sourceBytes) oneByte := by
    change (0#usize : Usize).val ≤ (1#usize : Usize).val ∧ (1#usize : Usize).val ≤ 4
    constructor <;> scalar_tac
  have twoRange : RangeValid (fun _ => sourceBytes) twoBytes := by
    change (0#usize : Usize).val ≤ (2#usize : Usize).val ∧ (2#usize : Usize).val ≤ 4
    constructor <;> scalar_tac
  have oneFits : (QuicStreamAdmission.owned (backingBytes (fun _ => sourceBytes)) oneByte).footprint.Fits
      (QuicStreamControl.sendLimits settings) := by decide
  have twoFits : (QuicStreamAdmission.owned (backingBytes (fun _ => sourceBytes)) twoBytes).footprint.Fits
      (QuicStreamControl.sendLimits settings) := by decide
  have fourFits := initially_admitted.2.2.2.1
  have oneLen :
      (QuicStreamAdmission.owned (backingBytes (fun _ => sourceBytes)) oneByte).bytes.length = 1 := by
    decide
  have twoLen :
      (QuicStreamAdmission.owned (backingBytes (fun _ => sourceBytes)) twoBytes).bytes.length = 2 := by
    decide
  have fourLen :
      (QuicStreamAdmission.owned (backingBytes (fun _ => sourceBytes)) payload).bytes.length = 4 := by
    decide
  have takeOne := write_at 4611686018427387902#u64 oneByte (by decide) oneRange oneFits
  have refuseTwo := write_at 4611686018427387902#u64 twoBytes (by decide) twoRange twoFits
  have refuseOne := write_at 4611686018427387903#u64 oneByte (by decide) oneRange oneFits
  have takeFour := write_at 4611686018427387899#u64 payload (by decide) piece_valid fourFits
  simp only [oneLen, twoLen, fourLen] at takeOne refuseTwo refuseOne takeFour
  rw [ite_eq_left (by decide)] at takeOne takeFour
  rw [ite_eq_right (by decide)] at refuseTwo refuseOne
  exact ⟨room_at _ (by decide), takeOne, refuseTwo, room_at _ (by decide),
    refuseOne, room_at _ (by decide), takeFour⟩

#print axioms constructed
#print axioms one_slot_run
#print axioms offset_room_run

def partiallyAcknowledgedEntry : Entry Unit := ⟨0#u64, payload, 2#usize⟩

def partiallyAcknowledgedSlot : Slot Unit :=
  ⟨some partiallyAcknowledgedEntry, Vec.from [12#u64] (by simp; scalar_tac)⟩

/-- The owner is retained while its leading two bytes remain outstanding. -/
def partiallyAcknowledged : SendBuffer Unit :=
  { fresh with
    slots := Vec.from [partiallyAcknowledgedSlot] (by simp; scalar_tac)
    live := 1#usize
    charged := 4#usize
    next := 4#u64 }

private theorem first_write :
    QuicStreamRepair.entryAtIndex partiallyAcknowledged 0 = some partiallyAcknowledgedEntry := by
  rfl

private theorem repair_layout : QuicStreamRepair.SearchLayout partiallyAcknowledged := by
  refine ⟨⟨rfl, ?_, by simp [partiallyAcknowledged, fresh], ?_, ?_⟩, by decide, ?_, ?_⟩
  · intro i here
    change i ∈ [0#usize] at here
    rw [List.mem_singleton] at here
    subst i
    decide
  · decide
  · decide
  · intro i available
    have atZero : i = 0 := by
      change i < 1 at available
      omega
    subst i
    exact ⟨_, first_write⟩
  · intro i j a b ordered available
    change j < 1 at available
    omega

private theorem partial_valid : ∀ slot ∈ partiallyAcknowledged.slots.val, ∀ entry,
    slot.entry = some entry → QuicStreamRepair.ValidEntry (fun _ => sourceBytes) slot entry := by
  intro slot member entry present
  change slot ∈ [partiallyAcknowledgedSlot] at member
  rw [List.mem_singleton] at member
  subst slot
  change some partiallyAcknowledgedEntry = some entry at present
  have eq := Option.some.inj present
  subst entry
  exact ⟨piece_valid, by decide⟩

private theorem leading_bytes (bytes : Slice U8)
    (repaired : QuicStreamRepair.Repaired (fun _ => sourceBytes) partiallyAcknowledgedSlot
      partiallyAcknowledgedEntry 0 4 4 bytes) : bytes.val = [17#u8, 34#u8] := by
  change ∃ stop : Nat, 0 ≤ stop ∧ stop ≤ 4 ∧
    (∀ i, 0 ≤ i → i < stop → QuicStreamRepair.markedAt partiallyAcknowledgedSlot i = false) ∧
    (stop < 4 → QuicStreamRepair.markedAt partiallyAcknowledgedSlot stop = true) ∧
    bytes.val = (sourceBytes.val.slice 0 4).slice 0 stop at repaired
  obtain ⟨stop, _, _, clearPrefix, marked, selected⟩ := repaired
  have hit : QuicStreamRepair.markedAt partiallyAcknowledgedSlot 2 = true := by decide
  have firstClear : QuicStreamRepair.markedAt partiallyAcknowledgedSlot 0 = false := by decide
  have secondClear : QuicStreamRepair.markedAt partiallyAcknowledgedSlot 1 = false := by decide
  have exactEnd : stop = 2 := by
    by_contra different
    by_cases smaller : stop < 2
    · have bad := marked (by omega)
      have offsets : stop = 0 ∨ stop = 1 := by omega
      rcases offsets with rfl | rfl
      · rw [firstClear] at bad
        contradiction
      · rw [secondClear] at bad
        contradiction
    · have skipped := clearPrefix 2 (by decide) (by omega)
      rw [hit] at skipped
      contradiction
  subst stop
  simpa [sourceBytes] using selected

/-- A retained four-byte write whose last two bytes are ACKed can lend only
its leading two bytes. This invokes the translated public selector. -/
theorem repair_boundary_run :
    SendBuffer.repair buffer partiallyAcknowledged 0#u64 4#u64 4#usize
      ⦃ bytes => bytes.val = [17#u8, 34#u8] ⦄ := by
  step with QuicStreamRepair.repair_spec buffer (fun _ => sourceBytes) buffer_law
    partiallyAcknowledged repair_layout 0#u64 4#u64 4#usize partial_valid as ⟨bytes, post⟩
  rcases post with ⟨none, _⟩ | ⟨i, slot, entry, _, _, _, _, member, present, repaired⟩
  · exact False.elim (none 0 (by decide) ⟨_, first_write, by decide⟩)
  · change slot ∈ [partiallyAcknowledgedSlot] at member
    rw [List.mem_singleton] at member
    subst slot
    change some partiallyAcknowledgedEntry = some entry at present
    have eq := Option.some.inj present
    subst entry
    exact leading_bytes bytes repaired

#print axioms repair_boundary_run

def splitAcknowledgedSlot : Slot Unit :=
  { partiallyAcknowledgedSlot with acknowledged := Vec.from [5#u64] (by simp; scalar_tac) }

def splitAcknowledged : SendBuffer Unit :=
  { partiallyAcknowledged with slots := Vec.from [splitAcknowledgedSlot] (by simp; scalar_tac) }

private theorem splitRepairLayout : QuicStreamRepair.SearchLayout splitAcknowledged := by
  refine ⟨⟨rfl, repair_layout.slots.indices, repair_layout.slots.distinct,
    repair_layout.slots.charge, repair_layout.slots.cursor⟩, repair_layout.liveBound, ?_, ?_⟩
  · intro i available
    have atZero : i = 0 := by
      change i < 1 at available
      omega
    subst i
    exact ⟨partiallyAcknowledgedEntry, rfl⟩
  · intro i j a b ordered available
    change j < 1 at available
    omega

/-- An ACKed starting byte does not suppress a later eligible byte in the
lost range. The following ACKed byte stops this repair after one byte. -/
theorem repair_next_run :
    SendBuffer.repair_next buffer splitAcknowledged 0#u64 4#u64 4#usize ⦃ out =>
      ∃ bytes, out = some (1#u64, bytes) ∧ bytes.val = [34#u8] ⦄ := by
  have disjoint : QuicStreamRepair.Disjoint splitAcknowledged := by
    intro i j a b before live
    change j < 1 at live
    omega
  have valid : ∀ slot ∈ splitAcknowledged.slots.val, ∀ entry,
      slot.entry = some entry → QuicStreamRepair.ValidEntry (fun _ => sourceBytes) slot entry := by
    intro slot member entry present
    change slot ∈ [splitAcknowledgedSlot] at member
    rw [List.mem_singleton] at member
    subst slot
    change some partiallyAcknowledgedEntry = some entry at present
    have eq := Option.some.inj present
    subst entry
    exact ⟨piece_valid, by decide⟩
  have atSlot : QuicStreamRepair.SlotAt splitAcknowledged 0 0#usize splitAcknowledgedSlot :=
    ⟨rfl, rfl⟩
  have pending : QuicStreamRepair.PendingAt splitAcknowledged 0 0 4 1 :=
    ⟨0#usize, splitAcknowledgedSlot, partiallyAcknowledgedEntry, atSlot, rfl,
      by unfold QuicStreamRepair.Pending; decide⟩
  step with QuicStreamRepair.repair_next_spec buffer (fun _ => sourceBytes) buffer_law
    splitAcknowledged splitRepairLayout disjoint valid 0#u64 4#u64 4#usize as ⟨out, spec⟩
  cases out with
  | none =>
    rcases spec with zero | absent
    · exact False.elim (by scalar_tac)
    · exact False.elim (absent 0 (by decide) 1 pending)
  | some pair =>
    obtain ⟨pos, bytes⟩ := pair
    obtain ⟨⟨index, slot, entry, i, live, actual, stored, candidate, repaired⟩, first, nonempty⟩ := spec
    have iZero : i = 0 := by change i < 1 at live; omega
    subst i
    have idx : index = 0#usize := Option.some.inj (actual.1.symm.trans atSlot.1)
    subst index
    have row : slot = splitAcknowledgedSlot := Option.some.inj (actual.2.symm.trans atSlot.2)
    subst slot
    have entryEq : entry = partiallyAcknowledgedEntry := Option.some.inj stored.symm
    subst entry
    have atMost : pos.val ≤ 1 := by
      by_contra large
      exact first 0 1 (by decide) (by omega) pending
    have notZero : pos.val ≠ 0 := by
      intro zero
      have eq : pos = 0#u64 := UScalar.eq_of_val_eq zero
      subst pos
      exact (by unfold QuicStreamRepair.Pending; decide : ¬ QuicStreamRepair.Pending splitAcknowledgedSlot
        partiallyAcknowledgedEntry 0 4 0) candidate
    have one : pos = 1#u64 := by apply UScalar.eq_of_val_eq; scalar_tac
    subst pos
    refine ⟨bytes, rfl, ?_⟩
    change ∃ stop : Nat, 1 ≤ stop ∧ stop ≤ 4 ∧
      (∀ i, 1 ≤ i → i < stop → QuicStreamRepair.markedAt splitAcknowledgedSlot i = false) ∧
      (stop < 4 → QuicStreamRepair.markedAt splitAcknowledgedSlot stop = true) ∧
      bytes.val = (sourceBytes.val.slice 0 4).slice 1 stop at repaired
    obtain ⟨stop, lo, _, clear, marked, lend⟩ := repaired
    have stopAtTwo : stop = 2 := by
      by_contra different
      by_cases small : stop < 2
      · have one : stop = 1 := by omega
        subst stop
        exact (by decide : QuicStreamRepair.markedAt splitAcknowledgedSlot 1 ≠ true)
          (marked (by decide))
      · exact (by decide : QuicStreamRepair.markedAt splitAcknowledgedSlot 2 ≠ false)
          (clear 2 (by decide) (by omega))
    subst stop
    exact lend

#print axioms repair_next_run

private theorem exact_result {A : Type} {result : Result A} {expected : A}
    (run : result ⦃ out => out = expected ⦄) : result = ok expected := by
  obtain ⟨_, ran, rfl⟩ := TableProofs.ok_of_spec run
  exact ran

private theorem index_first_mut {A : Type} (v : Vec A) (x : A) (one : v.val = [x]) :
    Vec.index_mut_usize v 0#usize = ok (x, Vec.set v 0#usize) := by
  have inside : (0#usize : Usize).val < v.val.length := by simp [one]
  obtain ⟨⟨value, set⟩, ran, read, rfl⟩ :=
    TableProofs.ok_of_spec (Vec.index_mut_usize_spec v 0#usize inside)
  have exactValue : value = x := by simpa [one] using read
  simpa only [exactValue] using ran

private def wholeSlot : Slot Unit := ⟨some ⟨0#u64, payload, 4#usize⟩, zeros⟩

private def written : SendBuffer Unit :=
  { partiallyAcknowledged with slots := Vec.from [wholeSlot] (by simp; scalar_tac) }

private theorem payload_size : core.num.Usize.saturating_sub payload.end payload.start = 4#usize := by
  apply UScalar.eq_of_val_eq
  rw [saturatingSize]
  rfl

private theorem write_from_fresh : SendBuffer.write buffer fresh payload = ok (.Ok (), written) := by
  apply exact_result
  unfold SendBuffer.write
  simp only [OctetsProofs.piece_len_spec, payload_size, bind_ok]
  step with Usize.sub_spec (x := fresh.limits.bytes) (y := fresh.charged) (by decide)
    as ⟨free, budget, _⟩
  have fullBudget : free = 8#usize := UScalar.eq_of_val_eq (by simpa [fresh, settings] using budget)
  subst free
  simp only [fresh, settings, show ¬ (1#usize : Usize) ≤ 0#usize by decide,
    show (4#usize : Usize) ≠ 0#usize by decide, lt_irrefl,
    show ¬ (8#usize : Usize) < 4#usize by decide, Bool.false_or, decide_false, Bool.false_eq_true,
    ↓reduceIte, lift, bind_ok, fictionet_engine_quic_shape.stream.ID_LIMIT]
  step with U64.sub_spec (x := 4611686018427387904#u64) (y := 0#u64) (by decide)
    as ⟨limit, room, _⟩
  have within : ¬ limit ≤ UScalar.cast .U64 4#usize := by
    rw [UScalar.le_equiv, usize_u64, room]
    decide
  simp only [within, ↓reduceIte, OctetsProofs.piece_buffer_spec, bind_ok, buffer]
  have length : Slice.len sourceBytes = 4#usize := UScalar.eq_of_val_eq rfl
  simp only [length, lt_irrefl, ↓reduceIte]
  change (do
    let index ← Vec.index_usize fresh.order 0#usize
    let (previous, setSlot) ← Vec.index_mut_usize fresh.slots index
    let live ← (0#usize : Usize) + 1#usize
    let charged ← (0#usize : Usize) + 4#usize
    let next ← (0#u64 : U64) + UScalar.cast .U64 4#usize
    ok (core.result.Result.Ok (), { fresh with
      slots := setSlot { previous with entry := some ⟨0#u64, payload, 4#usize⟩ },
      live, charged, next })) ⦃ out => out = (core.result.Result.Ok (), written) ⦄
  have readIndex : Vec.index_usize fresh.order 0#usize = ok 0#usize := rfl
  have readSlot : Vec.index_mut_usize fresh.slots 0#usize =
      ok (vacant, Vec.set fresh.slots 0#usize) := index_first_mut _ _ rfl
  simp only [readIndex, readSlot, bind_ok, advance]
  step as ⟨charge, charged⟩
  step as ⟨next, offset⟩
  have exactCharge : charge = 4#usize := UScalar.eq_of_val_eq (by simpa using charged)
  have exactOffset : next = 4#u64 := UScalar.eq_of_val_eq (by simpa [usize_u64] using offset)
  subst charge next
  rfl

private theorem count_two : count_bits 12#u64 = ok 2#usize := by
  have narrow : UScalar.cast .Usize 2#u64 = 2#usize := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
    rfl
  rw [← narrow]
  apply exact_result
  unfold count_bits
  step* <;> (simp_all [UScalar.val_and, Nat.shiftRight_eq_div_pow]; try scalar_tac)

private theorem mark_final_bytes :
    Slot.impl.acknowledged_loop zeros 4#usize 2#usize 4#usize =
      ok (partiallyAcknowledgedSlot.acknowledged, 2#usize) := by
  have bitmapMask : mask 2#usize 4#usize = ok 12#u64 := by
    rw [mask]
    have bits : (64#usize : Usize) - 4#usize = ok 60#usize := by
      apply exact_result
      step as ⟨out, value, _⟩
      apply UScalar.eq_of_val_eq
      simpa using value
    simp only [bits, bind_ok]
    apply exact_result
    step as ⟨left, leftValue, _⟩
    step as ⟨right, rightValue, _⟩
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, leftValue, rightValue]
    rw [U64.rMax, U64.size, U64.numBits]
    decide
  have index : Vec.index_usize zeros 0#usize = ok 0#u64 := rfl
  have indexMut : Vec.index_mut_usize zeros 0#usize =
      ok (0#u64, Vec.set zeros 0#usize) := index_first_mut _ _ rfl
  have inside : (2#usize : Usize) < 4#usize := by decide
  rw [Slot.impl.acknowledged_loop.eq_1, ite_eq_left inside]
  apply exact_result
  step as ⟨word, w⟩
  step as ⟨bit, b⟩
  step as ⟨left, l, _⟩
  step as ⟨room, r, _⟩
  have wordZero : word = 0#usize := UScalar.eq_of_val_eq (by simpa using w)
  have bitTwo : bit = 2#usize := UScalar.eq_of_val_eq (by simpa using b)
  have leftTwo : left = 2#usize := UScalar.eq_of_val_eq (by simpa using l)
  have roomLeft : room = 62#usize := UScalar.eq_of_val_eq (by simpa [b] using r)
  subst word bit left room
  have count : core.cmp.impls.OrdUsize.min 2#usize 62#usize = 2#usize := by rfl
  simp only [lift, bind_ok, count]
  step as ⟨stop, s⟩
  have stopFour : stop = 4#usize := UScalar.eq_of_val_eq (by simpa using s)
  subst stop
  change (do
    let wanted ← mask 2#usize 4#usize
    let old ← Vec.index_usize zeros 0#usize
    let (_, setWord) ← Vec.index_mut_usize zeros 0#usize
    let actual ← count_bits (wanted &&& ~~~old)
    let left ← (4#usize : Usize) - actual
    let next ← (2#usize : Usize) + 2#usize
    Slot.impl.acknowledged_loop (setWord (old ||| wanted)) 4#usize next left) ⦃ out =>
      out = (partiallyAcknowledgedSlot.acknowledged, 2#usize) ⦄
  have newMarks : (12#u64 : U64) &&& ~~~(0#u64 : U64) = 12#u64 := by decide
  have updated : (0#u64 : U64) ||| 12#u64 = 12#u64 := by decide
  simp only [bitmapMask, index, indexMut, bind_ok, newMarks, updated, count_two]
  step as ⟨left, l, _⟩
  step as ⟨next, n⟩
  have leftTwo : left = 2#usize := UScalar.eq_of_val_eq (by simpa using l)
  have nextFour : next = 4#usize := UScalar.eq_of_val_eq (by simpa using n)
  subst left next
  rw [Slot.impl.acknowledged_loop.eq_1, ite_eq_right (lt_irrefl _), WP.spec_ok]
  rfl

private theorem acknowledge_slot : Slot.impl.acknowledged buffer wholeSlot 2#u64 4#u64 =
    ok (0#usize, partiallyAcknowledgedSlot) := by
  unfold Slot.impl.acknowledged
  simp only [wholeSlot, OctetsProofs.piece_len_spec, payload_size, bind_ok, lift]
  have castFour : UScalar.cast .U64 4#usize = 4#u64 := UScalar.eq_of_val_eq (usize_u64 _)
  have endFour : (0#u64 : U64) + 4#u64 = ok 4#u64 := by
    apply exact_result
    step as ⟨out, value⟩
    exact UScalar.eq_of_val_eq (by simpa using value)
  have startTwo : UScalar.cast .Usize (core.num.U64.saturating_sub 2#u64 0#u64) = 2#usize := by
    have start : core.num.U64.saturating_sub 2#u64 0#u64 = 2#u64 := by
      apply UScalar.eq_of_val_eq
      unfold core.num.U64.saturating_sub
      simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat, Nat.zero_max]
      decide
    rw [start]
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
    rfl
  have minEnd : core.cmp.impls.OrdU64.min 4#u64 4#u64 = 4#u64 := rfl
  have endBytes : (4#u64 : U64) - 0#u64 = ok 4#u64 := rfl
  have stopFour : UScalar.cast .Usize 4#u64 = 4#usize := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
    rfl
  have overlaps : ¬ ((4#u64 : U64) ≤ 0#u64 ∨ (4#u64 : U64) ≤ 2#u64) := by decide
  have incomplete : ¬ ((2#u64 : U64) ≤ 0#u64 ∧ (4#u64 : U64) ≤ 4#u64) := by decide
  have remains : (2#usize : Usize) ≠ 0#usize := by decide
  simp only [castFour, endFour, bind_ok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    overlaps, incomplete, ↓reduceIte, startTwo, minEnd, endBytes, stopFour, mark_final_bytes]
  change (if (2#usize : Usize) = 0#usize then _ else _) = _
  rw [ite_eq_right remains]
  rfl

private theorem acknowledge_store : SendBuffer.acknowledge buffer written 2#u64 2#u64 =
    ok partiallyAcknowledged := by
  have nonzero : (2#u64 : U64) ≠ 0#u64 := by decide
  have endFour : core.num.U64.saturating_add 2#u64 2#u64 = 4#u64 := by
    apply UScalar.eq_of_val_eq
    rw [core.num.U64.saturating_add_val_eq]
    scalar_tac
  simp only [SendBuffer.acknowledge, nonzero, ↓reduceIte, lift, bind_ok, endFour]
  rw [SendBuffer.acknowledge_loop.eq_1]
  have live : (0#usize : Usize) < written.live := by decide
  simp only [live, ↓reduceIte]
  have idx : Vec.index_usize written.order 0#usize = ok 0#usize := rfl
  have readSlot : Vec.index_mut_usize written.slots 0#usize =
      ok (wholeSlot, Vec.set written.slots 0#usize) := index_first_mut _ _ rfl
  simp only [Vec.index_slice_index, Vec.index_mut_slice_index, idx, readSlot,
    bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, advance]
  change Aeneas.Std.bind (Aeneas.Std.bind (Slot.impl.acknowledged buffer wholeSlot 2#u64 4#u64)
    (fun (released, slot) => Aeneas.Std.bind
      (if released = 0#usize then
        ok (Vec.set written.slots 0#usize slot, written.order, written.charged, 1#usize)
      else do
        let charged ← written.charged - released
        ok (Vec.set written.slots 0#usize slot, written.order, charged, 0#usize))
      (fun (slots, order, charged, kept) =>
        SendBuffer.acknowledge_loop buffer { written with slots, order, charged }
          2#u64 4#u64 1#usize kept)))
    (fun (slots, order, charged, next, limits, sealed, abandoned, live) =>
      ok (⟨slots, order, live, charged, next, limits, sealed, abandoned⟩ : SendBuffer Unit)) = _
  rw [acknowledge_slot, bind_ok]
  change Aeneas.Std.bind
    (Aeneas.Std.bind (if (0#usize : Usize) = 0#usize then _ else _) _) _ = _
  rw [ite_eq_left rfl, bind_ok]
  change (do
    let (slots, order, charged, next, limits, sealed, abandoned, live) ←
      SendBuffer.acknowledge_loop buffer { written with
        slots := Vec.set written.slots 0#usize partiallyAcknowledgedSlot }
        2#u64 4#u64 1#usize 1#usize
    ok (⟨slots, order, live, charged, next, limits, sealed, abandoned⟩ : SendBuffer Unit)) = _
  have updated : ({ written with
      slots := Vec.set written.slots 0#usize partiallyAcknowledgedSlot } : SendBuffer Unit) =
      partiallyAcknowledged := rfl
  rw [updated, SendBuffer.acknowledge_loop.eq_1]
  simp only [show ¬ (1#usize : Usize) < partiallyAcknowledged.live by decide, ↓reduceIte]
  change Aeneas.Std.bind (ok _) _ = _
  rw [bind_ok]
  rfl

/-- Construct an owned send store, write four bytes, acknowledge the later
range and lend only the earlier range for recovery. -/
theorem acknowledge_then_repair_run :
    ∃ initial sent acknowledged,
      SendBuffer.new buffer settings = ok (some initial) ∧
      SendBuffer.write buffer initial payload = ok (.Ok (), sent) ∧
      SendBuffer.acknowledge buffer sent 2#u64 2#u64 = ok acknowledged ∧
      SendBuffer.repair buffer acknowledged 0#u64 4#u64 4#usize
        ⦃ bytes => bytes.val = [17#u8, 34#u8] ⦄ := by
  exact ⟨fresh, written, partiallyAcknowledged, constructed, write_from_fresh, acknowledge_store,
    repair_boundary_run⟩

private theorem acknowledge_remaining_slot :
    Slot.impl.acknowledged buffer partiallyAcknowledgedSlot 0#u64 4#u64 =
      ok (4#usize, vacant) := by
  have size : (core.num.Usize.saturating_sub payload.end payload.start).val = 4 := by
    rw [saturatingSize]
    simp [payload]
  have covered := acknowledge_entire_owner_spec buffer partiallyAcknowledgedSlot
    partiallyAcknowledgedEntry rfl 0#u64 4#u64
    (by change 0 < (core.num.Usize.saturating_sub payload.end payload.start).val; rw [size]; decide)
    (by decide)
    (by change 0 + (core.num.Usize.saturating_sub payload.end payload.start).val ≤ 4; rw [size])
    (by change ((core.num.Usize.saturating_sub payload.end payload.start).val + 63) / 64 ≤ 1; rw [size])
  obtain ⟨⟨released, next⟩, ran, amount, entry, _, words⟩ := TableProofs.ok_of_spec covered
  have number : released = 4#usize := UScalar.eq_of_val_eq (amount.trans size)
  have zeroed : next.acknowledged = zeros := by
    apply Vec.ext
    apply List.ext_getElem?
    intro j
    rw [words j]
    change (if j < ((core.num.Usize.saturating_sub payload.end payload.start).val + 63) / 64
      then some 0#u64 else partiallyAcknowledgedSlot.acknowledged.val[j]?) = zeros.val[j]?
    rw [size]
    cases j <;> simp [partiallyAcknowledgedSlot, zeros]
  have nextVacant : next = vacant := by
    cases next
    simp_all [vacant]
  rw [number, nextVacant] at ran
  exact ran

private def reclaimed : SendBuffer Unit :=
  { fresh with next := 4#u64 }

private theorem release_current_owner :
    SendBuffer.acknowledge buffer partiallyAcknowledged 0#u64 4#u64 = ok reclaimed := by
  have nonzero : (4#u64 : U64) ≠ 0#u64 := by decide
  have endFour : core.num.U64.saturating_add 0#u64 4#u64 = 4#u64 := by
    apply UScalar.eq_of_val_eq
    rw [core.num.U64.saturating_add_val_eq]
    scalar_tac
  simp only [SendBuffer.acknowledge, nonzero, ↓reduceIte, lift, bind_ok, endFour]
  rw [SendBuffer.acknowledge_loop.eq_1]
  have live : (0#usize : Usize) < partiallyAcknowledged.live := by decide
  simp only [live, ↓reduceIte]
  have idx : Vec.index_usize partiallyAcknowledged.order 0#usize = ok 0#usize := rfl
  have readSlot : Vec.index_mut_usize partiallyAcknowledged.slots 0#usize =
      ok (partiallyAcknowledgedSlot, Vec.set partiallyAcknowledged.slots 0#usize) :=
    index_first_mut _ _ rfl
  simp only [Vec.index_slice_index, Vec.index_mut_slice_index, idx, readSlot,
    bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, advance]
  change Aeneas.Std.bind (Aeneas.Std.bind (Slot.impl.acknowledged buffer partiallyAcknowledgedSlot 0#u64 4#u64)
    (fun (released, slot) => Aeneas.Std.bind
      (if released = 0#usize then
        ok (Vec.set partiallyAcknowledged.slots 0#usize slot, partiallyAcknowledged.order,
          partiallyAcknowledged.charged, 1#usize)
      else do
        let charged ← partiallyAcknowledged.charged - released
        ok (Vec.set partiallyAcknowledged.slots 0#usize slot, partiallyAcknowledged.order, charged, 0#usize))
      (fun (slots, order, charged, kept) =>
        SendBuffer.acknowledge_loop buffer { partiallyAcknowledged with slots, order, charged }
          0#u64 4#u64 1#usize kept)))
    (fun (slots, order, charged, next, limits, sealed, abandoned, live) =>
      ok (⟨slots, order, live, charged, next, limits, sealed, abandoned⟩ : SendBuffer Unit)) = _
  rw [acknowledge_remaining_slot, bind_ok]
  have bytes : partiallyAcknowledged.charged = 4#usize := rfl
  obtain ⟨amount, sub, value, _⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := 4#usize) (y := 4#usize) (by scalar_tac))
  have amountZero : amount = 0#usize := UScalar.eq_of_val_eq (by simpa using value)
  change Aeneas.Std.bind
    (Aeneas.Std.bind (if (4#usize : Usize) = 0#usize then _ else _) _) _ = _
  simp only [show (4#usize : Usize) ≠ 0#usize from by decide, ↓reduceIte,
    bytes, sub, amountZero, bind_ok]
  rw [SendBuffer.acknowledge_loop.eq_1]
  simp only [show ¬ (1#usize : Usize) < partiallyAcknowledged.live by decide, ↓reduceIte]
  rw [bind_ok]
  rfl

/-- A second ACK covers the earlier and already-settled bytes. The
translated store returns the complete descriptor and byte charge, keeps
the cursor at four, and immediately advertises Room for another write. -/
theorem acknowledge_releases_owner_run :
    ∃ initial sent earlier released,
      SendBuffer.new buffer settings = ok (some initial) ∧
      SendBuffer.write buffer initial payload = ok (.Ok (), sent) ∧
      SendBuffer.acknowledge buffer sent 2#u64 2#u64 = ok earlier ∧
      SendBuffer.acknowledge buffer earlier 0#u64 4#u64 = ok released ∧
      released.live.val = 0 ∧ released.charged.val = 0 ∧ released.next.val = 4 ∧
      SendBuffer.room buffer released = ok true := by
  refine ⟨fresh, written, partiallyAcknowledged, reclaimed, constructed, write_from_fresh,
    acknowledge_store, release_current_owner, rfl, rfl, rfl, ?_⟩
  have room := room_at 4#u64 (by decide)
  change SendBuffer.room buffer reclaimed = _ at room
  rw [room]
  congr

#print axioms acknowledge_releases_owner_run

open fictionet_engine_quic_shape.recovery QuicPacketRepair QuicStreamRepair in
private theorem selected_packet_frame :
    let window : RepairWindow := ⟨0#usize, 0#u64, 4#u64, .Data⟩
    RepairWindow.frame buffer window partiallyAcknowledged 4#usize ⦃ out =>
      ∃ frame, out = some frame ∧ frame.stream.offset = 0#u64 ∧
        frame.stream.length_bytes = 2#u64 ∧ frame.stream.fin = false ∧
        frame.data.val = [17#u8, 34#u8] ⦄ := by
  let window : RepairWindow := ⟨0#usize, 0#u64, 4#u64, .Data⟩
  have disjoint : QuicStreamRepair.Disjoint partiallyAcknowledged := by
    intro i j a b before live
    change j < 1 at live
    omega
  have atSlot : SlotAt partiallyAcknowledged 0 0#usize partiallyAcknowledgedSlot :=
    ⟨rfl, rfl⟩
  have pending : PendingAt partiallyAcknowledged 0 0 4 0 :=
    ⟨0#usize, partiallyAcknowledgedSlot, partiallyAcknowledgedEntry, atSlot, rfl,
      by unfold Pending; decide⟩
  dsimp only
  step with frame_spec buffer (fun _ => sourceBytes) buffer_law partiallyAcknowledged
    repair_layout disjoint partial_valid window 4#usize (by decide) as ⟨out, selected⟩
  cases out with
  | none => exact False.elim (selected.2 0 (by decide) 0 pending)
  | some frame =>
    obtain ⟨_, length, _, fin, selection⟩ := selected
    by_cases empty : frame.data.val = []
    · rw [ite_eq_left empty] at selection
      cases selection.1
    rw [ite_eq_right empty] at selection
    obtain ⟨⟨i, index, slot, entry, live, actual, stored, _, repaired⟩, earliest⟩ := selection
    have atZero : i = 0 := by change i < 1 at live; omega
    subst i
    have slotIndex : index = 0#usize := Option.some.inj (actual.1.symm.trans atSlot.1)
    subst index
    have slotEq : slot = partiallyAcknowledgedSlot := Option.some.inj (actual.2.symm.trans atSlot.2)
    subst slot
    have entryEq : entry = partiallyAcknowledgedEntry := Option.some.inj stored.symm
    subst entry
    have offsetZero : frame.stream.offset = 0#u64 := by
      apply UScalar.eq_of_val_eq
      by_contra different
      exact earliest 0 0 (by decide) (by scalar_tac) pending
    rw [offsetZero] at repaired
    have bytes := leading_bytes frame.data repaired
    have size : frame.stream.length_bytes = 2#u64 := by
      apply UScalar.eq_of_val_eq
      rw [length, bytes]
      rfl
    exact ⟨frame, rfl, offsetZero, size, fin, bytes⟩

/-- Construct the owner store, write four bytes, apply the later-range ACK
and execute the translated packet writer's repair selection. -/
theorem owned_packet_frame_run :
    ∃ initial sent acknowledged,
      SendBuffer.new buffer settings = ok (some initial) ∧
      SendBuffer.write buffer initial payload = ok (.Ok (), sent) ∧
      SendBuffer.acknowledge buffer sent 2#u64 2#u64 = ok acknowledged ∧
      let window : fictionet_engine_quic_shape.recovery.RepairWindow := ⟨0#usize, 0#u64, 4#u64, .Data⟩
      window.frame buffer acknowledged 4#usize ⦃ out =>
        ∃ frame, out = some frame ∧ frame.stream.offset = 0#u64 ∧
          frame.stream.length_bytes = 2#u64 ∧ frame.stream.fin = false ∧
          frame.data.val = [17#u8, 34#u8] ⦄ := by
  exact ⟨fresh, written, partiallyAcknowledged, constructed, write_from_fresh, acknowledge_store,
    selected_packet_frame⟩

#print axioms acknowledge_then_repair_run
#print axioms owned_packet_frame_run

end QuicStreamSendWitness
