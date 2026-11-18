module
public import QuicStreamSend
import Table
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

end QuicStreamSendWitness
