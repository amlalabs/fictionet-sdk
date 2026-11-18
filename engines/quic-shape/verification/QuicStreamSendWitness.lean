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

#print axioms constructed
#print axioms one_slot_run

end QuicStreamSendWitness
