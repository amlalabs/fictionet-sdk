import FictionetCodecCounted.checksum_copy_tail
import FictionetCodecCounted.checksum_copy_long_le
import CodecWork.Blocks
import FictionetCodecCounted.checksum_copy_rest
import FictionetCodecCounted.checksum_Internet_copy
import FictionetCodecCounted.checksum_copy_total_le
import CodecMeaning.Constants

/-! # The work of copying while summing

`copy_tail` and `copy_rest` copy a few fixed spans; `copy_long_le` copies the
whole slice and sums it by blocks; `copy_total_le` and `Internet.copy` choose
between them. Each copies every octet once: its work is a numeral and twice
the slice's length at most. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_codec.Counted

/-- Spans of four, two and one octets, each copied and summed. -/
def checksum.copy_tail.cost : Nat := 16

theorem checksum.copy_tail.bounded («from» «to» : Slice U8) (sum : U64) («at» : Usize) :
    Bounded (checksum.copy_tail «from» «to» sum «at») checksum.copy_tail.cost := by
  unfold checksum.copy_tail checksum.copy_tail.cost
  bound_done_split

/-- Spans of 32, 16 and 8 octets, each copied and summed, then the tail. -/
def checksum.copy_rest.cost : Nat := 120

theorem checksum.copy_rest.bounded («from» «to» : Slice U8) (sum : U64) («at» : Usize) :
    Bounded (checksum.copy_rest «from» «to» sum «at») checksum.copy_rest.cost := by
  unfold checksum.copy_rest checksum.copy_rest.cost
  bound_done_split

end fictionet_codec.Counted

counted_work fictionet_codec.Counted.checksum.copy_long_le

namespace fictionet_codec.Counted

theorem checksum.copy_total_le.work («from» «to» : Slice U8) :
    Bounded (checksum.copy_total_le «from» «to») (2 * «from».length + 240) := by
  have hS : fictionet_codec.checksum.SHORT_BYTES.val = 128 := by
    rw [CodecMeaning.checksum_SHORT_BYTES_eq]
    simp
  unfold checksum.copy_total_le
  bound_done_split

theorem checksum.copy_total_le.work_le («from» «to» : Slice U8) {X : Nat}
    (h : «from».length ≤ X) : Bounded (checksum.copy_total_le «from» «to») (2 * X + 240) :=
  (checksum.copy_total_le.work «from» «to»).mono (by omega)

end fictionet_codec.Counted

counted_work fictionet_codec.Counted.checksum.Internet.copy

namespace fictionet_codec.Counted

/-- `Internet.copy` copies only between slices of one length: its work by the
slice it writes. -/
theorem checksum.Internet.copy.work_le (self : fictionet_codec.checksum.Internet)
    («from» «to» : Slice U8) {X : Nat} (hX : «to».length ≤ X) :
    Bounded (checksum.Internet.copy self «from» «to») (2 * X + 300) := by
  by_cases h : «from».length = «to».length
  · refine (checksum.Internet.copy.work self «from» «to»).mono ?_
    bound_le
  · unfold checksum.Internet.copy
    bound_bind
    · dsimp only
      bound_ite
      · bound_done
      · rename_i hne
        exfalso
        apply h
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
        have := congrArg UScalar.val hne
        simpa only [Slice.len_val] using this
    · scalar_tac

end fictionet_codec.Counted
