import FictionetCodecCounted.checksum_add_words_loop
import FictionetCodecCounted.checksum_le_word
import FictionetCodecCounted.checksum_le_pair
import FictionetCodecCounted.checksum_USE_WIDENED
import FictionetCodec.Groups.checksum_le_word
import Library
import CodecWork.Loops
import FictionetCodecCounted.checksum_sum_le_halves_loop0
import FictionetCodecCounted.checksum_sum_rest
import FictionetCodecCounted.checksum_sum_short
import FictionetCodecCounted.checksum_sum_tail
import CodecMeaning.Effect.SumLeHalves
import FictionetCodec.Groups.checksum_sum_le_widened_loop0

/-! # The work of the checksum sums

`sum_le_halves` takes two steps per eight octets and finishes with up
to three pairs. `sum_le_widened` takes one per four and finishes with
at most one pair. The common bound covers either choice. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace CodecWork

theorem remainder_length (it : core.slice.iter.ChunksExact U8) (s : Slice U8)
    (h : core.slice.iter.ChunksExact.getRemainder it = ok s) :
    s.length = it.remainder.length := by
  rw [← Library.ok_inj h]

theorem sum_le_widened_loop0_remainder :
    ∀ (quads : core.slice.iter.ChunksExact U8) (sum : U64) r,
      fictionet_codec.checksum.sum_le_widened_loop0 quads sum = ok r →
      r.1.remainder = quads.remainder := by
  rintro ⟨cs, rem⟩
  induction cs with
  | nil =>
    intro sum r hr
    rw [fictionet_codec.checksum.sum_le_widened_loop0,
      Library.chunks_exact_next_nil _ rfl, bind_ok] at hr
    rw [← Library.ok_inj hr]
  | cons c cs ih =>
    intro sum r hr
    rw [fictionet_codec.checksum.sum_le_widened_loop0,
      Library.chunks_exact_next_cons _ c cs rfl] at hr
    simp only [bind_ok, Aeneas.Std.lift] at hr
    obtain ⟨word, -, hr⟩ := Library.bind_ok_inv hr
    cases word <;> exact ih _ r hr

end CodecWork

counted_work fictionet_codec.Counted.checksum.add_words
counted_cost fictionet_codec.Counted.checksum.sum_rest
counted_cost fictionet_codec.Counted.checksum.sum_short

namespace fictionet_codec.Counted

theorem checksum.sum_le_halves.work (bytes : Slice U8) :
    Bounded (checksum.sum_le_halves bytes) (bytes.length / 4 + 10) := by
  have hcnt := @CodecWork.chunks_exact_count U8
  have hrem := @CodecWork.chunks_exact_remainder U8
  have hgr := CodecWork.remainder_length
  have hl0 : ∀ w f h r c, (checksum.sum_le_halves_loop0 w f h).run = ok (r, c) →
      r.1.remainder.length = w.remainder.length := by
    intro w f h r c hr
    have hd := checksum.sum_le_halves_loop0.down w f h
    unfold Counted.Down at hd
    rw [(CodecEffect.sum_le_halves_loop0_to_run (hd r c hr)).1]
  unfold checksum.sum_le_halves
  bound_done

theorem checksum.sum_le_widened.work (bytes : Slice U8) :
    Bounded (checksum.sum_le_widened bytes) (bytes.length / 4 + 4) := by
  have hcnt := @CodecWork.chunks_exact_count U8
  have hrem := @CodecWork.chunks_exact_remainder U8
  have hgr := CodecWork.remainder_length
  have hl0 : ∀ q s r c, (checksum.sum_le_widened_loop0 q s).run = ok (r, c) →
      r.1.remainder.length = q.remainder.length := by
    intro q s r c hr
    have hd := checksum.sum_le_widened_loop0.down q s
    unfold Counted.Down at hd
    rw [CodecWork.sum_le_widened_loop0_remainder q s r (hd r c hr)]
  unfold checksum.sum_le_widened
  bound_done

theorem checksum.sum_le.work (bytes : Slice U8) :
    Bounded (checksum.sum_le bytes) (bytes.length / 4 + 11) := by
  unfold checksum.sum_le
  bound_done

end fictionet_codec.Counted
