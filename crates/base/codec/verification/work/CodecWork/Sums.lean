import FictionetCodecCounted.checksum_add_words_loop
import FictionetCodecCounted.checksum_le_word
import FictionetCodecCounted.checksum_le_pair
import FictionetCodecCounted.checksum_sum_le
import FictionetCodec.Groups.checksum_le_word
import Library
import CodecWork.Loops
import FictionetCodecCounted.checksum_sum_le_halves_loop0
import FictionetCodecCounted.checksum_sum_rest
import FictionetCodecCounted.checksum_sum_short
import FictionetCodecCounted.checksum_sum_tail
import FictionetCodec.Groups.checksum_sum_le_halves_loop0

/-! # The work of the checksum sums

`add_words` runs `count` rounds of five steps; `sum_rest` and `sum_short` add
words of fixed spans; `sum_le_halves` reads `bytes` a word at a time (two
steps for eight octets) and its last few octets a pair at a time, its work
`bytes.length / 4 + 10` at most. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace CodecWork

/-- `sum_le_halves_loop0` hands back the iterator with its remainder as it was. -/
theorem sum_le_halves_loop0_remainder :
    ∀ (words : core.slice.iter.ChunksExact U8) (full high : U64) r,
      fictionet_codec.checksum.sum_le_halves_loop0 words full high = ok r →
      r.1.remainder = words.remainder := by
  intro words
  generalize hk : words.chunks.length = k
  induction k generalizing words with
  | zero =>
    intro full high r hr
    have hnil : words.chunks = [] := List.eq_nil_of_length_eq_zero hk
    rw [fictionet_codec.checksum.sum_le_halves_loop0,
      Library.chunks_exact_next_nil words hnil] at hr
    simp only [bind_ok] at hr
    rw [← Library.ok_inj hr]
  | succ k ih =>
    intro full high r hr
    obtain ⟨x, rest, hcons⟩ : ∃ x rest, words.chunks = x :: rest := by
      cases h : words.chunks with
      | nil => simp [h] at hk
      | cons x rest => exact ⟨x, rest, rfl⟩
    rw [fictionet_codec.checksum.sum_le_halves_loop0,
      Library.chunks_exact_next_cons words x rest hcons] at hr
    simp only [bind_ok, Aeneas.Std.lift] at hr
    obtain ⟨v, -, hr⟩ := Library.bind_ok_inv hr
    obtain ⟨i, -, hr⟩ := Library.bind_ok_inv hr
    have := ih { words with chunks := rest } (by simp only [hcons, List.length_cons] at hk ⊢; omega)
      _ _ r hr
    simpa using this

end CodecWork

counted_work fictionet_codec.Counted.checksum.add_words
counted_cost fictionet_codec.Counted.checksum.sum_rest
counted_cost fictionet_codec.Counted.checksum.sum_short

namespace fictionet_codec.Counted

theorem checksum.sum_le_halves.work (bytes : Slice U8) :
    Bounded (checksum.sum_le_halves bytes) (bytes.length / 4 + 10) := by
  have hcnt := @CodecWork.chunks_exact_count U8
  have hrem := @CodecWork.chunks_exact_remainder U8
  have hgr : ∀ (it : core.slice.iter.ChunksExact U8) s,
      core.slice.iter.ChunksExact.getRemainder it = ok s → s.length = it.remainder.length := by
    intro it s h
    simp only [core.slice.iter.ChunksExact.getRemainder, ok.injEq] at h
    subst h
    rfl
  have hl0 : ∀ w f h r c, (checksum.sum_le_halves_loop0 w f h).run = ok (r, c) →
      r.1.remainder.length = w.remainder.length := by
    intro w f h r c hr
    have hd := checksum.sum_le_halves_loop0.down w f h
    unfold Counted.Down at hd
    rw [CodecWork.sum_le_halves_loop0_remainder w f h r (hd r c hr)]
  unfold checksum.sum_le_halves
  bound_done

end fictionet_codec.Counted

counted_work fictionet_codec.Counted.checksum.sum_le
