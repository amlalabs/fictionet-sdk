import FictionetCodecCounted.checksum_add_words_loop
import FictionetCodecCounted.checksum_le_word
import CoreProofs.Lemmas.Loop.For
import CodecWork.Chunks
import FictionetCodecCounted.checksum_sum_le_halves_loop0

/-! # Rounds of the checksum loops

`add_words_loop` adds one eight-octet word a round, `count` rounds;
`sum_le_halves_loop0` one word of the chunks, `sum_le_halves_loop1` one
pair. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_codec.Counted

theorem checksum.add_words_loop_rounds_le (span : Slice U8) (count : Usize) :
    ∀ (total : U64) (carry : Bool) (word : Usize),
    Bounded (checksum.add_words_loop span count total carry word) ((count.val - word.val) * 5) := by
  intro total carry word
  generalize hk : count.val - word.val = k
  induction k using Nat.strong_induction_on generalizing total carry word with
  | _ k ih =>
  subst hk
  rw [checksum.add_words_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next word count (by scalar_tac)
    have IH : ∀ total carry, Bounded (checksum.add_words_loop span count total carry nxt)
        ((count.val - nxt.val) * 5) := fun total carry => ih _ (by scalar_tac) total carry nxt rfl
    clear ih
    bound_done
  · bound_done

theorem checksum.sum_le_halves_loop0_rounds_le :
    ∀ (words : core.slice.iter.ChunksExact U8) (full high : U64),
    Bounded (checksum.sum_le_halves_loop0 words full high) (words.chunks.length * 2) := by
  intro words
  generalize hk : words.chunks.length = k
  induction k using Nat.strong_induction_on generalizing words with
  | _ k ih =>
  intro full high
  subst hk
  have IH : ∀ w f h, w.chunks.length < words.chunks.length →
      Bounded (checksum.sum_le_halves_loop0 w f h) (w.chunks.length * 2) :=
    fun w f h hl => ih _ hl w rfl f h
  have hcount := @CodecWork.chunks_next_count U8
  clear ih
  rw [checksum.sum_le_halves_loop0]
  bound_done

theorem checksum.sum_le_halves_loop1_rounds_le :
    ∀ (pairs : core.slice.iter.ChunksExact U8) (sum : U64),
    Bounded (checksum.sum_le_halves_loop1 pairs sum) (pairs.chunks.length * 3) := by
  intro pairs
  generalize hk : pairs.chunks.length = k
  induction k using Nat.strong_induction_on generalizing pairs with
  | _ k ih =>
  intro sum
  subst hk
  have IH : ∀ p s, p.chunks.length < pairs.chunks.length →
      Bounded (checksum.sum_le_halves_loop1 p s) (p.chunks.length * 3) :=
    fun p s hl => ih _ hl p rfl s
  have hcount := @CodecWork.chunks_next_count U8
  clear ih
  rw [checksum.sum_le_halves_loop1]
  bound_done

end fictionet_codec.Counted
