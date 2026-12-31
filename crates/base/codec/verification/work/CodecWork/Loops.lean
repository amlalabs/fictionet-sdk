import FictionetCodecCounted.checksum_add_words_loop
import FictionetCodecCounted.checksum_le_word
import CoreProofs.Lemmas.Loop.For
import CodecWork.Chunks
import FictionetCodecCounted.checksum_sum_le_halves_loop0
import FictionetCodecCounted.checksum_sum_le_widened_loop0

/-! # Rounds of the checksum loops

`add_words_loop` adds one eight-octet word per round. The halves loop
takes two steps per eight octets and the widened loop one per four.
Both finish with three steps per remaining pair. -/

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
  induction words using CodecWork.chunks_induction with
  | step words ih =>
    intro full high
    have hcount := @CodecWork.chunks_next_count U8
    rw [checksum.sum_le_halves_loop0]
    bound_done

theorem checksum.sum_le_widened_loop0_rounds_le :
    ∀ (quads : core.slice.iter.ChunksExact U8) (sum : U64),
    Bounded (checksum.sum_le_widened_loop0 quads sum) quads.chunks.length := by
  intro quads
  induction quads using CodecWork.chunks_induction with
  | step quads ih =>
    intro sum
    have hcount := @CodecWork.chunks_next_count U8
    rw [checksum.sum_le_widened_loop0]
    bound_done_split

theorem checksum.sum_le_halves_loop1_rounds_le :
    ∀ (pairs : core.slice.iter.ChunksExact U8) (sum : U64),
    Bounded (checksum.sum_le_halves_loop1 pairs sum) (pairs.chunks.length * 3) := by
  intro pairs
  induction pairs using CodecWork.chunks_induction with
  | step pairs ih =>
    intro sum
    have hcount := @CodecWork.chunks_next_count U8
    rw [checksum.sum_le_halves_loop1]
    bound_done

theorem checksum.sum_le_widened_loop1_rounds_le :
    ∀ (pairs : core.slice.iter.ChunksExact U8) (sum : U64),
    Bounded (checksum.sum_le_widened_loop1 pairs sum) (pairs.chunks.length * 3) := by
  intro pairs
  induction pairs using CodecWork.chunks_induction with
  | step pairs ih =>
    intro sum
    have hcount := @CodecWork.chunks_next_count U8
    rw [checksum.sum_le_widened_loop1]
    bound_done

end fictionet_codec.Counted
