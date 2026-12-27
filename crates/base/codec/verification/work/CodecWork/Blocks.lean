import FictionetCodecCounted.checksum_total_blocks_loop
import FictionetCodecCounted.checksum_complement
import CodecWork.Sums
import FictionetCodecCounted.checksum_internet
import FictionetCodecCounted.checksum_internet_long

/-! # The work of the Internet checksum of a slice

`total_blocks` sums the slice in blocks of `BLOCK_BYTES` octets and the
rest; `internet` sums a short slice by fixed spans, a long one by
`total_blocks`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_codec.Counted

theorem checksum.total_blocks_loop_rounds_le :
    ∀ (blocks : core.slice.iter.ChunksExact U8) (total : U64),
    (∀ c ∈ blocks.chunks, c.length ≤ 1073741824) →
    Bounded (checksum.total_blocks_loop blocks total) (blocks.chunks.length * 268435469) := by
  intro blocks
  generalize hk : blocks.chunks.length = k
  induction k using Nat.strong_induction_on generalizing blocks with
  | _ k ih =>
  intro total hc
  subst hk
  have IH : ∀ b t, b.chunks.length < blocks.chunks.length → (∀ c ∈ b.chunks, c.length ≤ 1073741824) →
      Bounded (checksum.total_blocks_loop b t) (b.chunks.length * 268435469) :=
    fun b t hl hb => ih _ hl b rfl t hb
  have hrest : ∀ c b', core.slice.iter.IteratorChunksExact.next blocks = ok (some c, b') →
      ∀ x ∈ b'.chunks, x.length ≤ 1073741824 :=
    fun _ _ h x hx => hc x (CodecWork.chunks_next_rest h x hx)
  have hmem : ∀ c b', core.slice.iter.IteratorChunksExact.next blocks = ok (some c, b') →
      c.length ≤ 1073741824 := fun _ _ h => hc _ (CodecWork.chunks_next_mem h)
  have hcount := @CodecWork.chunks_next_count U8
  clear ih
  rw [checksum.total_blocks_loop]
  bound_done

theorem checksum.total_blocks.work (bytes : Slice U8) :
    Bounded (checksum.total_blocks bytes)
      (bytes.length / 4 + bytes.length / 1073741824 * 13 + 12) := by
  have hB : checksum.BLOCK_BYTES.val = 1073741824 := by simp [checksum.BLOCK_BYTES]
  have hcnt := @CodecWork.chunks_exact_count U8
  have hrem := @CodecWork.chunks_exact_remainder U8
  have hch : ∀ (s : Slice U8) it, core.slice.Slice.chunks_exact s checksum.BLOCK_BYTES = ok it →
      ∀ c ∈ it.chunks, c.length ≤ 1073741824 := by
    intro s it h c hc
    have := CodecWork.chunks_exact_chunk h c hc
    simpa [checksum.BLOCK_BYTES] using this
  have hgr : ∀ (it : core.slice.iter.ChunksExact U8) s,
      core.slice.iter.ChunksExact.getRemainder it = ok s → s.length = it.remainder.length := by
    intro it s h
    simp only [core.slice.iter.ChunksExact.getRemainder, ok.injEq] at h
    subst h
    rfl
  unfold checksum.total_blocks
  bound_done

end fictionet_codec.Counted

counted_work fictionet_codec.Counted.checksum.internet_long
counted_work fictionet_codec.Counted.checksum.internet
