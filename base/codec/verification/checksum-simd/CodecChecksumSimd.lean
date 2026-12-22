module

public import CodecMeaning.Checksum
public import SimdSpec.Dispatch
public import SimdSpec.Transfer
import all FictionetCodec.Groups.checksum_vector_BATCH_BYTES
import all FictionetCodec.Groups.checksum_vector_batch_loop
import all FictionetCodec.Groups.checksum_vector_internet_simd_loop
import all FictionetCodec.Groups.checksum_vector_quad_sum

@[expose] public section

open Aeneas Aeneas.Std Result Wire SimdSpec fictionet_codec Library

namespace CodecMeaning.ChecksumSimd

private theorem chunks_spec (s : Slice U8) (n : Usize) (hn : 0 < n.val) :
    core.slice.Slice.chunks_exact s n ⦃ c =>
      (c.chunks.map Slice.val).flatten ++ c.remainder.val = s.val ∧
      (∀ x ∈ c.chunks, x.val.length = n.val) ∧ c.remainder.val.length < n.val ⦄ := by
  unfold core.slice.Slice.chunks_exact
  simp only [hn, ↓reduceDIte, WP.spec_ok, Slice.from_val]
  obtain ⟨hflat, hchunks, htail⟩ := toChunksExact_parts n.val hn s.val
  have hmap : ((List.toChunksExact n.val hn s.val).1.attach.map
      (fun x => match x with
        | ⟨c, hc⟩ => Slice.from c (by
            have := List.toChunksExact_chunk_length hn s.val c hc
            scalar_tac))).map Slice.val = (List.toChunksExact n.val hn s.val).1 := by
    rw [List.map_map]
    conv_rhs => rw [← List.attach_map_subtype_val (List.toChunksExact _ hn s.val).1]
    apply List.map_congr_left
    intro x _
    simp
  refine ⟨by rw [hmap, hflat], ?_, htail⟩
  intro x hx
  obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hx
  simp only [Slice.from_val]
  rw [hchunks c hc]

private theorem flatten_even (chunks : List (Slice U8))
    (heven : ∀ c ∈ chunks, c.val.length % 2 = 0) :
    (chunks.map Slice.val).flatten.length % 2 = 0 := by
  induction chunks with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append]
    have := heven c (by simp)
    have := ih (fun x hx => heven x (by simp [hx]))
    omega

private theorem flatten_length (chunks : List (Slice U8)) (n : Nat)
    (hs : ∀ c ∈ chunks, c.val.length = n) :
    (chunks.map Slice.val).flatten.length = chunks.length * n := by
  induction chunks with
  | nil => simp
  | cons c cs ih =>
    simp [hs c (by simp), ih (fun x hx => hs x (by simp [hx])), Nat.add_mul, Nat.add_comm]

/-- The iterator takes exactly one step per full chunk and leaves the
unprocessed suffix. The checksum uses this with widths 65,536 and 16. -/
theorem chunk_work (bytes : Slice U8) (n : Usize) (hn : 0 < n.val) :
    core.slice.Slice.chunks_exact bytes n ⦃ c =>
      c.chunks.length * n.val + c.remainder.val.length = bytes.val.length ∧
        c.remainder.val.length < n.val ⦄ := by
  apply WP.spec_mono (chunks_spec bytes n hn)
  rintro c ⟨hflat, hchunks, htail⟩
  refine ⟨?_, htail⟩
  rw [← flatten_length _ _ hchunks, ← List.length_append, hflat]

/-- A full batch accounts for 4,096 vector iterations. Across all
batches and the final slice, the input has one iteration per complete
vector and at most fifteen scalar bytes. -/
theorem work_partition (inputBytes : Nat) :
    inputBytes / 65536 * 4096 + inputBytes % 65536 / 16 = inputBytes / 16 ∧
      (inputBytes % 65536) % 16 = inputBytes % 16 := by omega

private theorem flatten_sum (chunks : List (Slice U8))
    (heven : ∀ c ∈ chunks, c.val.length % 2 = 0) :
    (words16 (chunks.map Slice.val).flatten).sum =
      (chunks.map fun c => (words16 c.val).sum).sum := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.flatten_cons, words16_sum_append _ _ (heven c (by simp)),
      ih (fun x hx => heven x (by simp [hx])), List.sum_cons]

private theorem quad_sum_spec (a b c d : U8) :
    checksum.vector.quad_sum (Array.make 4#usize [a, b, c, d]) ⦃ q =>
      q.val = b.val * 256 + a.val + (d.val * 256 + c.val) ⦄ := by
  unfold checksum.vector.quad_sum
  simp only [lift, bind_ok]
  have hw : (core.num.U32.from_le_bytes (Array.make 4#usize [a, b, c, d])).val =
      a.val + 256 * (b.val + 256 * (c.val + 256 * d.val)) := by
    rw [← UScalar.bv_toNat]
    unfold core.num.U32.from_le_bytes
    simp [fromLEBytes_toNat, leBits, UScalar.bv_toNat]
  have ha : a.val < 256 := by scalar_tac
  have hb : b.val < 256 := by scalar_tac
  have hc : c.val < 256 := by scalar_tac
  have hd : d.val < 256 := by scalar_tac
  step as ⟨high, hh⟩
  rw [Nat.shiftRight_eq_div_pow, hw] at hh
  norm_num at hh
  have hlo : ((core.num.U32.from_le_bytes (Array.make 4#usize [a, b, c, d])) &&& 65535#u32).val =
      a.val + 256 * b.val := by
    rw [UScalar.val_and, hw, show (65535#u32 : U32).val = 65535 by decide, land_65535]
    omega
  step as ⟨q, hq⟩
  rw [hlo] at hq
  omega

private def swapIndices : fictionet_simd.plain.Bytes 16#usize :=
  Array.make 16#usize [1#u8, 0#u8, 3#u8, 2#u8, 5#u8, 4#u8, 7#u8, 6#u8,
    9#u8, 8#u8, 11#u8, 10#u8, 13#u8, 12#u8, 15#u8, 14#u8]

private theorem swap_index (i : Nat) (hi : i < 16) :
    (swapIndices[i]!.bv &&& 15#8).toNat = if i % 2 = 0 then i + 1 else i - 1 := by
  have h : ∀ j : Fin 16,
      (swapIndices[j.val]!.bv &&& 15#8).toNat =
        if j.val % 2 = 0 then j.val + 1 else j.val - 1 := by decide
  exact h ⟨i, hi⟩

private theorem swapped_val (raw out : fictionet_simd.plain.Bytes 16#usize)
    (hs : lanes out = Lanes.shuffle (lanes raw) (lanes swapIndices))
    (i : Nat) (hi : i < 16) :
    out[i]!.val = raw[if i % 2 = 0 then i + 1 else i - 1]!.val := by
  have heq := congrArg (fun v : Lanes (16#usize : Usize).val => v[i]'(by simpa using hi)) hs
  simp only [getElem_lanes, Lanes.shuffle, Vector.getElem_ofFn] at heq
  change out[i]!.bv = (lanes raw).getD
    (i / 16 * 16 + ((lanes swapIndices)[i]'(by simpa using hi) &&& 15#8).toNat) 0#8 at heq
  simp only [getElem_lanes] at heq
  rw [show i / 16 * 16 = 0 by omega, Nat.zero_add, swap_index _ hi,
    getD_lanes_of_lt _ _ (by split <;> simp <;> omega)] at heq
  exact congrArg BitVec.toNat heq

private theorem words_sum_bound (l : Bytes) : (words16 l).sum ≤ l.length / 2 * 65535 +
    (l.length % 2) * 65535 := by
  match l with
  | [] => simp [words16]
  | [a] =>
    have : a.val < 256 := by scalar_tac
    simp [words16]
    omega
  | a :: b :: rest =>
    have ha : a.val < 256 := by scalar_tac
    have hb : b.val < 256 := by scalar_tac
    have ht := words_sum_bound rest
    simp only [words16, List.sum_cons, List.length_cons]
    omega

private theorem index_spec (value : fictionet_simd.plain.Bytes 16#usize) (i : Usize)
    (hi : i.val < 16) :
    value.index_usize i ⦃ b => b = value[i.val]! ⦄ := by
  have hlen : i.val < value.val.length := by simpa using hi
  step
  rw [Array.getElem!_Nat_eq, getElem!_pos value.val i.val hlen]
  exact b_post

private theorem batch_loop_spec (chunks : List (Slice U8)) (tail : Slice U8)
    (s0 s1 s2 s3 : U32) (hsize : ∀ c ∈ chunks, c.val.length = 16)
    (hbound : s0.val + s1.val + s2.val + s3.val + chunks.length * 524280 < 4294967296) :
    checksum.vector.batch_loop { chunks := chunks, remainder := tail } s0 s1 s2 s3 ⦃ r =>
      r.1 = { chunks := [], remainder := tail } ∧
      r.2.1.val + r.2.2.1.val + r.2.2.2.1.val + r.2.2.2.2.val =
        s0.val + s1.val + s2.val + s3.val + (chunks.map fun c => (words16 c.val).sum).sum ∧
      r.2.1.val + r.2.2.1.val + r.2.2.2.1.val + r.2.2.2.2.val < 4294967296 ⦄ := by
  induction chunks generalizing s0 s1 s2 s3 with
  | nil =>
    rw [checksum.vector.batch_loop]
    simpa [core.slice.iter.IteratorChunksExact.next] using hbound
  | cons chunk chunks ih =>
    rw [checksum.vector.batch_loop]
    simp only [core.slice.iter.IteratorChunksExact.next, bind_ok]
    have hl := hsize chunk (by simp)
    obtain ⟨o, hlo, ho⟩ := ok_of_spec (load_spec 16#usize chunk 0#usize)
    have hfit : (0#usize : Usize).val + (16#usize : Usize).val ≤ chunk.val.length := by
      simp [hl]
    rw [ite_eq_left hfit] at ho
    obtain ⟨raw, rfl, hraw⟩ := ho
    have hraw : raw.val = chunk.val := by
      have htake : raw.val = chunk.val.take 16 := by simpa [List.slice] using hraw
      rw [htake, List.take_of_length_le (by omega)]
    have hload : fictionet_simd.plain.load 16#usize chunk 0#usize ⦃ r => r = some raw ⦄ := by
      simp [hlo]
    step with hload as ⟨loaded, hloaded⟩
    subst loaded
    step with shuffle16_spec as ⟨flipped, hflip⟩
    change lanes flipped = Lanes.shuffle (lanes raw) (lanes swapIndices) at hflip
    step with index_spec as ⟨b0, hb0⟩
    step with index_spec as ⟨b1, hb1⟩
    step with index_spec as ⟨b2, hb2⟩
    step with index_spec as ⟨b3, hb3⟩
    step with index_spec as ⟨b4, hb4⟩
    step with index_spec as ⟨b5, hb5⟩
    step with index_spec as ⟨b6, hb6⟩
    step with index_spec as ⟨b7, hb7⟩
    step with index_spec as ⟨b8, hb8⟩
    step with index_spec as ⟨b9, hb9⟩
    step with index_spec as ⟨b10, hb10⟩
    step with index_spec as ⟨b11, hb11⟩
    step with index_spec as ⟨b12, hb12⟩
    step with index_spec as ⟨b13, hb13⟩
    step with index_spec as ⟨b14, hb14⟩
    step with index_spec as ⟨b15, hb15⟩
    step with quad_sum_spec as ⟨q0, hq0⟩
    simp only [lift, bind_ok]
    step with quad_sum_spec as ⟨q1, hq1⟩
    step with quad_sum_spec as ⟨q2, hq2⟩
    step with quad_sum_spec as ⟨q3, hq3⟩
    have hbyte (i : Nat) (hi : i < 16) :
        flipped[i]!.val = chunk.val[if i % 2 = 0 then i + 1 else i - 1]!.val := by
      rw [swapped_val raw flipped hflip i hi, Array.getElem!_Nat_eq, hraw]
    have hbyte0 : b0.val = chunk.val[1]!.val := by
      rw [hb0]
      exact hbyte 0 (by decide)
    have hbyte1 : b1.val = chunk.val[0]!.val := by
      rw [hb1]
      exact hbyte 1 (by decide)
    have hbyte2 : b2.val = chunk.val[3]!.val := by
      rw [hb2]
      exact hbyte 2 (by decide)
    have hbyte3 : b3.val = chunk.val[2]!.val := by
      rw [hb3]
      exact hbyte 3 (by decide)
    have hbyte4 : b4.val = chunk.val[5]!.val := by
      rw [hb4]
      exact hbyte 4 (by decide)
    have hbyte5 : b5.val = chunk.val[4]!.val := by
      rw [hb5]
      exact hbyte 5 (by decide)
    have hbyte6 : b6.val = chunk.val[7]!.val := by
      rw [hb6]
      exact hbyte 6 (by decide)
    have hbyte7 : b7.val = chunk.val[6]!.val := by
      rw [hb7]
      exact hbyte 7 (by decide)
    have hbyte8 : b8.val = chunk.val[9]!.val := by
      rw [hb8]
      exact hbyte 8 (by decide)
    have hbyte9 : b9.val = chunk.val[8]!.val := by
      rw [hb9]
      exact hbyte 9 (by decide)
    have hbyte10 : b10.val = chunk.val[11]!.val := by
      rw [hb10]
      exact hbyte 10 (by decide)
    have hbyte11 : b11.val = chunk.val[10]!.val := by
      rw [hb11]
      exact hbyte 11 (by decide)
    have hbyte12 : b12.val = chunk.val[13]!.val := by
      rw [hb12]
      exact hbyte 12 (by decide)
    have hbyte13 : b13.val = chunk.val[12]!.val := by
      rw [hb13]
      exact hbyte 13 (by decide)
    have hbyte14 : b14.val = chunk.val[15]!.val := by
      rw [hb14]
      exact hbyte 14 (by decide)
    have hbyte15 : b15.val = chunk.val[14]!.val := by
      rw [hb15]
      exact hbyte 15 (by decide)
    have hwords : q0.val + q1.val + q2.val + q3.val = (words16 chunk.val).sum := by
      rw [hq0, hq1, hq2, hq3, hbyte0, hbyte1, hbyte2, hbyte3, hbyte4, hbyte5, hbyte6, hbyte7,
        hbyte8, hbyte9, hbyte10, hbyte11, hbyte12, hbyte13, hbyte14, hbyte15]
      match h : chunk.val, hl with
      | [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p], _ =>
        simp [words16]
        omega
    have hchunk := words_sum_bound chunk.val
    rw [hl] at hchunk
    norm_num at hchunk
    simp only [List.length_cons] at hbound
    have ha (a q : U32) (h : a.val + q.val < 4294967296) :
        (core.num.U32.wrapping_add a q).val = a.val + q.val := by
      rw [core.num.U32.wrapping_add_val_eq, show UScalar.size .U32 = 4294967296 by scalar_tac,
        Nat.mod_eq_of_lt h]
    have h0 := ha s0 q0 (by omega)
    have h1 := ha s1 q1 (by omega)
    have h2 := ha s2 q2 (by omega)
    have h3 := ha s3 q3 (by omega)
    apply WP.spec_mono (ih _ _ _ _ (fun c hc => hsize c (by simp [hc])) (by
      rw [h0, h1, h2, h3]
      omega))
    rintro r ⟨hr, hv, hb⟩
    refine ⟨hr, ?_, hb⟩
    rw [hv, h0, h1, h2, h3, List.map_cons, List.sum_cons]
    omega

/-- The batch sums its whole vectors exactly, with fewer than sixteen bytes
left over. The four accumulated sums and their total fit in 32 bits. -/
theorem batch_spec (bytes : Slice U8) (hsize : bytes.val.length ≤ 65536) :
    checksum.vector.batch bytes ⦃ r =>
      ∃ front : Bytes, front ++ r.2.val = bytes.val ∧ front.length % 16 = 0 ∧
        r.2.val.length < 16 ∧ r.1.val = (words16 front).sum ⦄ := by
  unfold checksum.vector.batch
  obtain ⟨⟨chunks, tail⟩, hchunks, hflat, hsize', htail⟩ :=
    ok_of_spec (chunks_spec bytes 16#usize (by decide))
  simp only at hflat hsize' htail
  have hsize' (c : Slice U8) (hc : c ∈ chunks) : c.val.length = 16 := by
    simpa using hsize' c hc
  have hlen := flatten_length chunks 16 hsize'
  have hlen' := congrArg List.length hflat
  simp only [List.length_append, hlen] at hlen'
  rw [hchunks, bind_ok]
  step as ⟨s0, hs0⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step as ⟨s3, hs3⟩
  obtain ⟨⟨out, t0, t1, t2, t3⟩, hloop, hout, hsum, hbound⟩ :=
    ok_of_spec (batch_loop_spec chunks tail 0#u32 0#u32 0#u32 0#u32 hsize' (by
      simp
      omega))
  simp only at hout hsum hbound
  have hs0 : s0 = 0#u32 := hs0
  have hs1 : s1 = 0#u32 := hs1
  have hs2 : s2 = 0#u32 := hs2
  have hs3 : s3 = 0#u32 := hs3
  rw [hs0, hs1, hs2, hs3, hloop, bind_ok]
  simp only [hout, core.slice.iter.ChunksExact.getRemainder, bind_ok]
  step
  step
  step
  refine ⟨(chunks.map Slice.val).flatten, hflat, by rw [hlen]; omega, by simpa using htail, ?_⟩
  rw [flatten_sum chunks (fun c hc => by simp [hsize' c hc])]
  simp at hsum
  omega

private theorem main_loop_spec (chunks : List (Slice U8)) (tail : Slice U8) (sum : U16)
    (hc : ∀ c ∈ chunks, c.val.length = 65536) :
    checksum.vector.internet_simd_loop { chunks := chunks, remainder := tail } sum ⦃ r =>
      r.1 = { chunks := [], remainder := tail } ∧
      r.2.val = foldCarries (sum.val + (words16 (chunks.map Slice.val).flatten).sum) ⦄ := by
  induction chunks generalizing sum with
  | nil =>
    rw [checksum.vector.internet_simd_loop]
    simp [core.slice.iter.IteratorChunksExact.next, words16]
    rw [foldCarries_of_lt (by scalar_tac)]
  | cons c cs ih =>
    rw [checksum.vector.internet_simd_loop]
    simp only [core.slice.iter.IteratorChunksExact.next, bind_ok]
    have hlen := hc c (by simp)
    step with batch_spec c (by omega) as ⟨part, rest, front, hfront, hmultiple, hshort, hpart⟩
    have hlen' := congrArg List.length hfront
    simp only [List.length_append, hlen] at hlen'
    have hnil : rest.val = [] := List.length_eq_zero_iff.mp (by omega)
    have heq : front = c.val := by simpa [hnil] using hfront
    try simp only [lift, bind_ok]
    step with fold_to_16_spec as ⟨folded, hfold⟩
    step with add_spec as ⟨next, hnext⟩
    apply WP.spec_mono (ih next (fun x hx => hc x (by simp [hx])))
    rintro r ⟨hr, hs⟩
    refine ⟨hr, ?_⟩
    rw [hs, hnext, foldCarries_add_left, hfold, core.convert.num.FromU64U32.from_val_eq,
      hpart, heq, List.map_cons, List.flatten_cons, words16_sum_append _ _ (by simp [hlen])]
    rw [show sum.val + foldCarries (words16 c.val).sum +
        (words16 (cs.map Slice.val).flatten).sum =
        foldCarries (words16 c.val).sum + (sum.val + (words16 (cs.map Slice.val).flatten).sum)
      by omega, foldCarries_add_left]
    congr 1
    omega

/-- For every input, the SIMD entry point returns the RFC 1071 checksum.
Complete vectors and batches start at even byte offsets, and the scalar
tail retains the high-byte padding rule for an odd-length input. -/
theorem internet_simd_spec (bytes : Slice U8) :
    checksum.vector.internet_simd bytes ⦃ r => r.val = internetChecksum bytes.val ⦄ := by
  unfold checksum.vector.internet_simd
  have hn : checksum.vector.BATCH_BYTES.val = 65536 := by
    unfold checksum.vector.BATCH_BYTES
    rfl
  obtain ⟨⟨chunks, tail⟩, hchunks, hflat, hsize, hshort⟩ :=
    ok_of_spec (chunks_spec bytes checksum.vector.BATCH_BYTES (by rw [hn]; decide))
  simp only at hflat
  simp only [hn] at hsize hshort
  rw [hchunks, bind_ok]
  obtain ⟨⟨batches, sum⟩, hloop, hb, hs⟩ :=
    ok_of_spec (main_loop_spec chunks tail 0#u16 hsize)
  rw [hloop, bind_ok]
  have hb : batches = { chunks := [], remainder := tail } := hb
  subst batches
  simp only [core.slice.iter.ChunksExact.getRemainder, bind_ok]
  step with batch_spec tail (by omega) as ⟨part, rest, front, hf, hm, hrest, hp⟩
  try simp only [lift, bind_ok]
  step with fold_to_16_spec as ⟨folded, hfold⟩
  step with add_spec as ⟨next, hnext⟩
  let processed := (chunks.map Slice.val).flatten ++ front
  have hpre : processed ++ rest.val = bytes.val := by
    simp only [processed, List.append_assoc, hf, hflat]
  have heven := flatten_even chunks (fun c hc => by simp [hsize c hc])
  have hf' : front.length % 2 = 0 := by omega
  have hholds : Holds { sum := next, odd := none } processed := by
    refine ⟨?_, ?_⟩
    · change ((chunks.map Slice.val).flatten ++ front).length % 2 = 0
      rw [List.length_append]
      omega
    · change next.val = foldCarries (words16 ((chunks.map Slice.val).flatten ++ front)).sum
      have hs' : sum.val = foldCarries (words16 (chunks.map Slice.val).flatten).sum := by
        simpa using hs
      rw [hnext, hs', foldCarries_add_left, hfold, core.convert.num.FromU64U32.from_val_eq, hp,
        words16_sum_append _ _ heven]
      rw [Nat.add_comm, foldCarries_add_left, Nat.add_comm]
  step with run_spec as ⟨taken, state, htake, hstate⟩
  apply value_holds state
  rw [← hpre, hstate]
  exact holds_foldl _ _ _ hholds

#print axioms batch_spec
#print axioms chunk_work
#print axioms work_partition
#print axioms internet_simd_spec

end CodecMeaning.ChecksumSimd
