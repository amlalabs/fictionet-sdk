module

public import QpackRefines.Integer
public import HuffmanRefines.DecodeCodec

@[expose] public section

set_option autoImplicit false

/-! # Huffman-coded string literals

`decoder::huffman_length` feeds the octets `start..stop` of a block to the
Huffman decoder and counts the symbols it drains after each octet;
`decoder::huffman_copy` feeds the same octets and moves the symbols into an
output slice. Both runs are the Huffman proof's `feed` (`HuffmanRefines`):
`new`, then per octet `byte` and a drain of `next`. `decodeWith_finish`
puts `decodeWith` in that shape, and `decode_obligation` with
`huffmanDecode_iff` turns it into the spec's `Qpack.huffmanDecode`.

`huffman_length_spec` needs the count to stay in a `usize`: a drain
adds at most two symbols per octet, so twice the data length must fit. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_qpack fictionet_proto_huffman
open HuffmanRefines
open Fictionet.Spec.Huffman Fictionet.Spec.Huffman.Facts

namespace QpackRefines

/-- The data octets `start..stop` of a block. -/
def dataOf (block : List U8) (start stop : Nat) : List UInt8 :=
  octs ((block.drop start).take (stop - start))

theorem octs_eq_map (l : List U8) : octs l = l.map HuffmanRefines.oct := rfl

theorem nativeByte_oct (b : U8) : nativeByte (HuffmanRefines.oct b) = b :=
  u8_eq_of_val (HuffmanRefines.oct_toNat b)

theorem dataOf_self (block : List U8) (a : Nat) : dataOf block a a = [] := by
  simp [dataOf, octs]

theorem dataOf_cons (block : List U8) (pos stop : Nat) (hp : pos < stop)
    (hs : stop ≤ block.length) :
    dataOf block pos stop =
      HuffmanRefines.oct (block[pos]'(by omega)) :: dataOf block (pos + 1) stop := by
  have hd := List.drop_eq_getElem_cons (l := block) (i := pos) (by omega)
  have hk : stop - pos = (stop - (pos + 1)) + 1 := by omega
  simp only [dataOf, hd, hk, List.take_succ_cons, octs_eq_map, List.map_cons]

theorem dataOf_snoc (block : List U8) (start pos : Nat) (hs : start ≤ pos)
    (hp : pos < block.length) :
    dataOf block start (pos + 1) = dataOf block start pos ++ [HuffmanRefines.oct block[pos]] := by
  have hk : pos + 1 - start = (pos - start) + 1 := by omega
  have hget : (block.drop start)[pos - start]? = some block[pos] := by
    rw [List.getElem?_drop, show start + (pos - start) = pos by omega]
    exact List.getElem?_eq_getElem hp
  simp only [dataOf, hk, List.take_add_one, hget, Option.toList_some, octs_eq_map, List.map_append,
    List.map_cons, List.map_nil]

theorem pend_length (d : huffman.Decode) (hc : d.count.val ≤ 2) :
    (pend d).length = d.count.val := by
  unfold pend
  split
  · simp_all
  · split
    · simp_all
    · simp only [List.length_cons, List.length_nil]; omega

/-! ## Draining -/

theorem drain_count_ok : ∀ (k : Nat) (d : huffman.Decode) (acc : List UInt8) (count : Usize),
    d.count.val + 1 ≤ k → d.count.val ≤ 2 → d.error = false →
    count.val + d.count.val ≤ Usize.max →
    ∃ c d'', decoder.drain_count_loop d count = ok (.Ok c, d'') ∧
      drain k d acc = .ok (acc ++ pend d, d'') ∧ c.val = count.val + d.count.val ∧
      d''.count.val = 0 ∧ d''.error = false ∧
      d''.state = d.state ∧ d''.failed = d.failed ∧ d''.ended = d.ended
  | 0, _, _, _, hk, _, _, _ => by omega
  | k + 1, d, acc, count, hk, hc, he, hb => by
    obtain ⟨r, d', hn, hs, hf, hend, h⟩ := next_spec d hc
    rcases h with ⟨_, rfl, hc', hp, he'⟩ | ⟨_, he2, _⟩ | ⟨h0, _, rfl, hd'⟩
    · obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (Usize.add_spec (x := count) (y := 1#usize)
        (by have h1 : (1#usize).val = 1 := rfl; rw [h1]; omega))
      have h1 : (1#usize).val = 1 := rfl
      rw [h1] at hc1v
      obtain ⟨c, d'', hl, hd, hcv, h1, h2, h3, h4, h5⟩ :=
        drain_count_ok k d' (acc ++ [HuffmanRefines.oct d.first]) c1 (by omega) (by omega)
          (by rw [he', he]) (by omega)
      refine ⟨c, d'', ?_, ?_, by omega, h1, h2, h3.trans hs, h4.trans hf, h5.trans hend⟩
      · rw [decoder.drain_count_loop]
        simp only [hn, bind_ok, hc1]
        exact hl
      · simp only [drain, hn, Result.match.ok, hd, hp, List.append_assoc, List.singleton_append]
    · rw [he] at he2; cases he2
    · subst hd'
      refine ⟨count, d', ?_, ?_, by omega, h0, he, rfl, rfl, rfl⟩
      · rw [decoder.drain_count_loop, hn]; simp only [bind_ok]
        rfl
      · simp only [drain, hn, Result.match.ok, pend, h0, ↓reduceIte, List.append_nil]

theorem drain_count_err : ∀ (k : Nat) (d : huffman.Decode) (count : Usize),
    d.count.val + 1 ≤ k → d.count.val ≤ 2 → d.error = true →
    count.val + d.count.val ≤ Usize.max →
    ∃ d'', decoder.drain_count_loop d count = ok (.Err .BadHuffman, d'')
  | 0, _, _, hk, _, _, _ => by omega
  | k + 1, d, count, hk, hc, he, hb => by
    obtain ⟨r, d', hn, _, _, _, h⟩ := next_spec d hc
    rcases h with ⟨_, rfl, hc', _, he'⟩ | ⟨_, _, rfl, _⟩ | ⟨_, he2, _⟩
    · obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (Usize.add_spec (x := count) (y := 1#usize)
        (by have h1 : (1#usize).val = 1 := rfl; rw [h1]; omega))
      have h1 : (1#usize).val = 1 := rfl
      rw [h1] at hc1v
      obtain ⟨d'', hl⟩ := drain_count_err k d' c1 (by omega) (by omega) (by rw [he', he])
        (by omega)
      refine ⟨d'', ?_⟩
      rw [decoder.drain_count_loop]
      simp only [hn, bind_ok, hc1]
      exact hl
    · refine ⟨d', ?_⟩
      rw [decoder.drain_count_loop, hn]; simp only [bind_ok]
      rfl
    · rw [he] at he2; cases he2

/-! ## The decoded length -/

/-- `decodeWith`'s last step: `end` on the decoder `feed` leaves. -/
noncomputable def finish :
    Except Interface.Error (List UInt8 × huffman.Decode) → Except Interface.Error (List UInt8)
  | .ok (out, d) =>
    match (huffman.Decode.end d).match with
    | .ok (.Ok (), _) => .ok out
    | .ok (.Err e, _) => .error (errorOf e)
    | _ => .ok out
  | .error e => .error e

theorem decodeWith_finish (data : List UInt8) (d0 : huffman.Decode)
    (h : huffman.Decode.new = ok d0) : decodeWith data = finish (feed data d0 []) := by
  simp only [decodeWith, h, Result.match.ok, feedReversed_eq, List.reverse_nil]
  cases feed data d0 [] with
  | ok p => rfl
  | error e => rfl

theorem finish_ok {x : Except Interface.Error (List UInt8 × huffman.Decode)} {s : List UInt8}
    (h : finish x = .ok s) : ∃ df, x = .ok (s, df) := by
  match x, h with
  | .ok (out, d), h =>
    simp only [finish] at h
    split at h
    · cases h; exact ⟨d, rfl⟩
    · cases h
    · cases h; exact ⟨d, rfl⟩

/-- What `huffman_length`'s result says about a decoding outcome. -/
def LengthOf : core.result.Result Usize decoder.Fail → Except Interface.Error (List UInt8) → Prop
  | .Ok n, e => ∃ s, e = .ok s ∧ n.val = s.length
  | .Err f, e => f = .BadHuffman ∧ ∀ s, e ≠ .ok s

theorem huffman_length_loop_spec (block : Slice U8) (stop : Usize)
    (hstop : stop.val ≤ block.val.length) :
    ∀ (k : Nat) (pos count : Usize) (d : huffman.Decode) (data out : List UInt8),
      pos.val ≤ stop.val → stop.val - pos.val = k →
      Ready data out d → count.val = out.length →
      out.length + 2 * (stop.val - pos.val) ≤ Usize.max →
      ∃ r, decoder.huffman_length_loop block stop d count pos = ok r ∧
        LengthOf r (finish (feed (dataOf block.val pos.val stop.val) d out)) := by
  intro k
  induction k with
  | zero =>
    intro pos count d data out hle hk hd hc hb
    have heq : pos.val = stop.val := by omega
    obtain ⟨d', hend⟩ := end_spec data out d hd
    have hnot : ¬ pos < stop := by
      intro h
      have := (UScalar.lt_equiv _ _).mp h
      omega
    rw [decoder.huffman_length_loop]
    simp only [hnot, ↓reduceIte, hend, bind_ok, heq, dataOf_self, feed, finish,
      Result.match.ok]
    by_cases hp : Padded d.state.val
    · simp only [hp, ↓reduceIte]
      exact ⟨_, rfl, out, rfl, hc⟩
    · simp only [hp, ↓reduceIte]
      refine ⟨_, rfl, rfl, ?_⟩
      intro s h
      cases h
  | succ k ih =>
    intro pos count d data out hle hk hd hc hb
    have hlt : pos.val < stop.val := by omega
    have hlt' : pos < stop := (UScalar.lt_equiv _ _).mpr hlt
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec block pos (by simp; omega))
    obtain ⟨d', hbyte, hend, hc', h⟩ := byte_spec data out d x hd
    have hrest := dataOf_cons block.val pos.val stop.val hlt hstop
    rw [← hxv] at hrest
    rw [decoder.huffman_length_loop]
    simp only [hlt', ↓reduceIte, hx, bind_ok, hbyte, decoder.drain_count, hrest]
    rcases h with ⟨he, hf, hh⟩ | ⟨he, _, _⟩
    · obtain ⟨c, d'', hl, hdr, hcv, h1, h2, h3, h4, h5⟩ :=
        drain_count_ok 3 d' out count (by omega) hc' he (by omega)
      obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
        (by have h1 : (1#usize).val = 1 := rfl; rw [h1]; have := block.property; omega))
      have one : (1#usize).val = 1 := rfl
      rw [one] at hp1v
      have hr : Ready (data ++ [HuffmanRefines.oct x]) (out ++ pend d') d'' :=
        ⟨h1, h2, h4.trans hf, h5.trans hend, h3 ▸ hh⟩
      have hpl := pend_length d' hc'
      obtain ⟨r, hloop, hrel⟩ := ih p1 c d'' _ _ (by omega) (by omega) hr
        (by rw [hcv, hc, List.length_append, hpl]) (by rw [List.length_append, hpl]; omega)
      refine ⟨r, ?_, ?_⟩
      · simp only [hl, hp1, bind_ok]
        exact hloop
      · simp only [feed, nativeByte_oct, hbyte, Result.match.ok, hdr]
        rw [hp1v] at hrel
        exact hrel
    · obtain ⟨d'', hl⟩ := drain_count_err 3 d' count (by omega) hc' he (by omega)
      refine ⟨.Err .BadHuffman, ?_, ?_⟩
      · simp only [hl, bind_ok]; rfl
      · simp only [feed, nativeByte_oct, hbyte, Result.match.ok,
          drain_error 3 d' out (by omega) hc' he, finish]
        refine ⟨rfl, ?_⟩
        intro s h
        cases h

theorem huffmanDecode_none (data : List UInt8) (h : ∀ s, decodeWith data ≠ .ok s) :
    Qpack.huffmanDecode data = none := by
  cases hd : Qpack.huffmanDecode data with
  | none => rfl
  | some s =>
    exact absurd ((decode_obligation data s).mpr ((huffmanDecode_iff data s).mp hd)) (h s)

/-- `huffman_length` when twice the data length fits in a `usize`. -/
theorem huffman_length_spec (block : Slice U8) (start stop : Usize)
    (hs : start.val ≤ stop.val) (he : stop.val ≤ block.val.length)
    (hb : 2 * (stop.val - start.val) ≤ Usize.max) :
    ∃ r, decoder.huffman_length block start stop = ok r ∧
      match r with
      | .Ok n => ∃ s, Qpack.huffmanDecode (dataOf block.val start.val stop.val) = some s ∧
          n.val = s.length
      | .Err f => f = .BadHuffman ∧ Qpack.huffmanDecode (dataOf block.val start.val stop.val) = none := by
  obtain ⟨d0, hnew, h0⟩ := new_spec
  obtain ⟨r, hloop, hrel⟩ := huffman_length_loop_spec block stop he _ start 0#usize d0 [] []
    hs rfl h0 rfl (by simp; omega)
  rw [← decodeWith_finish _ d0 hnew] at hrel
  refine ⟨r, ?_, ?_⟩
  · unfold decoder.huffman_length
    simp only [hnew, bind_ok]
    exact hloop
  · cases r with
    | Ok n =>
      obtain ⟨s, hs, hn⟩ := hrel
      exact ⟨s, (huffmanDecode_iff _ s).mpr ((decode_obligation _ s).mp hs), hn⟩
    | Err f =>
      exact ⟨hrel.1, huffmanDecode_none _ hrel.2⟩

/-! ## Copying the decoded octets -/

theorem drain_prefix : ∀ (k : Nat) (d : huffman.Decode) (acc o : List UInt8) (d' : huffman.Decode),
    drain k d acc = .ok (o, d') → acc <+: o
  | 0, d, acc, o, d', h => by
    simp only [drain, Except.ok.injEq, Prod.mk.injEq] at h
    rw [h.1]
  | k + 1, d, acc, o, d', h => by
    simp only [drain] at h
    split at h
    · exact (List.prefix_append _ _).trans (drain_prefix k _ _ _ _ h)
    · cases h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [h.1]
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [h.1]

theorem feed_prefix : ∀ (bs : List UInt8) (d : huffman.Decode) (acc o : List UInt8)
    (d' : huffman.Decode), feed bs d acc = .ok (o, d') → acc <+: o
  | [], d, acc, o, d', h => by
    simp only [feed, Except.ok.injEq, Prod.mk.injEq] at h
    rw [h.1]
  | b :: bs, d, acc, o, d', h => by
    simp only [feed] at h
    split at h
    · split at h
      · rename_i acc' d'' hdr
        exact (drain_prefix 3 _ _ _ _ hdr).trans (feed_prefix bs _ _ _ _ h)
      · cases h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [h.1]

theorem take_set_succ (l : List U8) (i : Nat) (x : U8) (h : i < l.length) :
    (l.set i x).take (i + 1) = l.take i ++ [x] := by
  rw [List.take_add_one, List.getElem?_set_self h, List.take_set_of_le (Nat.le_refl i)]
  rfl

/-- One drained symbol of `drain_into`'s loop. -/
theorem drain_into_loop_some (d d' : huffman.Decode) («to» : Slice U8) (put : Usize) (s : U8)
    (hn : huffman.Decode.Insts.Fictionet_coreSourceResultU8Error.next d = ok (some (.Ok s), d')) :
    decoder.drain_into_loop d «to» put = (do
      let to1 ← if put < Slice.len «to» then Slice.update «to» put s else ok «to»
      let put1 ← put + 1#usize
      decoder.drain_into_loop d' to1 put1) := by
  rw [decoder.drain_into_loop, hn]
  simp only [bind_ok]
  rfl

theorem drain_into_ok : ∀ (k : Nat) (d : huffman.Decode) (acc : List UInt8) («to» : Slice U8)
    (put : Usize),
    d.count.val + 1 ≤ k → d.count.val ≤ 2 → d.error = false →
    put.val = acc.length → octs («to».val.take put.val) = acc →
    put.val + d.count.val ≤ «to».length →
    ∃ put' d'' to', decoder.drain_into_loop d «to» put = ok (put', d'', to') ∧
      drain k d acc = .ok (acc ++ pend d, d'') ∧ put'.val = put.val + d.count.val ∧
      to'.length = «to».length ∧ octs (to'.val.take put'.val) = acc ++ pend d
  | 0, _, _, _, _, hk, _, _, _, _, _ => by omega
  | k + 1, d, acc, «to», put, hk, hc, he, hput, hto, hb => by
    obtain ⟨r, d', hn, _, _, _, h⟩ := next_spec d hc
    rcases h with ⟨_, rfl, hc', hp, he'⟩ | ⟨_, he2, _⟩ | ⟨h0, _, rfl, hd'⟩
    · have hlt : put.val < «to».val.length := by simp only [Slice.length] at hb; omega
      have hlt' : put < Slice.len «to» := (UScalar.lt_equiv _ _).mpr (by simpa using hlt)
      obtain ⟨to1, hto1, hto1v⟩ := ok_of_spec (Slice.update_spec «to» put d.first hlt)
      obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := put) (y := 1#usize)
        (by have h1 : (1#usize).val = 1 := rfl; rw [h1]; have := «to».property; omega))
      have one : (1#usize).val = 1 := rfl
      rw [one] at hp1v
      have hlen1 : to1.length = «to».length := by rw [hto1v]; exact Slice.set_length _ _ _
      have htake : octs (to1.val.take p1.val) = acc ++ [HuffmanRefines.oct d.first] := by
        rw [hto1v, Slice.set_val_eq, hp1v, take_set_succ _ _ _ hlt, octs_eq_map, List.map_append,
          ← octs_eq_map, hto]
        rfl
      obtain ⟨put', d'', to', hl, hd, hpv, htl, htt⟩ :=
        drain_into_ok k d' (acc ++ [HuffmanRefines.oct d.first]) to1 p1 (by omega) (by omega)
          (by rw [he', he]) (by rw [hp1v, hput, List.length_append, List.length_singleton])
          htake (by rw [hlen1, hp1v]; omega)
      refine ⟨put', d'', to', ?_, ?_, by omega, by rw [htl, hlen1], ?_⟩
      · rw [drain_into_loop_some d d' «to» put d.first hn]
        simp only [bind_ok, hlt', ↓reduceIte, hto1, hp1]
        exact hl
      · simp only [drain, hn, Result.match.ok, hd, hp, List.append_assoc, List.singleton_append]
      · rw [htt, hp, List.append_assoc, List.singleton_append]
    · rw [he] at he2; cases he2
    · subst hd'
      refine ⟨put, d', «to», ?_, ?_, by omega, rfl, ?_⟩
      · rw [decoder.drain_into_loop, hn]; simp only [bind_ok]
        rfl
      · simp only [drain, hn, Result.match.ok, pend, h0, ↓reduceIte, List.append_nil]
      · simp only [pend, h0, ↓reduceIte, List.append_nil]
        exact hto

theorem huffman_copy_loop_spec (block : Slice U8) (stop : Usize)
    (hstop : stop.val ≤ block.val.length) (s : List UInt8) :
    ∀ (k : Nat) (pos put : Usize) («to» : Slice U8) (d df : huffman.Decode)
      (data out : List UInt8),
      pos.val ≤ stop.val → stop.val - pos.val = k →
      Ready data out d → put.val = out.length → octs («to».val.take put.val) = out →
      «to».length = s.length →
      feed (dataOf block.val pos.val stop.val) d out = .ok (s, df) →
      ∃ to', decoder.huffman_copy_loop block stop «to» d put pos = ok to' ∧ octs to'.val = s := by
  intro k
  induction k with
  | zero =>
    intro pos put «to» d df data out hle hk hd hput hto hl hfeed
    have heq : pos.val = stop.val := by omega
    have hnot : ¬ pos < stop := by
      intro h
      have := (UScalar.lt_equiv _ _).mp h
      omega
    rw [heq, dataOf_self] at hfeed
    simp only [feed, Except.ok.injEq, Prod.mk.injEq] at hfeed
    refine ⟨«to», ?_, ?_⟩
    · rw [decoder.huffman_copy_loop]
      simp only [hnot, ↓reduceIte]
    · have hlen : out.length = «to».val.length := by rw [hfeed.1]; exact hl.symm
      rw [← hfeed.1, ← hto, hput, hlen, List.take_length]
  | succ k ih =>
    intro pos put «to» d df data out hle hk hd hput hto hl hfeed
    have hlt : pos.val < stop.val := by omega
    have hlt' : pos < stop := (UScalar.lt_equiv _ _).mpr hlt
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec block pos (by simp; omega))
    obtain ⟨d', hbyte, hend, hc', h⟩ := byte_spec data out d x hd
    have hrest := dataOf_cons block.val pos.val stop.val hlt hstop
    rw [← hxv] at hrest
    rw [hrest] at hfeed
    simp only [feed, nativeByte_oct, hbyte, Result.match.ok] at hfeed
    rcases h with ⟨he, hf, hh⟩ | ⟨he, _, _⟩
    · obtain ⟨d'', hdr, h1, h2, h3, h4, h5⟩ := drain_ok 3 d' out (by omega) hc' he
      rw [hdr] at hfeed
      simp only at hfeed
      have hpre := feed_prefix _ _ _ _ _ hfeed
      have hpl := pend_length d' hc'
      have hfit : put.val + d'.count.val ≤ «to».length := by
        have := hpre.length_le
        rw [List.length_append, hpl] at this
        omega
      obtain ⟨put', d3, to1, hl1, hdr', hpv, htl, htt⟩ :=
        drain_into_ok 3 d' out «to» put (by omega) hc' he hput hto hfit
      rw [hdr] at hdr'
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hdr'
      subst hdr'
      obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
        (by have h1 : (1#usize).val = 1 := rfl; rw [h1]; have := block.property; omega))
      have one : (1#usize).val = 1 := rfl
      rw [one] at hp1v
      have hr : Ready (data ++ [HuffmanRefines.oct x]) (out ++ pend d') d'' :=
        ⟨h1, h2, h4.trans hf, h5.trans hend, h3 ▸ hh⟩
      rw [← hp1v] at hfeed
      obtain ⟨to', hloop, hres⟩ := ih p1 put' to1 d'' df _ _ (by omega) (by omega) hr
        (by rw [hpv, hput, List.length_append, hpl]) htt (by rw [htl, hl]) hfeed
      refine ⟨to', ?_, hres⟩
      rw [decoder.huffman_copy_loop]
      simp only [hlt', ↓reduceIte, hx, bind_ok, hbyte, decoder.drain_into, hl1, hp1]
      exact hloop
    · rw [drain_error 3 d' out (by omega) hc' he] at hfeed
      cases hfeed

theorem huffman_copy_spec (block : Slice U8) (start stop : Usize) («to» : Slice U8)
    (s : List UInt8) (hs : start.val ≤ stop.val) (he : stop.val ≤ block.val.length)
    (hd : Qpack.huffmanDecode (dataOf block.val start.val stop.val) = some s)
    (hl : «to».length = s.length) :
    ∃ to', decoder.huffman_copy block start stop «to» = ok to' ∧ octs to'.val = s := by
  obtain ⟨d0, hnew, h0⟩ := new_spec
  have hw := (decode_obligation _ s).mpr ((huffmanDecode_iff _ s).mp hd)
  rw [decodeWith_finish _ d0 hnew] at hw
  obtain ⟨df, hfeed⟩ := finish_ok hw
  obtain ⟨to', hloop, hres⟩ := huffman_copy_loop_spec block stop he s _ start 0#usize «to» d0 df
    [] [] hs rfl h0 rfl (by simp [octs]) hl hfeed
  refine ⟨to', ?_, hres⟩
  unfold decoder.huffman_copy
  simp only [hnew, bind_ok]
  exact hloop

end QpackRefines
