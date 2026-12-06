module

public import FictionetProtoUdp.Groups.datagram_computed
public import ProtoUdp.Effect.PseudoSum
public import CodecMeaning.Effect.InternetOfTotal
public import CodecMeaning.Effect.InternetValue
import Library

/-! # `datagram::computed`, the one place proofs read it

`computed` reads the first three 16-bit header words of `octets`, adds them
onto `pseudo_sum`, seeds an `Internet` checksum state via `of_total`, runs the
payload bytes after the header, and returns the finalized 16-bit checksum.

`computed_effect` states its run as `ComputedRun`, carrying the step count of
the call plus the helpers it runs. This is the only file that unfolds
`datagram.computed`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Reading one big-endian 16-bit header word widened to `U64` from `octets`. -/
inductive ComputedWord (octets : Slice U8) (idx0 idx1 : Usize) : U64 → Prop
  | mk {b0 b1 : U8}
      (byte0 : Slice.index_usize octets idx0 = ok b0)
      (byte1 : Slice.index_usize octets idx1 = ok b1) :
      ComputedWord octets idx0 idx1
        (core.convert.num.FromU64U16.from (core.num.U16.from_be_bytes (Std.Array.make 2#usize [b0, b1])))

/-- Reading the first three 16-bit header words (source, destination, length). -/
inductive ComputedWords (octets : Slice U8) : (U64 × U64 × U64) → Prop
  | mk {w0 w1 w2 : U64}
      (word0 : ComputedWord octets 0#usize 1#usize w0)
      (word1 : ComputedWord octets 2#usize 3#usize w1)
      (word2 : ComputedWord octets 4#usize 5#usize w2) :
      ComputedWords octets (w0, w1, w2)

/-- Summing `pseudo_sum` with the three header words. -/
inductive ComputedHeaderSum (addresses : datagram.Addresses) (octets : Slice U8)
    (w0 w1 w2 : U64) : U64 → Nat → Prop
  | mk {pseudo s1 s2 total : U64} {w_pseudo : Nat}
      (pseudo_run : PseudoSumRun addresses (Slice.len octets) pseudo w_pseudo)
      (add_w0 : pseudo + w0 = ok s1)
      (add_w1 : s1 + w1 = ok s2)
      (add_w2 : s2 + w2 = ok total) :
      ComputedHeaderSum addresses octets w0 w1 w2 total w_pseudo

/-- Feeding the payload slice into `Internet::of_total total` and finalizing with `value`. -/
inductive ComputedTailRun (total : U64) (payload : Slice U8) : U16 → Nat → Prop
  | mk {n : Usize} {sum1 : fictionet_codec.checksum.Internet} {out : U16} {w_val : Nat}
      (run_bytes : fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.run
        (fictionet_codec.checksum.Internet.mk (CodecEffect.foldTo16Value total) none) payload =
        ok (n, sum1))
      (value_run : CodecEffect.InternetValueRun sum1 out w_val) :
      ComputedTailRun total payload out (1 + w_val)

/-- What a run of `datagram::computed` answers and the steps it takes. -/
inductive ComputedRun (addresses : datagram.Addresses) (octets : Slice U8) : U16 → Nat → Prop
  | mk {w0 w1 w2 total : U64} {payload : Slice U8} {out : U16} {w_pseudo w_tail : Nat}
      (words : ComputedWords octets (w0, w1, w2))
      (header_sum : ComputedHeaderSum addresses octets w0 w1 w2 total w_pseudo)
      (payload_slice : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) octets
        { start := udp.HEADER_LEN } = ok payload)
      (tail_run : ComputedTailRun total payload out w_tail) :
      ComputedRun addresses octets out (1 + w_pseudo + w_tail)

private theorem computed_word_det {octets : Slice U8} {idx0 idx1 : Usize} {v1 v2 : U64}
    (r1 : ComputedWord octets idx0 idx1 v1) (r2 : ComputedWord octets idx0 idx1 v2) : v1 = v2 := by
  match r1, r2 with
  | .mk (byte0 := h0a) (byte1 := h1a), .mk (byte0 := h0b) (byte1 := h1b) =>
    rw [h0a, Result.ok.injEq] at h0b
    rw [h1a, Result.ok.injEq] at h1b
    subst h0b
    subst h1b
    rfl

private theorem computed_words_det {octets : Slice U8} {p1 p2 : U64 × U64 × U64}
    (r1 : ComputedWords octets p1) (r2 : ComputedWords octets p2) : p1 = p2 := by
  match r1, r2 with
  | .mk (word0 := h0a) (word1 := h1a) (word2 := h2a),
    .mk (word0 := h0b) (word1 := h1b) (word2 := h2b) =>
    exact Prod.ext (computed_word_det h0a h0b)
      (Prod.ext (computed_word_det h1a h1b) (computed_word_det h2a h2b))

private theorem computed_header_sum_det {addresses : datagram.Addresses} {octets : Slice U8}
    {w0 w1 w2 t1 t2 : U64} {s1 s2 : Nat}
    (r1 : ComputedHeaderSum addresses octets w0 w1 w2 t1 s1)
    (r2 : ComputedHeaderSum addresses octets w0 w1 w2 t2 s2) : t1 = t2 ∧ s1 = s2 := by
  match r1, r2 with
  | .mk (pseudo_run := hp1) (add_w0 := h0a) (add_w1 := h1a) (add_w2 := h2a),
    .mk (pseudo_run := hp2) (add_w0 := h0b) (add_w1 := h1b) (add_w2 := h2b) =>
    obtain ⟨rfl, rfl⟩ := PseudoSumRun.det hp1 hp2
    rw [h0a, Result.ok.injEq] at h0b; subst h0b
    rw [h1a, Result.ok.injEq] at h1b; subst h1b
    rw [h2a, Result.ok.injEq] at h2b; subst h2b
    exact ⟨rfl, rfl⟩

private theorem computed_tail_det {total : U64} {payload : Slice U8} {o1 o2 : U16} {s1 s2 : Nat}
    (r1 : ComputedTailRun total payload o1 s1) (r2 : ComputedTailRun total payload o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1, r2 with
  | .mk (run_bytes := hr1) (value_run := hv1), .mk (run_bytes := hr2) (value_run := hv2) =>
    rw [hr1, Result.ok.injEq, Prod.mk.injEq] at hr2
    obtain ⟨_, rfl⟩ := hr2
    obtain ⟨rfl, rfl⟩ := CodecEffect.InternetValueRun.det hv1 hv2
    exact ⟨rfl, rfl⟩

/-- Every run of `datagram::computed` produces the same checksum and step count. -/
theorem ComputedRun.det {addresses : datagram.Addresses} {octets : Slice U8}
    {out1 out2 : U16} {s1 s2 : Nat}
    (r1 : ComputedRun addresses octets out1 s1) (r2 : ComputedRun addresses octets out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .mk (words := hw1) (header_sum := hs1) (payload_slice := hp1) (tail_run := ht1),
    .mk (words := hw2) (header_sum := hs2) (payload_slice := hp2) (tail_run := ht2) =>
    have hweq := computed_words_det hw1 hw2
    injection hweq with h0 hrest
    injection hrest with h1 h2
    subst h0 h1 h2
    obtain ⟨rfl, rfl⟩ := computed_header_sum_det hs1 hs2
    rw [hp1, Result.ok.injEq] at hp2
    subst hp2
    obtain ⟨rfl, rfl⟩ := computed_tail_det ht1 ht2
    exact ⟨rfl, rfl⟩

/-- Exact step count of `datagram::computed` from its inputs. -/
noncomputable def computedSteps (addresses : datagram.Addresses) (octets : Slice U8) : Nat :=
  open Classical in
  if h : ∃ out w, ComputedRun addresses octets out w then
    h.choose_spec.choose
  else 0

theorem computed_to_run {addresses : datagram.Addresses} {octets : Slice U8} {out : U16}
    (h : datagram.computed addresses octets = ok out) :
    ComputedRun addresses octets out (computedSteps addresses octets) := by
  have hrun : ∃ w, ComputedRun addresses octets out w := by
    unfold datagram.computed at h
    obtain ⟨b0, hb0, h1⟩ := Library.bind_ok_inv h
    obtain ⟨b1, hb1, h2⟩ := Library.bind_ok_inv h1
    simp only [lift, bind_ok] at h2
    obtain ⟨b2, hb2, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨b3, hb3, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨b4, hb4, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨b5, hb5, h6⟩ := Library.bind_ok_inv h5
    obtain ⟨pseudo, hp, h7⟩ := Library.bind_ok_inv h6
    have hrp := pseudo_sum_to_run hp
    obtain ⟨s1, hs1, h8⟩ := Library.bind_ok_inv h7
    obtain ⟨s2, hs2, h9⟩ := Library.bind_ok_inv h8
    obtain ⟨total, hs3, h10⟩ := Library.bind_ok_inv h9
    rw [CodecEffect.internet_of_total_eq, bind_ok] at h10
    obtain ⟨payload, hpay, h11⟩ := Library.bind_ok_inv h10
    obtain ⟨⟨n, sum1⟩, hrb, h12⟩ := Library.bind_ok_inv h11
    simp only [uncurry_apply_pair] at h12
    have hrv := CodecEffect.internet_value_to_run h12
    exact ⟨_, .mk (.mk (.mk hb0 hb1) (.mk hb2 hb3) (.mk hb4 hb5))
      (.mk hrp hs1 hs2 hs3) hpay (.mk hrb hrv)⟩
  obtain ⟨w, run⟩ := hrun
  have hst : computedSteps addresses octets = w := by
    unfold computedSteps
    have hex : ∃ o s, ComputedRun addresses octets o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (ComputedRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

private theorem computed_word_eval {octets : Slice U8} {idx0 idx1 : Usize} {w : U64} {α : Type}
    {f : U64 → Result α} (h : ComputedWord octets idx0 idx1 w) :
    (do
      let b0 ← Slice.index_usize octets idx0
      let b1 ← Slice.index_usize octets idx1
      let u ← lift (core.num.U16.from_be_bytes (Std.Array.make 2#usize [b0, b1]))
      let v ← lift (core.convert.num.FromU64U16.from u)
      f v) = f w := by
  match h with
  | .mk (byte0 := h0) (byte1 := h1) =>
    rw [h0, bind_ok, h1, bind_ok]
    simp only [lift, bind_ok]

private theorem computed_words_eval {octets : Slice U8} {w0 w1 w2 : U64} {α : Type}
    {f : U64 → U64 → U64 → Result α} (h : ComputedWords octets (w0, w1, w2)) :
    (do
      let b0 ← Slice.index_usize octets 0#usize
      let b1 ← Slice.index_usize octets 1#usize
      let u0 ← lift (core.num.U16.from_be_bytes (Std.Array.make 2#usize [b0, b1]))
      let v0 ← lift (core.convert.num.FromU64U16.from u0)
      let b2 ← Slice.index_usize octets 2#usize
      let b3 ← Slice.index_usize octets 3#usize
      let u1 ← lift (core.num.U16.from_be_bytes (Std.Array.make 2#usize [b2, b3]))
      let v1 ← lift (core.convert.num.FromU64U16.from u1)
      let b4 ← Slice.index_usize octets 4#usize
      let b5 ← Slice.index_usize octets 5#usize
      let u2 ← lift (core.num.U16.from_be_bytes (Std.Array.make 2#usize [b4, b5]))
      let v2 ← lift (core.convert.num.FromU64U16.from u2)
      f v0 v1 v2) = f w0 w1 w2 := by
  match h with
  | .mk (word0 := h0) (word1 := h1) (word2 := h2) =>
    exact Eq.trans (computed_word_eval h0)
      (Eq.trans (computed_word_eval h1) (computed_word_eval h2))

private theorem computed_header_sum_eval {addresses : datagram.Addresses} {octets : Slice U8}
    {w0 w1 w2 total : U64} {wp : Nat} {α : Type} {f : U64 → Result α}
    (h : ComputedHeaderSum addresses octets w0 w1 w2 total wp) :
    (do
      let i9 := Slice.len octets
      let i10 ← datagram.pseudo_sum addresses i9
      let i11 ← i10 + w0
      let i12 ← i11 + w1
      let i13 ← i12 + w2
      f i13) = f total := by
  match h with
  | .mk (pseudo_run := hrp) (add_w0 := h0) (add_w1 := h1) (add_w2 := h2) =>
    dsimp only
    rw [pseudo_sum_of_run hrp, bind_ok, h0, bind_ok, h1, bind_ok, h2, bind_ok]

private theorem computed_tail_eval {total : U64} {payload : Slice U8} {out : U16} {wt : Nat}
    (h : ComputedTailRun total payload out wt) :
    (do
      let (_, sum1) ←
        fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.run
          (fictionet_codec.checksum.Internet.mk (CodecEffect.foldTo16Value total) none) payload
      fictionet_codec.checksum.Internet.value sum1) = ok out := by
  match h with
  | .mk (run_bytes := hrb) (value_run := hrv) =>
    rw [hrb, bind_ok]
    simp only [uncurry_apply_pair]
    exact CodecEffect.internet_value_of_run hrv

theorem computed_of_run {addresses : datagram.Addresses} {octets : Slice U8}
    {out : U16} {steps : Nat} (run : ComputedRun addresses octets out steps) :
    datagram.computed addresses octets = ok out := by
  unfold datagram.computed
  match run with
  | .mk (words := hwords) (header_sum := hsum) (payload_slice := hpay) (tail_run := htail) =>
    refine Eq.trans (computed_words_eval hwords) (Eq.trans (computed_header_sum_eval hsum) ?_)
    rw [CodecEffect.internet_of_total_eq, bind_ok, hpay, bind_ok]
    exact computed_tail_eval htail

/-- `datagram::computed` returns `out` if and only if a `ComputedRun` yields `out`. -/
theorem computed_effect (addresses : datagram.Addresses) (octets : Slice U8) (out : U16) :
    datagram.computed addresses octets = ok out ↔
      ComputedRun addresses octets out (computedSteps addresses octets) :=
  ⟨computed_to_run, computed_of_run⟩

end ProtoUdpEffect
