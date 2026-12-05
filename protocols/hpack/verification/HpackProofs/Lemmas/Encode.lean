module

import all Aeneas.Std.Scalar.SaturatingOps
import all Aeneas.Data.List.List
import all Init.Data.List.Control
public import FictionetProtoHpack
public import HpackProtoSpec
public import PrefixIntProofs.Lemmas.Writer
public import HuffmanProofs.Lemmas.Slice

@[expose] public section

set_option autoImplicit false

/-! # The encoder: what `Representation::emitter` writes

`hpack::Representation::emitter` makes a `Put` for one representation, and
`hpack::Literal::emitter` one for a string literal. A literal's octets are a
span of the caller's input, written as they are with the `H` flag the
literal carries; the emitter adds the representation's pattern, its integer
fields (with prefix-int's `PutInteger`) and the string lengths. A span
marked Huffman coded that is no Huffman code is refused (`check_coding`,
with huffman's `decoded_len`).

The lemmas say what one `emit` call of each part writes (`Call`): the first
bytes of what it has left that fit the room, the rest of the room as it was.
`PutInteger` has the octets prefix-int's proofs give it (`bytesOf`), a plain
`huffman::Body` its bytes, and a fresh `Seq` its two parts in turn. From
those, a buffer that holds the whole encoding gets all of it from one call,
and those octets are what RFC 7541 Section 6 allows an encoder to send
(`Hpack.RepWire Hpack.anyInt`).

`Call` is the one-call half of `CodecMeaning.EmitStep`, and `room_eq`,
`putBytes_call` and `seq_call` follow `CodecMeaning`'s proofs of the same
facts. Codec's `meaning` package is not a dependency of this one: adding it
would change the Lake manifests of every package that builds HPACK's
proofs (HTTP/2, QPACK, the HTTP/2 engine). -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open PrefixIntRefines (oct bytesOf)

namespace HpackRefines

/-! ## Octets -/

theorem oct_inj {a b : U8} (h : oct a = oct b) : a = b := by
  have h1 := congrArg UInt8.toNat h
  rw [PrefixIntRefines.oct_toNat, PrefixIntRefines.oct_toNat] at h1
  exact UScalar.eq_of_val_eq h1

theorem octs_inj : ∀ {a b : List U8}, a.map oct = b.map oct → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [oct_inj h.1, octs_inj h.2]

theorem octs_surj : ∀ (l : List UInt8), ∃ W : List U8, W.map oct = l
  | [] => ⟨[], rfl⟩
  | b :: l => by
    obtain ⟨W, hW⟩ := octs_surj l
    refine ⟨⟨BitVec.ofNat 8 b.toNat⟩ :: W, ?_⟩
    simp only [List.map_cons, hW, List.cons.injEq, and_true]
    apply UInt8.toNat_inj.mp
    rw [PrefixIntRefines.oct_toNat]
    show (BitVec.ofNat 8 b.toNat).toNat = b.toNat
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt b.toNat_lt

/-! ## `PutInteger` writes its octets -/

theorem drop_set_of_lt : ∀ (l : List U8) (i n : Nat) (y : U8), i < n →
    (l.set i y).drop n = l.drop n
  | [], _, _, _, _ => by simp
  | _ :: _, _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ + 1, _, _ => by simp
  | _ :: xs, i + 1, n + 1, y, h => by
    simp only [List.set_cons_succ, List.drop_succ_cons]
    exact drop_set_of_lt xs i n y (by omega)

/-- Each pass of `PutInteger::emit`'s loop writes the writer's next octet at
the position it has reached and touches nothing else. -/
theorem putInteger_loop : ∀ (k : Nat) (e : fictionet_proto_prefix_int.prefix_int.PutInteger)
    (out : Slice U8) (written : Usize), written.val ≤ out.val.length →
    out.val.length - written.val = k →
    ∃ e' out' n,
      fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop
        e out written = ok (e', out', n) ∧ written.val ≤ n.val ∧ n.val ≤ out.val.length ∧
      ∃ Wp : List U8, out'.val = out.val.take written.val ++ Wp ++ out.val.drop n.val ∧
        Wp.length = n.val - written.val ∧ Wp.map oct ++ bytesOf e' = bytesOf e ∧
        (n.val < out.val.length → bytesOf e' = []) := by
  intro k
  induction k with
  | zero =>
    intro e out written hle hk
    rw [fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop]
    have : ¬ written < Slice.len out := by
      intro h
      have := (UScalar.lt_equiv _ _).mp h
      simp at this
      omega
    simp only [this, ↓reduceIte]
    refine ⟨e, out, written, rfl, Nat.le_refl _, hle, [], ?_, by simp, by simp,
      fun h => absurd h (by omega)⟩
    simp
  | succ k ih =>
    intro e out written hle hk
    have hlt : written.val < out.val.length := by omega
    rw [fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop]
    have hlt' : written < Slice.len out := by
      apply (UScalar.lt_equiv _ _).mpr; simpa using hlt
    obtain ⟨o, e1, hn, ho⟩ := PrefixIntRefines.next_spec e
    simp only [hlt', ↓reduceIte, hn, bind_ok]
    cases o with
    | none =>
      obtain ⟨h1, h2⟩ := ho
      refine ⟨e1, out, written, rfl, Nat.le_refl _, hle, [], by simp, by simp,
        by simp [h1, h2], fun _ => h2⟩
    | some y =>
      obtain ⟨s, hs, hsv⟩ := ok_of_spec (Slice.update_spec out written y (by simpa using hlt))
      obtain ⟨w1, hw1, hw1v⟩ := ok_of_spec (Usize.add_spec (x := written) (y := 1#usize)
        (by have := out.property; scalar_tac))
      have h1 : (1#usize).val = 1 := rfl
      rw [h1] at hw1v
      simp only [hw1, bind_ok]
      have hsval : s.val = out.val.set written.val y := by rw [hsv, Slice.set_val_eq]
      have hslen : s.val.length = out.val.length := by rw [hsval]; simp
      obtain ⟨e', out', n, hloop, hn1, hn2, Wp, hW, hWl, hWb, hdone⟩ :=
        ih e1 s w1 (by omega) (by omega)
      refine ⟨e', out', n, ?_, by omega, by omega, y :: Wp, ?_, ?_, ?_, ?_⟩
      · show (do let s ← out.update written y; fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop e1 s w1) = ok (e', out', n)
        rw [hs]; simp only [bind_ok]; exact hloop
      · rw [hW, hw1v, hsval, take_set_succ _ _ _ hlt,
          drop_set_of_lt _ _ _ _ (by omega)]
        simp
      · simp only [List.length_cons, hWl]; omega
      · simp only [List.map_cons, List.cons_append, hWb]
        exact ho.symm
      · intro h; exact hdone (by omega)

/-! ## One call -/

/-- One `emit` call from state `e`, which has `W` left to write: whatever the
room, it writes the first bytes of `W` that fit, leaves the rest of the room
as it was, and says it is done exactly when it wrote all of `W`. -/
def Call {S : Type} (I : fictionet_codec.emit.Emit S) (e : S) (W : List U8) : Prop :=
  ∀ out : Slice U8, ∃ (n : Usize) (done : Bool) (e' : S) (out' : Slice U8),
    I.emit e out = ok ((n, done), e', out') ∧
    n.val = min out.val.length W.length ∧
    out'.val = W.take n.val ++ out.val.drop n.val ∧
    (done = true ↔ n.val = W.length)

/-- A room that holds all of `W` gets all of it, and the call is done. -/
theorem Call.whole {S : Type} {I : fictionet_codec.emit.Emit S} {e : S} {W : List U8}
    (h : Call I e W) (out : Slice U8) (hroom : W.length ≤ out.val.length) :
    ∃ (n : Usize) (e' : S) (out' : Slice U8),
      I.emit e out = ok ((n, true), e', out') ∧ n.val = W.length ∧
      out'.val = W ++ out.val.drop W.length := by
  obtain ⟨n, done, e', out', h1, h2, h3, h4⟩ := h out
  have hn : n.val = W.length := by omega
  have hd : done = true := h4.mpr hn
  subst hd
  refine ⟨n, e', out', h1, hn, ?_⟩
  rw [h3, hn, List.take_length]

/-- `PutInteger` writes the octets prefix-int's proofs give it. -/
theorem putInteger_call (e : fictionet_proto_prefix_int.prefix_int.PutInteger) (W : List U8)
    (hW : W.map oct = bytesOf e) :
    Call fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit e W := by
  intro out
  obtain ⟨e', out', n, hloop, -, hn, Wp, hout, hlen, hb, hdone⟩ :=
    putInteger_loop _ e out 0#usize (by simp) rfl
  have hd : (core.option.Option.is_none e'.first && core.option.Option.is_none e'.rest) = true ↔
      bytesOf e' = [] := by
    rw [PrefixIntRefines.bytesOf_nil]
    cases e'.first <;> cases e'.rest <;> simp [core.option.Option.is_none]
  rw [← hW] at hb
  obtain ⟨a, b, hab, ha, hb2⟩ := List.map_eq_append_iff.mp hb.symm
  have haW : a = Wp := octs_inj ha
  subst haW hab
  have h0 : (0#usize : Usize).val = 0 := rfl
  rw [h0] at hlen hout
  simp only [List.take_zero, List.nil_append, Nat.sub_zero] at hout hlen
  have hbnil : bytesOf e' = [] ↔ b = [] := by
    rw [← hb2]; simp
  refine ⟨n, core.option.Option.is_none e'.first && core.option.Option.is_none e'.rest, e', out',
    ?_, ?_, ?_, ?_⟩
  · show fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit
      e out = _
    unfold fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit
    rw [hloop]; simp only [bind_ok]; rfl
  · simp only [List.length_append]
    by_cases hlt : n.val < out.val.length
    · have := hbnil.mp (hdone hlt)
      subst this
      simp only [List.length_nil, Nat.add_zero]
      omega
    · omega
  · rw [hout, List.take_left' (by omega)]
  · rw [hd, hbnil, List.length_append]
    constructor
    · intro h; subst h; simp; omega
    · intro h; exact List.eq_nil_of_length_eq_zero (by omega)

/-! ## The room after the bytes written -/

/-- `room out used`, with `used` at most the room's length: the bytes after
the first `used`, and putting a slice of the same length back after them.
(`CodecMeaning.room_eq`.) -/
theorem room_eq (out : Slice U8) (used : Usize) (h : used.val ≤ out.val.length) :
    ∃ rest back, fictionet_codec.emit.room out used = ok (rest, back) ∧
      rest.val = out.val.drop used.val ∧
      ∀ s1 : Slice U8, s1.val.length = rest.val.length →
        (back s1).val = out.val.take used.val ++ s1.val := by
  have hm : core.cmp.impls.OrdUsize.min used (Slice.len out) = used := by
    simp only [core.cmp.impls.OrdUsize.min]
    split <;> scalar_tac
  have hs : used ≤ out.length := by scalar_tac
  simp only [fictionet_codec.emit.room, lift, bind_ok, hm, core.slice.Slice.split_at_mut, hs,
    ↓reduceDIte]
  refine ⟨_, _, rfl, by simp, fun s1 hl => ?_⟩
  simp only at hl ⊢
  rw [dite_eq_left_of_eq_true]
  · simp
  · simp [List.splitAt_eq] at hl ⊢
    scalar_tac

/-! ## Strings: `PutBytes`, a plain `Body` and the literal's `Seq` -/

/-- `PutBytes` writes the bytes it has left. (`CodecMeaning.putBytes_writes`.) -/
theorem putBytes_call (e : fictionet_codec.emit.PutBytes) :
    Call fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit e e.rest.val := by
  intro out
  generalize hc : core.cmp.impls.OrdUsize.min (Slice.len e.rest) (Slice.len out) = c
  have hcv : c.val = min e.rest.val.length out.val.length := by rw [← hc]; simp
  have h1 : c.val ≤ e.rest.length := by scalar_tac
  have h2 : c.val ≤ out.length := by scalar_tac
  simp only [fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit, lift, bind_ok, hc,
    core.slice.Slice.get, core.slice.Slice.get_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get_mut,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get, h1, h2, ↓reduceIte,
    core.slice.Slice.copy_from_slice, core.slice.Slice.is_empty]
  simp only [uncurry_apply_pair]
  have hl : (Slice.from (List.slice 0 c.val out.val) (by scalar_tac) : Slice U8).len =
      (Slice.from (List.slice 0 c.val e.rest.val) (by scalar_tac) : Slice U8).len := by
    apply UScalar.eq_of_val_eq
    simp [List.slice]
    omega
  have hlen : (Slice.from (List.slice 0 c.val e.rest.val) (by scalar_tac) : Slice U8).length =
      c.val := by
    simp [List.slice]
    omega
  simp only [hl, ↓reduceIte, bind_ok, uncurry_apply_pair, hlen, ↓reduceDIte]
  refine ⟨c, _, _, _, rfl, by rw [hcv, Nat.min_comm], ?_, ?_⟩
  · simp only [Slice.from_val, List.setSlice!, List.slice, List.take_zero, List.nil_append,
      List.drop_zero, Nat.sub_zero, List.length_take, Nat.zero_add]
    rw [show min (min c.val e.rest.val.length) out.val.length = c.val by omega]
    simp
  · simp
    omega

/-- A plain `huffman::Body` writes the bytes its `PutBytes` has left. -/
theorem body_plain_call (pb : fictionet_codec.emit.PutBytes) :
    Call fictionet_proto_huffman.huffman.Body.Insts.Fictionet_codecEmitEmit (.Plain pb)
      pb.rest.val := by
  intro out
  obtain ⟨n, done, pb', out', h1, h2, h3, h4⟩ := putBytes_call pb out
  have h1' : fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit pb out =
      ok ((n, done), pb', out') := h1
  refine ⟨n, done, .Plain pb', out', ?_, h2, h3, h4⟩
  show fictionet_proto_huffman.huffman.Body.Insts.Fictionet_codecEmitEmit.emit (.Plain pb) out = _
  simp only [fictionet_proto_huffman.huffman.Body.Insts.Fictionet_codecEmitEmit.emit, h1',
    bind_ok]
  rfl

/-- A `Seq` that has not reached its second part writes its first part's
bytes and then its second's. (`CodecMeaning.seqLeft_step`.) -/
theorem seq_call {A B : Type} (IA : fictionet_codec.emit.Emit A) (IB : fictionet_codec.emit.Emit B)
    (s : fictionet_codec.parse.Seq A B) (hon : s.on_second = false) (WA WB : List U8)
    (ha : Call IA s.first WA) (hb : Call IB s.second WB) :
    Call (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit IA IB) s (WA ++ WB) := by
  intro out
  obtain ⟨c, d, t, out1, h1, h2, h3, h4⟩ := ha out
  have h1' : IA.emit s.first out = ok ((c, d), t, out1) := h1
  show ∃ n done e' out', fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit IA IB s out =
    ok ((n, done), e', out') ∧ _
  simp only [fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit, hon,
    Bool.false_eq_true, ↓reduceIte, h1', bind_ok, uncurry_apply_pair]
  cases d
  · have hc : c.val < WA.length := by
      have := h4.not.mp (by simp); omega
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨c, false, _, out1, rfl, by simp; omega, ?_, by simp; omega⟩
    rw [h3, List.take_append_of_le_length (by omega)]
  · have hc : c.val = WA.length := h4.mp rfl
    simp only [↓reduceIte]
    obtain ⟨rest, back, hr, hrv, hback⟩ := room_eq out1 c (by rw [h3]; simp; omega)
    obtain ⟨c1, d1, t1, s1, g1, g2, g3, g4⟩ := hb rest
    have g1' : IB.emit s.second rest = ok ((c1, d1), t1, s1) := g1
    have hrl : rest.val.length = out.val.length - WA.length := by
      rw [hrv, h3]; simp; omega
    have hsum : (core.num.Usize.saturating_add c c1).val = c.val + c1.val := by
      rw [usize_sat_add_val]
      have : c.val + c1.val ≤ out.val.length := by omega
      have := out.property
      omega
    simp only [hr, bind_ok, g1', uncurry_apply_pair, lift]
    refine ⟨_, d1, _, _, rfl, by rw [hsum]; simp; omega, ?_, ?_⟩
    · have hA : out1.val.take c.val = WA := by rw [h3, hc]; simp
      have hR : rest.val = out.val.drop WA.length := by rw [hrv, h3, hc]; simp
      rw [hback s1 (by rw [g3]; simp; omega), hsum, g3, hA, hR, hc, List.drop_drop,
        List.take_length_add_append, List.append_assoc]
    · rw [hsum, g4, List.length_append]; omega

/-- The emitter type of a string literal. -/
abbrev TextI := fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
  fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit
  fictionet_proto_huffman.huffman.Body.Insts.Fictionet_codecEmitEmit

/-- The 7-bit prefix of a string length (RFC 7541 Section 5.2). -/
def N7 : PrefixInt.PrefixSize := ⟨7, by decide, by decide⟩

/-- A slice's length fits a `u64`, on either platform width. -/
theorem len_le_u64 (d : Slice U8) : d.val.length ≤ 2 ^ 64 - 1 := by
  have h1 : d.val.length ≤ Usize.max := d.property
  have hu : Usize.max ≤ U64.max := by
    rcases Usize.bounds_eq with e | e
    · rw [e]; simp [U32.max_eq, U64.max_eq]
    · rw [e]
  have h2 : U64.max = 2 ^ 64 - 1 := by simp [U64.max_eq]
  omega

/-! ## Refusing a span marked Huffman coded that is no Huffman code -/

/-- Why `Literal::emitter` refuses the span `d` of `l`: it is marked Huffman
coded and either no string has it as its Huffman code (RFC 7541 Section
5.2), or it is longer than half of `usize` (no Rust slice is). -/
def Refused (l : hpack.Literal) (d : Slice U8) (e : hpack.Error) : Prop :=
  l.huffman = true ∧ ((e = .Huffman ∧ ∀ s, ¬ Hpack.HuffDecodes (d.val.map oct) s) ∨
    (e = .TooLong ∧ Usize.max < 2 * d.val.length))

/-- `check_coding`: a span not marked Huffman coded passes; a marked one
passes exactly when it is the Huffman code of some string. -/
theorem check_coding_spec (l : hpack.Literal) (d : Slice U8) :
    ∃ r, hpack.check_coding l.huffman d = ok r ∧
      match r with
      | .Ok _ => l.huffman = true → ∃ s, Hpack.HuffDecodes (d.val.map oct) s
      | .Err e => Refused l d e := by
  cases hh : l.huffman with
  | false => exact ⟨.Ok (), rfl, fun h => absurd h (by simp)⟩
  | true =>
    obtain ⟨limit, hlimit, hlimitv⟩ := ok_of_spec (Usize.div_spec
      (x := core.num.Usize.MAX) (y := 2#usize) (by decide))
    have hlimitv' : limit.val = Usize.max / 2 := hlimitv
    simp only [hpack.check_coding, ↓reduceIte, hlimit, bind_ok]
    by_cases hsmall : d.val.length ≤ Usize.max / 2
    · have hcmp : ¬ Slice.len d > limit := by scalar_tac
      simp only [hcmp, ↓reduceIte]
      obtain ⟨r, hr, hcase⟩ := HuffmanRefines.decoded_len_decodeWith d (by omega)
      rw [hr, bind_ok]
      rcases hcase with ⟨n, out, rfl, -, hdw⟩ | ⟨e, rfl, hdw⟩
      · exact ⟨_, rfl, fun _ => ⟨out, (HuffmanRefines.decode_obligation _ out).mp hdw⟩⟩
      · refine ⟨_, rfl, hh, Or.inl ⟨rfl, fun s hs => ?_⟩⟩
        have hok := (HuffmanRefines.decode_obligation (HuffmanRefines.octsOf d.val) s).mpr hs
        rw [hdw] at hok
        cases hok
    · have hcmp : Slice.len d > limit := by scalar_tac
      simp only [hcmp, ↓reduceIte]
      exact ⟨_, rfl, hh, Or.inr ⟨rfl, by omega⟩⟩

/-- `Literal::emitter` for a span inside the input: the string length with
the literal's `H` flag, as prefix-int's encoder writes it, then the span's
bytes. -/
theorem literal_emitter_spec (l : hpack.Literal) (input d : Slice U8)
    (hd : fictionet_codec.parse.Span.of l.value input = ok (some d))
    (hcc : hpack.check_coding l.huffman d = ok (.Ok ())) :
    ∃ s W, hpack.Literal.emitter l input = ok (.Ok s) ∧ Call TextI s W ∧
      ∃ hdr, W = hdr ++ d.val ∧
        hdr.map oct = PrefixInt.rfcEncode N7 (if l.huffman then 1 else 0) d.val.length := by
  have hl64 := len_le_u64 d
  have hdl : d.length = d.val.length := rfl
  have hc128 : (UScalar.cast .U128 (Slice.len d)).val = d.val.length := by
    rw [UScalar.cast_val_eq, Slice.len_val, hdl]
    exact Nat.mod_eq_of_lt (by have : (2 : Nat) ^ UScalarTy.U128.numBits = 2 ^ 128 := rfl; omega)
  have hmax : (core.convert.num.FromU128U64.from core.num.U64.MAX).val = 2 ^ 64 - 1 := by
    rw [core.convert.num.FromU128U64.from_val_eq]; rfl
  have hnot : ¬ (UScalar.cast .U128 (Slice.len d) > core.convert.num.FromU128U64.from
      core.num.U64.MAX) := by
    intro h
    have := (UScalar.lt_equiv _ _).mp h
    omega
  have hc64 : (UScalar.cast .U64 (Slice.len d)).val = d.val.length := by
    rw [UScalar.cast_val_eq, Slice.len_val, hdl]
    exact Nat.mod_eq_of_lt (by have : (2 : Nat) ^ UScalarTy.U64.numBits = 2 ^ 64 := rfl; omega)
  have hflag : ∀ f : U8, f = (if l.huffman then 128#u8 else 0#u8) →
      f.val % 2 ^ N7.n = 0 ∧ f.val / 2 ^ N7.n = if l.huffman then 1 else 0 := by
    intro f hf; subst hf; cases l.huffman <;> decide
  obtain ⟨-, hgood⟩ := PrefixIntRefines.encode_refines N7 7#u8 rfl
    (if l.huffman then 128#u8 else 0#u8) (UScalar.cast .U64 (Slice.len d))
  obtain ⟨hf0, hfv⟩ := hflag _ rfl
  obtain ⟨e, he, -, -, hb⟩ := hgood hf0
  rw [hfv, hc64] at hb
  obtain ⟨Wh, hWh⟩ := octs_surj (bytesOf e)
  refine ⟨⟨e, .Plain ⟨d⟩, false, false, false⟩, Wh ++ d.val, ?_,
    seq_call _ _ _ rfl _ _ (putInteger_call e Wh hWh) (body_plain_call ⟨d⟩),
    Wh, rfl, by rw [hWh, hb]⟩
  unfold hpack.Literal.emitter
  simp only [hd, bind_ok, core.option.Option.ok_or, Library.result_branch_ok, lift, hnot,
    ↓reduceIte, hcc]
  have hif : (if l.huffman = true then ok 128#u8 else ok 0#u8 : Result U8) =
      ok (if l.huffman then 128#u8 else 0#u8) := by
    cases l.huffman <;> rfl
  rw [hif, bind_ok, he]
  simp only [Library.result_branch_ok, bind_ok, fictionet_codec.emit.PutBytes.new,
    fictionet_codec.parse.Seq.new]

/-! ## The octets on the RFC side -/

theorem intIn_rfcEncode (N : PrefixInt.PrefixSize) (u : Hpack.IntUse) (flags v : Nat)
    (hf : PrefixInt.FlagsFit N flags) :
    Hpack.IntIn Hpack.anyInt u N.n flags v (PrefixInt.rfcEncode N flags v) :=
  ⟨(PrefixInt.encoderMayAt_iff N _ _ _).mpr (PrefixInt.rfcEncode_allowed N _ _ hf).1, trivial⟩

/-- RFC 7541 Section 5.2 for an emitted literal: the length with its `H` flag,
then the data, which is the string itself or its Huffman encoding. -/
theorem strWire_emitted (h : Bool) (hdr data s : List UInt8)
    (hh : hdr = PrefixInt.rfcEncode N7 (if h then 1 else 0) data.length)
    (hs : if h then Hpack.HuffDecodes data s else data = s) :
    Hpack.StrWire Hpack.anyInt s (hdr ++ data) := by
  refine ⟨h, data.length, hdr, data, rfl, ?_, rfl, hs⟩
  rw [hh]
  exact intIn_rfcEncode N7 .stringLength _ _ (by unfold PrefixInt.FlagsFit; cases h <;> decide)

/-! ## `Put`: a whole representation in one call -/

abbrev PutI := fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit

/-- What one call of `Put::emit` writes, given a room for all of `W`: all of
`W`, and the rest of the room as it was. -/
def PutWhole (p : hpack.Put) (W : List U8) : Prop :=
  ∀ out : Slice U8, W.length ≤ out.val.length →
    ∃ (n : Usize) (p' : hpack.Put) (out' : Slice U8),
      hpack.Put.Insts.Fictionet_codecEmitEmit.emit p out = ok ((n, true), p', out') ∧
      n.val = W.length ∧ out'.val = W ++ out.val.drop W.length

theorem sat_add_val (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    (core.num.Usize.saturating_add a b).val = a.val + b.val := by
  rw [usize_sat_add_val]; omega

theorem put_indexed_whole (q : fictionet_proto_prefix_int.prefix_int.PutInteger) (W : List U8)
    (h : Call PutI q W) : PutWhole (.Indexed q) W := by
  intro out hroom
  obtain ⟨n, q', out', h1, hn, ho⟩ := h.whole out hroom
  have h1' : fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit
      q out = ok ((n, true), q', out') := h1
  refine ⟨n, .Indexed q', out', ?_, hn, ho⟩
  simp only [hpack.Put.Insts.Fictionet_codecEmitEmit.emit, h1', bind_ok]
  rfl

theorem put_sizeUpdate_whole (q : fictionet_proto_prefix_int.prefix_int.PutInteger)
    (W : List U8) (h : Call PutI q W) : PutWhole (.SizeUpdate q) W := by
  intro out hroom
  obtain ⟨n, q', out', h1, hn, ho⟩ := h.whole out hroom
  have h1' : fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit
      q out = ok ((n, true), q', out') := h1
  refine ⟨n, .SizeUpdate q', out', ?_, hn, ho⟩
  simp only [hpack.Put.Insts.Fictionet_codecEmitEmit.emit, h1', bind_ok]
  rfl

theorem put_end_whole : PutWhole .End [] := by
  intro out _
  exact ⟨0#usize, .End, out, rfl, rfl, by simp⟩

/-- A literal with an indexed name: the index, then the value. -/
theorem put_literal_none_whole (q : fictionet_proto_prefix_int.prefix_int.PutInteger)
    (v : fictionet_codec.parse.Seq fictionet_proto_prefix_int.prefix_int.PutInteger
      fictionet_proto_huffman.huffman.Body) (Wi Wv : List U8)
    (hi : Call PutI q Wi) (hv : Call TextI v Wv) : PutWhole (.Literal q none v) (Wi ++ Wv) := by
  intro out hroom
  simp only [List.length_append] at hroom
  have hmax : out.val.length ≤ Usize.max := out.property
  obtain ⟨n1, q1, out1, h1, hn1, ho1⟩ := hi.whole out (by omega)
  have h1' : fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit
      q out = ok ((n1, true), q1, out1) := h1
  have hl1 : out1.val.length = out.val.length := by rw [ho1]; simp; omega
  obtain ⟨rest, back, hr, hrv, hback⟩ := room_eq out1 n1 (by omega)
  have hrl : rest.val.length = out.val.length - Wi.length := by rw [hrv]; simp; omega
  obtain ⟨c, v', s3, g1, gc, g3⟩ := hv.whole rest (by omega)
  have g1' : fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit PutI
      fictionet_proto_huffman.huffman.Body.Insts.Fictionet_codecEmitEmit v rest =
      ok ((c, true), v', s3) := g1
  have hsum := sat_add_val n1 c (by omega)
  simp only [hpack.Put.Insts.Fictionet_codecEmitEmit.emit, h1', bind_ok, ↓reduceIte, hr,
    uncurry_apply_pair, g1', lift]
  refine ⟨_, _, _, rfl, by rw [hsum, hn1, gc, List.length_append], ?_⟩
  have hw : out1.val.take n1.val = Wi := by rw [ho1, hn1]; exact List.take_left' rfl
  rw [hback s3 (by rw [g3]; simp; omega), hw, g3, hrv, ho1, hn1, List.drop_left' rfl,
    List.drop_drop, List.length_append]
  simp only [List.append_assoc]

/-- A literal with a literal name: the index 0, the name, then the value. -/
theorem put_literal_some_whole (q : fictionet_proto_prefix_int.prefix_int.PutInteger)
    (nm v : fictionet_codec.parse.Seq fictionet_proto_prefix_int.prefix_int.PutInteger
      fictionet_proto_huffman.huffman.Body) (Wi Wn Wv : List U8)
    (hi : Call PutI q Wi) (hn : Call TextI nm Wn) (hv : Call TextI v Wv) :
    PutWhole (.Literal q (some nm) v) (Wi ++ Wn ++ Wv) := by
  intro out hroom
  simp only [List.length_append] at hroom
  have hmax : out.val.length ≤ Usize.max := out.property
  obtain ⟨n1, q1, out1, h1, hn1, ho1⟩ := hi.whole out (by omega)
  have h1' : fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit
      q out = ok ((n1, true), q1, out1) := h1
  have hl1 : out1.val.length = out.val.length := by rw [ho1]; simp; omega
  obtain ⟨rest, back, hr, hrv, hback⟩ := room_eq out1 n1 (by omega)
  have hrl : rest.val.length = out.val.length - Wi.length := by rw [hrv]; simp; omega
  obtain ⟨c, nm', s3, g1, gc, g3⟩ := hn.whole rest (by omega)
  have g1' : fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit PutI
      fictionet_proto_huffman.huffman.Body.Insts.Fictionet_codecEmitEmit nm rest =
      ok ((c, true), nm', s3) := g1
  have hsum := sat_add_val n1 c (by omega)
  have ho2 : (back s3).val = Wi ++ (Wn ++ rest.val.drop Wn.length) := by
    rw [hback s3 (by rw [g3]; simp; omega), hn1, g3, ho1]
    simp
  have hl2 : (back s3).val.length = out.val.length := by
    rw [ho2]; simp; omega
  obtain ⟨rest2, back1, hr2, hrv2, hback1⟩ :=
    room_eq (back s3) (core.num.Usize.saturating_add n1 c) (by rw [hsum]; omega)
  have hrl2 : rest2.val.length = out.val.length - Wi.length - Wn.length := by
    rw [hrv2, hsum]; simp; omega
  obtain ⟨c1, v', s7, k1, kc, k3⟩ := hv.whole rest2 (by omega)
  have k1' : fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit PutI
      fictionet_proto_huffman.huffman.Body.Insts.Fictionet_codecEmitEmit v rest2 =
      ok ((c1, true), v', s7) := k1
  have hsum2 := sat_add_val (core.num.Usize.saturating_add n1 c) c1 (by rw [hsum]; omega)
  simp only [hpack.Put.Insts.Fictionet_codecEmitEmit.emit, h1', bind_ok, ↓reduceIte, hr,
    uncurry_apply_pair, g1', lift, hr2, k1']
  refine ⟨_, _, _, rfl, by rw [hsum2, hsum, hn1, gc, kc]; simp only [List.length_append], ?_⟩
  have hw : (Wi ++ (Wn ++ rest.val.drop Wn.length)).take (Wi.length + Wn.length) = Wi ++ Wn := by
    rw [← List.append_assoc]; exact List.take_left' (by simp)
  have hr2 : rest2.val = rest.val.drop (Wn.length) := by
    rw [hrv2, hsum, ho2, hn1, gc, ← List.append_assoc, List.drop_left' (by simp)]
  rw [hback1 s7 (by rw [k3]; simp; omega), ho2, hsum, hn1, gc, hw, k3, hr2, hrv, ho1, hn1,
    List.drop_left' rfl, List.drop_drop, List.drop_drop]
  simp only [List.append_assoc, List.length_append]

/-! ## The integer fields -/

/-- Prefix sizes of the representations: 4, 5 and 6 bits (RFC 7541 Section 6). -/
def N4 : PrefixInt.PrefixSize := ⟨4, by decide, by decide⟩
def N6 : PrefixInt.PrefixSize := ⟨6, by decide, by decide⟩

/-- `PutInteger::new` at prefix `N` with the representation's bits `flags`:
an emitter whose octets are the RFC's encoding. -/
theorem putInteger_new (N : PrefixInt.PrefixSize) (p flags : U8) (hp : p.val = N.n)
    (hf : flags.val % 2 ^ N.n = 0) (v : U64) :
    ∃ q W, fictionet_proto_prefix_int.prefix_int.PutInteger.new p flags v = ok (.Ok q) ∧
      Call PutI q W ∧ W.map oct = PrefixInt.rfcEncode N (flags.val / 2 ^ N.n) v.val := by
  obtain ⟨-, hgood⟩ := PrefixIntRefines.encode_refines N p hp flags v
  obtain ⟨q, hq, -, -, hb⟩ := hgood hf
  obtain ⟨W, hW⟩ := octs_surj (bytesOf q)
  exact ⟨q, W, hq, putInteger_call q W hW, by rw [hW, hb]⟩

/-- The RFC's literal form of a translated `Indexing`. -/
def litKindOf : hpack.Indexing → Hpack.LitKind
  | .Incremental => .incremental
  | .Without => .withoutIndexing
  | .Never => .neverIndexed

theorem indexing_prefix (ix : hpack.Indexing) :
    ∃ (N : PrefixInt.PrefixSize) (p f : U8), hpack.Indexing.prefix ix = ok (p, f) ∧
      p.val = N.n ∧ f.val % 2 ^ N.n = 0 ∧ N.n = (litKindOf ix).prefixBits ∧
      f.val / 2 ^ N.n = (litKindOf ix).pattern ∧ PrefixInt.FlagsFit N (litKindOf ix).pattern := by
  cases ix
  · exact ⟨N6, 6#u8, 64#u8, rfl, rfl, by decide, rfl, by decide,
    by unfold PrefixInt.FlagsFit; decide⟩
  · exact ⟨N4, 4#u8, 0#u8, rfl, rfl, by decide, rfl, by decide,
    by unfold PrefixInt.FlagsFit; decide⟩
  · exact ⟨N4, 4#u8, 16#u8, rfl, rfl, by decide, rfl, by decide,
    by unfold PrefixInt.FlagsFit; decide⟩

/-- The string a literal's bytes stand for: the bytes themselves, or what
their Huffman code decodes to. -/
def StrOf (l : hpack.Literal) (d : Slice U8) (s : List UInt8) : Prop :=
  if l.huffman then Hpack.HuffDecodes (d.val.map oct) s else d.val.map oct = s

/-- `Literal::emitter` gives `check_coding`'s refusal. -/
theorem literal_emitter_refused (l : hpack.Literal) (input d : Slice U8)
    (hd : fictionet_codec.parse.Span.of l.value input = ok (some d)) (e : hpack.Error)
    (hcc : hpack.check_coding l.huffman d = ok (.Err e)) :
    hpack.Literal.emitter l input = ok (.Err e) := by
  have hl64 := len_le_u64 d
  have hdl : d.length = d.val.length := rfl
  have hc128 : (UScalar.cast .U128 (Slice.len d)).val = d.val.length := by
    rw [UScalar.cast_val_eq, Slice.len_val, hdl]
    exact Nat.mod_eq_of_lt (by have : (2 : Nat) ^ UScalarTy.U128.numBits = 2 ^ 128 := rfl; omega)
  have hmax : (core.convert.num.FromU128U64.from core.num.U64.MAX).val = 2 ^ 64 - 1 := by
    rw [core.convert.num.FromU128U64.from_val_eq]; rfl
  have hnot : ¬ (UScalar.cast .U128 (Slice.len d) > core.convert.num.FromU128U64.from
      core.num.U64.MAX) := by
    intro h
    have := (UScalar.lt_equiv _ _).mp h
    omega
  unfold hpack.Literal.emitter
  simp only [hd, bind_ok, core.option.Option.ok_or, Library.result_branch_ok, lift, hnot,
    ↓reduceIte, hcc, Library.result_branch_err, Library.result_residual_same]

/-- What `Literal::emitter` gives for a span `d` inside the input: an
emitter of a string literal RFC 7541 Section 5.2 allows for every string the
span stands for, of which there is one; or the refusal of a span marked
Huffman coded that is no Huffman code. -/
def LitOut (l : hpack.Literal) (d : Slice U8) :
    core.result.Result (fictionet_codec.parse.Seq fictionet_proto_prefix_int.prefix_int.PutInteger
      fictionet_proto_huffman.huffman.Body) hpack.Error → Prop
  | .Ok s => ∃ W, Call TextI s W ∧
      (l.huffman = true → ∃ str, Hpack.HuffDecodes (d.val.map oct) str) ∧
      ∀ str, StrOf l d str → Hpack.StrWire Hpack.anyInt str (W.map oct)
  | .Err e => Refused l d e

theorem literal_result (l : hpack.Literal) (input d : Slice U8)
    (hd : fictionet_codec.parse.Span.of l.value input = ok (some d)) :
    ∃ r, hpack.Literal.emitter l input = ok r ∧ LitOut l d r := by
  obtain ⟨c, hc, hcase⟩ := check_coding_spec l d
  cases c with
  | Ok u =>
    cases u
    obtain ⟨s, W, he, hcall, hdr, rfl, hh⟩ := literal_emitter_spec l input d hd hc
    refine ⟨.Ok s, he, _, hcall, hcase, fun str hs => ?_⟩
    rw [List.map_append]
    exact strWire_emitted l.huffman _ _ str (by rw [hh, List.length_map]) hs
  | Err e => exact ⟨.Err e, literal_emitter_refused l input d hd e hc, hcase⟩

/-! ## What the emitter does for each representation -/

/-- The Rust's literal as the RFC's string, written out as in the top
theorems' statements. -/
theorem strOf_iff (l : hpack.Literal) (d : Slice U8) (s : List UInt8) :
    StrOf l d s ↔ (if l.huffman then Hpack.HuffDecodes (d.val.map fun b => UInt8.ofNat b.val) s
      else (d.val.map fun b => UInt8.ofNat b.val) = s) := Iff.rfl

theorem indexed_emits (i : U64) (input : Slice U8) (h0 : i.val ≠ 0) :
    ∃ p W, hpack.Representation.emitter (.Indexed i) input = ok (.Ok p) ∧ PutWhole p W ∧
      Hpack.RepWire Hpack.anyInt (.indexed i.val) (W.map oct) := by
  obtain ⟨q, W, hq, hc, hW⟩ := putInteger_new N7 7#u8 128#u8 rfl (by decide) i
  refine ⟨.Indexed q, W, ?_, put_indexed_whole q W hc, h0, ?_⟩
  · have hi : i ≠ 0#u64 := fun h => h0 (by rw [h]; rfl)
    simp only [hpack.Representation.emitter]
    split
    · exact absurd rfl hi
    · rw [hq]; simp only [bind_ok, Library.result_branch_ok]
  · rw [hW]
    exact intIn_rfcEncode N7 .fieldIndex 1 i.val (by unfold PrefixInt.FlagsFit; decide)

theorem sizeUpdate_emits (m : U64) (input : Slice U8) :
    ∃ p W, hpack.Representation.emitter (.SizeUpdate m) input = ok (.Ok p) ∧ PutWhole p W ∧
      Hpack.RepWire Hpack.anyInt (.sizeUpdate m.val) (W.map oct) := by
  obtain ⟨q, W, hq, hc, hW⟩ := putInteger_new PrefixInt.N5 5#u8 32#u8 rfl (by decide) m
  refine ⟨.SizeUpdate q, W, ?_, put_sizeUpdate_whole q W hc, ?_⟩
  · simp only [hpack.Representation.emitter, hq, bind_ok, Library.result_branch_ok]
  · rw [hW]
    exact intIn_rfcEncode PrefixInt.N5 .maxSize 1 m.val (by unfold PrefixInt.FlagsFit; decide)

theorem literal_index_emits (i : U64) (v : hpack.Literal) (ix : hpack.Indexing)
    (input dv : Slice U8) (hdv : fictionet_codec.parse.Span.of v.value input = ok (some dv))
    (h0 : i.val ≠ 0) :
    ∃ r, hpack.Representation.emitter (.Literal (.Index i) v ix) input = ok r ∧
      match r with
      | .Ok p => ∃ W, PutWhole p W ∧
          (v.huffman = true → ∃ sv, Hpack.HuffDecodes (dv.val.map oct) sv) ∧
          ∀ sv, StrOf v dv sv →
            Hpack.RepWire Hpack.anyInt (.literal (litKindOf ix) (.index i.val) sv) (W.map oct)
      | .Err e => Refused v dv e := by
  obtain ⟨N, pf, fl, hpre, hpn, hfm, hbits, hpat, hfit⟩ := indexing_prefix ix
  obtain ⟨q, Wi, hq, hc, hWi⟩ := putInteger_new N pf fl hpn hfm i
  obtain ⟨rv, hev, hout⟩ := literal_result v input dv hdv
  have hi : i ≠ 0#u64 := fun h => h0 (by rw [h]; rfl)
  cases rv with
  | Ok s =>
    obtain ⟨Wv, hcv, hcodes, hstr⟩ := hout
    refine ⟨.Ok (.Literal q none s), ?_, Wi ++ Wv, put_literal_none_whole q s Wi Wv hc hcv,
      hcodes, fun sv hsv => ⟨h0, Wi.map oct, Wv.map oct, List.map_append, ?_, hstr sv hsv⟩⟩
    · simp only [hpack.Representation.emitter, hpre, bind_ok, uncurry_apply_pair]
      split
      · exact absurd rfl hi
      · rw [hq]; simp only [bind_ok, Library.result_branch_ok, hev]
    · rw [hWi, hpat, ← hbits]
      exact intIn_rfcEncode N .nameIndex _ i.val (hpat ▸ hfit)
  | Err e =>
    refine ⟨.Err e, ?_, hout⟩
    simp only [hpack.Representation.emitter, hpre, bind_ok, uncurry_apply_pair]
    split
    · exact absurd rfl hi
    · rw [hq]
      simp only [bind_ok, Library.result_branch_ok, hev, Library.result_branch_err,
        Library.result_residual_same]

theorem literal_literal_emits (n v : hpack.Literal) (ix : hpack.Indexing)
    (input dn dv : Slice U8) (hdn : fictionet_codec.parse.Span.of n.value input = ok (some dn))
    (hdv : fictionet_codec.parse.Span.of v.value input = ok (some dv)) :
    ∃ r, hpack.Representation.emitter (.Literal (.Literal n) v ix) input = ok r ∧
      match r with
      | .Ok p => ∃ W, PutWhole p W ∧
          (n.huffman = true → ∃ sn, Hpack.HuffDecodes (dn.val.map oct) sn) ∧
          (v.huffman = true → ∃ sv, Hpack.HuffDecodes (dv.val.map oct) sv) ∧
          ∀ sn sv, StrOf n dn sn → StrOf v dv sv →
            Hpack.RepWire Hpack.anyInt (.literal (litKindOf ix) (.literal sn) sv) (W.map oct)
      | .Err e => Refused n dn e ∨ Refused v dv e := by
  obtain ⟨N, pf, fl, hpre, hpn, hfm, hbits, hpat, hfit⟩ := indexing_prefix ix
  obtain ⟨q, Wi, hq, hc, hWi⟩ := putInteger_new N pf fl hpn hfm 0#u64
  obtain ⟨rn, hen, houtn⟩ := literal_result n input dn hdn
  obtain ⟨rv, hev, houtv⟩ := literal_result v input dv hdv
  cases rn with
  | Err e =>
    refine ⟨.Err e, ?_, Or.inl houtn⟩
    simp only [hpack.Representation.emitter, hpre, bind_ok, hen, Library.result_branch_err,
      Library.result_residual_same, uncurry_apply_pair]
  | Ok sn' =>
    obtain ⟨Wn, hcn, hcodesn, hstrn⟩ := houtn
    cases rv with
    | Err e =>
      refine ⟨.Err e, ?_, Or.inr houtv⟩
      simp only [hpack.Representation.emitter, hpre, bind_ok, hen, Library.result_branch_ok,
        uncurry_apply_pair, hq, hev, Library.result_branch_err, Library.result_residual_same]
    | Ok sv' =>
      obtain ⟨Wv, hcv, hcodesv, hstrv⟩ := houtv
      refine ⟨.Ok (.Literal q (some sn') sv'), ?_, Wi ++ Wn ++ Wv,
        put_literal_some_whole q sn' sv' Wi Wn Wv hc hcn hcv, hcodesn, hcodesv,
        fun sn sv hsn hsv => ⟨Wi.map oct, Wn.map oct, Wv.map oct, by simp, ?_, hstrn sn hsn,
          hstrv sv hsv⟩⟩
      · simp only [hpack.Representation.emitter, hpre, bind_ok, hen, Library.result_branch_ok,
          uncurry_apply_pair, hq, hev]
      · rw [hWi, hpat, ← hbits]
        exact intIn_rfcEncode N .nameIndex _ 0 (hpat ▸ hfit)

/-! ## The top theorems -/

/-- RFC 7541 Section 6 for the encoder: `Representation::emitter`, and one
`Put::emit` call with room for the whole encoding, write a representation
the RFC allows an encoder to send (`Hpack.RepWire Hpack.anyInt`), and leave
the rest of the room as it was: an indexed field (refused for index 0,
which the RFC reserves), a size update, or a literal of the form the Rust
names, with an indexed name (refused for index 0) or a literal one. A
literal's strings are spans of `input`, written with the `H` flag the
literal carries. A span marked Huffman coded is the Huffman code of some
string (RFC 7541 Section 5.2), or the emitter refuses it: with
`Error::Huffman` when no string has it as its code, with `Error::TooLong`
when it is longer than half of `usize` (no Rust slice is). The octets stand
for every string the spans stand for (the span itself, or what its Huffman
code decodes to). The end of a block writes nothing. -/
theorem encode_rfc (r : hpack.Representation) (input : Slice U8) :
    match r with
    | .Indexed i =>
      (i.val = 0 → hpack.Representation.emitter (.Indexed i) input = ok (.Err .Index)) ∧
      (i.val ≠ 0 → ∃ (p : hpack.Put) (W : List U8),
        hpack.Representation.emitter (.Indexed i) input = ok (.Ok p) ∧
        (∀ out : Slice U8, W.length ≤ out.val.length → ∃ n p' out',
          hpack.Put.Insts.Fictionet_codecEmitEmit.emit p out = ok ((n, true), p', out') ∧
          n.val = W.length ∧ out'.val = W ++ out.val.drop W.length) ∧
        Hpack.RepWire Hpack.anyInt (.indexed i.val) (W.map fun b => UInt8.ofNat b.val))
    | .SizeUpdate m => ∃ (p : hpack.Put) (W : List U8),
        hpack.Representation.emitter (.SizeUpdate m) input = ok (.Ok p) ∧
        (∀ out : Slice U8, W.length ≤ out.val.length → ∃ n p' out',
          hpack.Put.Insts.Fictionet_codecEmitEmit.emit p out = ok ((n, true), p', out') ∧
          n.val = W.length ∧ out'.val = W ++ out.val.drop W.length) ∧
        Hpack.RepWire Hpack.anyInt (.sizeUpdate m.val) (W.map fun b => UInt8.ofNat b.val)
    | .Literal (.Index i) v ix => ∀ dv : Slice U8,
        fictionet_codec.parse.Span.of v.value input = ok (some dv) →
      (i.val = 0 →
        hpack.Representation.emitter (.Literal (.Index i) v ix) input = ok (.Err .Index)) ∧
      (i.val ≠ 0 → ∃ r,
        hpack.Representation.emitter (.Literal (.Index i) v ix) input = ok r ∧
        match r with
        | .Ok p => ∃ W : List U8,
          (∀ out : Slice U8, W.length ≤ out.val.length → ∃ n p' out',
            hpack.Put.Insts.Fictionet_codecEmitEmit.emit p out = ok ((n, true), p', out') ∧
            n.val = W.length ∧ out'.val = W ++ out.val.drop W.length) ∧
          (v.huffman = true →
            ∃ sv : List UInt8, Hpack.HuffDecodes (dv.val.map fun b => UInt8.ofNat b.val) sv) ∧
          ∀ sv : List UInt8,
            (if v.huffman then Hpack.HuffDecodes (dv.val.map fun b => UInt8.ofNat b.val) sv
              else (dv.val.map fun b => UInt8.ofNat b.val) = sv) →
            Hpack.RepWire Hpack.anyInt
              (.literal (match ix with
                | .Incremental => .incremental
                | .Without => .withoutIndexing
                | .Never => .neverIndexed) (.index i.val) sv)
              (W.map fun b => UInt8.ofNat b.val)
        | .Err e => v.huffman = true ∧
          ((e = .Huffman ∧ ∀ sv : List UInt8,
              ¬ Hpack.HuffDecodes (dv.val.map fun b => UInt8.ofNat b.val) sv) ∨
            (e = .TooLong ∧ Usize.max < 2 * dv.val.length)))
    | .Literal (.Literal n) v ix => ∀ dn dv : Slice U8,
        fictionet_codec.parse.Span.of n.value input = ok (some dn) →
        fictionet_codec.parse.Span.of v.value input = ok (some dv) →
      ∃ r, hpack.Representation.emitter (.Literal (.Literal n) v ix) input = ok r ∧
        match r with
        | .Ok p => ∃ W : List U8,
          (∀ out : Slice U8, W.length ≤ out.val.length → ∃ n p' out',
            hpack.Put.Insts.Fictionet_codecEmitEmit.emit p out = ok ((n, true), p', out') ∧
            n.val = W.length ∧ out'.val = W ++ out.val.drop W.length) ∧
          (n.huffman = true →
            ∃ sn : List UInt8, Hpack.HuffDecodes (dn.val.map fun b => UInt8.ofNat b.val) sn) ∧
          (v.huffman = true →
            ∃ sv : List UInt8, Hpack.HuffDecodes (dv.val.map fun b => UInt8.ofNat b.val) sv) ∧
          ∀ sn sv : List UInt8,
            (if n.huffman then Hpack.HuffDecodes (dn.val.map fun b => UInt8.ofNat b.val) sn
              else (dn.val.map fun b => UInt8.ofNat b.val) = sn) →
            (if v.huffman then Hpack.HuffDecodes (dv.val.map fun b => UInt8.ofNat b.val) sv
              else (dv.val.map fun b => UInt8.ofNat b.val) = sv) →
            Hpack.RepWire Hpack.anyInt
              (.literal (match ix with
                | .Incremental => .incremental
                | .Without => .withoutIndexing
                | .Never => .neverIndexed) (.literal sn) sv)
              (W.map fun b => UInt8.ofNat b.val)
        | .Err e =>
          (n.huffman = true ∧
            ((e = .Huffman ∧ ∀ sn : List UInt8,
                ¬ Hpack.HuffDecodes (dn.val.map fun b => UInt8.ofNat b.val) sn) ∨
              (e = .TooLong ∧ Usize.max < 2 * dn.val.length))) ∨
          (v.huffman = true ∧
            ((e = .Huffman ∧ ∀ sv : List UInt8,
                ¬ Hpack.HuffDecodes (dv.val.map fun b => UInt8.ofNat b.val) sv) ∨
              (e = .TooLong ∧ Usize.max < 2 * dv.val.length)))
    | .End => ∃ p, hpack.Representation.emitter .End input = ok (.Ok p) ∧
        ∀ out : Slice U8, ∃ n p' out',
          hpack.Put.Insts.Fictionet_codecEmitEmit.emit p out = ok ((n, true), p', out') ∧
          n.val = 0 ∧ out' = out := by
  have hkind : ∀ ix : hpack.Indexing, (match ix with
      | .Incremental => Hpack.LitKind.incremental
      | .Without => .withoutIndexing
      | .Never => .neverIndexed) = litKindOf ix := by
    intro ix; cases ix <;> rfl
  cases r with
  | Indexed i =>
    refine ⟨fun h0 => ?_, fun h0 => indexed_emits i input h0⟩
    have : i = 0#u64 := UScalar.eq_of_val_eq h0
    subst this
    rfl
  | SizeUpdate m => exact sizeUpdate_emits m input
  | End => exact ⟨.End, rfl, fun out => ⟨0#usize, .End, out, rfl, rfl, rfl⟩⟩
  | Literal nm v ix =>
    cases nm with
    | Index i =>
      intro dv hdv
      refine ⟨fun h0 => ?_, fun h0 => ?_⟩
      · have : i = 0#u64 := UScalar.eq_of_val_eq h0
        subst this
        obtain ⟨N, pf, fl, hpre, -⟩ := indexing_prefix ix
        simp only [hpack.Representation.emitter, hpre, bind_ok]
        rfl
      · obtain ⟨r, he, hr⟩ := literal_index_emits i v ix input dv hdv h0
        refine ⟨r, he, ?_⟩
        cases r with
        | Ok p =>
          obtain ⟨W, hw, hcodes, hrep⟩ := hr
          exact ⟨W, hw, hcodes, fun sv hsv => by rw [hkind]; exact hrep sv hsv⟩
        | Err e => exact hr
    | Literal n =>
      intro dn dv hdn hdv
      obtain ⟨r, he, hr⟩ := literal_literal_emits n v ix input dn dv hdn hdv
      refine ⟨r, he, ?_⟩
      cases r with
      | Ok p =>
        obtain ⟨W, hw, hcodesn, hcodesv, hrep⟩ := hr
        exact ⟨W, hw, hcodesn, hcodesv, fun sn sv hsn hsv => by rw [hkind]; exact hrep sn sv hsn hsv⟩
      | Err e => exact hr

/-- RFC 7541 Section 5.2 for the encoder: `Literal::emitter`, for a span
inside `input`, and one `emit` call with room for the whole literal, write a
string literal the RFC allows (`Hpack.StrWire Hpack.anyInt`) for every
string the span stands for (its bytes when the literal is raw, what its
Huffman code decodes to when it is Huffman coded), and leave the rest of the
room as it was. A span marked Huffman coded is the Huffman code of some
string, or the emitter refuses it: with `Error::Huffman` when no string has
it as its code, with `Error::TooLong` when it is longer than half of
`usize` (no Rust slice is). A raw span is never refused. -/
theorem literal_encode_rfc (l : hpack.Literal) (input d : Slice U8)
    (hd : fictionet_codec.parse.Span.of l.value input = ok (some d)) :
    ∃ r, hpack.Literal.emitter l input = ok r ∧
      match r with
      | .Ok s => ∃ W : List U8,
        (∀ out : Slice U8, W.length ≤ out.val.length → ∃ n s' out',
          fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit
            fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit
            fictionet_proto_huffman.huffman.Body.Insts.Fictionet_codecEmitEmit s out =
            ok ((n, true), s', out') ∧
          n.val = W.length ∧ out'.val = W ++ out.val.drop W.length) ∧
        (l.huffman = true →
          ∃ str : List UInt8, Hpack.HuffDecodes (d.val.map fun b => UInt8.ofNat b.val) str) ∧
        ∀ str : List UInt8,
          (if l.huffman then Hpack.HuffDecodes (d.val.map fun b => UInt8.ofNat b.val) str
            else (d.val.map fun b => UInt8.ofNat b.val) = str) →
          Hpack.StrWire Hpack.anyInt str (W.map fun b => UInt8.ofNat b.val)
      | .Err e => l.huffman = true ∧
        ((e = .Huffman ∧ ∀ str : List UInt8,
            ¬ Hpack.HuffDecodes (d.val.map fun b => UInt8.ofNat b.val) str) ∨
          (e = .TooLong ∧ Usize.max < 2 * d.val.length)) := by
  obtain ⟨r, he, hr⟩ := literal_result l input d hd
  refine ⟨r, he, ?_⟩
  cases r with
  | Ok s =>
    obtain ⟨W, hc, hcodes, hstr⟩ := hr
    exact ⟨W, fun out hroom => hc.whole out hroom, hcodes, hstr⟩
  | Err e => exact hr

/-- RFC 7541 Section 5.1, Figures 2 and 3, on the integer-only
representations the emitter writes: the first octet keeps the
representation's pattern above the prefix (`1` for an indexed field, §6.1;
`001` for a size update, §6.3); a value below `2^N - 1` is the prefix
alone; otherwise the prefix is all ones and the continuation octets
(`Hpack.ContShape`: the high bit set on every octet but the last) carry the
value less `2^N - 1` (`Hpack.contValue`). -/
theorem integer_octets_rfc (input : Slice U8) :
    (∀ i : U64, i.val ≠ 0 → ∃ (p : hpack.Put) (W : List U8),
      hpack.Representation.emitter (.Indexed i) input = ok (.Ok p) ∧
      (∀ out : Slice U8, W.length ≤ out.val.length → ∃ n p' out',
        hpack.Put.Insts.Fictionet_codecEmitEmit.emit p out = ok ((n, true), p', out') ∧
        n.val = W.length ∧ out'.val = W ++ out.val.drop W.length) ∧
      ∃ (b : UInt8) (rest : List UInt8), (W.map fun b => UInt8.ofNat b.val) = b :: rest ∧
        b.toNat / 2 ^ 7 = 1 ∧
        if i.val < 2 ^ 7 - 1 then b.toNat % 2 ^ 7 = i.val ∧ rest = []
        else b.toNat % 2 ^ 7 = 2 ^ 7 - 1 ∧ Hpack.ContShape rest ∧
          Hpack.contValue rest = i.val - (2 ^ 7 - 1)) ∧
    (∀ m : U64, ∃ (p : hpack.Put) (W : List U8),
      hpack.Representation.emitter (.SizeUpdate m) input = ok (.Ok p) ∧
      (∀ out : Slice U8, W.length ≤ out.val.length → ∃ n p' out',
        hpack.Put.Insts.Fictionet_codecEmitEmit.emit p out = ok ((n, true), p', out') ∧
        n.val = W.length ∧ out'.val = W ++ out.val.drop W.length) ∧
      ∃ (b : UInt8) (rest : List UInt8), (W.map fun b => UInt8.ofNat b.val) = b :: rest ∧
        b.toNat / 2 ^ 5 = 1 ∧
        if m.val < 2 ^ 5 - 1 then b.toNat % 2 ^ 5 = m.val ∧ rest = []
        else b.toNat % 2 ^ 5 = 2 ^ 5 - 1 ∧ Hpack.ContShape rest ∧
          Hpack.contValue rest = m.val - (2 ^ 5 - 1)) := by
  refine ⟨fun i h0 => ?_, fun m => ?_⟩
  · obtain ⟨p, W, he, hw, -, hin, -⟩ := indexed_emits i input h0
    refine ⟨p, W, he, hw, ?_⟩
    cases hW : W.map oct with
    | nil => rw [hW] at hin; exact absurd hin Hpack.intWire_nil
    | cons b rest =>
      rw [hW] at hin
      exact ⟨b, rest, hW, (Hpack.intWire_cons_iff (by decide) 1 i.val b rest).mp hin⟩
  · obtain ⟨p, W, he, hw, hin, -⟩ := sizeUpdate_emits m input
    refine ⟨p, W, he, hw, ?_⟩
    cases hW : W.map oct with
    | nil => rw [hW] at hin; exact absurd hin Hpack.intWire_nil
    | cons b rest =>
      rw [hW] at hin
      exact ⟨b, rest, hW, (Hpack.intWire_cons_iff (by decide) 1 m.val b rest).mp hin⟩

end HpackRefines
