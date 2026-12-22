module

import all Aeneas.Std.Scalar.SaturatingOps
import all Aeneas.Data.List.List
import all Init.Data.List.Control
public import FictionetProtoHpack
public import HpackProtoSpec
public import PrefixIntProofs.Lemmas.Writer
public import HuffmanProofs.Lemmas.Slice
import all FictionetCodec.Groups.emit_PutBytes_Insts_Fictionet_codecEmitEmit_emit
import all FictionetCodec.Groups.emit_PutBytes_new
import all FictionetCodec.Groups.emit_room
import all FictionetCodec.Groups.parse_Seq
import all FictionetCodec.Groups.parse_Seq_new
import all FictionetProtoHpack.Groups.hpack_Indexing_prefix
import all FictionetProtoHpack.Groups.hpack_Literal_emitter
import all FictionetProtoHpack.Groups.hpack_Put
import all FictionetProtoHpack.Groups.hpack_Representation_emitter
import all FictionetProtoHpack.Groups.hpack_check_coding
import all FictionetProtoHuffman.Groups.huffman_Body_Insts_Fictionet_codecEmitEmit_emit
import all FictionetProtoPrefixInt.Groups.prefix_int_PutInteger_Insts_Fictionet_codecEmitEmit_emit_loop

@[expose] public section

set_option autoImplicit false

/-! # Effect lemmas for HPACK representation and literal emitters

Single owning `Effect` module for:
- `prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.{emit_loop, emit}`
- `fictionet_codec.emit.room`
- `fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit`
- `huffman.Body.Insts.Fictionet_codecEmitEmit.emit`
- `fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit`
- `hpack.check_coding`, `hpack.Literal.emitter`
- `hpack.Put.Insts.Fictionet_codecEmitEmit.emit`
- `hpack.Indexing.prefix`, `hpack.Representation.emitter` -/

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

/-- Named result of `PutInteger::emit`'s loop. -/
structure PutIntLoopOut (e : fictionet_proto_prefix_int.prefix_int.PutInteger)
    (out : Slice U8) (written : Usize) where
  e' : fictionet_proto_prefix_int.prefix_int.PutInteger
  out' : Slice U8
  n : Usize
  loop_eq : fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop
    e out written = ok (e', out', n)
  written_le : written.val ≤ n.val
  n_le : n.val ≤ out.val.length
  wp : List U8
  out_eq : out'.val = out.val.take written.val ++ wp ++ out.val.drop n.val
  wp_len : wp.length = n.val - written.val
  bytes_eq : wp.map oct ++ bytesOf e' = bytesOf e
  done_lt : n.val < out.val.length → bytesOf e' = []

/-- Each pass of `PutInteger::emit`'s loop writes the writer's next octet at
the position it has reached and touches nothing else. -/
theorem putInteger_loop : ∀ (k : Nat) (e : fictionet_proto_prefix_int.prefix_int.PutInteger)
    (out : Slice U8) (written : Usize), written.val ≤ out.val.length →
    out.val.length - written.val = k →
    Nonempty (PutIntLoopOut e out written) := by
  intro k
  induction k with
  | zero =>
    intro e out written hle hk
    have hnot : ¬ written < Slice.len out := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; simp at this; omega
    exact ⟨{
      e' := e
      out' := out
      n := written
      loop_eq := by
        rw [fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop]
        simp only [hnot, ↓reduceIte]
      written_le := Nat.le_refl _
      n_le := hle
      wp := []
      out_eq := by simp
      wp_len := by simp
      bytes_eq := by simp
      done_lt := fun h => absurd h (by omega)
    }⟩
  | succ k ih =>
    intro e out written hle hk
    have hlt : written.val < out.val.length := by omega
    have hlt' : written < Slice.len out := by
      apply (UScalar.lt_equiv _ _).mpr; simpa using hlt
    obtain ⟨o, e1, hn, ho⟩ := PrefixIntRefines.next_spec e
    cases o with
    | none =>
      exact ⟨{
        e' := e1
        out' := out
        n := written
        loop_eq := by
          rw [fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop]
          simp only [hlt', ↓reduceIte, hn, bind_ok]
          rfl
        written_le := Nat.le_refl _
        n_le := hle
        wp := []
        out_eq := by simp
        wp_len := by simp
        bytes_eq := by simp [ho.1, ho.2]
        done_lt := fun _ => ho.2
      }⟩
    | some y =>
      obtain ⟨s, hs, hsv⟩ := ok_of_spec (Slice.update_spec out written y (by simpa using hlt))
      obtain ⟨w1, hw1, hw1v⟩ := ok_of_spec (Usize.add_spec (x := written) (y := 1#usize)
        (by have := out.property; scalar_tac))
      have h1 : (1#usize).val = 1 := rfl
      rw [h1] at hw1v
      have hsval : s.val = out.val.set written.val y := by rw [hsv, Slice.set_val_eq]
      have hslen : s.val.length = out.val.length := by rw [hsval]; simp
      obtain ⟨lo⟩ := ih e1 s w1 (by omega) (by omega)
      have hwle := lo.written_le
      have hnle := lo.n_le
      exact ⟨{
        e' := lo.e'
        out' := lo.out'
        n := lo.n
        loop_eq := by
          rw [fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop]
          simp only [hlt', ↓reduceIte, hn, bind_ok]
          change (do let s ← Slice.update out written y
                     let w1 ← written + 1#usize
                     fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop e1 s w1) = _
          rw [hs, bind_tc_ok, hw1, bind_tc_ok]
          exact lo.loop_eq
        written_le := by omega
        n_le := by omega
        wp := y :: lo.wp
        out_eq := by
          rw [lo.out_eq, hw1v, hsval, take_set_succ _ _ _ hlt, drop_set_of_lt _ _ _ _ (by omega)]
          simp
        wp_len := by simp only [List.length_cons, lo.wp_len]; omega
        bytes_eq := by simp only [List.map_cons, List.cons_append, lo.bytes_eq]; exact ho.symm
        done_lt := fun h => lo.done_lt (by omega)
      }⟩

/-! ## One call -/

/-- Named result of one `emit` call. -/
structure CallStep {S : Type} (I : fictionet_codec.emit.Emit S) (e : S) (W : List U8)
    (out : Slice U8) where
  n : Usize
  done : Bool
  state' : S
  out' : Slice U8
  emit_eq : I.emit e out = ok ((n, done), state', out')
  len_eq : n.val = min out.val.length W.length
  out_eq : out'.val = W.take n.val ++ out.val.drop n.val
  done_iff : done = true ↔ n.val = W.length

/-- One `emit` call from state `e`, which has `W` left to write. -/
def Call {S : Type} (I : fictionet_codec.emit.Emit S) (e : S) (W : List U8) : Prop :=
  ∀ out : Slice U8, Nonempty (CallStep I e W out)

/-- Named result of one whole `emit` call. -/
structure WholeStep {S : Type} (I : fictionet_codec.emit.Emit S) (e : S) (W : List U8)
    (out : Slice U8) where
  n : Usize
  state' : S
  out' : Slice U8
  emit_eq : I.emit e out = ok ((n, true), state', out')
  len_eq : n.val = W.length
  out_eq : out'.val = W ++ out.val.drop W.length

/-- A room that holds all of `W` gets all of it, and the call is done. -/
theorem Call.whole_step {S : Type} {I : fictionet_codec.emit.Emit S} {e : S} {W : List U8}
    (h : Call I e W) (out : Slice U8) (hroom : W.length ≤ out.val.length) :
    Nonempty (WholeStep I e W out) := by
  obtain ⟨st⟩ := h out
  have hlen := st.len_eq
  have hn : st.n.val = W.length := by omega
  have hd : st.done = true := st.done_iff.mpr hn
  exact ⟨{
    n := st.n
    state' := st.state'
    out' := st.out'
    emit_eq := by rw [← hd]; exact st.emit_eq
    len_eq := hn
    out_eq := by rw [st.out_eq, hn, List.take_length]
  }⟩

theorem Call.whole {S : Type} {I : fictionet_codec.emit.Emit S} {e : S} {W : List U8}
    (h : Call I e W) (out : Slice U8) (hroom : W.length ≤ out.val.length) :
    ∃ (n : Usize) (e' : S) (out' : Slice U8),
      I.emit e out = ok ((n, true), e', out') ∧ n.val = W.length ∧
      out'.val = W ++ out.val.drop W.length := by
  obtain ⟨ws⟩ := h.whole_step out hroom
  exists ws.n, ws.state', ws.out'
  exact ⟨ws.emit_eq, ws.len_eq, ws.out_eq⟩

/-- `PutInteger` writes the octets prefix-int's proofs give it. -/
theorem putInteger_call (e : fictionet_proto_prefix_int.prefix_int.PutInteger) (W : List U8)
    (hW : W.map oct = bytesOf e) :
    Call fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit e W := by
  intro out
  obtain ⟨lo⟩ := putInteger_loop _ e out 0#usize (by simp) rfl
  have hd : (core.option.Option.is_none lo.e'.first && core.option.Option.is_none lo.e'.rest) = true ↔
      bytesOf lo.e' = [] := by
    rw [PrefixIntRefines.bytesOf_nil]
    cases lo.e'.first <;> cases lo.e'.rest <;> simp [core.option.Option.is_none]
  have hb := lo.bytes_eq
  rw [← hW] at hb
  obtain ⟨a, b, hrest⟩ := List.map_eq_append_iff.mp hb.symm
  have hab := hrest.1
  have ha := hrest.2.1
  have hb2 := hrest.2.2
  have haW : a = lo.wp := octs_inj ha
  subst haW hab
  have h0 : (0#usize : Usize).val = 0 := rfl
  have hlen := lo.wp_len
  have hout := lo.out_eq
  rw [h0] at hlen hout
  simp only [List.take_zero, List.nil_append, Nat.sub_zero] at hout hlen
  have hbnil : bytesOf lo.e' = [] ↔ b = [] := by rw [← hb2]; simp
  have hnle := lo.n_le
  exact ⟨{
    n := lo.n
    done := core.option.Option.is_none lo.e'.first && core.option.Option.is_none lo.e'.rest
    state' := lo.e'
    out' := lo.out'
    emit_eq := by
      show fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit
        e out = _
      unfold fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit
      rw [lo.loop_eq]; simp only [bind_ok]; rfl
    len_eq := by
      simp only [List.length_append]
      by_cases hlt : lo.n.val < out.val.length
      · have := hbnil.mp (lo.done_lt hlt)
        subst this
        simp only [List.length_nil, Nat.add_zero]; omega
      · omega
    out_eq := by rw [hout, List.take_left' (by omega)]
    done_iff := by
      rw [hd, hbnil, List.length_append]
      constructor
      · intro h; subst h; simp; omega
      · intro h; exact List.eq_nil_of_length_eq_zero (by omega)
  }⟩

/-! ## The room after the bytes written -/

/-- Named result of `fictionet_codec.emit.room`. -/
structure RoomOut (out : Slice U8) (used : Usize) where
  rest : Slice U8
  back : Slice U8 → Slice U8
  eq : fictionet_codec.emit.room out used = ok (rest, back)
  rest_eq : rest.val = out.val.drop used.val
  back_eq : ∀ s1 : Slice U8, s1.val.length = rest.val.length →
    (back s1).val = out.val.take used.val ++ s1.val

/-- `room out used`, with `used` at most the room's length. -/
theorem room_eq (out : Slice U8) (used : Usize) (h : used.val ≤ out.val.length) :
    Nonempty (RoomOut out used) := by
  have hm : core.cmp.impls.OrdUsize.min used (Slice.len out) = used := by
    simp only [core.cmp.impls.OrdUsize.min]
    split <;> scalar_tac
  have hs : used ≤ out.length := by scalar_tac
  have heq : ∃ p : Slice U8 × (Slice U8 → Slice U8),
      fictionet_codec.emit.room out used = ok p ∧
      p.1.val = out.val.drop used.val ∧
      ∀ s1 : Slice U8, s1.val.length = p.1.val.length →
        (p.2 s1).val = out.val.take used.val ++ s1.val := by
    simp only [fictionet_codec.emit.room, lift, bind_ok, hm, core.slice.Slice.split_at_mut, hs,
      ↓reduceDIte]
    refine ⟨_, rfl, by simp, fun s1 hl => ?_⟩
    simp only at hl ⊢
    rw [dite_eq_left_of_eq_true]
    · simp
    · simp [List.splitAt_eq] at hl ⊢; scalar_tac
  obtain ⟨p, heq', hrv, hback⟩ := heq
  exact ⟨{ rest := p.1, back := p.2, eq := heq', rest_eq := hrv, back_eq := hback }⟩

/-! ## Strings: `PutBytes`, a plain `Body` and the literal's `Seq` -/

/-- `PutBytes` writes the bytes it has left. -/
theorem putBytes_call (e : fictionet_codec.emit.PutBytes) :
    Call fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit e e.rest.val := by
  intro out
  generalize hc : core.cmp.impls.OrdUsize.min (Slice.len e.rest) (Slice.len out) = c
  have hcv : c.val = min e.rest.val.length out.val.length := by rw [← hc]; simp
  have h1 : c.val ≤ e.rest.length := by scalar_tac
  have h2 : c.val ≤ out.length := by scalar_tac
  have hl : (Slice.from (List.slice 0 c.val out.val) (by scalar_tac) : Slice U8).len =
      (Slice.from (List.slice 0 c.val e.rest.val) (by scalar_tac) : Slice U8).len := by
    apply UScalar.eq_of_val_eq
    simp [List.slice]; omega
  have hlen : (Slice.from (List.slice 0 c.val e.rest.val) (by scalar_tac) : Slice U8).length =
      c.val := by
    simp [List.slice]; omega
  have heq : ∃ out' : Slice U8,
      fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit e out =
        ok ((c, decide ((e.rest.drop c).length = 0)), { e with rest := e.rest.drop c }, out') ∧
      out'.val = e.rest.val.take c.val ++ out.val.drop c.val := by
    simp only [fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit, lift, bind_ok, hc,
      core.slice.Slice.get, core.slice.Slice.get_mut,
      core.slice.index.SliceIndexRangeToUsizeSlice.get,
      core.slice.index.SliceIndexRangeToUsizeSlice.get_mut,
      core.slice.index.SliceIndexRangeFromUsizeSlice.get, h1, h2, ↓reduceIte,
      core.slice.Slice.copy_from_slice, core.slice.Slice.is_empty,
      uncurry_apply_pair, hl, hlen, ↓reduceDIte]
    refine ⟨_, rfl, ?_⟩
    simp only [Slice.from_val, List.setSlice!, List.slice, List.take_zero, List.nil_append,
      List.drop_zero, Nat.sub_zero, List.length_take, Nat.zero_add]
    rw [show min (min c.val e.rest.val.length) out.val.length = c.val by omega]
    simp
  obtain ⟨out', hemit, hout⟩ := heq
  exact ⟨{
    n := c
    done := decide ((e.rest.drop c).length = 0)
    state' := { e with rest := e.rest.drop c }
    out' := out'
    emit_eq := hemit
    len_eq := by rw [hcv, Nat.min_comm]
    out_eq := hout
    done_iff := by simp; omega
  }⟩

/-- A plain `huffman::Body` writes the bytes its `PutBytes` has left. -/
theorem body_plain_call (pb : fictionet_codec.emit.PutBytes) :
    Call fictionet_proto_huffman.huffman.Body.Insts.Fictionet_codecEmitEmit (.Plain pb)
      pb.rest.val := by
  intro out
  obtain ⟨st⟩ := putBytes_call pb out
  have h1' : fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit pb out =
      ok ((st.n, st.done), st.state', st.out') := st.emit_eq
  exact ⟨{
    n := st.n, done := st.done, state' := .Plain st.state', out' := st.out'
    emit_eq := by
      show fictionet_proto_huffman.huffman.Body.Insts.Fictionet_codecEmitEmit.emit (.Plain pb) out = _
      simp only [fictionet_proto_huffman.huffman.Body.Insts.Fictionet_codecEmitEmit.emit, h1',
        bind_ok]
      rfl
    len_eq := st.len_eq, out_eq := st.out_eq, done_iff := st.done_iff
  }⟩

/-- A `Seq` that has not reached its second part writes its first part's
bytes and then its second's. -/
theorem seq_call {A B : Type} (IA : fictionet_codec.emit.Emit A) (IB : fictionet_codec.emit.Emit B)
    (s : fictionet_codec.parse.Seq A B) (hon : s.on_second = false) (WA WB : List U8)
    (ha : Call IA s.first WA) (hb : Call IB s.second WB) :
    Call (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit IA IB) s (WA ++ WB) := by
  intro out
  obtain ⟨st1⟩ := ha out
  have h1' : IA.emit s.first out = ok ((st1.n, st1.done), st1.state', st1.out') := st1.emit_eq
  have hlen1 := st1.len_eq
  cases hd : st1.done with
  | false =>
    have hc : st1.n.val < WA.length := by
      have := st1.done_iff.not.mp (by rw [hd]; simp); omega
    exact ⟨{
      n := st1.n, done := false, state' := { s with first := st1.state' }, out' := st1.out'
      emit_eq := by
        show fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit IA IB s out = _
        simp only [fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit, hon,
          Bool.false_eq_true, ↓reduceIte, h1', hd, bind_ok, uncurry_apply_pair]
      len_eq := by simp; omega
      out_eq := by rw [st1.out_eq, List.take_append_of_le_length (by omega)]
      done_iff := by simp; omega
    }⟩
  | true =>
    have hc : st1.n.val = WA.length := st1.done_iff.mp hd
    obtain ⟨rm⟩ := room_eq st1.out' st1.n (by rw [st1.out_eq]; simp; omega)
    obtain ⟨st2⟩ := hb rm.rest
    have g1' : IB.emit s.second rm.rest = ok ((st2.n, st2.done), st2.state', st2.out') := st2.emit_eq
    have hrl : rm.rest.val.length = out.val.length - WA.length := by
      rw [rm.rest_eq, st1.out_eq]; simp; omega
    have hlen2 := st2.len_eq
    have hsum : (core.num.Usize.saturating_add st1.n st2.n).val = st1.n.val + st2.n.val := by
      rw [usize_sat_add_val]
      have : st1.n.val + st2.n.val ≤ out.val.length := by omega
      have := out.property
      omega
    exact ⟨{
      n := core.num.Usize.saturating_add st1.n st2.n
      done := st2.done
      state' := { s with first := st1.state', second := st2.state', on_second := true }
      out' := rm.back st2.out'
      emit_eq := by
        show fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit IA IB s out = _
        simp only [fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit, hon,
          Bool.false_eq_true, ↓reduceIte, h1', hd, bind_ok, uncurry_apply_pair, rm.eq, g1', lift]
      len_eq := by rw [hsum]; simp; omega
      out_eq := by
        have hA : st1.out'.val.take st1.n.val = WA := by rw [st1.out_eq, hc]; simp
        have hR : rm.rest.val = out.val.drop WA.length := by rw [rm.rest_eq, st1.out_eq, hc]; simp
        rw [rm.back_eq st2.out' (by rw [st2.out_eq]; simp; omega), hsum, st2.out_eq, hA, hR, hc,
          List.drop_drop, List.take_length_add_append, List.append_assoc]
      done_iff := by rw [hsum, st2.done_iff, List.length_append]; omega
    }⟩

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

/-- Why `Literal::emitter` refuses the span `d` of `l`. -/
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
      rcases hcase with hok_case | ⟨e, rfl, hdw⟩
      · obtain ⟨n, out, hrest⟩ := hok_case
        cases hrest.1
        exact ⟨_, rfl, fun _ => ⟨out, (HuffmanRefines.decode_obligation _ out).mp hrest.2.2⟩⟩
      · refine ⟨_, rfl, hh, Or.inl ⟨rfl, fun s hs => ?_⟩⟩
        have hok := (HuffmanRefines.decode_obligation (HuffmanRefines.octsOf d.val) s).mpr hs
        rw [hdw] at hok
        cases hok
    · have hcmp : Slice.len d > limit := by scalar_tac
      simp only [hcmp, ↓reduceIte]
      exact ⟨_, rfl, hh, Or.inr ⟨rfl, by omega⟩⟩

/-- Named result of `hpack.Literal.emitter` on a passing span. -/
structure LitEmitterOut (l : hpack.Literal) (input d : Slice U8) where
  seq : fictionet_codec.parse.Seq fictionet_proto_prefix_int.prefix_int.PutInteger
    fictionet_proto_huffman.huffman.Body
  bytes : List U8
  hdr : List U8
  emit_eq : hpack.Literal.emitter l input = ok (.Ok seq)
  call : Call TextI seq bytes
  bytes_eq : bytes = hdr ++ d.val
  hdr_eq : hdr.map oct = PrefixInt.rfcEncode N7 (if l.huffman then 1 else 0) d.val.length

/-- `Literal::emitter` for a span inside the input. -/
theorem literal_emitter_spec (l : hpack.Literal) (input d : Slice U8)
    (hd : fictionet_codec.parse.Span.of l.value input = ok (some d))
    (hcc : hpack.check_coding l.huffman d = ok (.Ok ())) :
    Nonempty (LitEmitterOut l input d) := by
  have hl64 := len_le_u64 d
  have hdl : d.length = d.val.length := rfl
  have hc128 : (UScalar.cast .U128 (Slice.len d)).val = d.val.length := by
    rw [UScalar.cast_val_eq, Slice.len_val, hdl]
    exact Nat.mod_eq_of_lt (by have : (2 : Nat) ^ UScalarTy.U128.numBits = 2 ^ 128 := rfl; omega)
  have hmax : (core.convert.num.FromU128U64.from core.num.U64.MAX).val = 2 ^ 64 - 1 := by
    rw [core.convert.num.FromU128U64.from_val_eq]; rfl
  have hnot : ¬ (UScalar.cast .U128 (Slice.len d) > core.convert.num.FromU128U64.from
      core.num.U64.MAX) := by
    intro h; have := (UScalar.lt_equiv _ _).mp h; omega
  have hc64 : (UScalar.cast .U64 (Slice.len d)).val = d.val.length := by
    rw [UScalar.cast_val_eq, Slice.len_val, hdl]
    exact Nat.mod_eq_of_lt (by have : (2 : Nat) ^ UScalarTy.U64.numBits = 2 ^ 64 := rfl; omega)
  have hflag : ∀ f : U8, f = (if l.huffman then 128#u8 else 0#u8) →
      f.val % 2 ^ N7.n = 0 ∧ f.val / 2 ^ N7.n = if l.huffman then 1 else 0 := by
    intro f hf; subst hf; cases l.huffman <;> decide
  obtain ⟨hf0, hfv⟩ := hflag _ rfl
  obtain ⟨e, he, hrest⟩ := (PrefixIntRefines.encode_refines N7 7#u8 rfl
    (if l.huffman then 128#u8 else 0#u8) (UScalar.cast .U64 (Slice.len d))).2 hf0
  have hb := hrest.2.2
  rw [hfv, hc64] at hb
  obtain ⟨Wh, hWh⟩ := octs_surj (bytesOf e)
  let pb := fictionet_codec.emit.PutBytes.mk d
  let seq := fictionet_codec.parse.Seq.mk e (fictionet_proto_huffman.huffman.Body.Plain pb) false false false
  exact ⟨{
    seq := seq
    bytes := Wh ++ d.val
    hdr := Wh
    emit_eq := by
      unfold hpack.Literal.emitter
      simp only [hd, bind_ok, core.option.Option.ok_or, Library.result_branch_ok, lift, hnot,
        ↓reduceIte, hcc]
      have hif : (if l.huffman = true then ok 128#u8 else ok 0#u8 : Result U8) =
          ok (if l.huffman then 128#u8 else 0#u8) := by
        cases l.huffman <;> rfl
      rw [hif, bind_ok, he]
      simp only [Library.result_branch_ok, bind_ok, fictionet_codec.emit.PutBytes.new,
        fictionet_codec.parse.Seq.new, seq, pb]
    call := seq_call _ _ seq rfl Wh d.val (putInteger_call e Wh hWh) (body_plain_call pb)
    bytes_eq := rfl
    hdr_eq := by rw [hWh, hb]
  }⟩

/-! ## The octets on the RFC side -/

theorem intIn_rfcEncode (N : PrefixInt.PrefixSize) (u : Hpack.IntUse) (flags v : Nat)
    (hf : PrefixInt.FlagsFit N flags) :
    Hpack.IntIn Hpack.anyInt u N.n flags v (PrefixInt.rfcEncode N flags v) :=
  ⟨(PrefixInt.encoderMayAt_iff N _ _ _).mpr (PrefixInt.rfcEncode_allowed N _ _ hf).1, trivial⟩

/-- RFC 7541 Section 5.2 for an emitted literal. -/
theorem strWire_emitted (h : Bool) (hdr data s : List UInt8)
    (hh : hdr = PrefixInt.rfcEncode N7 (if h then 1 else 0) data.length)
    (hs : if h then Hpack.HuffDecodes data s else data = s) :
    Hpack.StrWire Hpack.anyInt s (hdr ++ data) := by
  exists h, data.length, hdr, data
  refine ⟨rfl, ?_, rfl, hs⟩
  rw [hh]
  exact intIn_rfcEncode N7 .stringLength _ _ (by unfold PrefixInt.FlagsFit; cases h <;> decide)

/-! ## `Put`: a whole representation in one call -/

abbrev PutI := fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit

/-- What one call of `Put::emit` writes, given a room for all of `W`. -/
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
  obtain ⟨ws⟩ := h.whole_step out hroom
  have h1' : fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit
      q out = ok ((ws.n, true), ws.state', ws.out') := ws.emit_eq
  exists ws.n, .Indexed ws.state', ws.out'
  refine ⟨?_, ws.len_eq, ws.out_eq⟩
  simp only [hpack.Put.Insts.Fictionet_codecEmitEmit.emit, h1', bind_ok]
  rfl

theorem put_sizeUpdate_whole (q : fictionet_proto_prefix_int.prefix_int.PutInteger) (W : List U8)
    (h : Call PutI q W) : PutWhole (.SizeUpdate q) W := by
  intro out hroom
  obtain ⟨ws⟩ := h.whole_step out hroom
  have h1' : fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit
      q out = ok ((ws.n, true), ws.state', ws.out') := ws.emit_eq
  exists ws.n, .SizeUpdate ws.state', ws.out'
  refine ⟨?_, ws.len_eq, ws.out_eq⟩
  simp only [hpack.Put.Insts.Fictionet_codecEmitEmit.emit, h1', bind_ok]
  rfl

theorem put_end_whole : PutWhole .End [] := by
  intro out _
  refine ⟨0#usize, .End, out, ?_⟩
  exact ⟨rfl, rfl, by simp⟩

/-- A literal with an indexed name: the index, then the value. -/
theorem put_literal_none_whole (q : fictionet_proto_prefix_int.prefix_int.PutInteger)
    (v : fictionet_codec.parse.Seq fictionet_proto_prefix_int.prefix_int.PutInteger
      fictionet_proto_huffman.huffman.Body) (Wi Wv : List U8)
    (hi : Call PutI q Wi) (hv : Call TextI v Wv) : PutWhole (.Literal q none v) (Wi ++ Wv) := by
  intro out hroom
  simp only [List.length_append] at hroom
  have hmax : out.val.length ≤ Usize.max := out.property
  obtain ⟨w1⟩ := hi.whole_step out (by omega)
  have h1' : fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit
      q out = ok ((w1.n, true), w1.state', w1.out') := w1.emit_eq
  have hl1 : w1.out'.val.length = out.val.length := by rw [w1.out_eq]; simp; omega
  obtain ⟨rm⟩ := room_eq w1.out' w1.n (by rw [w1.len_eq]; omega)
  have hrl : rm.rest.val.length = out.val.length - Wi.length := by
    rw [rm.rest_eq, w1.len_eq]; simp; omega
  obtain ⟨w2⟩ := hv.whole_step rm.rest (by omega)
  have g1' : fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit PutI
      fictionet_proto_huffman.huffman.Body.Insts.Fictionet_codecEmitEmit v rm.rest =
      ok ((w2.n, true), w2.state', w2.out') := w2.emit_eq
  have hsum := sat_add_val w1.n w2.n (by rw [w1.len_eq, w2.len_eq]; omega)
  exists core.num.Usize.saturating_add w1.n w2.n, .Literal w1.state' none w2.state', rm.back w2.out'
  refine ⟨by
    simp only [hpack.Put.Insts.Fictionet_codecEmitEmit.emit, h1', bind_ok, ↓reduceIte, rm.eq,
      uncurry_apply_pair, g1', lift],
    by rw [hsum, w1.len_eq, w2.len_eq, List.length_append], ?_⟩
  have hw : w1.out'.val.take w1.n.val = Wi := by rw [w1.out_eq, w1.len_eq]; exact List.take_left' rfl
  rw [rm.back_eq w2.out' (by rw [w2.out_eq]; simp; omega), hw, w2.out_eq, rm.rest_eq, w1.out_eq,
    w1.len_eq, List.drop_left' rfl, List.drop_drop, List.length_append]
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
  obtain ⟨w1⟩ := hi.whole_step out (by omega)
  have h1' : fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit
      q out = ok ((w1.n, true), w1.state', w1.out') := w1.emit_eq
  have hl1 : w1.out'.val.length = out.val.length := by rw [w1.out_eq]; simp; omega
  obtain ⟨rm1⟩ := room_eq w1.out' w1.n (by rw [w1.len_eq]; omega)
  have hrl : rm1.rest.val.length = out.val.length - Wi.length := by
    rw [rm1.rest_eq, w1.len_eq]; simp; omega
  obtain ⟨w2⟩ := hn.whole_step rm1.rest (by omega)
  have g1' : fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit PutI
      fictionet_proto_huffman.huffman.Body.Insts.Fictionet_codecEmitEmit nm rm1.rest =
      ok ((w2.n, true), w2.state', w2.out') := w2.emit_eq
  have hsum := sat_add_val w1.n w2.n (by rw [w1.len_eq, w2.len_eq]; omega)
  have ho2 : (rm1.back w2.out').val = Wi ++ (Wn ++ rm1.rest.val.drop Wn.length) := by
    rw [rm1.back_eq w2.out' (by rw [w2.out_eq]; simp; omega), w1.len_eq, w2.out_eq, w1.out_eq]
    simp
  have hl2 : (rm1.back w2.out').val.length = out.val.length := by rw [ho2]; simp; omega
  obtain ⟨rm2⟩ := room_eq (rm1.back w2.out') (core.num.Usize.saturating_add w1.n w2.n)
    (by rw [hsum, w1.len_eq, w2.len_eq]; omega)
  have hrl2 : rm2.rest.val.length = out.val.length - Wi.length - Wn.length := by
    rw [rm2.rest_eq, hsum, w1.len_eq, w2.len_eq]; simp; omega
  obtain ⟨w3⟩ := hv.whole_step rm2.rest (by omega)
  have k1' : fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit PutI
      fictionet_proto_huffman.huffman.Body.Insts.Fictionet_codecEmitEmit v rm2.rest =
      ok ((w3.n, true), w3.state', w3.out') := w3.emit_eq
  have hsum2 := sat_add_val (core.num.Usize.saturating_add w1.n w2.n) w3.n
    (by rw [hsum, w1.len_eq, w2.len_eq, w3.len_eq]; omega)
  exists core.num.Usize.saturating_add (core.num.Usize.saturating_add w1.n w2.n) w3.n,
    .Literal w1.state' (some w2.state') w3.state', rm2.back w3.out'
  refine ⟨by
    simp only [hpack.Put.Insts.Fictionet_codecEmitEmit.emit, h1', bind_ok, ↓reduceIte, rm1.eq,
      uncurry_apply_pair, g1', lift, rm2.eq, k1'],
    by rw [hsum2, hsum, w1.len_eq, w2.len_eq, w3.len_eq]; simp only [List.length_append], ?_⟩
  have hw : (Wi ++ (Wn ++ rm1.rest.val.drop Wn.length)).take (Wi.length + Wn.length) = Wi ++ Wn := by
    rw [← List.append_assoc]; exact List.take_left' (by simp)
  have hr2 : rm2.rest.val = rm1.rest.val.drop Wn.length := by
    rw [rm2.rest_eq, hsum, ho2, w1.len_eq, w2.len_eq, ← List.append_assoc, List.drop_left' (by simp)]
  rw [rm2.back_eq w3.out' (by rw [w3.out_eq]; simp; omega), ho2, hsum, w1.len_eq, w2.len_eq, hw,
    w3.out_eq, hr2, rm1.rest_eq, w1.out_eq, w1.len_eq, List.drop_left' rfl, List.drop_drop,
    List.drop_drop]
  simp only [List.append_assoc, List.length_append]

/-! ## The integer fields -/

/-- Prefix sizes of the representations: 4, 5 and 6 bits (RFC 7541 Section 6). -/
def N4 : PrefixInt.PrefixSize := ⟨4, by decide, by decide⟩
def N6 : PrefixInt.PrefixSize := ⟨6, by decide, by decide⟩

/-- Named result of `PutInteger::new`. -/
structure PutIntNewOut (N : PrefixInt.PrefixSize) (p flags : U8) (v : U64) where
  put : fictionet_proto_prefix_int.prefix_int.PutInteger
  bytes : List U8
  new_eq : fictionet_proto_prefix_int.prefix_int.PutInteger.new p flags v = ok (.Ok put)
  call : Call PutI put bytes
  bytes_eq : bytes.map oct = PrefixInt.rfcEncode N (flags.val / 2 ^ N.n) v.val

/-- `PutInteger::new` at prefix `N` with the representation's bits `flags`. -/
theorem putInteger_new (N : PrefixInt.PrefixSize) (p flags : U8) (hp : p.val = N.n)
    (hf : flags.val % 2 ^ N.n = 0) (v : U64) :
    Nonempty (PutIntNewOut N p flags v) := by
  obtain ⟨q, hq, hrest⟩ := (PrefixIntRefines.encode_refines N p hp flags v).2 hf
  have hb := hrest.2.2
  obtain ⟨W, hW⟩ := octs_surj (bytesOf q)
  exact ⟨{ put := q, bytes := W, new_eq := hq, call := putInteger_call q W hW, bytes_eq := by rw [hW, hb] }⟩

/-- The RFC's literal form of a translated `Indexing`. -/
def litKindOfEff : hpack.Indexing → Hpack.LitKind
  | .Incremental => .incremental
  | .Without => .withoutIndexing
  | .Never => .neverIndexed

/-- Named characterization of `hpack.Indexing.prefix`. -/
structure IndexingPrefixOut (ix : hpack.Indexing) where
  N : PrefixInt.PrefixSize
  p : U8
  f : U8
  eq : hpack.Indexing.prefix ix = ok (p, f)
  p_val : p.val = N.n
  f_mod : f.val % 2 ^ N.n = 0
  n_eq : N.n = (litKindOfEff ix).prefixBits
  pat_eq : f.val / 2 ^ N.n = (litKindOfEff ix).pattern
  fit : PrefixInt.FlagsFit N (litKindOfEff ix).pattern

theorem indexing_prefix (ix : hpack.Indexing) : Nonempty (IndexingPrefixOut ix) := by
  cases ix
  · exact ⟨{
      N := N6, p := 6#u8, f := 64#u8, eq := rfl, p_val := rfl
      f_mod := (by decide), n_eq := rfl, pat_eq := (by decide)
      fit := (by unfold PrefixInt.FlagsFit; decide)
    }⟩
  · exact ⟨{
      N := N4, p := 4#u8, f := 0#u8, eq := rfl, p_val := rfl
      f_mod := (by decide), n_eq := rfl, pat_eq := (by decide)
      fit := (by unfold PrefixInt.FlagsFit; decide)
    }⟩
  · exact ⟨{
      N := N4, p := 4#u8, f := 16#u8, eq := rfl, p_val := rfl
      f_mod := (by decide), n_eq := rfl, pat_eq := (by decide)
      fit := (by unfold PrefixInt.FlagsFit; decide)
    }⟩

/-- The string a literal's bytes stand for. -/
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
    intro h; have := (UScalar.lt_equiv _ _).mp h; omega
  unfold hpack.Literal.emitter
  simp only [hd, bind_ok, core.option.Option.ok_or, Library.result_branch_ok, lift, hnot,
    ↓reduceIte, hcc, Library.result_branch_err, Library.result_residual_same]

/-- What `Literal::emitter` gives for a span `d` inside the input. -/
def LitOutEff (l : hpack.Literal) (d : Slice U8) :
    core.result.Result (fictionet_codec.parse.Seq fictionet_proto_prefix_int.prefix_int.PutInteger
      fictionet_proto_huffman.huffman.Body) hpack.Error → Prop
  | .Ok s => ∃ W, Call TextI s W ∧
      (l.huffman = true → ∃ str, Hpack.HuffDecodes (d.val.map oct) str) ∧
      ∀ str, StrOf l d str → Hpack.StrWire Hpack.anyInt str (W.map oct)
  | .Err e => Refused l d e

theorem literal_result (l : hpack.Literal) (input d : Slice U8)
    (hd : fictionet_codec.parse.Span.of l.value input = ok (some d)) :
    ∃ r, hpack.Literal.emitter l input = ok r ∧ LitOutEff l d r := by
  obtain ⟨c, hc, hcase⟩ := check_coding_spec l d
  cases c with
  | Ok u =>
    cases u
    obtain ⟨le⟩ := literal_emitter_spec l input d hd hc
    refine ⟨.Ok le.seq, le.emit_eq, ?_⟩
    exists le.bytes
    refine ⟨le.call, hcase, fun str hs => ?_⟩
    rw [le.bytes_eq, List.map_append]
    exact strWire_emitted l.huffman _ _ str (by rw [le.hdr_eq, List.length_map]) hs
  | Err e => exact ⟨.Err e, literal_emitter_refused l input d hd e hc, hcase⟩

/-! ## What `Representation::emitter` does for each representation -/

theorem strOf_iff (l : hpack.Literal) (d : Slice U8) (s : List UInt8) :
    StrOf l d s ↔ (if l.huffman then Hpack.HuffDecodes (d.val.map fun b => UInt8.ofNat b.val) s
      else (d.val.map fun b => UInt8.ofNat b.val) = s) := Iff.rfl

theorem rep_emitter_indexed_zero (input : Slice U8) :
    hpack.Representation.emitter (.Indexed 0#u64) input = ok (.Err .Index) := by rfl

theorem rep_emitter_literal_index_zero (v : hpack.Literal) (ix : hpack.Indexing) (input : Slice U8) :
    hpack.Representation.emitter (.Literal (.Index 0#u64) v ix) input = ok (.Err .Index) := by
  obtain ⟨ip⟩ := indexing_prefix ix
  simp only [hpack.Representation.emitter, ip.eq, bind_ok]
  rfl

theorem rep_emitter_end (input : Slice U8) :
    hpack.Representation.emitter .End input = ok (.Ok .End) := by rfl

/-- Named result of `Representation::emitter (.Indexed i)` when `i ≠ 0`. -/
structure IndexedEmitsOut (i : U64) (input : Slice U8) where
  put : hpack.Put
  bytes : List U8
  emit_eq : hpack.Representation.emitter (.Indexed i) input = ok (.Ok put)
  whole : PutWhole put bytes
  wire : Hpack.RepWire Hpack.anyInt (.indexed i.val) (bytes.map oct)

theorem indexed_emits (i : U64) (input : Slice U8) (h0 : i.val ≠ 0) :
    Nonempty (IndexedEmitsOut i input) := by
  obtain ⟨pi⟩ := putInteger_new N7 7#u8 128#u8 rfl (by decide) i
  have hi : i ≠ 0#u64 := fun h => h0 (by rw [h]; rfl)
  exact ⟨{
    put := .Indexed pi.put
    bytes := pi.bytes
    emit_eq := by
      simp only [hpack.Representation.emitter]
      split
      · exact absurd rfl hi
      · rw [pi.new_eq]; simp only [bind_ok, Library.result_branch_ok]
    whole := put_indexed_whole pi.put pi.bytes pi.call
    wire := ⟨h0, by
      rw [pi.bytes_eq]
      exact intIn_rfcEncode N7 .fieldIndex 1 i.val (by unfold PrefixInt.FlagsFit; decide)⟩
  }⟩

/-- Named result of `Representation::emitter (.SizeUpdate m)`. -/
structure SizeUpdateEmitsOut (m : U64) (input : Slice U8) where
  put : hpack.Put
  bytes : List U8
  emit_eq : hpack.Representation.emitter (.SizeUpdate m) input = ok (.Ok put)
  whole : PutWhole put bytes
  wire : Hpack.RepWire Hpack.anyInt (.sizeUpdate m.val) (bytes.map oct)

theorem sizeUpdate_emits (m : U64) (input : Slice U8) :
    Nonempty (SizeUpdateEmitsOut m input) := by
  obtain ⟨pi⟩ := putInteger_new PrefixInt.N5 5#u8 32#u8 rfl (by decide) m
  exact ⟨{
    put := .SizeUpdate pi.put
    bytes := pi.bytes
    emit_eq := by simp only [hpack.Representation.emitter, pi.new_eq, bind_ok, Library.result_branch_ok]
    whole := put_sizeUpdate_whole pi.put pi.bytes pi.call
    wire := by
      rw [pi.bytes_eq]
      exact intIn_rfcEncode PrefixInt.N5 .maxSize 1 m.val (by unfold PrefixInt.FlagsFit; decide)
  }⟩

theorem literal_index_emits_eff (i : U64) (v : hpack.Literal) (ix : hpack.Indexing)
    (input dv : Slice U8) (hdv : fictionet_codec.parse.Span.of v.value input = ok (some dv))
    (h0 : i.val ≠ 0) :
    ∃ r, hpack.Representation.emitter (.Literal (.Index i) v ix) input = ok r ∧
      match r with
      | .Ok p => ∃ W, PutWhole p W ∧
          (v.huffman = true → ∃ sv, Hpack.HuffDecodes (dv.val.map oct) sv) ∧
          ∀ sv, StrOf v dv sv →
            Hpack.RepWire Hpack.anyInt (.literal (litKindOfEff ix) (.index i.val) sv) (W.map oct)
      | .Err e => Refused v dv e := by
  obtain ⟨ip⟩ := indexing_prefix ix
  obtain ⟨pi⟩ := putInteger_new ip.N ip.p ip.f ip.p_val ip.f_mod i
  obtain ⟨rv, hev, hout⟩ := literal_result v input dv hdv
  have hi : i ≠ 0#u64 := fun h => h0 (by rw [h]; rfl)
  cases rv with
  | Ok s =>
    obtain ⟨Wv, hcv, hcodes, hstr⟩ := hout
    refine ⟨.Ok (.Literal pi.put none s), ?_, ?_⟩
    · simp only [hpack.Representation.emitter, ip.eq, bind_ok, uncurry_apply_pair]
      split
      · exact absurd rfl hi
      · rw [pi.new_eq]; simp only [bind_ok, Library.result_branch_ok, hev]
    · refine ⟨pi.bytes ++ Wv, put_literal_none_whole pi.put s pi.bytes Wv pi.call hcv, hcodes,
        fun sv hsv => ?_⟩
      refine ⟨h0, ?_⟩
      exists pi.bytes.map oct, Wv.map oct
      refine ⟨List.map_append, ?_, hstr sv hsv⟩
      rw [pi.bytes_eq, ip.pat_eq, ← ip.n_eq]
      exact intIn_rfcEncode ip.N .nameIndex _ i.val (ip.pat_eq ▸ ip.fit)
  | Err e =>
    refine ⟨.Err e, ?_, hout⟩
    simp only [hpack.Representation.emitter, ip.eq, bind_ok, uncurry_apply_pair]
    split
    · exact absurd rfl hi
    · rw [pi.new_eq]
      simp only [bind_ok, Library.result_branch_ok, hev, Library.result_branch_err,
        Library.result_residual_same]

/-- Named result of `literal_literal_emits` in the `Ok` branch. -/
structure LiteralLitOk (n v : hpack.Literal) (ix : hpack.Indexing) (dn dv : Slice U8)
    (p : hpack.Put) where
  bytes : List U8
  whole : PutWhole p bytes
  huff_name : n.huffman = true → ∃ sn, Hpack.HuffDecodes (dn.val.map oct) sn
  huff_value : v.huffman = true → ∃ sv, Hpack.HuffDecodes (dv.val.map oct) sv
  rep_wire : ∀ sn sv, StrOf n dn sn → StrOf v dv sv →
    Hpack.RepWire Hpack.anyInt (.literal (litKindOfEff ix) (.literal sn) sv) (bytes.map oct)

theorem literal_literal_emits (n v : hpack.Literal) (ix : hpack.Indexing)
    (input dn dv : Slice U8) (hdn : fictionet_codec.parse.Span.of n.value input = ok (some dn))
    (hdv : fictionet_codec.parse.Span.of v.value input = ok (some dv)) :
    ∃ r, hpack.Representation.emitter (.Literal (.Literal n) v ix) input = ok r ∧
      match r with
      | .Ok p => Nonempty (LiteralLitOk n v ix dn dv p)
      | .Err e => Refused n dn e ∨ Refused v dv e := by
  obtain ⟨ip⟩ := indexing_prefix ix
  obtain ⟨pi⟩ := putInteger_new ip.N ip.p ip.f ip.p_val ip.f_mod 0#u64
  obtain ⟨rn, hen, houtn⟩ := literal_result n input dn hdn
  obtain ⟨rv, hev, houtv⟩ := literal_result v input dv hdv
  cases rn with
  | Err e =>
    refine ⟨.Err e, ?_, Or.inl houtn⟩
    simp only [hpack.Representation.emitter, ip.eq, bind_ok, hen, Library.result_branch_err,
      Library.result_residual_same, uncurry_apply_pair]
  | Ok sn' =>
    obtain ⟨Wn, hcn, hcodesn, hstrn⟩ := houtn
    cases rv with
    | Err e =>
      refine ⟨.Err e, ?_, Or.inr houtv⟩
      simp only [hpack.Representation.emitter, ip.eq, bind_ok, hen, Library.result_branch_ok,
        uncurry_apply_pair, pi.new_eq, hev, Library.result_branch_err, Library.result_residual_same]
    | Ok sv' =>
      obtain ⟨Wv, hcv, hcodesv, hstrv⟩ := houtv
      refine ⟨.Ok (.Literal pi.put (some sn') sv'), ?_, ?_⟩
      · simp only [hpack.Representation.emitter, ip.eq, bind_ok, hen, Library.result_branch_ok,
          uncurry_apply_pair, pi.new_eq, hev]
      · exact ⟨{
          bytes := pi.bytes ++ Wn ++ Wv
          whole := put_literal_some_whole pi.put sn' sv' pi.bytes Wn Wv pi.call hcn hcv
          huff_name := hcodesn
          huff_value := hcodesv
          rep_wire := fun sn sv hsn hsv => by
            exists pi.bytes.map oct, Wn.map oct, Wv.map oct
            refine ⟨by simp, ?_, hstrn sn hsn, hstrv sv hsv⟩
            rw [pi.bytes_eq, ip.pat_eq, ← ip.n_eq]
            exact intIn_rfcEncode ip.N .nameIndex _ 0 (ip.pat_eq ▸ ip.fit)
        }⟩

end HpackRefines
