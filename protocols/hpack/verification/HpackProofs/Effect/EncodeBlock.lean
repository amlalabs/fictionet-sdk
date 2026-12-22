module

public import HpackProofs.Effect.Fields
public import HpackProofs.Effect.Encode
import all FictionetProtoHpack.Groups.decoder_Fields_len
import all FictionetProtoHpack.Groups.encoder_Encoder_encode
import all FictionetProtoHpack.Groups.encoder_Encoder_finish
import all FictionetProtoHpack.Groups.encoder_Encoder_new
import all FictionetProtoHpack.Groups.encoder_Encoder_set_limit
import all FictionetProtoHpack.Groups.encoder_field
import all FictionetProtoHpack.Groups.encoder_field_list_loop
import all FictionetProtoHpack.Groups.encoder_least
import all FictionetProtoHpack.Groups.encoder_put_integer
import all FictionetProtoHpack.Groups.encoder_put_string
import all FictionetProtoHpack.Groups.encoder_size_update

@[expose] public section

set_option autoImplicit false

/-! # Effect lemmas for the HPACK field block encoder

Single owning `Effect` module for `encoder.least`, `encoder.Encoder.new`,
`encoder.Encoder.set_limit`, `encoder.put_integer`, `encoder.put_string`,
`encoder.size_update`, `encoder.field`, `encoder.field_list_loop`,
`encoder.field_list`, `encoder.Encoder.finish`, and `encoder.Encoder.encode`. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open PrefixIntRefines (oct)

namespace HpackRefines

/-! ## Writes at a position -/

/-- `out'` is `out` with `W` written at `pos`. -/
def Wrote (out out' : Slice U8) (pos : Nat) (W : List U8) : Prop :=
  out'.val.length = out.val.length ∧ out'.val.take (pos + W.length) = out.val.take pos ++ W

theorem Wrote.nil (out : Slice U8) (pos : Nat) : Wrote out out pos [] := ⟨rfl, by simp⟩

theorem Wrote.end_le {out out' : Slice U8} {pos : Nat} {W : List U8}
    (h : Wrote out out' pos W) (hat : pos ≤ out.val.length) : pos + W.length ≤ out.val.length := by
  have h2 := congrArg List.length h.2
  simp only [List.length_take, List.length_append] at h2
  rw [h.1] at h2
  omega

theorem Wrote.trans {out out1 out2 : Slice U8} {pos : Nat} {W1 W2 : List U8}
    (h1 : Wrote out out1 pos W1) (h2 : Wrote out1 out2 (pos + W1.length) W2) :
    Wrote out out2 pos (W1 ++ W2) := by
  refine ⟨h2.1.trans h1.1, ?_⟩
  rw [List.length_append, ← Nat.add_assoc, h2.2, h1.2, List.append_assoc]

theorem usize_le_u64 (x : Usize) : x.val ≤ 2 ^ 64 - 1 := by
  have h1 : x.val ≤ Usize.max := by scalar_tac
  have hu : Usize.max ≤ U64.max := by
    rcases Usize.bounds_eq with e | e
    · rw [e]; simp [U32.max_eq, U64.max_eq]
    · rw [e]
  have h2 : U64.max = 2 ^ 64 - 1 := by simp [U64.max_eq]
  omega

theorem cast_u64_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by have := usize_le_u64 x; simp; omega)

/-- Named result of a slice-writing encoder helper (`put_integer`, `put_string`,
`field`, `field_list_loop`). -/
structure WriteOut (out : Slice U8) (pos : Usize) (specBytes : List UInt8)
    (call : Result (core.result.Result Usize encoder.EncodeError × Slice U8)) where
  bytes : List U8
  bytes_eq : bytes.map oct = specBytes
  res : core.result.Result Usize encoder.EncodeError
  out' : Slice U8
  len_eq : out'.val.length = out.val.length
  outcome : match res with
    | .Ok pos' => pos'.val = pos.val + bytes.length ∧ Wrote out out' pos.val bytes
    | .Err _ => out.val.length < pos.val + bytes.length
  eq : call = ok (res, out')

/-- `put_integer` with prefix `N` and the representation's bits `flags`. -/
theorem put_integer_spec (N : PrefixInt.PrefixSize) (p flags : U8) (hp : p.val = N.n)
    (hf : flags.val % 2 ^ N.n = 0) (out : Slice U8) (pos : Usize)
    (hat : pos.val ≤ out.val.length) (v : U64) :
    Nonempty (WriteOut out pos (PrefixInt.rfcEncode N (flags.val / 2 ^ N.n) v.val)
      (encoder.put_integer out pos p flags v)) := by
  obtain ⟨pi⟩ := putInteger_new N p flags hp hf v
  obtain ⟨rm⟩ := room_eq out pos hat
  obtain ⟨st⟩ := pi.call rm.rest
  have hemit' : fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit
      pi.put rm.rest = ok ((st.n, st.done), st.state', st.out') := st.emit_eq
  have hrl : rm.rest.val.length = out.val.length - pos.val := by rw [rm.rest_eq]; simp
  have hst_len := st.len_eq
  have hs1l : st.out'.val.length = rm.rest.val.length := by
    rw [st.out_eq]; simp only [List.length_append, List.length_take, List.length_drop]; omega
  have hbl : (rm.back st.out').val = out.val.take pos.val ++ st.out'.val := rm.back_eq st.out' hs1l
  have hblen : (rm.back st.out').val.length = out.val.length := by
    rw [hbl]; simp only [List.length_append, List.length_take]; omega
  cases hd : st.done with
  | true =>
    have hnW : st.n.val = pi.bytes.length := st.done_iff.mp hd
    have hsum : pos.val + st.n.val ≤ Usize.max := by have := out.property; omega
    obtain ⟨a', ha', ha'v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := st.n) hsum)
    exact ⟨{
      bytes := pi.bytes
      bytes_eq := pi.bytes_eq
      res := .Ok a'
      out' := rm.back st.out'
      eq := by
        unfold encoder.put_integer
        simp only [pi.new_eq, bind_ok, rm.eq, hemit', hd, uncurry_apply_pair, ↓reduceIte, ha']
      len_eq := hblen
      outcome := ⟨by omega, hblen, by
        rw [hbl, st.out_eq, hnW, List.take_length, ← List.append_assoc]
        exact List.take_left' (by simp; omega)⟩
    }⟩
  | false =>
    have hnW : st.n.val ≠ pi.bytes.length := fun h => by
      have := st.done_iff.mpr h; rw [hd] at this; cases this
    exact ⟨{
      bytes := pi.bytes
      bytes_eq := pi.bytes_eq
      res := .Err .Room
      out' := rm.back st.out'
      eq := by
        unfold encoder.put_integer
        simp only [pi.new_eq, bind_ok, rm.eq, hemit', hd, uncurry_apply_pair,
          Bool.false_eq_true, ↓reduceIte]
      len_eq := hblen
      outcome := by omega
    }⟩

/-- A raw string literal (RFC 7541 Section 5.2, `H` clear). -/
def rawStr (b : List U8) : List UInt8 := PrefixInt.rfcEncode N7 0 b.length ++ b.map oct

/-- `put_string`: from `pos`, the raw string literal of `bytes` when it fits,
else the refusal. -/
theorem put_string_spec (out : Slice U8) (pos : Usize) (hat : pos.val ≤ out.val.length)
    (bytes : Slice U8) :
    Nonempty (WriteOut out pos (rawStr bytes.val) (encoder.put_string out pos bytes)) := by
  have hlen : (UScalar.cast .U64 (Slice.len bytes)).val = bytes.val.length := by
    rw [cast_u64_val]; simp
  obtain ⟨wl⟩ := put_integer_spec N7 7#u8 0#u8 rfl (by decide) out pos hat
    (UScalar.cast .U64 (Slice.len bytes))
  have hz : (0#u8 : U8).val / 2 ^ N7.n = 0 := rfl
  have hWl : wl.bytes.map oct = PrefixInt.rfcEncode N7 0 bytes.val.length :=
    wl.bytes_eq.trans (by rw [hz, hlen])
  have hbl : bytes.length = bytes.val.length := rfl
  have hol : wl.out'.length = wl.out'.val.length := rfl
  have hr := wl.outcome
  cases hrr : wl.res with
  | Err e =>
    rw [hrr] at hr
    exact ⟨{
      bytes := wl.bytes ++ bytes.val
      bytes_eq := by simp [rawStr, hWl]
      res := .Err e
      out' := wl.out'
      eq := by
        unfold encoder.put_string
        simp only [lift, bind_ok, wl.eq, hrr, uncurry_apply_pair]
      len_eq := wl.len_eq
      outcome := by simp only [List.length_append]; omega
    }⟩
  | Ok next =>
    rw [hrr] at hr
    obtain ⟨hnext, hw1⟩ := hr
    have hnl : next.val ≤ wl.out'.val.length := by
      have := hw1.end_le hat; rw [wl.len_eq]; omega
    obtain ⟨d, hd, hdv⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len wl.out') (y := next)
      (by simp only [Slice.len_val]; scalar_tac))
    simp only [Slice.len_val] at hdv
    by_cases big : out.val.length < next.val + bytes.val.length
    · have c : Slice.len bytes > d := by
        apply (UScalar.lt_equiv _ _).mpr; simp only [Slice.len_val]; have := wl.len_eq; omega
      exact ⟨{
        bytes := wl.bytes ++ bytes.val
        bytes_eq := by simp [rawStr, hWl]
        res := .Err .Room
        out' := wl.out'
        eq := by
          unfold encoder.put_string
          simp only [lift, bind_ok, wl.eq, hrr, uncurry_apply_pair, hd, c, ↓reduceIte]
        len_eq := wl.len_eq
        outcome := by simp only [List.length_append]; omega
      }⟩
    · have c : ¬ Slice.len bytes > d := by
        intro c; have := (UScalar.lt_equiv _ _).mp c; simp only [Slice.len_val] at this
        have := wl.len_eq; omega
      obtain ⟨e1, he1, he1v⟩ := ok_of_spec (Usize.add_spec (x := next) (y := Slice.len bytes)
        (by have := out.property; simp only [Slice.len_val]; scalar_tac))
      simp only [Slice.len_val] at he1v
      obtain ⟨p, hp, hrest⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
          { start := next, «end» := e1 } wl.out'
          (by show next.val ≤ e1.val; omega) (by show e1.val ≤ wl.out'.length; have := wl.len_eq; omega))
      have hs2 := hrest.2.1
      have hback := hrest.2.2
      obtain ⟨s1, hs, hse⟩ := ok_of_spec
        (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 p.1 bytes
          (by rw [hs2]; simp only [he1v]; omega))
      rw [hse] at hs
      obtain ⟨px, pback⟩ := p
      simp only at hs hback
      have hset : (pback bytes).val = wl.out'.val.setSlice! next.val bytes.val := by rw [hback]; simp
      have hsl : (pback bytes).val.length = out.val.length := by
        rw [hset]; simp [List.length_setSlice!]; have := wl.len_eq; omega
      have hw2 : Wrote wl.out' (pback bytes) next.val bytes.val := by
        refine ⟨by have := wl.len_eq; omega, ?_⟩
        rw [hset]
        have hm : min bytes.val.length (wl.out'.val.length - next.val) = bytes.val.length := by
          have := wl.len_eq; omega
        simp only [List.setSlice!]
        rw [hm, List.take_of_length_le (Nat.le_refl _), List.take_left' (by simp; omega)]
      rw [hnext] at hw2
      exact ⟨{
        bytes := wl.bytes ++ bytes.val
        bytes_eq := by simp [rawStr, hWl]
        res := .Ok e1
        out' := pback bytes
        eq := by
          unfold encoder.put_string
          simp only [lift, bind_ok, wl.eq, hrr, uncurry_apply_pair, hd, c, ↓reduceIte, he1,
            Slice.index_mut_SliceIndexRangeUsizeSliceInst, hp, hs]
        len_eq := hsl
        outcome := ⟨by simp only [List.length_append]; omega, hw1.trans hw2⟩
      }⟩

/-- The literal with a new name the encoder writes for a field. -/
def fieldOctets (d : Hpack.Decoded) : List UInt8 :=
  PrefixInt.rfcEncode N4 (if d.neverIndexed then 1 else 0) 0 ++
    (PrefixInt.rfcEncode N7 0 d.field.name.length ++ d.field.name) ++
    (PrefixInt.rfcEncode N7 0 d.field.value.length ++ d.field.value)

theorem field_spec (f : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8}
    (h : Arena f done cur) (i : Usize) (hi : i.val < done.length) (out : Slice U8) (pos : Usize)
    (hat : pos.val ≤ out.val.length) :
    Nonempty (WriteOut out pos (fieldOctets done[i.val]) (encoder.field f i out pos)) := by
  obtain ⟨ro⟩ := row_spec f h i hi
  obtain ⟨oc, hoc, hocv⟩ := octets_spec f h i hi
  have hocl : oc.val.length = done[i.val].field.name.length + done[i.val].field.value.length := by
    have := congrArg List.length hocv; simp only [octs, List.length_map, List.length_append] at this
    exact this
  let flags : U8 := if ro.row.never then 16#u8 else 0#u8
  have hflags : (if ro.row.never then ok 16#u8 else ok 0#u8 : Result U8) = ok flags := by
    simp only [flags]; split <;> rfl
  have hf : flags.val % 2 ^ N4.n = 0 := by simp only [flags]; split <;> decide
  have hfv : flags.val / 2 ^ N4.n = if done[i.val].neverIndexed then 1 else 0 := by
    simp only [flags, ← ro.never_eq]; split <;> decide
  obtain ⟨wh⟩ := put_integer_spec N4 4#u8 flags rfl hf out pos hat 0#u64
  have h0 : (0#u64 : U64).val = 0 := rfl
  have hWh : wh.bytes.map oct = PrefixInt.rfcEncode N4 (if done[i.val].neverIndexed then 1 else 0) 0 :=
    wh.bytes_eq.trans (by rw [hfv, h0])
  obtain ⟨sn, hsn, hsnv, -⟩ := ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := ro.row.name } oc
    (by show ro.row.name.val ≤ oc.length; simp [Slice.length]; have := ro.name_eq; omega))
  obtain ⟨sv, hsv, hsvv, -⟩ := ok_of_spec (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
    { start := ro.row.name } oc
    (by show ro.row.name.val ≤ oc.length; simp [Slice.length]; have := ro.name_eq; omega))
  have hsnc : octs sn.val = done[i.val].field.name := by
    rw [hsnv]; simp only [List.slice, List.drop_zero, Nat.sub_zero]
    have := congrArg (List.take done[i.val].field.name.length) hocv
    simp only [octs, List.map_take] at this ⊢
    rw [ro.name_eq, this]; simp
  have hsvc : octs sv.val = done[i.val].field.value := by
    rw [hsvv]
    have := congrArg (List.drop done[i.val].field.name.length) hocv
    simp only [octs, List.map_drop] at this ⊢
    rw [ro.name_eq, this]; simp
  have hsnl : sn.val.length = done[i.val].field.name.length := by rw [← hsnc]; simp [octs]
  have hsvl : sv.val.length = done[i.val].field.value.length := by rw [← hsvc]; simp [octs]
  have hr1 := wh.outcome
  cases hrr1 : wh.res with
  | Err e =>
    rw [hrr1] at hr1
    obtain ⟨wn⟩ := put_string_spec wh.out' 0#usize (by simp) sn
    obtain ⟨wv⟩ := put_string_spec wh.out' 0#usize (by simp) sv
    exact ⟨{
      bytes := wh.bytes ++ wn.bytes ++ wv.bytes
      bytes_eq := by
        simp only [List.map_append, hWh, wn.bytes_eq, wv.bytes_eq, rawStr, fieldOctets, hsnl, hsvl]
        rw [show sn.val.map oct = octs sn.val from rfl, show sv.val.map oct = octs sv.val from rfl,
          hsnc, hsvc]
      res := .Err e
      out' := wh.out'
      eq := by
        unfold encoder.field
        simp only [ro.eq, bind_ok, hoc, hflags, wh.eq, hrr1, uncurry_apply_pair]
      len_eq := wh.len_eq
      outcome := by simp only [List.length_append]; omega
    }⟩
  | Ok next =>
    rw [hrr1] at hr1
    obtain ⟨hnext, hw1⟩ := hr1
    have hnl : next.val ≤ wh.out'.val.length := by have := hw1.end_le hat; rw [wh.len_eq]; omega
    obtain ⟨wn⟩ := put_string_spec wh.out' next hnl sn
    obtain ⟨wv0⟩ := put_string_spec wh.out' 0#usize (by simp) sv
    have hWall : (wh.bytes ++ wn.bytes ++ wv0.bytes).map oct = fieldOctets done[i.val] := by
      simp only [List.map_append, hWh, wn.bytes_eq, wv0.bytes_eq, rawStr, fieldOctets, hsnl, hsvl]
      rw [show sn.val.map oct = octs sn.val from rfl, show sv.val.map oct = octs sv.val from rfl,
        hsnc, hsvc]
    have hr2 := wn.outcome
    cases hrr2 : wn.res with
    | Err e =>
      rw [hrr2] at hr2
      exact ⟨{
        bytes := wh.bytes ++ wn.bytes ++ wv0.bytes
        bytes_eq := hWall
        res := .Err e
        out' := wn.out'
        eq := by
          unfold encoder.field
          simp only [ro.eq, bind_ok, hoc, hflags, wh.eq, hrr1, uncurry_apply_pair,
            Slice.index_SliceIndexRangeToUsizeSliceInst, hsn, wn.eq, hrr2]
        len_eq := wn.len_eq.trans wh.len_eq
        outcome := by have := wh.len_eq; simp only [List.length_append]; omega
      }⟩
    | Ok next2 =>
      rw [hrr2] at hr2
      obtain ⟨hnext2, hw2⟩ := hr2
      have hn2l : next2.val ≤ wn.out'.val.length := by
        have := hw2.end_le hnl; rw [wn.len_eq]; omega
      obtain ⟨wv⟩ := put_string_spec wn.out' next2 hn2l sv
      have hWvv : wv.bytes = wv0.bytes := octs_inj (by
        show wv.bytes.map oct = wv0.bytes.map oct
        rw [wv.bytes_eq, wv0.bytes_eq])
      have hr3 := wv.outcome
      cases hrr3 : wv.res with
      | Err e =>
        rw [hrr3] at hr3
        exact ⟨{
          bytes := wh.bytes ++ wn.bytes ++ wv.bytes
          bytes_eq := by rw [hWvv]; exact hWall
          res := .Err e
          out' := wv.out'
          eq := by
            unfold encoder.field
            simp only [ro.eq, bind_ok, hoc, hflags, wh.eq, hrr1, uncurry_apply_pair,
              Slice.index_SliceIndexRangeToUsizeSliceInst, hsn, wn.eq, hrr2,
              Slice.index_SliceIndexRangeFromUsizeSliceInst, hsv, wv.eq, hrr3]
          len_eq := wv.len_eq.trans (wn.len_eq.trans wh.len_eq)
          outcome := by have := wn.len_eq; have := wh.len_eq; simp only [List.length_append]; omega
        }⟩
      | Ok next3 =>
        rw [hrr3] at hr3
        obtain ⟨hnext3, hw3⟩ := hr3
        rw [hnext] at hw2
        rw [hnext2, hnext] at hw3
        have hw_all := (hw1.trans hw2).trans (by simpa [Nat.add_assoc] using hw3)
        exact ⟨{
          bytes := wh.bytes ++ wn.bytes ++ wv.bytes
          bytes_eq := by rw [hWvv]; exact hWall
          res := .Ok next3
          out' := wv.out'
          eq := by
            unfold encoder.field
            simp only [ro.eq, bind_ok, hoc, hflags, wh.eq, hrr1, uncurry_apply_pair,
              Slice.index_SliceIndexRangeToUsizeSliceInst, hsn, wn.eq, hrr2,
              Slice.index_SliceIndexRangeFromUsizeSliceInst, hsv, wv.eq, hrr3]
          len_eq := wv.len_eq.trans (wn.len_eq.trans wh.len_eq)
          outcome := ⟨by simp only [List.length_append]; omega, by simpa [List.append_assoc] using hw_all⟩
        }⟩

theorem field_list_loop_spec (f : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8}
    (h : Arena f done cur) :
    ∀ (k : Nat) (index : Usize) (out : Slice U8) (e : Usize), done.length - index.val = k →
      index.val ≤ done.length → e.val ≤ out.val.length →
      Nonempty (WriteOut out e (((done.drop index.val).map fieldOctets).flatten)
        (encoder.field_list_loop f out index e)) := by
  intro k
  induction k with
  | zero =>
    intro index out e hk hle he
    have hend : index.val = done.length := by omega
    have c : ¬ index < f.count := by
      intro c; have := (UScalar.lt_equiv _ _).mp c; rw [h.count] at this; omega
    exact ⟨{
      bytes := []
      bytes_eq := by simp [hend]
      res := .Ok e
      out' := out
      eq := by rw [encoder.field_list_loop]; simp only [fields_len, bind_ok, c, ↓reduceIte]
      len_eq := rfl
      outcome := ⟨by simp, Wrote.nil out e.val⟩
    }⟩
  | succ k ih =>
    intro index out e hk hle he
    have hi : index.val < done.length := by omega
    have c : index < f.count := by
      apply (UScalar.lt_equiv _ _).mpr; rw [h.count]; exact hi
    obtain ⟨wf⟩ := field_spec f h index hi out e he
    have hdrop : done.drop index.val = done[index.val] :: done.drop (index.val + 1) :=
      List.drop_eq_getElem_cons hi
    have hle' := h.length_le
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := index) (y := 1#usize)
      (by have := f.rows.property; scalar_tac))
    have h1 : (1#usize : Usize).val = 1 := rfl
    rw [h1] at hi1v
    have hr1 := wf.outcome
    cases hrr1 : wf.res with
    | Err err =>
      rw [hrr1] at hr1
      obtain ⟨wr⟩ := ih i1 wf.out' 0#usize (by omega) (by omega) (by simp)
      exact ⟨{
        bytes := wf.bytes ++ wr.bytes
        bytes_eq := by rw [List.map_append, wf.bytes_eq, wr.bytes_eq, hi1v, hdrop, List.map_cons, List.flatten_cons]
        res := .Err err
        out' := wf.out'
        eq := by
          rw [encoder.field_list_loop]
          simp only [fields_len, bind_ok, c, ↓reduceIte, wf.eq, hrr1, uncurry_apply_pair]
        len_eq := wf.len_eq
        outcome := by simp only [List.length_append]; omega
      }⟩
    | Ok next =>
      rw [hrr1] at hr1
      obtain ⟨hnext, hw1⟩ := hr1
      have hnl : next.val ≤ wf.out'.val.length := by
        have := hw1.end_le he; rw [wf.len_eq]; omega
      obtain ⟨wr⟩ := ih i1 wf.out' next (by omega) (by omega) hnl
      have hr2 := wr.outcome
      cases hrr2 : wr.res with
      | Err err =>
        rw [hrr2] at hr2
        exact ⟨{
          bytes := wf.bytes ++ wr.bytes
          bytes_eq := by rw [List.map_append, wf.bytes_eq, wr.bytes_eq, hi1v, hdrop, List.map_cons, List.flatten_cons]
          res := .Err err
          out' := wr.out'
          eq := by
            rw [encoder.field_list_loop]
            simp only [fields_len, bind_ok, c, ↓reduceIte, wf.eq, hrr1, uncurry_apply_pair,
              hi1, wr.eq, hrr2]
          len_eq := wr.len_eq.trans wf.len_eq
          outcome := by have := wf.len_eq; simp only [List.length_append]; omega
        }⟩
      | Ok e2 =>
        rw [hrr2] at hr2
        obtain ⟨he2, hw2⟩ := hr2
        rw [hnext] at hw2
        exact ⟨{
          bytes := wf.bytes ++ wr.bytes
          bytes_eq := by rw [List.map_append, wf.bytes_eq, wr.bytes_eq, hi1v, hdrop, List.map_cons, List.flatten_cons]
          res := .Ok e2
          out' := wr.out'
          eq := by
            rw [encoder.field_list_loop]
            simp only [fields_len, bind_ok, c, ↓reduceIte, wf.eq, hrr1, uncurry_apply_pair,
              hi1, wr.eq, hrr2]
          len_eq := wr.len_eq.trans wf.len_eq
          outcome := ⟨by simp only [List.length_append]; omega, hw1.trans hw2⟩
        }⟩

/-- The size update a pending reduction requires (RFC 7541 Section 6.3). -/
def sizeOctets : Option Usize → List UInt8
  | some m => PrefixInt.rfcEncode PrefixInt.N5 1 m.val
  | none => []

/-- The context after a block that signalled `pending`. -/
def afterBlock (e : encoder.Encoder) : encoder.Encoder :=
  match e.pending_min with
  | some m => { e with max_size := m, pending_min := none }
  | none => { e with pending_min := none }

/-- Named result of `encoder.Encoder.encode`. -/
structure EncodeBlockOut (e : encoder.Encoder) (f : decoder.Fields) (out : Slice U8) where
  bytes : List U8
  bytes_eq : bytes.map oct = sizeOctets e.pending_min ++ ((fieldsOf f).map fieldOctets).flatten
  res : core.result.Result Usize encoder.EncodeError
  encoder' : encoder.Encoder
  out' : Slice U8
  outcome : match res with
    | .Ok n => n.val = bytes.length ∧ out'.val.take n.val = bytes ∧ encoder' = afterBlock e
    | .Err _ => out.val.length < bytes.length ∧ encoder' = e
  eq : encoder.Encoder.encode e f out = ok (res, encoder', out')

/-- `Encoder::encode`. -/
theorem encode_spec (e : encoder.Encoder) (f : decoder.Fields) (hf : FieldsHolds f)
    (out : Slice U8) : Nonempty (EncodeBlockOut e f out) := by
  obtain ⟨cur, h⟩ := hf
  have h0 : (0#usize : Usize).val = 0 := rfl
  cases hp : e.pending_min with
  | none =>
    obtain ⟨wr⟩ := field_list_loop_spec f h (fieldsOf f).length 0#usize out 0#usize
      (by simp) (by simp) (by simp)
    have hr2 := wr.outcome
    cases hrr2 : wr.res with
    | Err err =>
      rw [hrr2] at hr2
      exact ⟨{
        bytes := wr.bytes
        bytes_eq := by rw [wr.bytes_eq]; simp [sizeOctets, hp]
        res := .Err err
        encoder' := e
        out' := wr.out'
        eq := by
          unfold encoder.Encoder.encode encoder.field_list
          simp only [hp, encoder.size_update, bind_ok, uncurry_apply_pair, wr.eq, hrr2]
        outcome := ⟨by simpa using hr2, rfl⟩
      }⟩
    | Ok n =>
      rw [hrr2] at hr2
      obtain ⟨hn, hw⟩ := hr2
      exact ⟨{
        bytes := wr.bytes
        bytes_eq := by rw [wr.bytes_eq]; simp [sizeOctets, hp]
        res := .Ok n
        encoder' := { e with pending_min := none }
        out' := wr.out'
        eq := by
          unfold encoder.Encoder.encode encoder.field_list
          simp only [hp, encoder.size_update, bind_ok, uncurry_apply_pair, wr.eq, hrr2,
            encoder.Encoder.finish]
        outcome := ⟨by simpa using hn, by have := hw.2; rw [hn]; simpa using this,
          by simp [afterBlock, hp]⟩
      }⟩
  | some m =>
    have hm : (UScalar.cast .U64 m).val = m.val := cast_u64_val m
    obtain ⟨ws⟩ := put_integer_spec PrefixInt.N5 5#u8 32#u8 rfl (by decide) out 0#usize
      (by simp) (UScalar.cast .U64 m)
    have h32 : (32#u8 : U8).val / 2 ^ PrefixInt.N5.n = 1 := rfl
    have hWs : ws.bytes.map oct = PrefixInt.rfcEncode PrefixInt.N5 1 m.val :=
      ws.bytes_eq.trans (by rw [h32, hm])
    have hsz : encoder.size_update (some m) out = ok (ws.res, ws.out') := by
      simp only [encoder.size_update, lift, bind_ok, ws.eq]
    have hr1 := ws.outcome
    cases hrr1 : ws.res with
    | Err err =>
      rw [hrr1] at hr1
      obtain ⟨wr⟩ := field_list_loop_spec f h (fieldsOf f).length 0#usize ws.out' 0#usize
        (by simp) (by simp) (by simp)
      exact ⟨{
        bytes := ws.bytes ++ wr.bytes
        bytes_eq := by rw [List.map_append, hWs, wr.bytes_eq]; simp [sizeOctets, hp]
        res := .Err err
        encoder' := e
        out' := ws.out'
        eq := by
          unfold encoder.Encoder.encode
          simp only [hp, hsz, hrr1, bind_ok, uncurry_apply_pair]
        outcome := ⟨by simp only [List.length_append]; omega, rfl⟩
      }⟩
    | Ok pos =>
      rw [hrr1] at hr1
      obtain ⟨hat, hw1⟩ := hr1
      have hat0 : pos.val = ws.bytes.length := by simpa using hat
      have hal : pos.val ≤ ws.out'.val.length := by
        have := hw1.end_le (by simp); rw [ws.len_eq]; omega
      obtain ⟨wr⟩ := field_list_loop_spec f h (fieldsOf f).length 0#usize ws.out' pos
        (by simp) (by simp) hal
      have hr2 := wr.outcome
      cases hrr2 : wr.res with
      | Err err =>
        rw [hrr2] at hr2
        exact ⟨{
          bytes := ws.bytes ++ wr.bytes
          bytes_eq := by rw [List.map_append, hWs, wr.bytes_eq]; simp [sizeOctets, hp]
          res := .Err err
          encoder' := e
          out' := wr.out'
          eq := by
            unfold encoder.Encoder.encode encoder.field_list
            simp only [hp, hsz, hrr1, bind_ok, uncurry_apply_pair, wr.eq, hrr2]
          outcome := ⟨by have := ws.len_eq; simp only [List.length_append]; omega, rfl⟩
        }⟩
      | Ok n =>
        rw [hrr2] at hr2
        obtain ⟨hn, hw2⟩ := hr2
        exact ⟨{
          bytes := ws.bytes ++ wr.bytes
          bytes_eq := by rw [List.map_append, hWs, wr.bytes_eq]; simp [sizeOctets, hp]
          res := .Ok n
          encoder' := { e with max_size := m, pending_min := none }
          out' := wr.out'
          eq := by
            unfold encoder.Encoder.encode encoder.field_list
            simp only [hp, hsz, hrr1, bind_ok, uncurry_apply_pair, wr.eq, hrr2,
              encoder.Encoder.finish]
          outcome := ⟨by simp only [List.length_append]; omega, by
            have hw1' : Wrote out ws.out' 0 ws.bytes := hw1
            have hw2' : Wrote ws.out' wr.out' (0 + ws.bytes.length) wr.bytes :=
              ⟨hw2.1, (hat0.trans (Nat.zero_add _).symm) ▸ hw2.2⟩
            have h12 := (hw1'.trans hw2').2
            simp only [Nat.zero_add, List.take_zero, List.nil_append, List.length_append] at h12
            exact (congrArg (fun k => wr.out'.val.take k) (hn.trans (by rw [hat0]))).trans h12,
            by simp [afterBlock, hp]⟩
        }⟩

/-! ## `Encoder::new`, `least`, and `Encoder::set_limit` -/

theorem encoder_new_eq (limit : Usize) :
    encoder.Encoder.new limit = ok (encoder.Encoder.mk limit limit none) := by rfl

theorem least_eff (p : Option Usize) (l : Usize) :
    ∃ x, encoder.least p l = ok x ∧
      x.val = (match p.map (·.val) with | some m => min m l.val | none => l.val) := by
  unfold encoder.least
  cases p with
  | none => exact ⟨l, rfl, rfl⟩
  | some q =>
    simp only [Option.map]
    by_cases hq : l < q
    · have := (UScalar.lt_equiv _ _).mp hq
      exact ⟨l, by simp only [hq, ↓reduceIte], by rw [Nat.min_eq_right (by omega)]⟩
    · have : ¬ l.val < q.val := fun h => hq ((UScalar.lt_equiv _ _).mpr h)
      exact ⟨q, by simp only [hq, ↓reduceIte], by rw [Nat.min_eq_left (by omega)]⟩

theorem encoder_set_limit_lt (e : encoder.Encoder) (l x : Usize)
    (hlt : l < e.max_size) (hx : encoder.least e.pending_min l = ok x) :
    encoder.Encoder.set_limit e l = ok { e with limit := l, pending_min := some x } := by
  simp only [encoder.Encoder.set_limit, hlt, ↓reduceIte, hx, bind_ok]

theorem encoder_set_limit_ge (e : encoder.Encoder) (l : Usize) (hge : ¬ l < e.max_size) :
    encoder.Encoder.set_limit e l = ok { e with limit := l } := by
  simp only [encoder.Encoder.set_limit, hge, ↓reduceIte]

end HpackRefines
