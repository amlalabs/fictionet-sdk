module

public import HpackProofs.Lemmas.Fields
public import HpackProofs.Lemmas.Encode

@[expose] public section

set_option autoImplicit false

/-! # The field block encoder: what `Encoder::encode` writes

`encoder::Encoder::encode` writes, at the start of the output, the size
update a pending reduction requires and then one literal with a new name per
field of a `decoder::Fields` arena, never indexed when the field is marked
so. `encode_spec` gives the octets: `blockOctets`, the size update's RFC
encoding (`PrefixInt.rfcEncode` with the 5-bit prefix and pattern `001`)
when one is pending, then for each field the 4-bit-prefix zero with the
literal's pattern, and its name and value as raw string literals. When they
do not fit the output, the encoder refuses and keeps its context.

`push_field_spec`: `Fields::push_field` appends one field to the arena, or
refuses and keeps the arena's fields. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open PrefixIntRefines (oct)

namespace HpackRefines

/-! ## Writes at a position -/

/-- `out'` is `out` with `W` written at `pos`: the same length, and its first
`pos + W.length` octets are the first `pos` of `out`, then `W`. -/
def Wrote (out out' : Slice U8) (pos : Nat) (W : List U8) : Prop :=
  out'.val.length = out.val.length ∧ out'.val.take (pos + W.length) = out.val.take pos ++ W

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

/-- `put_integer` with prefix `N` and the representation's bits `flags`:
from `pos`, the RFC's encoding of `v` when it fits, else the refusal. -/
theorem put_integer_spec (N : PrefixInt.PrefixSize) (p flags : U8) (hp : p.val = N.n)
    (hf : flags.val % 2 ^ N.n = 0) (out : Slice U8) (pos : Usize)
    (hat : pos.val ≤ out.val.length) (v : U64) :
    ∃ W : List U8, W.map oct = PrefixInt.rfcEncode N (flags.val / 2 ^ N.n) v.val ∧
      ∃ r out', encoder.put_integer out pos p flags v = ok (r, out') ∧
        out'.val.length = out.val.length ∧
        match r with
        | .Ok pos' => pos'.val = pos.val + W.length ∧ Wrote out out' pos.val W
        | .Err _ => out.val.length < pos.val + W.length := by
  obtain ⟨q, W, hq, hc, hW⟩ := putInteger_new N p flags hp hf v
  refine ⟨W, hW, ?_⟩
  obtain ⟨rest, back, hr, hrv, hback⟩ := room_eq out pos hat
  obtain ⟨n, done, e', s1, hemit, hn, hs1, hdone⟩ := hc rest
  have hemit' : fictionet_proto_prefix_int.prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit
      q rest = ok ((n, done), e', s1) := hemit
  have hrl : rest.val.length = out.val.length - pos.val := by rw [hrv]; simp
  have hs1l : s1.val.length = rest.val.length := by
    rw [hs1]; simp only [List.length_append, List.length_take, List.length_drop]; omega
  have hbl : (back s1).val = out.val.take pos.val ++ s1.val := hback s1 hs1l
  have hblen : (back s1).val.length = out.val.length := by
    rw [hbl]; simp only [List.length_append, List.length_take]; omega
  unfold encoder.put_integer
  simp only [hq, bind_ok, hr, hemit', uncurry_apply_pair]
  cases done with
  | true =>
    have hnW : n.val = W.length := hdone.mp rfl
    have hsum : pos.val + n.val ≤ Usize.max := by
      have := out.property; omega
    obtain ⟨a', ha', ha'v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := n) hsum)
    simp only [↓reduceIte, ha', bind_ok]
    refine ⟨_, _, rfl, hblen, by omega, hblen, ?_⟩
    rw [hbl, hs1, hnW, List.take_length, ← List.append_assoc]
    exact List.take_left' (by simp; omega)
  | false =>
    have hnW : n.val ≠ W.length := fun h => by simpa using hdone.mpr h
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, _, rfl, hblen, ?_⟩
    omega


/-- A raw string literal (RFC 7541 Section 5.2, `H` clear): its length with
the 7-bit prefix, then its octets. -/
def rawStr (b : List U8) : List UInt8 := PrefixInt.rfcEncode N7 0 b.length ++ b.map oct

/-- `put_string`: from `pos`, the raw string literal of `bytes` when it fits,
else the refusal. -/
theorem put_string_spec (out : Slice U8) (pos : Usize) (hat : pos.val ≤ out.val.length)
    (bytes : Slice U8) :
    ∃ W : List U8, W.map oct = rawStr bytes.val ∧
      ∃ r out', encoder.put_string out pos bytes = ok (r, out') ∧
        out'.val.length = out.val.length ∧
        match r with
        | .Ok pos' => pos'.val = pos.val + W.length ∧ Wrote out out' pos.val W
        | .Err _ => out.val.length < pos.val + W.length := by
  have hlen : (UScalar.cast .U64 (Slice.len bytes)).val = bytes.val.length := by
    rw [cast_u64_val]; simp
  obtain ⟨Wl, hWl, r, out1, hput, hl1, hr⟩ :=
    put_integer_spec N7 7#u8 0#u8 rfl (by decide) out pos hat (UScalar.cast .U64 (Slice.len bytes))
  have hz : (0#u8 : U8).val / 2 ^ N7.n = 0 := rfl
  rw [hz, hlen] at hWl
  refine ⟨Wl ++ bytes.val, by simp [rawStr, hWl], ?_⟩
  have hbl : bytes.length = bytes.val.length := rfl
  have hol : out1.length = out1.val.length := rfl
  unfold encoder.put_string
  simp only [lift, bind_ok, hput, uncurry_apply_pair]
  cases r with
  | Err e =>
    refine ⟨_, _, rfl, hl1, ?_⟩
    simp only at hr ⊢
    simp only [List.length_append]; omega
  | Ok next =>
    obtain ⟨hnext, hw1⟩ := hr
    simp only
    have hnl : next.val ≤ out1.val.length := by
      have : next.val ≤ out.val.length := by
        have := hw1.2
        have h2 : (out1.val.take (pos.val + Wl.length)).length = pos.val + Wl.length := by
          rw [this]; simp; omega
        simp at h2; omega
      omega
    obtain ⟨d, hd, hdv⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len out1) (y := next)
      (by simp only [Slice.len_val]; scalar_tac))
    simp only [Slice.len_val] at hdv
    simp only [hd, bind_ok]
    by_cases big : out.val.length < next.val + bytes.val.length
    · have c : Slice.len bytes > d := by
        apply (UScalar.lt_equiv _ _).mpr
        simp only [Slice.len_val]
        omega
      simp only [c, ↓reduceIte]
      refine ⟨_, _, rfl, hl1, ?_⟩
      simp only [List.length_append]; omega
    · have c : ¬ Slice.len bytes > d := by
        intro c
        have := (UScalar.lt_equiv _ _).mp c
        simp only [Slice.len_val] at this
        omega
      simp only [c, ↓reduceIte]
      obtain ⟨e1, he1, he1v⟩ := ok_of_spec (Usize.add_spec (x := next) (y := Slice.len bytes)
        (by have := out.property; simp only [Slice.len_val]; scalar_tac))
      simp only [Slice.len_val] at he1v
      simp only [he1, bind_ok]
      obtain ⟨p, hp, hs1, hs2, hback⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
          { start := next, «end» := e1 } out1
          (by show next.val ≤ e1.val; omega) (by show e1.val ≤ out1.length; omega))
      obtain ⟨s1, hs, hse⟩ := ok_of_spec
        (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 p.1 bytes
          (by rw [hs2]; simp only [he1v]; omega))
      rw [hse] at hs
      obtain ⟨px, pback⟩ := p
      simp only at hs hback
      simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst, hp, bind_ok,
        uncurry_apply_pair, hs]
      have hset : (pback bytes).val = out1.val.setSlice! next.val bytes.val := by
        rw [hback]; simp
      have hsl : (pback bytes).val.length = out.val.length := by
        rw [hset]; simp [List.length_setSlice!]; omega
      refine ⟨_, _, rfl, hsl, by simp only [List.length_append]; omega, ?_⟩
      have hw2 : Wrote out1 (pback bytes) next.val bytes.val := by
        refine ⟨by omega, ?_⟩
        rw [hset]
        have hm : min bytes.val.length (out1.val.length - next.val) = bytes.val.length := by omega
        simp only [List.setSlice!]
        rw [hm, List.take_of_length_le (Nat.le_refl _), List.take_left' (by simp; omega)]
      rw [hnext] at hw2
      exact hw1.trans hw2

/-! ## Reading the arena -/

theorem fields_len (f : decoder.Fields) : decoder.Fields.len f = ok f.count := rfl

/-- The `i`th row of an arena holding `done` is the `i`th field's. -/
theorem row_spec (f : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8}
    (h : Arena f done cur) (i : Usize) (hi : i.val < done.length) :
    ∃ r, decoder.Fields.row f i = ok (some r) ∧ f.rows.val[i.val]? = some r ∧
      r.start.val = (flat (done.take i.val)).length ∧
      r.name.val = done[i.val].field.name.length ∧
      r.value.val = done[i.val].field.value.length ∧ r.never = done[i.val].neverIndexed := by
  obtain ⟨r, hr, hs, hn, hv, hnv⟩ := h.row i.val hi
  have hle := h.length_le
  have hri : i.val < f.rows.val.length := by omega
  have hr' : f.rows.val[i.val] = r := by
    rw [List.getElem?_eq_getElem hri] at hr; exact Option.some.inj hr
  have c : ¬ i ≥ f.count := by
    intro c; have := (UScalar.le_equiv _ _).mp c; rw [h.count] at this; omega
  refine ⟨r, ?_, hr, hs, hn, hv, hnv⟩
  unfold decoder.Fields.row
  simp only [c, ↓reduceIte, alloc.vec.Vec.index_slice_index]
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec f.rows i hri)
  rw [hx, bind_ok, hxv.trans hr']

/-- The octets of the `i`th field of an arena holding `done`: its name then
its value. -/
theorem octets_spec (f : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8}
    (h : Arena f done cur) (i : Usize) (hi : i.val < done.length) :
    ∃ s : Slice U8, decoder.Fields.impl.octets f i = ok s ∧
      octs s.val = done[i.val].field.name ++ done[i.val].field.value := by
  obtain ⟨r, -, hr, hs, hn, hv, -⟩ := row_spec f h i hi
  have hle := h.length_le
  have hri : i.val < f.rows.val.length := by omega
  have hr' : f.rows.val[i.val] = r := by
    rw [List.getElem?_eq_getElem hri] at hr; exact Option.some.inj hr
  have c : ¬ i ≥ f.count := by
    intro c; have := (UScalar.le_equiv _ _).mp c; rw [h.count] at this; omega
  have hsplit := flat_split done i.val hi
  have hcont := h.content
  unfold written at hcont
  have hend : (flat (done.take i.val)).length + done[i.val].field.name.length +
      done[i.val].field.value.length ≤ f.used.val := by
    rw [h.used, hsplit]; simp only [List.length_append]; omega
  have hu := h.room
  have ho := h.octets
  unfold decoder.Fields.impl.octets
  simp only [c, ↓reduceIte, alloc.vec.Vec.index_slice_index]
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec f.rows i hri)
  have hxr : x = r := hxv.trans hr'
  rw [hx, bind_ok, hxr]
  obtain ⟨a, ha, hav⟩ := ok_of_spec (Usize.add_spec (x := r.start) (y := r.name)
    (by have := f.octets.property; scalar_tac))
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (Usize.add_spec (x := a) (y := r.value)
    (by have := f.octets.property; scalar_tac))
  simp only [ha, hb, bind_ok]
  obtain ⟨s, hs', hsv, -⟩ := ok_of_spec (alloc.vec.Vec.index_Range_spec f.octets
    { start := r.start, «end» := b } (by show r.start.val ≤ b.val; omega)
    (by show b.val ≤ f.octets.length; simp [alloc.vec.Vec.length]; omega))
  refine ⟨s, hs', ?_⟩
  have hname : flat done ++ cur = flat (done.take i.val) ++
      (done[i.val].field.name ++ done[i.val].field.value) ++
      (flat (done.drop (i.val + 1)) ++ cur) := by
    rw [hsplit]; simp only [List.append_assoc]
  rw [hsv]
  have hw := octs_window f.octets.val f.used.val r.start.val
    (r.name.val + r.value.val) (by omega)
  simp only [List.slice] at *
  rw [show b.val - r.start.val = r.name.val + r.value.val by omega, hw, hcont, hname, hs, hn, hv]
  have e := window (flat (done.take i.val)) (done[i.val].field.name ++ done[i.val].field.value)
    (flat (done.drop (i.val + 1)) ++ cur)
  simp only [List.length_append] at e
  exact e


/-! ## One field, the list, the block -/

/-- The literal with a new name the encoder writes for a field: the 4-bit
prefix zero with pattern `0001` when never indexed, else `0000` (RFC 7541
Sections 6.2.2 and 6.2.3), then the name and the value as raw strings. -/
def fieldOctets (d : Hpack.Decoded) : List UInt8 :=
  PrefixInt.rfcEncode N4 (if d.neverIndexed then 1 else 0) 0 ++
    (PrefixInt.rfcEncode N7 0 d.field.name.length ++ d.field.name) ++
    (PrefixInt.rfcEncode N7 0 d.field.value.length ++ d.field.value)

theorem Wrote.nil (out : Slice U8) (pos : Nat) : Wrote out out pos [] := ⟨rfl, by simp⟩

theorem Wrote.end_le {out out' : Slice U8} {pos : Nat} {W : List U8}
    (h : Wrote out out' pos W) (hat : pos ≤ out.val.length) : pos + W.length ≤ out.val.length := by
  have h2 := congrArg List.length h.2
  simp only [List.length_take, List.length_append] at h2
  rw [h.1] at h2
  omega

theorem field_spec (f : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8}
    (h : Arena f done cur) (i : Usize) (hi : i.val < done.length) (out : Slice U8) (pos : Usize)
    (hat : pos.val ≤ out.val.length) :
    ∃ W : List U8, W.map oct = fieldOctets done[i.val] ∧
      ∃ r out', encoder.field f i out pos = ok (r, out') ∧ out'.val.length = out.val.length ∧
        match r with
        | .Ok pos' => pos'.val = pos.val + W.length ∧ Wrote out out' pos.val W
        | .Err _ => out.val.length < pos.val + W.length := by
  obtain ⟨row, hrow, -, -, hn, -, hnv⟩ := row_spec f h i hi
  obtain ⟨oc, hoc, hocv⟩ := octets_spec f h i hi
  have hocl : oc.val.length = done[i.val].field.name.length + done[i.val].field.value.length := by
    have := congrArg List.length hocv; simp only [octs, List.length_map, List.length_append] at this
    exact this
  let flags : U8 := if row.never then 16#u8 else 0#u8
  have hflags : (if row.never then ok 16#u8 else ok 0#u8 : Result U8) = ok flags := by
    simp only [flags]; split <;> rfl
  have hf : flags.val % 2 ^ N4.n = 0 := by simp only [flags]; split <;> decide
  have hfv : flags.val / 2 ^ N4.n = if done[i.val].neverIndexed then 1 else 0 := by
    simp only [flags, ← hnv]; split <;> decide
  obtain ⟨Wh, hWh, r1, out1, hp1, hl1, hr1⟩ := put_integer_spec N4 4#u8 flags rfl hf out pos hat 0#u64
  rw [hfv] at hWh
  have h0 : (0#u64 : U64).val = 0 := rfl
  rw [h0] at hWh
  unfold encoder.field
  simp only [hrow, bind_ok, hoc, hflags, hp1, uncurry_apply_pair]
  -- the name and value slices
  obtain ⟨sn, hsn, hsnv, -⟩ := ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := row.name } oc (by show row.name.val ≤ oc.length; simp [Slice.length]; omega))
  obtain ⟨sv, hsv, hsvv, -⟩ := ok_of_spec (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
    { start := row.name } oc (by show row.name.val ≤ oc.length; simp [Slice.length]; omega))
  have hsnc : octs sn.val = done[i.val].field.name := by
    rw [hsnv]; simp only [List.slice, List.drop_zero, Nat.sub_zero]
    have := congrArg (List.take done[i.val].field.name.length) hocv
    simp only [octs, List.map_take] at this ⊢
    rw [hn, this]; simp
  have hsvc : octs sv.val = done[i.val].field.value := by
    rw [hsvv]
    have := congrArg (List.drop done[i.val].field.name.length) hocv
    simp only [octs, List.map_drop] at this ⊢
    rw [hn, this]; simp
  have hsnl : sn.val.length = done[i.val].field.name.length := by
    rw [← hsnc]; simp [octs]
  have hsvl : sv.val.length = done[i.val].field.value.length := by
    rw [← hsvc]; simp [octs]
  cases r1 with
  | Err e =>
    obtain ⟨Wn, hWn, -⟩ := put_string_spec out1 0#usize (by simp) sn
    obtain ⟨Wv, hWv, -⟩ := put_string_spec out1 0#usize (by simp) sv
    refine ⟨Wh ++ Wn ++ Wv, ?_, _, _, rfl, hl1, ?_⟩
    · simp only [List.map_append, hWh, hWn, hWv, rawStr, fieldOctets, hsnl, hsvl]
      rw [show sn.val.map oct = octs sn.val from rfl, show sv.val.map oct = octs sv.val from rfl,
        hsnc, hsvc]
    · simp only at hr1 ⊢; simp only [List.length_append]; omega
  | Ok next =>
    obtain ⟨hnext, hw1⟩ := hr1
    have hnl : next.val ≤ out1.val.length := by have := hw1.end_le hat; omega
    obtain ⟨Wn, hWn, r2, out2, hp2, hl2, hr2⟩ := put_string_spec out1 next hnl sn
    simp only [Slice.index_SliceIndexRangeToUsizeSliceInst, hsn, bind_ok, hp2,
      uncurry_apply_pair]
    obtain ⟨Wv, hWv, -⟩ := put_string_spec out1 0#usize (by simp) sv
    have hWall : (Wh ++ Wn ++ Wv).map oct = fieldOctets done[i.val] := by
      simp only [List.map_append, hWh, hWn, hWv, rawStr, fieldOctets, hsnl, hsvl]
      rw [show sn.val.map oct = octs sn.val from rfl, show sv.val.map oct = octs sv.val from rfl,
        hsnc, hsvc]
    have hWvl : Wv.length = (PrefixInt.rfcEncode N7 0 sv.val.length).length + sv.val.length := by
      have := congrArg List.length hWv; simp [rawStr] at this; exact this
    cases r2 with
    | Err e =>
      refine ⟨Wh ++ Wn ++ Wv, hWall, _, _, rfl, by omega, ?_⟩
      simp only at hr2 ⊢; simp only [List.length_append]; omega
    | Ok next2 =>
      obtain ⟨hnext2, hw2⟩ := hr2
      have hn2l : next2.val ≤ out2.val.length := by have := hw2.end_le hnl; omega
      obtain ⟨Wv', hWv', r3, out3, hp3, hl3, hr3⟩ := put_string_spec out2 next2 hn2l sv
      have hWvv : Wv' = Wv := octs_inj (by
        show Wv'.map oct = Wv.map oct
        rw [hWv', hWv])
      subst hWvv
      simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst, hsv, bind_ok, hp3]
      refine ⟨Wh ++ Wn ++ Wv', hWall, _, _, rfl, by omega, ?_⟩
      cases r3 with
      | Err e => simp only at hr3 ⊢; simp only [List.length_append]; omega
      | Ok next3 =>
        obtain ⟨hnext3, hw3⟩ := hr3
        refine ⟨by simp only [List.length_append]; omega, ?_⟩
        rw [hnext] at hw2
        rw [hnext2, hnext] at hw3
        have := (hw1.trans hw2).trans (by simpa [Nat.add_assoc] using hw3)
        simpa [List.append_assoc] using this

theorem field_list_loop_spec (f : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8}
    (h : Arena f done cur) :
    ∀ (k : Nat) (index : Usize) (out : Slice U8) (e : Usize), done.length - index.val = k →
      index.val ≤ done.length → e.val ≤ out.val.length →
      ∃ W : List U8, W.map oct = ((done.drop index.val).map fieldOctets).flatten ∧
        ∃ r out', encoder.field_list_loop f out index e = ok (r, out') ∧
          out'.val.length = out.val.length ∧
          match r with
          | .Ok e' => e'.val = e.val + W.length ∧ Wrote out out' e.val W
          | .Err _ => out.val.length < e.val + W.length := by
  intro k
  induction k with
  | zero =>
    intro index out e hk hle he
    have hend : index.val = done.length := by omega
    refine ⟨[], by simp [hend], ?_⟩
    rw [encoder.field_list_loop]
    have c : ¬ index < f.count := by
      intro c; have := (UScalar.lt_equiv _ _).mp c; rw [h.count] at this; omega
    simp only [fields_len, bind_ok, c, ↓reduceIte]
    exact ⟨_, _, rfl, rfl, by simp, Wrote.nil out e.val⟩
  | succ k ih =>
    intro index out e hk hle he
    have hi : index.val < done.length := by omega
    have c : index < f.count := by
      apply (UScalar.lt_equiv _ _).mpr; rw [h.count]; exact hi
    obtain ⟨Wf, hWf, r1, out1, hp1, hl1, hr1⟩ := field_spec f h index hi out e he
    have hdrop : done.drop index.val = done[index.val] :: done.drop (index.val + 1) :=
      List.drop_eq_getElem_cons hi
    rw [encoder.field_list_loop]
    simp only [fields_len, bind_ok, c, ↓reduceIte, hp1, uncurry_apply_pair]
    have hle' := h.length_le
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := index) (y := 1#usize)
      (by have := f.rows.property; scalar_tac))
    have h1 : (1#usize : Usize).val = 1 := rfl
    rw [h1] at hi1v
    cases r1 with
    | Err err =>
      obtain ⟨Wr, hWr, -⟩ := ih i1 out1 0#usize (by omega) (by omega) (by simp)
      refine ⟨Wf ++ Wr, ?_, _, _, rfl, hl1, ?_⟩
      · rw [List.map_append, hWf, hWr, hi1v, hdrop, List.map_cons, List.flatten_cons]
      · simp only at hr1 ⊢; simp only [List.length_append]; omega
    | Ok next =>
      obtain ⟨hnext, hw1⟩ := hr1
      have hnl : next.val ≤ out1.val.length := by have := hw1.end_le he; omega
      obtain ⟨Wr, hWr, r2, out2, hp2, hl2, hr2⟩ := ih i1 out1 next (by omega) (by omega) hnl
      simp only [hi1, bind_ok, hp2]
      refine ⟨Wf ++ Wr, ?_, _, _, rfl, by omega, ?_⟩
      · rw [List.map_append, hWf, hWr, hi1v, hdrop, List.map_cons, List.flatten_cons]
      cases r2 with
      | Err err => simp only at hr2 ⊢; simp only [List.length_append]; omega
      | Ok e2 =>
        obtain ⟨he2, hw2⟩ := hr2
        refine ⟨by simp only [List.length_append]; omega, ?_⟩
        rw [hnext] at hw2
        exact hw1.trans hw2

/-- The size update a pending reduction requires (RFC 7541 Section 6.3): the
5-bit prefix with pattern `001`. -/
def sizeOctets : Option Usize → List UInt8
  | some m => PrefixInt.rfcEncode PrefixInt.N5 1 m.val
  | none => []

/-- The context after a block that signalled `pending`. -/
def afterBlock (e : encoder.Encoder) : encoder.Encoder :=
  match e.pending_min with
  | some m => { e with max_size := m, pending_min := none }
  | none => { e with pending_min := none }

/-- `Encoder::encode`: the octets `W`, which are the size update a pending
reduction requires and then each field's literal, written at the start of
the output with the context moved on, when they fit; else the refusal with
the context kept. -/
theorem encode_spec (e : encoder.Encoder) (f : decoder.Fields) (hf : FieldsHolds f)
    (out : Slice U8) :
    ∃ W : List U8, W.map oct = sizeOctets e.pending_min ++ ((fieldsOf f).map fieldOctets).flatten ∧
      ∃ r e' out', encoder.Encoder.encode e f out = ok (r, e', out') ∧
        match r with
        | .Ok n => n.val = W.length ∧ out'.val.take n.val = W ∧ e' = afterBlock e
        | .Err _ => out.val.length < W.length ∧ e' = e := by
  obtain ⟨cur, h⟩ := hf
  have h0 : (0#usize : Usize).val = 0 := rfl
  cases hp : e.pending_min with
  | none =>
    obtain ⟨Wr, hWr, r2, out2, hp2, hl2, hr2⟩ :=
      field_list_loop_spec f h (fieldsOf f).length 0#usize out 0#usize (by simp) (by simp)
        (by simp)
    refine ⟨Wr, by rw [hWr]; simp [sizeOctets], ?_⟩
    cases r2 with
    | Err err =>
      have hres : encoder.Encoder.encode e f out = ok (.Err err, e, out2) := by
        unfold encoder.Encoder.encode encoder.field_list
        simp only [hp, encoder.size_update, bind_ok]
        simp only [uncurry_apply_pair, hp2, bind_ok]
      exact ⟨_, _, _, hres, by simpa using hr2, rfl⟩
    | Ok n =>
      obtain ⟨hn, hw⟩ := hr2
      have hres : encoder.Encoder.encode e f out =
          ok (.Ok n, { e with pending_min := none }, out2) := by
        unfold encoder.Encoder.encode encoder.field_list
        simp only [hp, encoder.size_update, bind_ok]
        simp only [uncurry_apply_pair, hp2, bind_ok, encoder.Encoder.finish]
      refine ⟨_, _, _, hres, by simpa using hn, ?_, by simp [afterBlock, hp]⟩
      have := hw.2
      rw [hn]; simpa using this
  | some m =>
    have hm : (UScalar.cast .U64 m).val = m.val := cast_u64_val m
    obtain ⟨Ws, hWs, r1, out1, hp1, hl1, hr1⟩ :=
      put_integer_spec PrefixInt.N5 5#u8 32#u8 rfl (by decide) out 0#usize (by simp)
        (UScalar.cast .U64 m)
    have h32 : (32#u8 : U8).val / 2 ^ PrefixInt.N5.n = 1 := rfl
    rw [h32, hm] at hWs
    have hsz : encoder.size_update (some m) out = ok (r1, out1) := by
      simp only [encoder.size_update, lift, bind_ok, hp1]
    cases r1 with
    | Err err =>
      obtain ⟨Wr, hWr, -⟩ := field_list_loop_spec f h (fieldsOf f).length 0#usize out1 0#usize
        (by simp) (by simp) (by simp)
      have hres : encoder.Encoder.encode e f out = ok (.Err err, e, out1) := by
        unfold encoder.Encoder.encode
        simp only [hp, hsz, bind_ok, uncurry_apply_pair]
      refine ⟨Ws ++ Wr, by rw [List.map_append, hWs, hWr]; simp [sizeOctets], _, _, _, hres,
        ?_, rfl⟩
      simp only [List.length_append]
      simp only at hr1
      omega
    | Ok pos =>
      obtain ⟨hat, hw1⟩ := hr1
      have hat0 : pos.val = Ws.length := by simpa using hat
      have hal : pos.val ≤ out1.val.length := by
        have := hw1.end_le (by simp); omega
      obtain ⟨Wr, hWr, r2, out2, hp2, hl2, hr2⟩ :=
        field_list_loop_spec f h (fieldsOf f).length 0#usize out1 pos (by simp) (by simp) hal
      refine ⟨Ws ++ Wr, by rw [List.map_append, hWs, hWr]; simp [sizeOctets], ?_⟩
      cases r2 with
      | Err err =>
        have hres : encoder.Encoder.encode e f out = ok (.Err err, e, out2) := by
          unfold encoder.Encoder.encode encoder.field_list
          simp only [hp, hsz, bind_ok]
          simp only [uncurry_apply_pair, hp2, bind_ok]
        refine ⟨_, _, _, hres, ?_, rfl⟩
        simp only at hr2
        simp only [List.length_append]
        omega
      | Ok n =>
        obtain ⟨hn, hw2⟩ := hr2
        have hres : encoder.Encoder.encode e f out =
            ok (.Ok n, { e with max_size := m, pending_min := none }, out2) := by
          unfold encoder.Encoder.encode encoder.field_list
          simp only [hp, hsz, bind_ok]
          simp only [uncurry_apply_pair, hp2, bind_ok, encoder.Encoder.finish]
        refine ⟨_, _, _, hres, by simp only [List.length_append]; omega, ?_,
          by simp [afterBlock, hp]⟩
        rw [hat0] at hw2
        have := (hw1.trans (by rw [h0, Nat.zero_add]; exact hw2)).2
        rw [h0, Nat.zero_add, List.take_zero, List.nil_append, List.length_append] at this
        rw [hn, hat0]; exact this

/-! ## Building the header list: `push_field` -/

/-- Where the octets of the fields an arena holds end. -/
theorem end_spec (f : decoder.Fields) {done : List Hpack.Decoded} {cur : List UInt8}
    (h : Arena f done cur) : ∃ s : Usize, decoder.Fields.end f = ok s ∧ s.val = (flat done).length := by
  unfold decoder.Fields.end
  by_cases c0 : f.count = 0#usize
  · have hd : done = [] := by
      have := h.count; rw [c0] at this; exact List.eq_nil_of_length_eq_zero (by simpa using this.symm)
    subst hd
    simp only [c0, ↓reduceIte]
    exact ⟨_, rfl, by simp [flat]⟩
  · have hpos : 0 < done.length := by
      have := h.count
      have : f.count.val ≠ 0 := fun e => c0 (by scalar_tac)
      omega
    simp only [c0, ↓reduceIte]
    obtain ⟨j, hj, hjv⟩ := ok_of_spec (Usize.sub_spec (x := f.count) (y := 1#usize)
      (by have := h.count; show 1 ≤ f.count.val; omega))
    have h1 : (1#usize : Usize).val = 1 := rfl
    rw [h1, h.count] at hjv
    have hjl : j.val < done.length := by omega
    obtain ⟨r, -, hr, hs, hn, hv, -⟩ := row_spec f h j hjl
    have hle := h.length_le
    have hri : j.val < f.rows.val.length := by omega
    have hr' : f.rows.val[j.val] = r := by
      rw [List.getElem?_eq_getElem hri] at hr; exact Option.some.inj hr
    have hsplit := flat_split done j.val hjl
    have hdrop : done.drop (j.val + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop] at hsplit
    have hfl : (flat done).length = r.start.val + r.name.val + r.value.val := by
      rw [hsplit, hs, hn, hv]; simp [flat]; omega
    have hu := h.room
    have hul : (flat done).length ≤ f.used.val := by rw [h.used]; omega
    simp only [hj, bind_ok, alloc.vec.Vec.index_slice_index]
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec f.rows j hri)
    rw [hx, bind_ok, hxv.trans hr']
    obtain ⟨a, ha, hav⟩ := ok_of_spec (Usize.add_spec (x := r.start) (y := r.name)
      (by have := f.octets.property; have := h.octets; scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Usize.add_spec (x := a) (y := r.value)
      (by have := f.octets.property; have := h.octets; scalar_tac))
    simp only [ha, hb, bind_ok]
    exact ⟨b, rfl, by omega⟩

/-- An arena with its write position moved back to the end of its fields. -/
theorem Arena.reset {f : decoder.Fields} {done : List Hpack.Decoded} {cur : List UInt8}
    (h : Arena f done cur) (u : Usize) (hu : u.val = (flat done).length) :
    Arena { f with used := u } done [] := by
  have hc := h.content
  unfold written at hc
  refine ⟨h.octets, h.rows, h.count, h.charged, h.within, by simp [hu], ?_, ?_, h.row⟩
  · show u.val ≤ f.budget.val
    have := h.room; have := h.used; omega
  · show octs (f.octets.val.take u.val) = flat done ++ []
    have hul : u.val ≤ f.used.val := by have := h.used; omega
    have := congrArg (List.take u.val) hc
    simp only [octs, List.map_take, List.take_take, Nat.min_eq_left hul] at this ⊢
    rw [this, List.append_nil, hu, List.take_left' rfl]

/-- `Fields::push_field`: the arena then holds its fields and the new one,
or, when that does not fit its budget, its fields as they were. -/
theorem push_field_spec (f : decoder.Fields) (hf : FieldsHolds f) (nm vl : Slice U8)
    (never : Bool) :
    ∃ r f', decoder.Fields.push_field f nm vl never = ok (r, f') ∧ FieldsHolds f' ∧
      f'.budget = f.budget ∧
      match r with
      | .Ok () => fieldsOf f' = fieldsOf f ++ [⟨⟨octs nm.val, octs vl.val⟩, never⟩]
      | .Err _ => fieldsOf f' = fieldsOf f := by
  obtain ⟨cur, h⟩ := hf
  obtain ⟨st, hst, hstv⟩ := end_spec f h
  have h0 := h.reset st hstv
  unfold decoder.Fields.push_field
  simp only [hst, bind_ok]
  obtain ⟨r1, f1, he1, hb1, hr1⟩ := extend_spec _ nm h0
  simp only [he1]
  rcases hr1 with ⟨-, rfl, h1⟩ | ⟨-, rfl, rfl⟩
  · obtain ⟨r2, f2, he2, hb2, hr2⟩ := extend_spec _ vl h1
    simp only [bind_ok, he2, uncurry_apply_pair]
    rcases hr2 with ⟨-, rfl, h2⟩ | ⟨-, rfl, rfl⟩
    · obtain ⟨r3, f3, hc3, hb3, hr3⟩ := close_spec f2 st (Slice.len nm) never h2 hstv
        (by simp [octs])
      simp only [hc3]
      rcases hr3 with ⟨-, rfl, h3⟩ | ⟨-, rfl, rfl⟩
      · simp only [bind_ok]
        refine ⟨_, _, rfl, h3.holds, by rw [hb3, hb2, hb1], ?_⟩
        simp only
        rw [h3.fieldsOf_eq, h.fieldsOf_eq]
        simp [pending, octs]
      · simp only [bind_ok]
        refine ⟨_, _, rfl, (h2.reset st hstv).holds, by simp [hb2, hb1], ?_⟩
        simp only
        rw [(h2.reset st hstv).fieldsOf_eq, h.fieldsOf_eq]
    · refine ⟨_, _, rfl, (h1.reset st hstv).holds, by simp [hb1], ?_⟩
      simp only
      rw [(h1.reset st hstv).fieldsOf_eq, h.fieldsOf_eq]
  · simp only [bind_ok]
    refine ⟨_, _, rfl, h0.holds, rfl, ?_⟩
    simp only
    rw [h0.fieldsOf_eq, h.fieldsOf_eq]

end HpackRefines
