import DhcpRead
import DhcpValues
import DhcpDirection

/-! # The DHCP decoder against the wire spec

`protocols/dhcp/src/dhcp.rs` reads a payload in three steps: `fixed` (size,
'op', 'hlen', the magic cookie), `areas` (the options field, the overload,
the overloaded fields, option 52's place, option 53 joined), and `kind`
(option 53's value). This file proves each translated function against the
rules of the spec's `decode` (RFC 2131 §3, §4.1; RFC 2132 §9.3, §9.6) and
ends in `decode_spec`: on every payload the translated `decode` returns,
and its answer is the spec's reading (the message and its type) or the
spec's rejection.

The message the decoder hands on is `readingOf`: the fixed fields the
translated `decode` returned, and 'chaddr', 'sname', 'file' and every
option value as the translated `chaddr`, `sname`, `file` and `option`
return them. `readingOf_eq` proves that message is the spec's. No value in
it is computed by the spec's own `scan` or `collect`. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_dhcp CodecInputProofs DhcpArea DhcpSpecFacts DhcpRead
open DhcpValues

namespace DhcpDecode

/-- The spec's view of a payload. -/
def wire (sl : Slice U8) : Dhcp.Bytes := sl.val.map ofW

theorem wire_length (sl : Slice U8) : (wire sl).length = sl.val.length := by
  simp [wire]

theorem byteAt_wire (sl : Slice U8) (i : Nat) (h : i < sl.val.length) :
    Dhcp.byteAt (wire sl) i = ofW sl.val[i] := by
  simp [Dhcp.byteAt, wire, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem h]

/-! ## The fixed fields -/

/-- The big-endian 16-bit number at `i`. -/
def w16 (l : List U8) (i : Nat) : Nat := (l.getD i 0#u8).val * 256 + (l.getD (i + 1) 0#u8).val

/-- The big-endian 32-bit number at `i`. -/
def w32 (l : List U8) (i : Nat) : Nat := w16 l i * 65536 + w16 l (i + 2)

theorem getD_eq (l : List U8) (i : Nat) (h : i < l.length) : l.getD i 0#u8 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem w16_lt (l : List U8) (i : Nat) : w16 l i < 65536 := by
  have := u8_lt (l.getD i 0#u8)
  have := u8_lt (l.getD (i + 1) 0#u8)
  unfold w16; omega

theorem cast16 (x : U8) : (UScalar.cast .U16 x : U16).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by have := u8_lt x; simp [UScalarTy.numBits]; omega)

theorem cast32 (x : U16) : (UScalar.cast .U32 x : U32).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by have := x.hmax; simp [UScalarTy.numBits] at this ⊢; omega)

theorem be16_spec (sl : Slice U8) (pos : Usize) (h : pos.val + 1 < sl.val.length) :
    ∃ r, dhcp.be16 sl pos = ok r ∧ r.val = w16 sl.val pos.val := by
  unfold dhcp.be16
  rw [idx sl pos (by omega), bind_ok]
  simp only [lift, bind_ok]
  have h0 := u8_lt sl.val[pos.val]
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (U16.mul_spec (x := UScalar.cast .U16 sl.val[pos.val])
    (y := 256#u16) (by rw [cast16]; scalar_tac))
  have hi2v' : i2.val = sl.val[pos.val].val * 256 := by rw [hi2v, cast16]; rfl
  rw [hi2, bind_ok]
  obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
    (by scalar_tac))
  have hi3v' : i3.val = pos.val + 1 := by simpa using hi3v
  rw [hi3, bind_ok]
  have hi3l : i3.val < sl.val.length := by omega
  rw [idx sl i3 hi3l, bind_ok]
  have h1 := u8_lt sl.val[i3.val]
  obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (U16.add_spec (x := i2)
    (y := UScalar.cast .U16 sl.val[i3.val]) (by rw [cast16, hi2v']; scalar_tac))
  refine ⟨r, hr, ?_⟩
  rw [hrv, cast16, hi2v', ← getD_eq _ _ hi3l, hi3v', w16, getD_eq sl.val pos.val (by omega)]

theorem be32_spec (sl : Slice U8) (pos : Usize) (h : pos.val + 3 < sl.val.length) :
    ∃ r, dhcp.be32 sl pos = ok r ∧ r.val = w32 sl.val pos.val := by
  unfold dhcp.be32
  obtain ⟨a, ha, hav⟩ := be16_spec sl pos (by omega)
  rw [ha, bind_ok]
  simp only [lift, bind_ok]
  have ha16 := w16_lt sl.val pos.val
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (U32.mul_spec (x := UScalar.cast .U32 a)
    (y := 65536#u32) (by rw [cast32, hav]; scalar_tac))
  rw [hi2, bind_ok]
  obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (Usize.add_spec (x := pos) (y := 2#usize)
    (by scalar_tac))
  rw [hi3, bind_ok]
  obtain ⟨c, hc, hcv⟩ := be16_spec sl i3 (by simp at hi3v; omega)
  rw [hc, bind_ok]
  have hc16 := w16_lt sl.val i3.val
  obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (U32.add_spec (x := i2)
    (y := UScalar.cast .U32 c) (by rw [cast32, hcv]; rw [cast32, hav] at hi2v; scalar_tac))
  refine ⟨r, hr, ?_⟩
  rw [cast32] at hi2v hrv
  simp at hi3v
  rw [hrv, hi2v, hav, hcv, w32, hi3v]
  simp

/-- The translated header holds the payload's fixed fields. -/
structure HeaderIs (l : List U8) (hd : dhcp.Header) : Prop where
  op : hd.op = l.getD 0 0#u8
  htype : hd.htype = l.getD 1 0#u8
  hlen : hd.hlen = l.getD 2 0#u8
  hops : hd.hops = l.getD 3 0#u8
  xid : hd.xid.val = w32 l 4
  secs : hd.secs.val = w16 l 8
  flags : hd.flags.val = w16 l 10
  ciaddr : hd.ciaddr.val = w32 l 12
  yiaddr : hd.yiaddr.val = w32 l 16
  siaddr : hd.siaddr.val = w32 l 20
  giaddr : hd.giaddr.val = w32 l 24

theorem header_spec (sl : Slice U8) (h : 28 ≤ sl.val.length) :
    ∃ hd, dhcp.header sl = ok hd ∧ HeaderIs sl.val hd := by
  unfold dhcp.header
  rw [idx sl 0#usize (by simp; omega), bind_ok, idx sl 1#usize (by simp; omega), bind_ok,
    idx sl 2#usize (by simp; omega), bind_ok, idx sl 3#usize (by simp; omega), bind_ok]
  obtain ⟨a4, h4, v4⟩ := be32_spec sl 4#usize (by simp; omega)
  obtain ⟨a8, h8, v8⟩ := be16_spec sl 8#usize (by simp; omega)
  obtain ⟨a10, h10, v10⟩ := be16_spec sl 10#usize (by simp; omega)
  obtain ⟨a12, h12, v12⟩ := be32_spec sl 12#usize (by simp; omega)
  obtain ⟨a16, h16, v16⟩ := be32_spec sl 16#usize (by simp; omega)
  obtain ⟨a20, h20, v20⟩ := be32_spec sl 20#usize (by simp; omega)
  obtain ⟨a24, h24, v24⟩ := be32_spec sl 24#usize (by simp; omega)
  rw [h4, bind_ok, h8, bind_ok, h10, bind_ok, h12, bind_ok, h16, bind_ok, h20, bind_ok, h24, bind_ok]
  refine ⟨_, rfl, ⟨?_, ?_, ?_, ?_, v4, v8, v10, v12, v16, v20, v24⟩⟩
  · exact (getD_eq sl.val 0 (by omega)).symm
  · exact (getD_eq sl.val 1 (by omega)).symm
  · exact (getD_eq sl.val 2 (by omega)).symm
  · exact (getD_eq sl.val 3 (by omega)).symm

#print axioms header_spec

/-! ## The magic cookie and 'op' -/

theorem cookie_spec (sl : Slice U8) (h : 240 ≤ sl.val.length) :
    dhcp.cookie sl = ok (decide (Dhcp.slice (wire sl) Dhcp.optionsOffset 4 = Dhcp.cookie)) := by
  have e : Dhcp.slice (wire sl) Dhcp.optionsOffset 4 =
      [ofW sl.val[236], ofW sl.val[237], ofW sl.val[238], ofW sl.val[239]] := by
    simp only [Dhcp.slice, Dhcp.optionsOffset, wire]
    rw [← List.map_drop, ← List.map_take]
    apply List.ext_getElem
    · simp; omega
    · intro i h1 _
      simp at h1
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
  rw [e]
  unfold dhcp.cookie
  have i236 : dhcp.OPTIONS_AT.val = 236 := by simp [dhcp.OPTIONS_AT]
  rw [idx sl dhcp.OPTIONS_AT (by rw [i236]; omega), bind_ok]
  simp only [i236]
  have hc : ∀ (x : U8) (n : Nat), n < 256 → (ofW x = UInt8.ofNat n ↔ x.val = n) :=
    fun x n hn => ofW_code x n hn
  by_cases c0 : sl.val[236] = 99#u8
  · obtain ⟨j1, hj1, hj1v⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.OPTIONS_AT)
      (y := 1#usize) (by rw [i236]; scalar_tac))
    obtain ⟨j2, hj2, hj2v⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.OPTIONS_AT)
      (y := 2#usize) (by rw [i236]; scalar_tac))
    obtain ⟨j3, hj3, hj3v⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.OPTIONS_AT)
      (y := 3#usize) (by rw [i236]; scalar_tac))
    rw [i236] at hj1v hj2v hj3v
    simp at hj1v hj2v hj3v
    simp only [c0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hj1, bind_ok,
      idx sl j1 (by omega), hj2, idx sl j2 (by omega), hj3, idx sl j3 (by omega), hj1v, hj2v, hj3v]
    have e0 : ofW (99#u8) = 99 := rfl
    by_cases c1 : sl.val[237] = 130#u8
    · by_cases c2 : sl.val[238] = 83#u8
      · by_cases c3 : sl.val[239] = 99#u8
        · simp [c1, c2, c3]; rfl
        · have : ofW sl.val[239] ≠ 99 := fun h' => c3 ((ofW_eq _ _).mp h')
          simp [c1, c2, c3, Dhcp.cookie, this]
      · have : ofW sl.val[238] ≠ 83 := fun h' => c2 ((ofW_eq _ _).mp h')
        simp [c1, c2, Dhcp.cookie, this]
    · have : ofW sl.val[237] ≠ 130 := fun h' => c1 ((ofW_eq _ _).mp h')
      simp [c1, Dhcp.cookie, this]
  · have : ofW sl.val[236] ≠ 99 := fun h' => c0 ((ofW_eq _ _).mp h')
    simp [c0, Dhcp.cookie, this]

#print axioms cookie_spec

theorem known_op_spec (op : U8) :
    dhcp.known_op op = ok (decide (op.val = 1 ∨ op.val = 2)) := by
  unfold dhcp.known_op
  split
  · congr 1
  · congr 1
  · rename_i h1 h2
    have a1 : op.val ≠ 1 := by
      intro h; apply h1; apply UScalar.eq_of_val_eq; rw [h]; rfl
    have a2 : op.val ≠ 2 := by
      intro h; apply h2; apply UScalar.eq_of_val_eq; rw [h]; rfl
    simp [a1, a2]


/-! ## The fixed part -/

/-- The spec's name for each refusal. -/
def rejectOf : dhcp.Reject → Dhcp.Reject
  | .TooShort => .tooShort
  | .TooLong => .tooLong
  | .BadOp => .badOp
  | .BadHlen => .badHlen
  | .BadCookie => .badCookie
  | .OptionsOverrun => .optionsOverrun
  | .BadOverload => .badOverload
  | .FileOverrun => .fileOverrun
  | .SnameOverrun => .snameOverrun
  | .OverloadOutsideOptions => .overloadOutsideOptions
  | .NoMessageType => .noMessageType
  | .BadMessageType => .badMessageType

theorem min_val : dhcp.MIN_MESSAGE.val = 240 := by simp [dhcp.MIN_MESSAGE]
theorem max_val : dhcp.MAX_MESSAGE.val = 65507 := by simp [dhcp.MAX_MESSAGE]
theorem file_val : dhcp.FILE_AT.val = 108 := by simp [dhcp.FILE_AT]
theorem sname_val : dhcp.SNAME_AT.val = 44 := by simp [dhcp.SNAME_AT]
theorem options_val : dhcp.OPTIONS_AT.val = 236 := by simp [dhcp.OPTIONS_AT]

theorem opOk_iff (sl : Slice U8) (h : 1 ≤ sl.val.length) (hd : dhcp.Header)
    (hh : HeaderIs sl.val hd) : OpOk (wire sl) ↔ (hd.op.val = 1 ∨ hd.op.val = 2) := by
  rw [OpOk, byteAt_wire sl 0 h, ofW_toNat, hh.op, getD_eq sl.val 0 h]

theorem hlen_iff (sl : Slice U8) (h : 3 ≤ sl.val.length) (hd : dhcp.Header)
    (hh : HeaderIs sl.val hd) : (16 < (Dhcp.byteAt (wire sl) 2).toNat) ↔ hd.hlen > 16#u8 := by
  rw [byteAt_wire sl 2 h, ofW_toNat, hh.hlen, getD_eq sl.val 2 h]
  constructor <;> intro h' <;> scalar_tac

theorem fixed_spec (sl : Slice U8) :
    ∃ r, dhcp.fixed sl = ok r ∧
      match r with
      | .Ok hd => FixedOk (wire sl) ∧ HeaderIs sl.val hd
      | .Err e => Dhcp.decode (wire sl) = .error (rejectOf e) := by
  unfold dhcp.fixed
  have wl := wire_length sl
  by_cases h1 : Slice.len sl < dhcp.MIN_MESSAGE
  · have h1' : (wire sl).length < Dhcp.optionsOffset + 4 := by
      have := (UScalar.lt_equiv _ _).mp h1; rw [min_val, Slice.len_val] at this; simp [Slice.length] at this; simp [wire_length, Dhcp.optionsOffset]; omega
    simp only [h1, ↓reduceIte]
    exact ⟨_, rfl, decode_tooShort _ h1'⟩
  have h1' : ¬ (wire sl).length < Dhcp.optionsOffset + 4 := by
    have : ¬ (Slice.len sl).val < dhcp.MIN_MESSAGE.val := fun h => h1 ((UScalar.lt_equiv _ _).mpr h)
    rw [min_val, Slice.len_val] at this; simp [Slice.length] at this; simp [wire_length, Dhcp.optionsOffset]; omega
  have hl : 240 ≤ sl.val.length := by simp [Dhcp.optionsOffset] at h1'; omega
  simp only [h1, ↓reduceIte]
  by_cases h2 : Slice.len sl > dhcp.MAX_MESSAGE
  · have h2' : 65507 < (wire sl).length := by
      have := (UScalar.lt_equiv _ _).mp h2; rw [max_val, Slice.len_val] at this; simp [Slice.length] at this; simp [wire_length]; omega
    simp only [h2, ↓reduceIte]
    exact ⟨_, rfl, decode_tooLong _ h1' h2'⟩
  have h2' : ¬ 65507 < (wire sl).length := by
    have : ¬ dhcp.MAX_MESSAGE.val < (Slice.len sl).val := fun h => h2 ((UScalar.lt_equiv _ _).mpr h)
    rw [max_val, Slice.len_val] at this; simp [Slice.length] at this; simp [wire_length]; omega
  simp only [h2, ↓reduceIte]
  obtain ⟨hd, hhd, hh⟩ := header_spec sl (by omega)
  rw [hhd, bind_ok, known_op_spec, bind_ok]
  by_cases hop : hd.op.val = 1 ∨ hd.op.val = 2
  · simp only [hop, decide_true, ↓reduceIte]
    have hop' := (opOk_iff sl (by omega) hd hh).mpr hop
    by_cases hh2 : hd.hlen > 16#u8
    · simp only [hh2, ↓reduceIte]
      exact ⟨_, rfl, decode_badHlen _ h1' h2' hop' ((hlen_iff sl (by omega) hd hh).mpr hh2)⟩
    have hh2' : ¬ 16 < (Dhcp.byteAt (wire sl) 2).toNat :=
      fun h => hh2 ((hlen_iff sl (by omega) hd hh).mp h)
    simp only [hh2, ↓reduceIte]
    rw [cookie_spec sl hl, bind_ok]
    by_cases hc : Dhcp.slice (wire sl) Dhcp.optionsOffset 4 = Dhcp.cookie
    · simp only [hc, decide_true, ↓reduceIte]
      exact ⟨_, rfl, ⟨h1', h2', hop', hh2', hc⟩, hh⟩
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, decode_badCookie _ h1' h2' hop' hh2' hc⟩
  · simp only [hop, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, decode_badOp _ h1' h2' (fun h => hop ((opOk_iff sl (by omega) hd hh).mp h))⟩

#print axioms fixed_spec


/-! ## One-octet values: the overload and the message type -/

/-- The spec's overload. -/
def ovOf : dhcp.Overload → Option Dhcp.Overload
  | .None => none
  | .File => some .file
  | .Sname => some .sname
  | .Both => some .both

/-- The spec's message type. -/
def typeOf : dhcp.MessageType → Dhcp.MessageType
  | .Discover => .discover
  | .Offer => .offer
  | .Request => .request
  | .Decline => .decline
  | .Ack => .ack
  | .Nak => .nak
  | .Release => .release
  | .Inform => .inform

theorem file_spec (o : dhcp.Overload) : dhcp.Overload.file o = ok (Dhcp.usesFile (ovOf o)) := by
  cases o <;> rfl

theorem sname_spec (o : dhcp.Overload) : dhcp.Overload.sname o = ok (Dhcp.usesSname (ovOf o)) := by
  cases o <;> rfl

/-- A joined value of exactly one octet, as `Joined::octet` reads it. -/
theorem octet_canon (j : dhcp.Joined) (v : Dhcp.Bytes) (h : Canon j (some v)) :
    (if j.len = 1#u8 then some j.first else none) =
      (if v.length = 1 then some (toW (Dhcp.byteAt v 0)) else none) := by
  obtain ⟨_, hl, hf⟩ := h
  simp only [Option.getD_some] at hl
  by_cases h1 : v.length = 1
  · obtain ⟨x, hx⟩ : ∃ x, v = [x] := by
      cases v with
      | nil => simp at h1
      | cons x w => cases w with
        | nil => exact ⟨x, rfl⟩
        | cons _ _ => simp at h1
    subst hx
    have : j.len = 1#u8 := UScalar.eq_of_val_eq (by simpa using hl)
    simp [this, hf x [] rfl, Dhcp.byteAt]
  · have : j.len ≠ 1#u8 := by
      intro h'
      have := congrArg UScalar.val h'
      simp at this
      omega
    simp [this, h1]

theorem toW_lit (x : UInt8) (n : Nat) (hn : n < 256) (h : x.toNat = n) :
    toW x = UScalar.ofNatCore n (by simp [UScalarTy.numBits]; omega) :=
  UScalar.eq_of_val_eq (by simp [← h]; rfl)

theorem overload_spec (j : dhcp.Joined) (insts : List (UInt8 × Dhcp.Bytes))
    (hc : Canon j (Dhcp.collect insts 52)) :
    ∃ r, dhcp.overload j = ok r ∧
      match r with
      | some o => Dhcp.overloadOf insts = .ok (ovOf o)
      | none => ∃ e, Dhcp.overloadOf insts = .error e := by
  unfold dhcp.overload Dhcp.overloadOf
  cases hcol : Dhcp.collect insts 52 with
  | none =>
    rw [hcol] at hc
    have : j.seen = false := by simpa using hc.1
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩
  | some v =>
    rw [hcol] at hc
    have hs : j.seen = true := by simpa using hc.1
    simp only [hs, ↓reduceIte, octet_spec, bind_ok, octet_canon j v hc]
    by_cases h1 : v.length = 1
    · simp only [h1, ↓reduceIte]
      have hv : (toW (Dhcp.byteAt v 0)).val = (Dhcp.byteAt v 0).toNat := rfl
      by_cases c1 : (Dhcp.byteAt v 0).toNat = 1
      · rw [toW_lit _ 1 (by omega) c1]
        refine ⟨_, rfl, ?_⟩
        simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h1, c1, ovOf]
      by_cases c2 : (Dhcp.byteAt v 0).toNat = 2
      · rw [toW_lit _ 2 (by omega) c2]
        refine ⟨_, rfl, ?_⟩
        simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h1, c2, ovOf]
      by_cases c3 : (Dhcp.byteAt v 0).toNat = 3
      · rw [toW_lit _ 3 (by omega) c3]
        refine ⟨_, rfl, ?_⟩
        simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h1, c3, ovOf]
      refine ⟨none, ?_, (), ?_⟩
      · split
        · rename_i heq; exact absurd (by rw [← hv, heq]; rfl) c1
        · rename_i heq; exact absurd (by rw [← hv, heq]; rfl) c2
        · rename_i heq; exact absurd (by rw [← hv, heq]; rfl) c3
        · rfl
      · have hdn : Dhcp.Kind.overload.decode v = none := by
          simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h1]
          simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hdn]
    · simp only [h1, ↓reduceIte]
      refine ⟨_, rfl, (), ?_⟩
      simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h1]

#print axioms overload_spec

/-- The translation's message type of a code, as the spec names it. -/
theorem of_spec (code : U8) :
    ∃ r, dhcp.MessageType.of code = ok r ∧
      (r.map typeOf) = Dhcp.MessageType.ofCode code.val := by
  unfold dhcp.MessageType.of
  split
  any_goals exact ⟨_, rfl, rfl⟩
  rename_i n1 n2 n3 n4 n5 n6 n7 n8
  refine ⟨none, rfl, ?_⟩
  unfold Dhcp.MessageType.ofCode
  split <;> rename_i h <;> first
    | rfl
    | (exfalso; first
        | exact n1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        | exact n2 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        | exact n3 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        | exact n4 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        | exact n5 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        | exact n6 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        | exact n7 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        | exact n8 (UScalar.eq_of_val_eq (by rw [h]; rfl)))


/-! ## The option areas -/

/-- An option ran past its area: the scan stopped in a length or a value. -/
def ranOver : dhcp.Phase → Bool
  | .Length => true
  | .Value => true
  | .Code => false
  | .Ended => false

theorem overran_spec (a : dhcp.Area) : dhcp.Area.overran a = ok (ranOver a.phase) := by
  unfold dhcp.Area.overran ranOver
  cases a.phase <;> rfl

theorem stop_overrun {p : dhcp.Phase} {st : Dhcp.ScanStop} (h : StopIs p st) :
    ranOver p = true ↔ st = .overrun := by
  cases st with
  | ended rest => simp only [StopIs] at h; simp [h, ranOver]
  | unterminated => simp only [StopIs] at h; simp [h, ranOver]
  | overrun => simp only [StopIs] at h; rcases h with h | h <;> simp [h, ranOver]

/-- What a scan from the start reads over an area's octets `l`. -/
theorem area_read (l : List U8) :
    StopIs (feed fullM byteM dhcp.Area.START l).1.phase (Dhcp.scan (l.map ofW)).stop ∧
    ((Dhcp.scan (l.map ofW)).stop ≠ .overrun →
      Canon (feed fullM byteM dhcp.Area.START l).1.overload
        (Dhcp.collect (Dhcp.scan (l.map ofW)).insts 52) ∧
      Canon (feed fullM byteM dhcp.Area.START l).1.kind
        (Dhcp.collect (Dhcp.scan (l.map ofW)).insts 53)) := by
  have h := feed_scan l.length l (le_refl _) dhcp.Area.START none none (by simp [dhcp.Area.START])
    start_inv (by simpa [dhcp.Area.START] using canon_none)
    (by simpa [dhcp.Area.START] using canon_none)
  simpa using h

theorem scanOverloaded_overrun (a : Dhcp.Area) (r : Dhcp.Reject) (bytes : Dhcp.Bytes)
    (h : (Dhcp.scan bytes).stop = .overrun) : Dhcp.scanOverloaded a r bytes = .error r := by
  simp [Dhcp.scanOverloaded, h]

theorem scanOverloaded_ok (a : Dhcp.Area) (r : Dhcp.Reject) (bytes : Dhcp.Bytes)
    (h : (Dhcp.scan bytes).stop ≠ .overrun) :
    ∃ fs, Dhcp.scanOverloaded a r bytes = .ok fs ∧ fs.insts = (Dhcp.scan bytes).insts := by
  cases hst : (Dhcp.scan bytes).stop with
  | overrun => exact absurd hst h
  | unterminated =>
    exact ⟨⟨(Dhcp.scan bytes).insts, [.unterminated a]⟩, by simp [Dhcp.scanOverloaded, hst], rfl⟩
  | ended rest =>
    exact ⟨⟨(Dhcp.scan bytes).insts, if rest.all (· == 0) then [] else [.trailing a]⟩,
      by simp [Dhcp.scanOverloaded, hst], rfl⟩

theorem field_spec (sl : Slice U8) (used : Bool) (start stop : Usize)
    (h1 : start.val ≤ stop.val) (h2 : stop.val ≤ sl.val.length) :
    dhcp.field sl used start stop =
      ok (if used then (feed fullM byteM dhcp.Area.START (sl.val.slice start.val stop.val)).1
        else dhcp.Area.START) := by
  unfold dhcp.field
  cases used
  · rfl
  · simp only [↓reduceIte]
    exact scan_spec sl start stop h1 h2

theorem slice_wire (sl : Slice U8) (a n : Nat) :
    (sl.val.slice a (a + n)).map ofW = Dhcp.slice (wire sl) a n := by
  simp [List.slice, Dhcp.slice, wire, List.map_take, List.map_drop]

theorem drop_wire (sl : Slice U8) (a : Nat) :
    (sl.val.slice a sl.val.length).map ofW = (wire sl).drop a := by
  simp only [List.slice, wire, List.map_take, List.map_drop]
  rw [List.take_of_length_le]
  simp

/-- `Joined::then`: the joined value of one part, then another. -/
theorem then_canon (a b : dhcp.Joined) (oa ob : Option Dhcp.Bytes) (ha : Canon a oa)
    (hb : Canon b ob) : ∃ r, dhcp.Joined.then a b = ok r ∧ Canon r (joinO oa ob) := by
  have hbl := u8_lt b.len
  rw [then_spec a b (by omega)]
  refine ⟨_, rfl, ?_⟩
  obtain ⟨ha1, al, af⟩ := ha
  obtain ⟨bs, bl, bf⟩ := hb
  cases ob with
  | none =>
    have hz : b.len = 0#u8 := UScalar.eq_of_val_eq (by simpa using bl)
    have hs : b.seen = false := by simpa using bs
    simp only [hz, ↓reduceIte, hs, Bool.or_false, joinO_none_right]
    exact ⟨ha1, al, af⟩
  | some w =>
    have hs : b.seen = true := by simpa using bs
    cases w with
    | nil =>
      have hz : b.len = 0#u8 := UScalar.eq_of_val_eq (by simpa using bl)
      simp only [hz, ↓reduceIte, hs, Bool.or_true]
      refine ⟨by cases oa <;> rfl, ?_, ?_⟩
      · cases oa <;> simpa using al
      · intro x w h
        cases oa with
        | none => simp at h
        | some u => simp at h; exact af x w (by simp [h])
    | cons y t =>
      have hnz : b.len ≠ 0#u8 := by
        intro h; have := congrArg UScalar.val h; simp at bl this; omega
      have hal := u8_lt a.len
      simp only [hnz, ↓reduceIte, hs, Bool.or_true]
      refine ⟨by cases oa <;> rfl, ?_, ?_⟩
      · show (addJ a b.first b.len.val).len.val = _
        rw [addJ_len]
        cases oa with
        | none => simp at al bl ⊢; omega
        | some u => simp at al bl ⊢; omega
      · intro x w h
        show (addJ a b.first b.len.val).first = toW x
        simp only [addJ]
        cases oa with
        | none =>
          simp at h al
          have hz : a.len = 0#u8 := UScalar.eq_of_val_eq (by simpa using al)
          simp [hz, bf y t rfl, h.1]
        | some u =>
          cases u with
          | nil =>
            simp at h al
            have hz : a.len = 0#u8 := UScalar.eq_of_val_eq (by simpa using al)
            simp [hz, bf y t rfl, h.1]
          | cons z u =>
            simp at h al
            have hnz' : a.len ≠ 0#u8 := by
              intro h0; have := congrArg UScalar.val h0; simp at this; omega
            simp [hnz', af z u rfl, h.1]

/-- What the scan of an overloaded field reads: when `used`, the field's
octets from the start; otherwise nothing. -/
theorem field_read (sl : Slice U8) (used : Bool) (a : Dhcp.Area) (r : Dhcp.Reject)
    (start stop n : Nat) (hn : stop = start + n) :
    let F := if used then (feed fullM byteM dhcp.Area.START (sl.val.slice start stop)).1
      else dhcp.Area.START
    (ranOver F.phase = true →
      used = true ∧ Dhcp.scanOverloaded a r (Dhcp.slice (wire sl) start n) = .error r) ∧
    (ranOver F.phase = false → ∃ fs : Dhcp.AreaScan,
      (if used then Dhcp.scanOverloaded a r (Dhcp.slice (wire sl) start n) = .ok fs
        else fs = ⟨[], []⟩) ∧
      Canon F.overload (Dhcp.collect fs.insts 52) ∧ Canon F.kind (Dhcp.collect fs.insts 53)) := by
  intro F
  subst hn
  have hrd := area_read (sl.val.slice start (start + n))
  rw [slice_wire] at hrd
  obtain ⟨hstop, hcan⟩ := hrd
  have hov := stop_overrun hstop
  cases used
  · refine ⟨fun h => by simp [F, dhcp.Area.START, ranOver] at h, fun _ => ⟨⟨[], []⟩, rfl, ?_, ?_⟩⟩
    · simpa [F, dhcp.Area.START] using canon_none
    · simpa [F, dhcp.Area.START] using canon_none
  · refine ⟨fun h => ⟨rfl, scanOverloaded_overrun _ _ _ (hov.mp h)⟩, fun h => ?_⟩
    have hno : (Dhcp.scan (Dhcp.slice (wire sl) start n)).stop ≠ .overrun := by
      intro h'; rw [← hov] at h'; simp [F] at h; rw [h] at h'; cases h'
    obtain ⟨fs, hfs, hfi⟩ := scanOverloaded_ok a r _ hno
    obtain ⟨k52, k53⟩ := hcan hno
    exact ⟨fs, by simpa using hfs, by simpa [F, hfi] using k52, by simpa [F, hfi] using k53⟩

theorem areas_spec (sl : Slice U8) (hf : FixedOk (wire sl)) :
    ∃ r, dhcp.areas sl = ok r ∧
      match r with
      | .Ok (o, j) => ∃ fs ss, AreasOk (wire sl) (ovOf o) fs ss ∧
          (fs.insts ++ ss.insts).any (fun p => p.1 == 52) = false ∧
          Canon j (Dhcp.collect (instsOf (wire sl) fs ss) 53)
      | .Err e => Dhcp.decode (wire sl) = .error (rejectOf e) := by
  have hl : 240 ≤ sl.val.length := by
    have := hf.long; simp [wire_length, Dhcp.optionsOffset] at this; omega
  have hlen : (Slice.len sl).val = sl.val.length := by rw [Slice.len_val]
  unfold dhcp.areas
  dsimp only
  rw [scan_spec sl dhcp.MIN_MESSAGE (Slice.len sl) (by rw [min_val, hlen]; omega) (by rw [hlen]),
    bind_ok, overran_spec, bind_ok]
  rw [min_val, hlen]
  have hopt := area_read (sl.val.slice 240 sl.val.length)
  rw [drop_wire sl 240] at hopt
  obtain ⟨hstop, hcan⟩ := hopt
  have hov := stop_overrun hstop
  cases hA : ranOver (feed fullM byteM dhcp.Area.START (sl.val.slice 240 sl.val.length)).1.phase
  · have hover : (Dhcp.scan ((wire sl).drop 240)).stop ≠ .overrun := by
      intro h; rw [← hov, hA] at h; cases h
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨c52, c53⟩ := hcan hover
    obtain ⟨ro, hro, hrov⟩ := overload_spec _ _ c52
    rw [hro, bind_ok]
    cases ro with
    | none => exact ⟨_, rfl, decode_badOverload _ hf hover hrov⟩
    | some o =>
      simp only
      have hoo : OptionsOk (wire sl) (ovOf o) := ⟨hover, hrov⟩
      rw [file_spec, bind_ok, field_spec sl _ dhcp.FILE_AT dhcp.OPTIONS_AT
        (by rw [file_val, options_val]; omega) (by rw [options_val]; omega), bind_ok,
        overran_spec, bind_ok, file_val, options_val]
      obtain ⟨fover, fok⟩ := field_read sl (Dhcp.usesFile (ovOf o)) .file .fileOverrun 108 236 128
        rfl
      cases hF : ranOver (if Dhcp.usesFile (ovOf o) = true then
          (feed fullM byteM dhcp.Area.START (sl.val.slice 108 236)).1 else dhcp.Area.START).phase
      · obtain ⟨fs, hfs, fc52, fc53⟩ := fok hF
        have hfs' : FileIs (wire sl) (ovOf o) fs := hfs
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [sname_spec, bind_ok, field_spec sl _ dhcp.SNAME_AT dhcp.FILE_AT
          (by rw [sname_val, file_val]; omega) (by rw [file_val]; omega), bind_ok,
          overran_spec, bind_ok, sname_val, file_val]
        obtain ⟨sover, sok⟩ := field_read sl (Dhcp.usesSname (ovOf o)) .sname .snameOverrun 44 108
          64 rfl
        cases hS : ranOver (if Dhcp.usesSname (ovOf o) = true then
            (feed fullM byteM dhcp.Area.START (sl.val.slice 44 108)).1 else dhcp.Area.START).phase
        · obtain ⟨ss, hss, sc52, sc53⟩ := sok hS
          have hss' : SnameIs (wire sl) (ovOf o) ss := hss
          have ha : AreasOk (wire sl) (ovOf o) fs ss := ⟨hoo, hfs', hss'⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          have fseen := fc52.1
          have sseen := sc52.1
          rw [collect_isSome] at fseen sseen
          generalize hFv : (if Dhcp.usesFile (ovOf o) = true then
            (feed fullM byteM dhcp.Area.START (sl.val.slice 108 236)).1 else dhcp.Area.START) = F
            at fseen fc53 ⊢
          generalize hSv : (if Dhcp.usesSname (ovOf o) = true then
            (feed fullM byteM dhcp.Area.START (sl.val.slice 44 108)).1 else dhcp.Area.START) = S
            at sseen sc53 ⊢
          by_cases hfo : F.overload.seen = true
          · simp only [hfo, ↓reduceIte]
            refine ⟨_, rfl, decode_outside _ hf _ fs ss ha ?_⟩
            rw [List.any_append, ← fseen, hfo]; rfl
          · have hfo' : F.overload.seen = false := by simpa using hfo
            simp only [hfo', Bool.false_eq_true, ↓reduceIte]
            by_cases hso : S.overload.seen = true
            · simp only [hso, ↓reduceIte]
              refine ⟨_, rfl, decode_outside _ hf _ fs ss ha ?_⟩
              rw [List.any_append, ← sseen, hso]; exact Bool.or_true _
            · have hso' : S.overload.seen = false := by simpa using hso
              simp only [hso', Bool.false_eq_true, ↓reduceIte]
              obtain ⟨j1, hj1, cj1⟩ := then_canon _ F.kind _ _ c53 fc53
              rw [hj1, bind_ok]
              obtain ⟨j2, hj2, cj2⟩ := then_canon j1 S.kind _ _ cj1 sc53
              rw [hj2, bind_ok]
              refine ⟨_, rfl, fs, ss, ha, ?_, ?_⟩
              · rw [List.any_append, ← fseen, ← sseen, hfo', hso']; rfl
              · rw [instsOf, collect_append, collect_append]
                exact cj2
        · obtain ⟨hu, he⟩ := sover hS
          simp only [↓reduceIte]
          exact ⟨_, rfl, decode_snameOverrun _ hf _ hoo fs hfs' _ hu he⟩
      · obtain ⟨hu, he⟩ := fover hF
        simp only [↓reduceIte]
        exact ⟨_, rfl, decode_fileOverrun _ hf _ hoo _ hu he⟩
  · have hover : (Dhcp.scan ((wire sl).drop 240)).stop = .overrun := hov.mp hA
    simp only [↓reduceIte]
    exact ⟨_, rfl, decode_optionsOverrun _ hf hover⟩

#print axioms areas_spec


/-! ## Option 53 -/

theorem kind_spec (j : dhcp.Joined) (o : Option Dhcp.Bytes) (hc : Canon j o) :
    ∃ r, dhcp.kind j = ok r ∧
      match r with
      | .Ok k => ∃ v, o = some v ∧
          Dhcp.Kind.messageType.decode v = some (.messageType (typeOf k))
      | .Err .NoMessageType => o = none
      | .Err .BadMessageType => ∃ v, o = some v ∧
          ∀ t, Dhcp.Kind.messageType.decode v ≠ some (.messageType t)
      | .Err _ => False := by
  unfold dhcp.kind
  cases o with
  | none =>
    have : j.seen = false := by simpa using hc.1
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, trivial⟩
  | some v =>
    have hs : j.seen = true := by simpa using hc.1
    simp only [hs, ↓reduceIte, octet_spec, bind_ok, octet_canon j v hc]
    by_cases h1 : v.length = 1
    · simp only [h1, ↓reduceIte]
      obtain ⟨r, hr, hrv⟩ := of_spec (toW (Dhcp.byteAt v 0))
      rw [hr, bind_ok]
      have hdec : Dhcp.Kind.messageType.decode v =
          (Dhcp.MessageType.ofCode (Dhcp.byteAt v 0).toNat).map Dhcp.Value.messageType := by
        simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h1]
      have hval : (toW (Dhcp.byteAt v 0)).val = (Dhcp.byteAt v 0).toNat := rfl
      rw [hval] at hrv
      cases r with
      | none =>
        refine ⟨_, rfl, v, rfl, fun t ht => ?_⟩
        rw [hdec, ← hrv] at ht
        simp at ht
      | some k =>
        refine ⟨_, rfl, v, rfl, ?_⟩
        rw [hdec, ← hrv]
        rfl
    · simp only [h1, ↓reduceIte]
      refine ⟨_, rfl, v, rfl, fun t ht => ?_⟩
      simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h1] at ht

#print axioms kind_spec

/-! ## The message a reading means -/

/-- Every option instance of a payload with overload `ov`, in the order of
interpretation (RFC 2131 §4.1, RFC 3396 §5): the options field, then
'file' and 'sname' when they hold options. -/
def instsR (b : Dhcp.Bytes) (ov : Option Dhcp.Overload) : List (UInt8 × Dhcp.Bytes) :=
  (Dhcp.scan (b.drop (Dhcp.optionsOffset + 4))).insts ++
    (if Dhcp.usesFile ov then (Dhcp.scan (Dhcp.slice b Dhcp.fileOffset 128)).insts else []) ++
    (if Dhcp.usesSname ov then (Dhcp.scan (Dhcp.slice b Dhcp.snameOffset 64)).insts else [])

theorem scanOverloaded_insts {a : Dhcp.Area} {r : Dhcp.Reject} {bytes : Dhcp.Bytes}
    {fs : Dhcp.AreaScan} (h : Dhcp.scanOverloaded a r bytes = .ok fs) :
    fs.insts = (Dhcp.scan bytes).insts := by
  unfold Dhcp.scanOverloaded at h
  cases hst : (Dhcp.scan bytes).stop <;> simp [hst] at h <;> rw [← h]

theorem instsOf_eq (b : Dhcp.Bytes) (ov : Option Dhcp.Overload) (fs ss : Dhcp.AreaScan)
    (ha : AreasOk b ov fs ss) : instsOf b fs ss = instsR b ov := by
  have hf := ha.file
  have hs := ha.sname
  unfold FileIs at hf
  unfold SnameIs at hs
  unfold instsOf instsR
  by_cases hu : Dhcp.usesFile ov = true <;> by_cases hv : Dhcp.usesSname ov = true <;>
    simp only [hu, hv, Bool.false_eq_true, ↓reduceIte] at hf hs ⊢ <;>
    (try rw [scanOverloaded_insts hf]) <;> (try rw [scanOverloaded_insts hs]) <;>
    (try rw [hf]) <;> (try rw [hs])

/-- The spec's meaning of a translated reading of payload `b`: the fixed
fields the translation read, and the spec's own 'chaddr', 'sname', 'file'
and options for the overload it found. Proofs compare against it; the
decoder returns `readingOf`, which takes those values from the translation. -/
def messageOf (b : Dhcp.Bytes) (m : dhcp.Message) : Dhcp.Message where
  op := if m.header.op = 1#u8 then .bootRequest else .bootReply
  htype := ofW m.header.htype
  hlen := ofW m.header.hlen
  hops := ofW m.header.hops
  xid := UInt32.ofNat m.header.xid.val
  secs := UInt16.ofNat m.header.secs.val
  broadcast := decide (32768 ≤ m.header.flags.val)
  reservedFlags := UInt16.ofNat (m.header.flags.val % 32768)
  ciaddr := UInt32.ofNat m.header.ciaddr.val
  yiaddr := UInt32.ofNat m.header.yiaddr.val
  siaddr := UInt32.ofNat m.header.siaddr.val
  giaddr := UInt32.ofNat m.header.giaddr.val
  chaddr := Dhcp.slice b 28 16
  sname := if Dhcp.usesSname (ovOf m.overload) then .options
    else (Dhcp.textField .sname (Dhcp.slice b Dhcp.snameOffset 64)).1
  file := if Dhcp.usesFile (ovOf m.overload) then .options
    else (Dhcp.textField .file (Dhcp.slice b Dhcp.fileOffset 128)).1
  opts := Dhcp.collect (instsR b (ovOf m.overload))

theorem beNat2 (a b : U8) : Wire.beNat [a, b] = a.val * 256 + b.val := by
  simp [Wire.beNat]

theorem beNat4 (a b c d : U8) :
    Wire.beNat [a, b, c, d] = (a.val * 256 + b.val) * 65536 + (c.val * 256 + d.val) := by
  simp [Wire.beNat]; omega

theorem mk_ofW (x : U8) : (⟨(ofW x).toBitVec⟩ : U8) = x := rfl

theorem word32_wire (sl : Slice U8) (i : Nat) (h : i + 3 < sl.val.length) :
    Dhcp.word32 (wire sl) i = UInt32.ofNat (w32 sl.val i) := by
  simp only [Dhcp.word32, Dhcp.be32, byteAt_wire sl i (by omega), byteAt_wire sl (i + 1) (by omega),
    byteAt_wire sl (i + 2) (by omega), byteAt_wire sl (i + 3) (by omega), List.map_cons, List.map_nil,
    mk_ofW, beNat4]
  apply congrArg
  unfold w32 w16
  rw [getD_eq _ i (by omega), getD_eq _ (i + 1) (by omega), getD_eq _ (i + 2) (by omega),
    getD_eq _ (i + 2 + 1) (by omega)]

theorem be16_wire (sl : Slice U8) (i : Nat) (h : i + 1 < sl.val.length) :
    Dhcp.be16 (Dhcp.byteAt (wire sl) i) (Dhcp.byteAt (wire sl) (i + 1)) =
      UInt16.ofNat (w16 sl.val i) := by
  simp only [Dhcp.be16, byteAt_wire sl i (by omega), byteAt_wire sl (i + 1) (by omega),
    List.map_cons, List.map_nil, mk_ofW, beNat2]
  apply congrArg
  unfold w16
  rw [getD_eq _ i (by omega), getD_eq _ (i + 1) (by omega)]

theorem msgOf_eq (sl : Slice U8) (hl : 240 ≤ sl.val.length) (m : dhcp.Message)
    (hh : HeaderIs sl.val m.header) :
    msgOf (wire sl) (opOf (wire sl)) (ovOf m.overload) (instsR (wire sl) (ovOf m.overload)) =
      messageOf (wire sl) m := by
  have b0 := byteAt_wire sl 0 (by omega)
  have b1 := byteAt_wire sl 1 (by omega)
  have b2 := byteAt_wire sl 2 (by omega)
  have b3 := byteAt_wire sl 3 (by omega)
  have b10 := byteAt_wire sl 10 (by omega)
  have b11 := byteAt_wire sl 11 (by omega)
  have g0 := getD_eq sl.val 0 (by omega)
  have g1 := getD_eq sl.val 1 (by omega)
  have g2 := getD_eq sl.val 2 (by omega)
  have g3 := getD_eq sl.val 3 (by omega)
  have g10 := getD_eq sl.val 10 (by omega)
  have g11 := getD_eq sl.val 11 (by omega)
  have l10 := u8_lt sl.val[10]
  have l11 := u8_lt sl.val[11]
  have hfl := hh.flags
  simp only [w16, g10, g11] at hfl
  simp only [msgOf, messageOf, opOf, b0, b1, b2, b3, b10, b11, hh.op, hh.htype, hh.hlen,
    hh.hops, g0, g1, g2, g3, ofW_toNat, word32_wire sl 4 (by omega), word32_wire sl 12 (by omega),
    word32_wire sl 16 (by omega), word32_wire sl 20 (by omega), word32_wire sl 24 (by omega),
    be16_wire sl 8 (by omega), hh.xid, hh.secs, hh.ciaddr, hh.yiaddr, hh.siaddr, hh.giaddr, hfl]
  congr 1
  · by_cases h : sl.val[0].val = 1
    · have : sl.val[0] = 1#u8 := UScalar.eq_of_val_eq (by simpa using h)
      simp [this]
    · have : sl.val[0] ≠ 1#u8 := fun h' => h (by rw [h']; rfl)
      simp [h, this]
  · simp only [decide_eq_decide]; omega
  · congr 1; omega


/-! ## The values, from the translation -/

theorem area_options (sl : Slice U8) :
    area sl.val 240 sl.val.length = (wire sl).drop (Dhcp.optionsOffset + 4) := by
  simp [area, List.slice, wire, Dhcp.optionsOffset, List.map_drop]

theorem area_field (sl : Slice U8) (off len : Nat) :
    area sl.val off (off + len) = Dhcp.slice (wire sl) off len := by
  simp [area, List.slice, wire, Dhcp.slice, List.map_take, List.map_drop]

/-- Every option instance, as the three areas the translation gathers. -/
theorem instsR_areas (sl : Slice U8) (ov : Option Dhcp.Overload) :
    instsR (wire sl) ov =
      (Dhcp.scan (area sl.val 240 sl.val.length)).insts ++
        fieldInsts (Dhcp.usesFile ov) sl.val 108 236 ++
        fieldInsts (Dhcp.usesSname ov) sl.val 44 108 := by
  unfold instsR fieldInsts
  rw [area_options, area_field sl 108 128, area_field sl 44 64]
  rfl

/-- The translated `option`, on a payload long enough to be a message and
an output as long as the payload: it returns, the value always fits, and it
is the spec's joined value of the code (`collect`, RFC 3396 §7) over every
option area in the order of interpretation (RFC 2131 §4.1). -/
theorem option_spec (sl : Slice U8) (ov : dhcp.Overload) (code : U8) (out : Slice U8)
    (hl : 240 ≤ sl.val.length) (hroom : sl.val.length ≤ out.val.length) :
    ∃ r out', dhcp.option sl ov code out = ok (r, out') ∧ out'.val.length = out.val.length ∧
      match r with
      | .Absent => Dhcp.collect (instsR (wire sl) (ovOf ov)) (ofW code) = none
      | .Held n => n.val ≤ out'.val.length ∧ Dhcp.collect (instsR (wire sl) (ovOf ov)) (ofW code) =
          some ((out'.val.take n.val).map ofW)
      | .NoRoom => False := by
  unfold dhcp.option
  have hlen : (Slice.len sl).val = sl.val.length := by simp
  have hshort : ¬ Slice.len sl < dhcp.MIN_MESSAGE := by
    intro h
    have := (UScalar.lt_equiv _ _).mp h
    rw [min_val, hlen] at this
    omega
  simp only [hshort, ↓reduceIte]
  have h0 : Holds dhcp.Gathered.NONE out none :=
    ⟨by simp [dhcp.Gathered.NONE], by simp [dhcp.Gathered.NONE],
      by simp [dhcp.Gathered.NONE], by simp [dhcp.Gathered.NONE]⟩
  obtain ⟨f1, o1, hg1, hl1, hh1⟩ := gather_spec sl dhcp.MIN_MESSAGE (Slice.len sl) code out
    dhcp.Gathered.NONE none (by rw [min_val, hlen]; omega) (by rw [hlen]) h0
    (by rw [min_val, hlen]; simp; omega)
  rw [min_val, hlen, joinO_none_left] at hh1
  have b1 := field_length true sl.val 240 sl.val.length (ofW code) (le_refl _)
  simp only [fieldInsts, ↓reduceIte] at b1
  obtain ⟨f2, o2, hg2, hl2, hh2⟩ := gather_field_spec sl (Dhcp.usesFile (ovOf ov)) dhcp.FILE_AT
    dhcp.OPTIONS_AT code o1 f1 _ (by rw [file_val, options_val]; omega)
    (by rw [options_val]; omega) hh1 (by rw [file_val, options_val, hl1]; omega)
  rw [file_val, options_val] at hh2
  have b2 := field_length (Dhcp.usesFile (ovOf ov)) sl.val 108 236 (ofW code) (by omega)
  obtain ⟨f3, o3, hg3, hl3, hh3⟩ := gather_field_spec sl (Dhcp.usesSname (ovOf ov)) dhcp.SNAME_AT
    dhcp.FILE_AT code o2 f2 _ (by rw [sname_val, file_val]; omega)
    (by rw [file_val]; omega) hh2
    (by rw [sname_val, file_val, hl2, hl1, joinO_getD, List.length_append]; omega)
  rw [sname_val, file_val, ← collect_append, ← collect_append, ← instsR_areas] at hh3
  refine ⟨if f3.seen then (if f3.fits then .Held f3.len else .NoRoom) else .Absent, o3, ?_,
    by rw [hl3, hl2, hl1], ?_⟩
  · cases hs : f3.seen <;> cases hf : f3.fits <;>
      simp [hg1, file_spec, hg2, sname_spec, hg3, hs, hf]
  · rw [hh3.fits, hh3.seen]
    cases hc : Dhcp.collect (instsR (wire sl) (ovOf ov)) (ofW code) with
    | none => simp
    | some v =>
      have hv := hh3.value
      rw [hc] at hv
      simp only [Option.isSome_some, ↓reduceIte, hv, Option.getD_some, and_true]
      exact hh3.room

#print axioms option_spec

/-- The translated `option` returns on every payload, overload, code and
output: it never panics, whatever the output's length. -/
theorem option_returns (sl : Slice U8) (ov : dhcp.Overload) (code : U8) (out : Slice U8) :
    ∃ r out', dhcp.option sl ov code out = ok (r, out') := by
  unfold dhcp.option
  have hlen : (Slice.len sl).val = sl.val.length := by simp
  by_cases hshort : Slice.len sl < dhcp.MIN_MESSAGE
  · exact ⟨.Absent, out, by simp [hshort]⟩
  have hl : 240 ≤ sl.val.length := by
    have : ¬ (Slice.len sl).val < dhcp.MIN_MESSAGE.val :=
      fun h => hshort ((UScalar.lt_equiv _ _).mpr h)
    rw [min_val, hlen] at this
    omega
  obtain ⟨f1, o1, hg1, -⟩ := gather_loop_returns sl (Slice.len sl) code (by rw [hlen]) _
    dhcp.MIN_MESSAGE out dhcp.Gathered.NONE (le_refl _)
  have hfield : ∀ (used : Bool) (a b : Usize) (o : Slice U8) (f : dhcp.Gathered),
      b.val ≤ sl.val.length → ∃ f' o', dhcp.gather_field sl used a b code o f = ok (f', o') := by
    intro used a b o f hb
    unfold dhcp.gather_field
    cases used
    · exact ⟨f, o, by simp⟩
    · obtain ⟨f', o', h, -⟩ := gather_loop_returns sl b code hb _ a o f (le_refl _)
      exact ⟨f', o', by simpa using h⟩
  obtain ⟨f2, o2, hg2⟩ := hfield (Dhcp.usesFile (ovOf ov)) dhcp.FILE_AT dhcp.OPTIONS_AT o1 f1
    (by rw [options_val]; omega)
  obtain ⟨f3, o3, hg3⟩ := hfield (Dhcp.usesSname (ovOf ov)) dhcp.SNAME_AT dhcp.FILE_AT o2 f2
    (by rw [file_val]; omega)
  have hg1' : dhcp.gather sl dhcp.MIN_MESSAGE (Slice.len sl) code out dhcp.Gathered.NONE =
      ok (f1, o1) := hg1
  refine ⟨if f3.seen then (if f3.fits then .Held f3.len else .NoRoom) else .Absent, o3, ?_⟩
  cases hs : f3.seen <;> cases hf : f3.fits <;>
    simp [hshort, hg1', file_spec, hg2, sname_spec, hg3, hs, hf]

#print axioms option_returns

/-- The output option values are read into: as long as the payload, so
every value fits (`option_spec`). -/
def roomFor (sl : Slice U8) : Slice U8 :=
  Slice.from (List.replicate sl.val.length 0#u8) (by simp)

theorem roomFor_length (sl : Slice U8) : (roomFor sl).val.length = sl.val.length := by
  simp [roomFor]

/-- The octets a translated call returned. -/
def octets (r : Result (Slice U8)) : Dhcp.Bytes :=
  match r.match with
  | .ok s => s.val.map ofW
  | _ => []

/-- The flag a translated call returned. -/
def flagOf (r : Result Bool) : Bool :=
  match r.match with
  | .ok b => b
  | _ => false

/-- The value a translated `option` call returned: the octets it wrote. -/
def valueOf (r : Result (dhcp.Value × Slice U8)) : Option Dhcp.Bytes :=
  match r.match with
  | .ok (.Held n, out) => some ((out.val.take n.val).map ofW)
  | _ => none

/-- The message a translated reading `m` of the payload `sl` is: the fixed
fields `decode` returned, 'chaddr', 'sname' and 'file' as the translated
`chaddr`, `sname` and `file` return them, and each option's value as the
translated `option` returns it. -/
def readingOf (sl : Slice U8) (m : dhcp.Message) : Dhcp.Message where
  op := if m.header.op = 1#u8 then .bootRequest else .bootReply
  htype := ofW m.header.htype
  hlen := ofW m.header.hlen
  hops := ofW m.header.hops
  xid := UInt32.ofNat m.header.xid.val
  secs := UInt16.ofNat m.header.secs.val
  broadcast := decide (32768 ≤ m.header.flags.val)
  reservedFlags := UInt16.ofNat (m.header.flags.val % 32768)
  ciaddr := UInt32.ofNat m.header.ciaddr.val
  yiaddr := UInt32.ofNat m.header.yiaddr.val
  siaddr := UInt32.ofNat m.header.siaddr.val
  giaddr := UInt32.ofNat m.header.giaddr.val
  chaddr := octets (dhcp.chaddr sl)
  sname := if flagOf (dhcp.Overload.sname m.overload) then .options
    else .text (octets (dhcp.sname sl))
  file := if flagOf (dhcp.Overload.file m.overload) then .options
    else .text (octets (dhcp.file sl))
  opts := fun c => valueOf (dhcp.option sl m.overload (toW c) (roomFor sl))

/-- What the translation returns for a payload long enough to be a message
is the spec's meaning of it: 'chaddr', the text of 'sname' and 'file', and
the joined value of every option code. -/
theorem readingOf_eq (sl : Slice U8) (hl : 240 ≤ sl.val.length) (m : dhcp.Message) :
    readingOf sl m = messageOf (wire sl) m := by
  have h1 : octets (dhcp.chaddr sl) = Dhcp.slice (wire sl) 28 16 := by
    obtain ⟨s, hs, hv⟩ := chaddr_spec sl (by omega)
    simp only [octets, hs]
    exact hv
  have h2 : (if flagOf (dhcp.Overload.sname m.overload) then Dhcp.FieldContent.options
      else .text (octets (dhcp.sname sl))) =
      (if Dhcp.usesSname (ovOf m.overload) then Dhcp.FieldContent.options
        else (Dhcp.textField .sname (Dhcp.slice (wire sl) Dhcp.snameOffset 64)).1) := by
    obtain ⟨s, hs, hv⟩ := text_spec sl dhcp.SNAME_AT dhcp.FILE_AT
      (by rw [sname_val, file_val]; omega) (by rw [file_val]; omega)
    rw [sname_val, file_val, area_field sl 44 64] at hv
    have ht : dhcp.sname sl = ok s := hs
    simp [sname_spec, ht, flagOf, octets, hv, Dhcp.textField, Dhcp.snameOffset]
  have h3 : (if flagOf (dhcp.Overload.file m.overload) then Dhcp.FieldContent.options
      else .text (octets (dhcp.file sl))) =
      (if Dhcp.usesFile (ovOf m.overload) then Dhcp.FieldContent.options
        else (Dhcp.textField .file (Dhcp.slice (wire sl) Dhcp.fileOffset 128)).1) := by
    obtain ⟨s, hs, hv⟩ := text_spec sl dhcp.FILE_AT dhcp.OPTIONS_AT
      (by rw [file_val, options_val]; omega) (by rw [options_val]; omega)
    rw [file_val, options_val, area_field sl 108 128] at hv
    have ht : dhcp.file sl = ok s := hs
    simp [file_spec, ht, flagOf, octets, hv, Dhcp.textField, Dhcp.fileOffset]
  have h4 : (fun c => valueOf (dhcp.option sl m.overload (toW c) (roomFor sl))) =
      Dhcp.collect (instsR (wire sl) (ovOf m.overload)) := by
    funext c
    obtain ⟨r, out', hr, -, hv⟩ := option_spec sl m.overload (toW c) (roomFor sl) hl
      (by rw [roomFor_length])
    rw [ofW_toW] at hv
    cases r with
    | Absent => simp [valueOf, hr, hv]
    | Held n => simp [valueOf, hr, hv]
    | NoRoom => exact absurd hv id
  simp only [readingOf, messageOf, h1, h2, h3, h4]

#print axioms readingOf_eq

/-! ## The decoder -/

theorem msgType_of (m : Dhcp.Message) (v : Dhcp.Bytes) (t : Dhcp.MessageType)
    (hv : m.opts 53 = some v) (hd : Dhcp.Kind.messageType.decode v = some (.messageType t)) :
    m.msgType = some t := by
  simp [Dhcp.Message.msgType, Dhcp.Message.value, hv, Dhcp.kindOf, hd]

/-- The translated `decode`, on every payload: it returns, and its answer
is the spec's reading (the message, its type) or the spec's rejection. -/
theorem decode_spec (sl : Slice U8) :
    ∃ r, dhcp.decode sl = ok r ∧
      match r with
      | .Ok m => ∃ rd, Dhcp.decode (wire sl) = .ok rd ∧ rd.msg = messageOf (wire sl) m ∧
          rd.msg.msgType = some (typeOf m.kind)
      | .Err e => Dhcp.decode (wire sl) = .error (rejectOf e) := by
  unfold dhcp.decode
  obtain ⟨r1, hr1, hv1⟩ := fixed_spec sl
  rw [hr1, bind_ok]
  cases r1 with
  | Err e =>
    simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
    exact ⟨_, rfl, hv1⟩
  | Ok hd =>
    obtain ⟨hf, hh⟩ := hv1
    have hl : 240 ≤ sl.val.length := by
      have := hf.long; simp [wire_length, Dhcp.optionsOffset] at this; omega
    simp only [Library.result_branch_ok, bind_ok]
    obtain ⟨r2, hr2, hv2⟩ := areas_spec sl hf
    rw [hr2, bind_ok]
    cases r2 with
    | Err e =>
      simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
      exact ⟨_, rfl, hv2⟩
    | Ok p =>
      obtain ⟨o, j⟩ := p
      obtain ⟨fs, ss, ha, h52, hcj⟩ := hv2
      simp only [Library.result_branch_ok, bind_ok]
      obtain ⟨r3, hr3, hv3⟩ := kind_spec j _ hcj
      simp only [uncurry, hr3, bind_ok]
      cases r3 with
      | Ok k =>
        simp only [Library.result_branch_ok, bind_ok]
        obtain ⟨v, hv, hdec⟩ := hv3
        obtain ⟨rd, hrd, hmsg⟩ := decode_ok _ hf _ fs ss ha h52 v hv _ hdec
        refine ⟨_, rfl, rd, hrd, ?_, ?_⟩
        · rw [hmsg, instsOf_eq _ _ _ _ ha]
          exact msgOf_eq sl hl ⟨hd, o, k⟩ hh
        · apply msgType_of _ v _ _ hdec
          rw [hmsg]
          exact hv
      | Err e =>
        simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
        refine ⟨_, rfl, ?_⟩
        cases e with
        | NoMessageType => exact decode_noType _ hf _ fs ss ha h52 hv3
        | BadMessageType =>
          obtain ⟨v, hv, hdec⟩ := hv3
          exact decode_badType _ hf _ fs ss ha h52 v hv hdec
        | _ => exact absurd hv3 id

#print axioms decode_spec

/-- A wire octet list as a slice, for payloads a slice can hold. -/
def sliceOf (b : Dhcp.Bytes) (h : b.length ≤ Usize.max) : Slice U8 :=
  Slice.from (b.map toW) (by simp; scalar_tac)

theorem wire_sliceOf (b : Dhcp.Bytes) (h : b.length ≤ Usize.max) : wire (sliceOf b h) = b := by
  simp [wire, sliceOf]
  conv_rhs => rw [← List.map_id b]
  apply List.map_congr_left
  intro x _
  rfl

/-- The decoder: the translated `decode`, on a payload a slice holds, with
'chaddr', 'sname', 'file' and every option value from the translated
`chaddr`, `sname`, `file` and `option` (`readingOf`); a payload longer than
any slice is longer than 65507 octets, so too long. -/
def decoder : Dhcp.Bytes → Except Dhcp.DecodeError Dhcp.Message := fun b =>
  if h : b.length ≤ Usize.max then
    match (dhcp.decode (sliceOf b h)).match with
    | .ok (.Ok m) => .ok (readingOf (sliceOf b h) m)
    | .ok (.Err e) => .error (.reject (rejectOf e))
    | _ => .error (.reject .tooLong)
  else .error (.reject .tooLong)

/-- The decoder's answer for a translated result. -/
def outcome (sl : Slice U8) : core.result.Result dhcp.Message dhcp.Reject →
    Except Dhcp.DecodeError Dhcp.Message
  | .Ok m => .ok (readingOf sl m)
  | .Err e => .error (.reject (rejectOf e))

/-- The `decoder` obligation of `CodecObligations` (`DecoderCorrect`,
Part 1): on every payload the translated decoder accepts only with the
RFC reading, and rejects only an unreadable payload, naming a rule it
breaks. -/
theorem decoder_correct : Dhcp.DecoderCorrect decoder := by
  intro b
  by_cases hb : b.length ≤ Usize.max
  · obtain ⟨r, hr, hv⟩ := decode_spec (sliceOf b hb)
    rw [wire_sliceOf] at hv
    have hd : decoder b = outcome (sliceOf b hb) r := by
      simp only [decoder, hb, ↓reduceDIte, hr]
      cases r <;> simp [outcome]
    rw [hd]
    cases r with
    | Ok m =>
      obtain ⟨rd, hrd, hmsg, -⟩ := hv
      have hlong : 240 ≤ b.length := by
        by_contra hs
        rw [decode_tooShort b (by simp [Dhcp.optionsOffset]; omega)] at hrd
        cases hrd
      have hread := readingOf_eq (sliceOf b hb) (by
        have := congrArg List.length (wire_sliceOf b hb)
        rw [wire_length] at this
        omega) m
      rw [wire_sliceOf] at hread
      exact ⟨rd, hrd, by rw [hmsg]; exact hread.symm⟩
    | Err e =>
      exact ⟨fun rd h => (by rw [hv] at h; cases h), decode_error_violates b _ hv⟩
  · have hlong : 65507 < b.length := by
      have : 65507 < Usize.max := by scalar_tac
      omega
    have h1 : ¬ b.length < Dhcp.optionsOffset + 4 := by simp [Dhcp.optionsOffset]; omega
    have hdl := decode_tooLong b h1 hlong
    have hd : decoder b = .error (.reject .tooLong) := by
      simp only [decoder, hb, ↓reduceDIte]
    rw [hd]
    exact ⟨fun rd h => (by rw [hdl] at h; cases h), hlong⟩

#print axioms decoder_correct

/-- The engine cannot represent an opcode that contradicts the message
type. Check direction on the translated reading before projecting it. -/
def checkedDecoder : Dhcp.Bytes → Except Dhcp.DecodeError Dhcp.Message := fun b =>
  match decoder b with
  | .ok m => if DhcpDirection.directionOk m then .ok m else .error (.deviation .opMismatch)
  | .error e => .error e

theorem checkedDecoder_correct : Dhcp.DecoderCorrect checkedDecoder := by
  intro b
  have correct := decoder_correct b
  unfold checkedDecoder
  cases hd : decoder b with
  | error e => simpa only [hd] using correct
  | ok m =>
    rw [hd] at correct
    obtain ⟨rd, read, same⟩ := correct
    by_cases direction : DhcpDirection.directionOk m = true
    · simp only [direction, ↓reduceIte]
      exact ⟨rd, read, same⟩
    · simp only [direction]
      refine ⟨rd, read, ?_⟩
      by_contra absent
      exact direction (by rw [← same]; exact (DhcpDirection.decode_direction read).mp absent)

theorem checkedDecoder_deliverable {b : Dhcp.Bytes} {m : Dhcp.Message}
    (accepted : checkedDecoder b = .ok m) :
    ∃ rd, Dhcp.decode b = .ok rd ∧ rd.msg = m ∧ .opMismatch ∉ rd.deviations := by
  unfold checkedDecoder at accepted
  cases hd : decoder b with
  | error e => simp only [hd, reduceCtorEq] at accepted
  | ok w =>
    simp only [hd] at accepted
    split at accepted
    next direction =>
      simp only [Except.ok.injEq] at accepted
      subst w
      have correct := decoder_correct b
      rw [hd] at correct
      obtain ⟨rd, read, same⟩ := correct
      exact ⟨rd, read, same, (DhcpDirection.decode_direction read).mpr (by rw [same]; exact direction)⟩
    next => cases accepted

#print axioms checkedDecoder_correct
#print axioms checkedDecoder_deliverable

end DhcpDecode
