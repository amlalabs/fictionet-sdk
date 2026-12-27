import LinkEthCrc
import LinkEthEncode

/-! # The frame check sequence in the translated code

`ethernet::fcs`, `ethernet::decode_with_fcs` and `ethernet::FcsEmitter`
take the CRC with `Crc32` (`CodecMeaning.Crc.run_spec`); by `LinkEthCrc` its
complemented register, least significant octet first, is the FCS of IEEE
802.3 clause 3.2.9. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecMeaning CodecMeaning.Crc LinkEthCrc

namespace LinkEthFcs

/-- The CRC `Crc32` gives for the bytes `l`: the register after them from all
ones, complemented. -/
def crcValue (l : List U8) : BitVec 32 := ~~~ crcFold ieee (BitVec.allOnes 32) l

/-- A new `Crc32` run over `bytes` holds the register after them. -/
theorem run_new (bytes : Slice U8) :
    ∃ c : checksum.Crc 3988292384#u32, checksum.Crc.Insts.Fictionet_codecParseBytewise.run
        ⟨~~~ 0#u32⟩ bytes = ok (Slice.len bytes, c) ∧
      U32.bv (~~~ c.state) = crcValue bytes.val := by
  obtain ⟨c, hc, hcv⟩ := run_spec (POLY := 3988292384#u32) ⟨~~~ 0#u32⟩ bytes
  refine ⟨c, hc, ?_⟩
  have hcv' : UScalar.bv c.state = crcFold ieee (BitVec.allOnes 32) bytes.val := by
    rw [show UScalar.bv c.state = U32.bv c.state from rfl, hcv]
    congr 1
  show UScalar.bv (~~~ c.state) = _
  rw [UScalar.bv_not, hcv']
  rfl

/-- The octets `toLEBytes` gives, as numbers: the value's base-256 digits,
least significant first. -/
theorem toLEBytes_toNat : ∀ (w : Nat) (v : BitVec w),
    v.toLEBytes.map BitVec.toNat = (List.range ((w + 7) / 8)).map fun k => v.toNat / 256 ^ k % 256
  | w, v => by
    by_cases hw : w > 0
    · rw [BitVec.toLEBytes, ite_eq_left hw, List.map_cons, toLEBytes_toNat (w - 8)]
      have hlen : (w + 7) / 8 = (w - 8 + 7) / 8 + 1 := by omega
      rw [hlen, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp [BitVec.toNat_setWidth]
      · apply List.map_congr_left
        intro k _
        simp only [Function.comp, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
          Nat.shiftRight_eq_div_pow]
        have hv := v.isLt
        have hlt : v.toNat / 2 ^ 8 < 2 ^ (w - 8) := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]
          exact Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
        have h256 : (2 : Nat) ^ 8 * 256 ^ k = 256 ^ (k + 1) := by
          rw [Nat.pow_succ (n := 256), Nat.mul_comm]
          rfl
        rw [Nat.mod_eq_of_lt hlt, Nat.div_div_eq_div_mul, h256]
    · have h0 : w = 0 := by omega
      subst h0
      rw [BitVec.toLEBytes, ite_eq_right hw]
      rfl
  termination_by w => w
  decreasing_by omega

theorem ofWire_mk (b : BitVec 8) : Link.ofWire (UScalar.mk b) = UInt8.ofNat b.toNat := by
  apply UInt8.toNat_inj.mp
  simp [Link.ofWire]

theorem to_le_bytes_octets (v : U32) :
    (core.num.U32.to_le_bytes v).val.map Link.ofWire = leOctets v.bv := by
  unfold core.num.U32.to_le_bytes
  simp only [Std.Array.from_val, List.map_map]
  have hf : (Link.ofWire ∘ UScalar.mk) = (fun n => UInt8.ofNat n) ∘ BitVec.toNat := by
    funext b
    exact ofWire_mk b
  rw [hf, ← List.map_map, toLEBytes_toNat 32 v.bv, List.map_map]
  rfl
/-! ## Spans of a decoded frame -/

/-- Where a decoded payload ends. -/
def spanEnd : ethernet.Payload → Nat
  | .Typed _ s => s.end.val
  | .Llc s => s.end.val

theorem payload_end (lt : U16) (tagged : Bool) (n : Usize) (p : ethernet.Payload)
    (h : ethernet.payload lt tagged n = ok (.Ok p)) : spanEnd p ≤ n.val := by
  unfold ethernet.payload at h
  by_cases h60 : n < 60#usize
  · simp [h60] at h
  · simp only [h60, ↓reduceIte] at h
    have hst : ∃ st : Usize, (if tagged then ok 18#usize else ok 14#usize : Result Usize) = ok st ∧
        st.val ≤ 18 := by
      cases tagged
      · exact ⟨14#usize, rfl, by decide⟩
      · exact ⟨18#usize, rfl, by decide⟩
    obtain ⟨st, hst, hst18⟩ := hst
    rw [hst, bind_ok] at h
    by_cases hl : lt ≤ 1500#u16
    · simp only [hl, ↓reduceIte, lift, bind_ok] at h
      have hc : (UScalar.cast .Usize lt).val = lt.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq .Usize lt (by have := lt.hmax; scalar_tac)
      obtain ⟨e, he, hev⟩ := Library.ok_of_spec
        (Usize.add_spec (x := st) (y := UScalar.cast .Usize lt) (by rw [hc]; scalar_tac))
      rw [he, bind_ok] at h
      by_cases hne : n < e
      · simp [hne] at h
      · simp only [hne, ↓reduceIte] at h
        split at h
        · split at h
          · simp only [ok.injEq, core.result.Result.Ok.injEq] at h
            subst h
            simp only [spanEnd]
            scalar_tac
          · simp at h
        · simp only [ok.injEq, core.result.Result.Ok.injEq] at h
          subst h
          simp only [spanEnd]
          scalar_tac
    · simp only [hl, ↓reduceIte] at h
      split at h
      · simp at h
      · simp only [ok.injEq, core.result.Result.Ok.injEq] at h
        subst h
        simp [spanEnd]

theorem payload_frame_end (sl : Slice U8) (lt : U16) (tagged : Bool) (f : ethernet.Frame)
    (mk : ethernet.Payload → ethernet.Frame) (hmk : ∀ p, (mk p).payload = p)
    (h : (do
      let r ← ethernet.payload lt tagged (Slice.len sl)
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue v => ok (core.result.Result.Ok (mk v))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          ethernet.Frame (core.convert.FromSame ethernet.Error) residual) = ok (.Ok f)) :
    spanEnd f.payload ≤ sl.val.length := by
  obtain ⟨r, hp, -⟩ := LinkEthDecode.payload_spec sl.val lt tagged (Slice.len sl) rfl
  rw [hp, bind_ok] at h
  cases r with
  | Ok p =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ok.injEq,
      core.result.Result.Ok.injEq] at h
    rw [← h, hmk]
    have := payload_end lt tagged _ p hp
    simpa using this
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h

/-- A frame `decode_up_to` gives has its payload inside the input. -/
theorem decode_up_to_end (sl : Slice U8) (longest : Usize) (f : ethernet.Frame)
    (h : ethernet.decode_up_to sl longest = ok (.Ok f)) :
    spanEnd f.payload ≤ sl.val.length := by
  by_cases hs : sl.val.length < 60
  · simp [ethernet.decode_up_to, show Slice.len sl < 60#usize from hs] at h
  by_cases hl : longest.val < sl.val.length
  · simp [ethernet.decode_up_to, show ¬Slice.len sl < 60#usize from hs,
      show Slice.len sl > longest from hl] at h
  have hh := LinkEthRead.header_spec sl (by omega)
  simp only [ethernet.decode_up_to, show ¬Slice.len sl < 60#usize from hs,
    show ¬Slice.len sl > longest from hl, ↓reduceIte, hh, bind_ok, Pz.u16_get,
    core.result.Result.Insts.CoreOpsTry.branch] at h
  by_cases ht : LinkPz.num16 (LinkEthRead.headerValue sl.val).length_type = 33024#u16
  · simp only [ht, ↓reduceIte] at h
    let rest := sl.drop 14#usize
    have hrest : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        sl ⟨14#usize⟩ = ok rest := by
      simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
        show 14 ≤ sl.val.length by omega, rest]
    rw [hrest, bind_ok, LinkEthRead.tag_spec rest (by simp [rest]; omega), bind_ok] at h
    simp only [lift, bind_ok] at h
    by_cases hr : LinkPz.num16 (LinkEthTag.tagValue rest.val).control &&& 4095#u16 = 4095#u16
    · simp [hr] at h
    · simp only [hr, ↓reduceIte] at h
      exact payload_frame_end sl _ true f (fun p => ⟨_, _, _, p⟩) (fun _ => rfl) h
  · simp only [ht, ↓reduceIte] at h
    exact payload_frame_end sl _ false f (fun p => ⟨_, _, _, p⟩) (fun _ => rfl) h

/-- A frame `decode` gives has its payload inside the input. -/
theorem decode_end (sl : Slice U8) (f : ethernet.Frame) (h : ethernet.decode sl = ok (.Ok f)) :
    spanEnd f.payload ≤ sl.val.length :=
  decode_up_to_end sl 1996#usize f h

theorem span_take (b : List U8) (m : Nat) (sp : fictionet_codec.parse.Span) (h : sp.end.val ≤ m) :
    LinkEthDecode.span (b.take m) sp = LinkEthDecode.span b sp := by
  simp only [LinkEthDecode.span, List.drop_take, List.take_take]
  congr 2
  omega

theorem frameOf_take (b : List U8) (m : Nat) (f : ethernet.Frame) (h : spanEnd f.payload ≤ m) :
    LinkEthDecode.frameOf (b.take m) f = LinkEthDecode.frameOf b f := by
  rcases f with ⟨d, s, t, pl⟩
  cases pl <;> simp only [LinkEthDecode.frameOf, LinkEthDecode.payloadOf, spanEnd] at h ⊢ <;>
    rw [span_take _ _ _ h]

/-- The four octets after the frame, read as one little-endian number, are
that number's `leOctets`. -/
theorem leOctets_from_le (a b c d : U8) :
    leOctets (U32.bv (core.num.U32.from_le_bytes (Std.Array.make 4#usize [a, b, c, d]))) =
      [Link.ofWire a, Link.ofWire b, Link.ofWire c, Link.ofWire d] := by
  have hv : (U32.bv (core.num.U32.from_le_bytes (Std.Array.make 4#usize [a, b, c, d]))).toNat =
      Wire.leNat [a, b, c, d] := by
    rw [U32.bv_toNat, u32_from_le_bytes]
    rfl
  have ha : a.val < 256 := by scalar_tac
  have hb : b.val < 256 := by scalar_tac
  have hc : c.val < 256 := by scalar_tac
  have hd : d.val < 256 := by scalar_tac
  simp only [leOctets, hv, show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil,
    List.cons.injEq, and_true, Wire.leNat]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> simp [LinkWire.ofWire_nat] <;> omega

/-- The spec's CRC of the octets `l`: `Crc32`'s value, bit 0 first. -/
theorem crcBits_value (l : List U8) (hl : 4 ≤ l.length) :
    Link.Eth.crcBits (l.map Link.ofWire) = regBits (crcValue l) := by
  rw [crcBits_eq _ (by simpa using hl), fold_ofWire]
  rfl

/-- The spec's FCS octets of `l`: `Crc32`'s value, least significant octet first. -/
theorem fcsOctets_value (l : List U8) (hl : 4 ≤ l.length) :
    Link.Eth.fcsOctets (l.map Link.ofWire) = leOctets (crcValue l) := by
  rw [fcsOctets_eq _ (by simpa using hl), fold_ofWire]
  rfl

def fcsErr : ethernet.FcsError → Link.Eth.Error
  | .Frame e => LinkEthDecode.err e
  | .BadFcs => .badFcs

def fcsResultOf (b : List U8) : core.result.Result ethernet.Frame ethernet.FcsError →
    Except Link.Eth.Error Link.Eth.Frame
  | .Ok f => .ok (LinkEthDecode.frameOf b f)
  | .Err e => .error (fcsErr e)

theorem new_crc : checksum.Crc.new 3988292384#u32 = ok ⟨~~~ 0#u32⟩ := by
  unfold checksum.Crc.new
  simp only [lift, bind_ok]

/-- `decode_with_fcs`, on every input, gives what the spec's decoder with
FCS at the envelope capacity gives. -/
theorem decode_with_fcs_refines (sl : Slice U8) :
    ∃ out, ethernet.decode_with_fcs sl = ok out ∧
      fcsResultOf sl.val out = Link.Eth.decodeWithFcs (sl.val.map Link.ofWire) := by
  by_cases hs : sl.val.length < 64
  · refine ⟨.Err (.Frame .TooShort), ?_, ?_⟩
    · simp [ethernet.decode_with_fcs, show Slice.len sl < 64#usize from hs]
    · simp [fcsResultOf, fcsErr, LinkEthDecode.err, Link.Eth.decodeWithFcs,
        Link.Eth.decodeWithFcsFor, Link.Eth.minFrameNoFcs, hs]
  obtain ⟨e, he, hev⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := Slice.len sl) (y := 4#usize) (by scalar_tac))
  have hev' : e.val = sl.val.length - 4 := by scalar_tac
  by_cases hl : 1996 < e.val
  · refine ⟨.Err (.Frame .TooLong), ?_, ?_⟩
    · have hl' : e > 1996#usize := hl
      simp only [ethernet.decode_with_fcs, show ¬ Slice.len sl < 64#usize from hs, he, bind_ok,
        hl', ↓reduceIte]
    · simp [fcsResultOf, fcsErr, LinkEthDecode.err, Link.Eth.decodeWithFcs,
        Link.Eth.decodeWithFcsFor, Link.Eth.minFrameNoFcs, Link.Eth.FrameLimit.withoutFcs, hs]
      omega
  have hle : e.val ≤ 1996 := by omega
  have hnl : ¬ e > 1996#usize := by scalar_tac
  let body : Slice U8 := Slice.from (sl.val.take e.val) (by scalar_tac)
  have hbody : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) sl
      { «end» := e } = ok body := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
      show e.val ≤ sl.length by scalar_tac, ↓reduceIte, ok.injEq, body]
    congr 1
  have hbv : body.val = sl.val.take e.val := Slice.from_val _ _
  have hblen : body.val.length = e.val := by rw [hbv]; simp; omega
  have hidx : ∀ (k : Usize), (hk : k.val < sl.val.length) → sl.index_usize k = ok (sl.val[k.val]'hk) := by
    intro k hk
    obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Slice.index_usize_spec sl k (by scalar_tac))
    rw [hx, hxv]
  obtain ⟨e1, he1, he1v⟩ := Library.ok_of_spec (Usize.add_spec (x := e) (y := 1#usize) (by scalar_tac))
  obtain ⟨e2, he2, he2v⟩ := Library.ok_of_spec (Usize.add_spec (x := e) (y := 2#usize) (by scalar_tac))
  obtain ⟨e3, he3, he3v⟩ := Library.ok_of_spec (Usize.add_spec (x := e) (y := 3#usize) (by scalar_tac))
  let sent := core.num.U32.from_le_bytes (Std.Array.make 4#usize
    [sl.val[e.val]'(by omega), sl.val[e1.val]'(by scalar_tac), sl.val[e2.val]'(by scalar_tac),
      sl.val[e3.val]'(by scalar_tac)])
  obtain ⟨c, hrun, hc⟩ := run_new body
  have hval : checksum.Crc.value c = ok (~~~ c.state) := rfl
  have hfcs : (sl.val.map Link.ofWire).drop (sl.val.length - 4) = leOctets (U32.bv sent) := by
    rw [leOctets_from_le, ← List.map_drop, ← hev']
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      List.drop_of_length_le (by omega)]
    have h1 : e1.val = e.val + 1 := by scalar_tac
    have h2 : e2.val = e.val + 1 + 1 := by scalar_tac
    have h3 : e3.val = e.val + 1 + 1 + 1 := by scalar_tac
    simp only [List.map_cons, List.map_nil, h1, h2, h3]
  have hcheck : Link.Eth.bitsOf ((sl.val.map Link.ofWire).drop (sl.val.length - 4)) ≠
      Link.Eth.crcBits ((sl.val.map Link.ofWire).take (sl.val.length - 4)) ↔
      ¬ (~~~ c.state = sent) := by
    rw [hfcs, bitsOf_leOctets, ← hev', ← List.map_take,
      ← hbv, crcBits_value _ (by omega), ← hc]
    constructor
    · intro h hv
      apply h
      rw [hv]
    · intro h hr
      apply h
      have := regBits_inj hr
      exact UScalar.eq_of_val_eq (by
        have h2 := congrArg BitVec.toNat this
        simpa only [U32.bv_toNat] using h2.symm)
  have hspec : Link.Eth.decodeWithFcs (sl.val.map Link.ofWire) =
      if Link.Eth.bitsOf ((sl.val.map Link.ofWire).drop (sl.val.length - 4)) ≠
        Link.Eth.crcBits ((sl.val.map Link.ofWire).take (sl.val.length - 4)) then .error .badFcs
      else Link.Eth.decode ((sl.val.map Link.ofWire).take (sl.val.length - 4)) := by
    simp only [Link.Eth.decodeWithFcs, Link.Eth.decodeWithFcsFor, Link.Eth.minFrameNoFcs,
      List.length_map, Link.Eth.FrameLimit.withoutFcs, List.length_take, Link.Eth.decode]
    have c1 : ¬ (sl.val.length < 60 + 4) := by omega
    have c2 : ¬ (True ∧ min (sl.val.length - 4) sl.val.length > 1996) := by omega
    simp only [c1, c2, ↓reduceIte]
  obtain ⟨r, hr, hrv⟩ := LinkEthDecode.decode_refines body
  have hrust : ethernet.decode_with_fcs sl =
      if ~~~ c.state = sent then (do
        let r ← ethernet.decode body
        match r with
        | core.result.Result.Ok frame => ok (core.result.Result.Ok frame)
        | core.result.Result.Err error => ok (core.result.Result.Err (ethernet.FcsError.Frame error)))
      else ok (core.result.Result.Err ethernet.FcsError.BadFcs) := by
    simp only [ethernet.decode_with_fcs, show ¬ Slice.len sl < 64#usize from hs, he, bind_ok, hnl,
      ↓reduceIte, hbody, hidx e (by omega), he1, he2, he3, hidx e1 (by scalar_tac),
      hidx e2 (by scalar_tac), hidx e3 (by scalar_tac), lift, new_crc, hrun, uncurry_apply_pair,
      hval, bne_iff_ne, ne_eq, ite_not]
    rfl
  rw [hrust, hspec]
  by_cases hbad : ~~~ c.state = sent
  · have hgood : ¬ (Link.Eth.bitsOf ((sl.val.map Link.ofWire).drop (sl.val.length - 4)) ≠
        Link.Eth.crcBits ((sl.val.map Link.ofWire).take (sl.val.length - 4))) :=
      fun h => hcheck.mp h hbad
    rw [ite_eq_left hbad, ite_eq_right hgood, hr, bind_ok, ← hev', ← List.map_take, ← hbv, ← hrv]
    cases r with
    | Ok f =>
      refine ⟨_, rfl, ?_⟩
      simp only [fcsResultOf, LinkEthDecode.resultOf, hbv]
      rw [frameOf_take _ _ f (by have := decode_end body f hr; omega)]
    | Err er => exact ⟨_, rfl, rfl⟩
  · have hb : Link.Eth.bitsOf ((sl.val.map Link.ofWire).drop (sl.val.length - 4)) ≠
        Link.Eth.crcBits ((sl.val.map Link.ofWire).take (sl.val.length - 4)) := hcheck.mpr hbad
    rw [ite_eq_right hbad, ite_eq_left hb]
    exact ⟨_, rfl, rfl⟩
/-! ## The FCS emitter -/

/-- The four octets `FcsEmitter` writes after the frame octets `L`. -/
def fcsTail (L : List U8) : List U8 :=
  (core.num.U32.to_le_bytes (⟨crcValue L⟩ : U32)).val

/-- What an `FcsEmitter` has left to write: the rest of the frame and the
FCS of the whole frame, the CRC of the octets already written being in its
register; or, once the frame is written, the rest of the FCS. -/
def FcsLeft (e : ethernet.FcsEmitter) (W : List U8) : Prop :=
  if e.on_fcs then Writes (emit.PutArray.Insts.Fictionet_codecEmitEmit 4#usize) e.fcs W
  else ∃ P WA, Writes LinkEthEncode.frameEmitter e.frame WA ∧
    UScalar.bv e.crc.state = crcFold ieee (BitVec.allOnes 32) P ∧ W = WA ++ fcsTail (P ++ WA)

theorem get_prefix (out : Slice U8) (n : Usize) (h : n.val ≤ out.val.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) out { «end» := n } =
      ok (some (Slice.from (out.val.take n.val) (by scalar_tac))) := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
    show n.val ≤ out.length by scalar_tac, ↓reduceIte]
  congr 2

theorem fcsLeft_step (e : ethernet.FcsEmitter) (W : List U8) (h : FcsLeft e W) :
    EmitStep ethernet.FcsEmitter.Insts.Fictionet_codecEmitEmit FcsLeft e W := by
  intro out
  unfold FcsLeft at h
  cases hon : e.on_fcs
  · simp only [hon, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨P, WA, ha, hcrc, rfl⟩ := h
    obtain ⟨c, d, fe, out1, h1, h2, h3, h4, h5⟩ := ha.step out
    have hc : c.val ≤ out1.val.length := by rw [h3]; simp; omega
    have htake : out1.val.take c.val = WA.take c.val := by
      rw [h3, List.take_append_of_le_length (by simp; omega)]
      simp
    obtain ⟨crc1, hrun, hcrc1⟩ := run_spec e.crc (Slice.from (out1.val.take c.val) (by scalar_tac))
    have hcrc1' : UScalar.bv crc1.state = crcFold ieee (BitVec.allOnes 32) (P ++ WA.take c.val) := by
      rw [crcFold_append, ← hcrc, ← htake,
        show UScalar.bv crc1.state = U32.bv crc1.state from rfl, hcrc1, Slice.from_val]
      rfl
    have hget := get_prefix out1 c hc
    have h1' : ethernet.FrameEmitter.Insts.Fictionet_codecEmitEmit.emit e.frame out =
        ok ((c, d), fe, out1) := h1
    have hemit0 : ethernet.FcsEmitter.Insts.Fictionet_codecEmitEmit.emit e out =
        if d then (do
          let i ← checksum.Crc.value crc1
          let a ← lift (core.num.U32.to_le_bytes i)
          let pa ← emit.PutArray.new a
          let (s, room_back) ← emit.room out1 c
          let ((count1, done2), pa1, s1) ←
            emit.PutArray.Insts.Fictionet_codecEmitEmit.emit pa s
          let i1 ← lift (core.num.Usize.saturating_add c count1)
          ok ((i1, done2), ({ frame := fe, crc := crc1, fcs := pa1, on_fcs := true } :
            ethernet.FcsEmitter), room_back s1))
        else ok ((c, false), { e with frame := fe, crc := crc1 }, out1) := by
      simp only [ethernet.FcsEmitter.Insts.Fictionet_codecEmitEmit.emit, hon, Bool.false_eq_true,
        ↓reduceIte, h1', bind_ok, uncurry_apply_pair, hget, hrun]
    cases d
    · have hlt : c.val < WA.length := by
        have := h4.not.mp (by simp); omega
      refine ⟨c, false, { e with frame := fe, crc := crc1 }, out1,
        hemit0.trans (by simp only [Bool.false_eq_true, ↓reduceIte]), ?_, ?_,
        by simp; omega, ?_⟩
      · simp only [List.length_append]; omega
      · rw [h3, List.take_append_of_le_length (by omega)]
      · unfold FcsLeft
        simp only [hon, Bool.false_eq_true, ↓reduceIte]
        refine ⟨P ++ WA.take c.val, WA.drop c.val, h5, hcrc1', ?_⟩
        rw [List.drop_append_of_le_length (by omega), List.append_assoc, List.take_append_drop]
    · have hcw : c.val = WA.length := h4.mp rfl
      have hval : checksum.Crc.value crc1 = ok (⟨crcValue (P ++ WA)⟩ : U32) := by
        simp only [checksum.Crc.value, ok.injEq]
        apply UScalar.eq_of_val_eq
        rw [← UScalar.bv_toNat, ← UScalar.bv_toNat, UScalar.bv_not, hcrc1', hcw, List.take_length]
        rfl
      obtain ⟨a, ha⟩ : ∃ a, core.num.U32.to_le_bytes (⟨crcValue (P ++ WA)⟩ : U32) = a := ⟨_, rfl⟩
      have htail : fcsTail (P ++ WA) = a.val := by rw [fcsTail, ha]
      have ha4 : a.val.length = 4 := a.property
      have hpa : emit.PutArray.new a = ok ⟨a, 0#usize⟩ := rfl
      have hwa := putArray_writes a ⟨a, 0#usize⟩ hpa
      obtain ⟨rest, back, hr, hrv, hback⟩ := room_eq out1 c hc
      obtain ⟨c1, d1, pa1, s1, g1, g2, g3, g4, g5⟩ := hwa.step rest
      have hrest : rest.val = out.val.drop WA.length := by
        rw [hrv, h3, hcw]; simp
      have hrl : rest.val.length = out.val.length - WA.length := by rw [hrest]; simp
      have hsum : (core.num.Usize.saturating_add c c1).val = c.val + c1.val := by
        rw [Library.usize_sat_add_val]
        have : c.val + c1.val ≤ out.val.length := by omega
        have hp := out.property
        rw [Nat.min_eq_right (by omega)]
      have g1' : emit.PutArray.Insts.Fictionet_codecEmitEmit.emit ⟨a, 0#usize⟩ rest =
          ok ((c1, d1), pa1, s1) := g1
      refine ⟨core.num.Usize.saturating_add c c1, d1,
        { frame := fe, crc := crc1, fcs := pa1, on_fcs := true }, back s1, ?_, ?_, ?_, ?_, ?_⟩
      · refine hemit0.trans ?_
        simp only [↓reduceIte, hval, lift, bind_ok, ha, hpa, hr, uncurry_apply_pair, g1']
      · rw [hsum, g2, ha4, List.length_append]
        have : (fcsTail (P ++ WA)).length = 4 := by rw [fcsTail, ha]; exact ha4
        rw [this]; omega
      · have hA : out1.val.take c.val = WA := by rw [htake, hcw, List.take_length]
        rw [hback s1 (by rw [g3]; simp; omega), hsum, g3, hA, hrest, hcw, List.drop_drop,
          List.take_length_add_append, List.append_assoc, htail]
      · rw [hsum, g4, ha4, List.length_append]
        have : (fcsTail (P ++ WA)).length = 4 := by rw [fcsTail, ha]; exact ha4
        rw [this]; omega
      · unfold FcsLeft
        simp only [↓reduceIte]
        rw [hsum, hcw, List.drop_length_add_append, htail]
        exact g5
  · simp only [hon, ↓reduceIte] at h
    obtain ⟨rest, back, hr, hrv, hback⟩ := room_eq out 0#usize (by simp)
    obtain ⟨c1, d1, pa1, s1, g1, g2, g3, g4, g5⟩ := h.step rest
    have hrv' : rest.val = out.val := by rw [hrv]; rfl
    have hsum : (core.num.Usize.saturating_add 0#usize c1).val = c1.val := by
      rw [Library.usize_sat_add_val, show (0#usize : Usize).val = 0 from rfl, Nat.zero_add]
      have : c1.val ≤ out.val.length := by rw [← hrv']; omega
      have := out.property
      scalar_tac
    have g1' : emit.PutArray.Insts.Fictionet_codecEmitEmit.emit e.fcs rest =
        ok ((c1, d1), pa1, s1) := g1
    refine ⟨core.num.Usize.saturating_add 0#usize c1, d1, { e with fcs := pa1 }, back s1, ?_,
      by rw [hsum, g2, hrv'], ?_, by rw [hsum]; exact g4, ?_⟩
    · simp only [ethernet.FcsEmitter.Insts.Fictionet_codecEmitEmit.emit, hon, ↓reduceIte, hr,
        bind_ok, uncurry_apply_pair, g1', lift]
    · rw [hback s1 (by rw [g3]; simp; omega), hsum, g3, hrv']
      rfl
    · unfold FcsLeft
      simp only [hon, ↓reduceIte, hsum]
      exact g5
theorem fcsTail_octets (L : List U8) (hL : 4 ≤ L.length) :
    fcsTail L = (Link.Eth.fcsOctets (L.map Link.ofWire)).map Link.toWire := by
  rw [fcsOctets_value L hL, ← to_le_bytes_octets, List.map_map]
  simp only [fcsTail, Function.comp_def, LinkWire.toWire_ofWire, List.map_id']

theorem canonical_length (r : ethernet.Request) : 60 ≤ (LinkEthEncode.canonical r).length := by
  simp only [LinkEthEncode.canonical, List.length_append, List.length_replicate,
    LinkEthEncode.header_length, LinkEthEncode.data_eq, List.length_map]
  omega

/-- `encode_with_fcs`: the frame `encode` writes, then its FCS; refused
exactly when `encode` refuses. -/
theorem encode_with_fcs_refines (r : ethernet.Request) :
    ∃ out, ethernet.encode_with_fcs r = ok out ∧ match out with
      | none => ¬ ∃ b, Link.Eth.Encodes (LinkEthEncode.requestOf r) b
      | some e => LinkEthEncode.Valid r ∧
          Writes ethernet.FcsEmitter.Insts.Fictionet_codecEmitEmit e
            ((LinkEthEncode.canonical r ++ Link.Eth.fcsOctets (LinkEthEncode.canonical r)).map
              Link.toWire) := by
  obtain ⟨out, ho, hv⟩ := LinkEthEncode.encode_refines r
  cases out with
  | none =>
    refine ⟨none, ?_, hv⟩
    simp [ethernet.encode_with_fcs, ho]
  | some fe =>
    obtain ⟨hvalid, hw⟩ := hv
    refine ⟨some ⟨fe, ⟨~~~ 0#u32⟩, ⟨Std.Array.repeat 4#usize 0#u8, 0#usize⟩, false⟩, ?_, hvalid, ?_⟩
    · simp only [ethernet.encode_with_fcs, ho, bind_ok, new_crc, emit.PutArray.new]
    · apply writes_of_step FcsLeft fcsLeft_step
      unfold FcsLeft
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨[], (LinkEthEncode.canonical r).map Link.toWire, hw, ?_, ?_⟩
      · rw [crcFold, List.foldl_nil]
        rfl
      · have hlen : 4 ≤ ((LinkEthEncode.canonical r).map Link.toWire).length := by
          rw [List.length_map]; have := canonical_length r; omega
        rw [List.nil_append, fcsTail_octets _ hlen, List.map_append, List.map_map]
        simp only [Function.comp_def, LinkWire.ofWire_toWire, List.map_id']

/-- `fcs`: the four FCS octets of a frame of at least four octets. -/
theorem fcs_spec (frame : Slice U8) (h : 4 ≤ frame.val.length) :
    ∃ a, ethernet.fcs frame = ok a ∧
      a.val.map Link.ofWire = Link.Eth.fcsOctets (frame.val.map Link.ofWire) := by
  obtain ⟨c, hrun, hc⟩ := run_new frame
  refine ⟨core.num.U32.to_le_bytes (~~~ c.state), ?_, ?_⟩
  · simp only [ethernet.fcs, new_crc, bind_ok, hrun, uncurry_apply_pair, checksum.Crc.value]
  · rw [to_le_bytes_octets, fcsOctets_value _ h]
    exact congrArg leOctets hc

end LinkEthFcs
