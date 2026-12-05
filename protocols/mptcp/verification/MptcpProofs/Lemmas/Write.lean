import MptcpProofs.Lemmas.Emit
import Mptcp.Facts.Encode
import CodecMeaning.Checksum

/-! # What `MptcpOption::emitter` writes, subtype by subtype

For each value the emitter takes, the octets it writes (`enc l`) are the
spec's own layout of that value's spec meaning
(`MptcpSpec.optionBytes (abs ctx bytes v)`, RFC 8684 §3.1 to §3.7), and the
value meets the spec's sender form and value rules on every segment its
form belongs to. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_mptcp MptcpOptionBytes MptcpOptionDecode MptcpOptionEmit

namespace MptcpOptionWrite

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-! ## Network byte order

Numbers written big-endian, from CodecMeaning (`Checksum.lean`). -/

theorem u32_be (x : U32) : (core.num.U32.to_be_bytes x).val = Wire.beBytes 4 x.val :=
  CodecMeaning.u32_to_be_bytes x

theorem u16_be (x : U16) : (core.num.U16.to_be_bytes x).val = Wire.beBytes 2 x.val := by
  have number : Wire.beNat (core.num.U16.to_be_bytes x).val = x.val := by
    have digits := core.num.U16.to_be_bytes.step_spec x
    simp only [lift, WP.spec_ok] at digits
    have mapped : (x.bv.toBEBytes.map (@UScalar.mk .U8)).map U8.bv = x.bv.toBEBytes := by
      rw [List.map_map]
      exact List.map_id _
    rw [digits, ← CodecMeaning.fromBEBytes_toNat, mapped]
    rw [BitVec.fromBEBytes, BitVec.toNat_cast, BitVec.toBEBytes, List.reverse_reverse]
    rw [BitVec.fromLEBytes_toLEBytes (w := 16) (by decide)]
    rfl
  have bytes := Wire.beBytes_beNat (core.num.U16.to_be_bytes x).val
  have size : (core.num.U16.to_be_bytes x).val.length = 2 := by simp
  rw [size, number] at bytes
  exact bytes.symm

theorem u64_be (x : U64) : (core.num.U64.to_be_bytes x).val = Wire.beBytes 8 x.val := by
  have number : Wire.beNat (core.num.U64.to_be_bytes x).val = x.val := by
    have digits := core.num.U64.to_be_bytes.step_spec x
    simp only [lift, WP.spec_ok] at digits
    have mapped : (x.bv.toBEBytes.map (@UScalar.mk .U8)).map U8.bv = x.bv.toBEBytes := by
      rw [List.map_map]
      exact List.map_id _
    rw [digits, ← CodecMeaning.fromBEBytes_toNat, mapped]
    rw [BitVec.fromBEBytes, BitVec.toNat_cast, BitVec.toBEBytes, List.reverse_reverse]
    rw [BitVec.fromLEBytes_toLEBytes (w := 64) (by decide)]
    rfl
  have bytes := Wire.beBytes_beNat (core.num.U64.to_be_bytes x).val
  have size : (core.num.U64.to_be_bytes x).val.length = 8 := by simp
  rw [size, number] at bytes
  exact bytes.symm

theorem wire_be16 (x : U16) : wire (core.num.U16.to_be_bytes x).val = MptcpSpec.be16 (UInt16.ofNat x.val) := by
  rw [u16_be]
  have hx : x.val < 65536 := by have := x.hBounds; simpa using this
  simp [MptcpSpec.be16, MptcpSpec.beBytes, wire, Nat.mod_eq_of_lt hx]

theorem wire_be32 (x : U32) : wire (core.num.U32.to_be_bytes x).val = MptcpSpec.be32 (UInt32.ofNat x.val) := by
  rw [u32_be]
  have hx : x.val < 4294967296 := by have := x.hBounds; simpa using this
  simp [MptcpSpec.be32, MptcpSpec.beBytes, wire, Nat.mod_eq_of_lt hx]

theorem wire_be64 (x : U64) : wire (core.num.U64.to_be_bytes x).val = MptcpSpec.be64 (UInt64.ofNat x.val) := by
  rw [u64_be]
  have hx : x.val < 18446744073709551616 := by have := x.hBounds; simpa using this
  simp [MptcpSpec.be64, MptcpSpec.beBytes, wire, Nat.mod_eq_of_lt hx]

/-- The spec's encoding of a value is what its layout writes. -/
theorem encodes_of {ctx : MptcpSpec.SegFlags} {m : MptcpSpec.MptcpOption} {l : List U8}
    (hl : wire l = MptcpSpec.optionBytes m) (hf : MptcpSpec.SenderForm ctx m)
    (hv : MptcpSpec.senderValueOk m) (hs : MptcpSpec.senderSegmentOk ctx m) :
    MptcpSpec.Encodes ctx m (wire l) :=
  hl ▸ MptcpSpec.encodes_optionBytes ctx m hf hv hs

/-- The emitter writes `v` as the spec's layout of its meaning, on every
segment its form belongs to. -/
def Writes (v : mptcp.MptcpOption) (bytes : Slice U8) : Prop :=
  ∃ l, mptcp.MptcpOption.emitter v bytes = ok (.Ok (enc l)) ∧ l.length ≤ 40 ∧
    ∀ ctx, Fits ctx v → MptcpSpec.senderSegmentOk ctx (abs ctx bytes.val v) →
      MptcpSpec.Encodes ctx (abs ctx bytes.val v) (wire l)

theorem write_prio (b : Bool) (bytes : Slice U8) : Writes (.Prio b) bytes := by
  unfold Writes
  refine ⟨?l, ?run, ?len, ?enc⟩
  case run =>
    unfold mptcp.MptcpOption.emitter
    simp only [lift, bind_ok, enc_nil]
    simp [put_enc, core.result.Result.Insts.CoreOpsTry.branch, finish_enc]
    rfl
  case len => simp
  case enc =>
    intro ctx _ hs
    apply encodes_of _ (by simp [MptcpSpec.SenderForm, MptcpOptionDecode.abs])
      (by simp [MptcpSpec.senderValueOk, MptcpOptionDecode.abs]) hs
    cases b <;> simp [mptcp.KIND, MptcpSpec.optionBytes, MptcpSpec.optionBody, MptcpOptionDecode.abs] <;> decide

/-- The emitter's run, by `simp`: the encoder from `enc []`, every `put`
appending, `finish` writing Length. -/
macro "emitter_run" : tactic => `(tactic| (
  unfold mptcp.MptcpOption.emitter
  simp only [lift, bind_ok, enc_nil]
  simp [put_enc, core.result.Result.Insts.CoreOpsTry.branch, finish_enc]
  try rfl))

theorem write_fail (n : U64) (bytes : Slice U8) : Writes (.Fail n) bytes := by
  unfold Writes
  refine ⟨?l, ?run, ?len, ?enc⟩
  case run => emitter_run
  case len => simp
  case enc =>
    intro ctx _ hs
    apply encodes_of _ (by simp [MptcpSpec.SenderForm, MptcpOptionDecode.abs])
      (by simp [MptcpSpec.senderValueOk, MptcpOptionDecode.abs]) hs
    simp [mptcp.KIND, MptcpSpec.optionBytes, MptcpSpec.optionBody, MptcpOptionDecode.abs, wire_be64]
    done

theorem write_fastclose (n : U64) (bytes : Slice U8) : Writes (.FastClose n) bytes := by
  unfold Writes
  refine ⟨?l, ?run, ?len, ?enc⟩
  case run => emitter_run
  case len => simp
  case enc =>
    intro ctx _ hs
    apply encodes_of _ (by simp [MptcpSpec.SenderForm, MptcpOptionDecode.abs])
      (by simp [MptcpSpec.senderValueOk, MptcpOptionDecode.abs]) hs
    simp [mptcp.KIND, MptcpSpec.optionBytes, MptcpSpec.optionBody, MptcpOptionDecode.abs, wire_be64]
    done

theorem code_ofCode (c : UInt8) : (MptcpSpec.TcpRstReason.ofCode c).code = c := by
  unfold MptcpSpec.TcpRstReason.ofCode
  split <;> rename_i h <;> simp [MptcpSpec.TcpRstReason.code] <;> exact UInt8.toNat_inj.mp (by simp [h])

theorem ofCode_form (c : UInt8) : ∀ d, MptcpSpec.TcpRstReason.ofCode c = .other d → 6 < d.toNat := by
  intro d h
  unfold MptcpSpec.TcpRstReason.ofCode at h
  split at h <;> simp_all <;> omega

theorem write_tcprst (t : Bool) (r : U8) (bytes : Slice U8) : Writes (.TcpRst t r) bytes := by
  unfold Writes
  refine ⟨?l, ?run, ?len, ?enc⟩
  case run => emitter_run
  case len => simp
  case enc =>
    intro ctx _ hs
    apply encodes_of _ ?form (by simp [MptcpSpec.senderValueOk, MptcpOptionDecode.abs]) hs
    · simp [mptcp.KIND, MptcpSpec.optionBytes, MptcpSpec.optionBody, MptcpOptionDecode.abs, code_ofCode]
      cases t <;> decide
    case form =>
      simp only [MptcpOptionDecode.abs, MptcpSpec.SenderForm]
      cases h : MptcpSpec.TcpRstReason.ofCode (b8 r) <;> simp
      exact ofCode_form _ _ h

/-- The spec's eight octets of a number it read from eight octets. -/
theorem be64_u64 (h : List U8) (hl : h.length = 8) : MptcpSpec.be64 (MptcpSpec.u64 (wire h)) = wire h := by
  have hlt : Wire.beNat h < 18446744073709551616 := MptcpOptionDecode.beNat_small h (by omega)
  have e : (UInt64.ofNat (Wire.beNat h)).toNat = Wire.beNat h :=
    UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hlt)
  simp only [MptcpSpec.be64, MptcpSpec.u64, beNat_wire, MptcpSpec.beBytes, e]
  have := Wire.beBytes_beNat h
  rw [hl] at this
  rw [this]

theorem write_join_syn (b : Bool) (id : U8) (tok rnd : U32) (bytes : Slice U8) :
    Writes (.Join (.Syn b id tok rnd)) bytes := by
  unfold Writes
  refine ⟨?l, ?run, ?len, ?enc⟩
  case run => emitter_run
  case len => simp
  case enc =>
    intro ctx hf hs
    apply encodes_of _ (by simpa [MptcpSpec.SenderForm, MptcpOptionDecode.abs, Fits] using hf)
      (by simp [MptcpSpec.senderValueOk, MptcpOptionDecode.abs]) hs
    simp [mptcp.KIND, MptcpSpec.optionBytes, MptcpSpec.optionBody, MptcpOptionDecode.abs, wire_be32]
    cases b <;> decide

theorem write_join_synack (b : Bool) (id : U8) (h : Std.Array U8 8#usize) (rnd : U32) (bytes : Slice U8) :
    Writes (.Join (.SynAck b id h rnd)) bytes := by
  unfold Writes
  refine ⟨?l, ?run, ?len, ?enc⟩
  case run => emitter_run
  case len => simp
  case enc =>
    intro ctx hf hs
    apply encodes_of _ (by simpa [MptcpSpec.SenderForm, MptcpOptionDecode.abs, Fits] using hf)
      (by simp [MptcpSpec.senderValueOk, MptcpOptionDecode.abs]) hs
    simp [mptcp.KIND, MptcpSpec.optionBytes, MptcpSpec.optionBody, MptcpOptionDecode.abs, wire_be32,
      be64_u64 h.val (by simp)]
    cases b <;> decide

theorem write_join_ack (h : Std.Array U8 20#usize) (bytes : Slice U8) :
    Writes (.Join (.Ack h)) bytes := by
  unfold Writes
  refine ⟨?l, ?run, ?len, ?enc⟩
  case run => emitter_run
  case len => simp
  case enc =>
    intro ctx hf hs
    apply encodes_of _ (by simpa [MptcpSpec.SenderForm, MptcpOptionDecode.abs, Fits] using hf)
      (by simp [MptcpSpec.senderValueOk, MptcpOptionDecode.abs]) hs
    simp [mptcp.KIND, MptcpSpec.optionBytes, MptcpSpec.optionBody, MptcpOptionDecode.abs]

/-! ## The options that carry octets of the caller's -/

/-- A span inside `bytes`. -/
def SpanIn (sp : fictionet_codec.parse.Span) (bytes : Slice U8) : Prop :=
  sp.start.val ≤ sp.«end».val ∧ sp.«end».val ≤ bytes.length

theorem span_of {sp : fictionet_codec.parse.Span} {bytes : Slice U8} (h : SpanIn sp bytes) :
    ∃ s : Slice U8, fictionet_codec.parse.Span.of sp bytes = ok (some s) ∧
      s.val = List.slice sp.start.val sp.«end».val bytes.val := by
  have hc : sp.start ≤ sp.«end» ∧ sp.«end».val ≤ bytes.length := h
  refine ⟨?s, ?h1, ?h2⟩
  case h1 =>
    unfold fictionet_codec.parse.Span.of
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice,
      core.slice.index.SliceIndexRangeUsizeSlice.get, hc, and_self, ↓reduceIte]
    rfl
  case h2 => simp

theorem wire_slice (s e : Nat) (l : List U8) :
    wire (List.slice s e l) = ((wire l).take e).drop s := by
  simp [List.slice, wire, List.map_drop, List.map_take, List.drop_take]

theorem write_remove (sp : fictionet_codec.parse.Span) (bytes : Slice U8) (h : SpanIn sp bytes)
    (hn : 1 ≤ sp.«end».val - sp.start.val) (hm : sp.«end».val - sp.start.val ≤ 37) :
    Writes (.RemoveAddr sp) bytes := by
  obtain ⟨s, hs, hsv⟩ := span_of h
  have hlen : s.val.length = sp.«end».val - sp.start.val := by
    rw [hsv]; simp [List.slice]; have := h.2; simp at this; omega
  have hne : ¬ s.val = [] := fun e => by rw [e] at hlen; simp at hlen; omega
  have hgt : ¬ 37 < s.val.length := by omega
  have hsub : (40#usize - 3#usize : Result Usize) = ok 37#usize := by
    obtain ⟨z, hz, hzv⟩ := returns (Usize.sub_spec (x := 40#usize) (y := 3#usize) (by scalar_tac))
    rw [hz]
    congr 1
    exact UScalar.eq_of_val_eq (by simpa using hzv)
  have hfit : 3 + s.val.length ≤ 40 := by omega
  unfold Writes
  refine ⟨?l, ?run, ?len, ?enc⟩
  case run =>
    unfold mptcp.MptcpOption.emitter
    simp only [lift, bind_ok, enc_nil]
    simp [put_enc, core.result.Result.Insts.CoreOpsTry.branch, finish_enc, hs, core.option.Option.ok_or,
      core.slice.Slice.is_empty, hne, mptcp.MAX_REMOVE_IDS, mptcp.MAX_LEN, hgt, Slice.len, hsub, hfit]
    rw [finish_enc _ (by simp) (by simp; omega)]
  case len => simp; omega
  case enc =>
    intro ctx _ hs'
    have hw : wire s.val = MptcpOptionDecode.spanned bytes.val sp := by
      rw [hsv, wire_slice]; rfl
    have hwl : (MptcpOptionDecode.spanned bytes.val sp).length = sp.«end».val - sp.start.val := by
      rw [← hw]; simp [hlen]
    apply encodes_of _ (by simp [MptcpSpec.SenderForm, MptcpOptionDecode.abs, hwl]; omega)
      (by simp [MptcpSpec.senderValueOk, MptcpOptionDecode.abs]) hs'
    simp only [MptcpOptionDecode.abs, MptcpSpec.optionBytes, MptcpSpec.optionBody, ← hw]
    simp [mptcp.KIND, hlen]
    apply UInt8.toNat_inj.mp
    simp [UInt8.toNat_add, UInt8.toNat_ofNat]

/-- The subtype octet of MP_EXPERIMENTAL: 0xf above the low nibble. -/
theorem or_240 (n : Nat) (h : n < 16) : 240 ||| n = 240 + n := by
  rw [show 240 = 15 <<< 4 from rfl, ← Nat.shiftLeft_add_eq_or_of_lt (show n < 2 ^ 4 by omega)]

theorem write_experimental (lo : U8) (sp : fictionet_codec.parse.Span) (bytes : Slice U8)
    (h : SpanIn sp bytes) (hlo : lo.val ≤ 15) (hm : sp.«end».val - sp.start.val ≤ 37) :
    Writes (.Experimental lo sp) bytes := by
  obtain ⟨s, hs, hsv⟩ := span_of h
  have hlen : s.val.length = sp.«end».val - sp.start.val := by
    rw [hsv]; simp [List.slice]; have := h.2; simp at this; omega
  have hgt : ¬ 15 < lo.val := by omega
  have hfit : 3 + s.val.length ≤ 40 := by omega
  unfold Writes
  refine ⟨?l, ?run, ?len, ?enc⟩
  case run =>
    unfold mptcp.MptcpOption.emitter
    simp only [lift, bind_ok, enc_nil]
    simp [put_enc, core.result.Result.Insts.CoreOpsTry.branch, finish_enc, hs, core.option.Option.ok_or,
      hgt, Slice.len, hfit]
    rw [finish_enc _ (by simp) (by simp; omega)]
  case len => simp; omega
  case enc =>
    intro ctx _ hs'
    have hw : wire s.val = MptcpOptionDecode.spanned bytes.val sp := by
      rw [hsv, wire_slice]; rfl
    have hwl : (MptcpOptionDecode.spanned bytes.val sp).length = sp.«end».val - sp.start.val := by
      rw [← hw]; simp [hlen]
    apply encodes_of _ (by simp [MptcpSpec.SenderForm, MptcpOptionDecode.abs, hwl]; omega)
      (by simp [MptcpSpec.senderValueOk, MptcpOptionDecode.abs]) hs'
    simp only [MptcpOptionDecode.abs, MptcpSpec.optionBytes, MptcpSpec.optionBody, ← hw]
    simp [mptcp.KIND, hlen]
    constructor
    · apply UInt8.toNat_inj.mp
      simp [UInt8.toNat_add, UInt8.toNat_ofNat]
    · apply UInt8.toNat_inj.mp
      have hl : (UInt8.ofBitVec lo.bv).toNat = lo.val := rfl
      simp [UInt8.toNat_add, UInt8.toNat_ofNat, UInt8.toNat_or, hl, or_240 lo.val (by omega)]
      omega

/-! ## ADD_ADDR -/

theorem write_add_addr (a : mptcp.AddAddr) (bytes : Slice U8) : Writes (.AddAddr a) bytes := by
  rcases a with ⟨id, addr, port, hmac⟩
  rcases addr with o | o <;> rcases port with _ | p <;> rcases hmac with _ | h <;>
  · unfold Writes
    refine ⟨?_, ?_, ?_, ?_⟩
    rotate_left
    · emitter_run
    · simp
    · intro ctx _ hs
      apply encodes_of _ (by simp [MptcpSpec.SenderForm, MptcpOptionDecode.abs, MptcpSpec.IpAddr.Valid])
        (by simp [MptcpSpec.senderValueOk, MptcpOptionDecode.abs]) hs
      simp [mptcp.KIND, MptcpSpec.optionBytes, MptcpSpec.optionBody, MptcpOptionDecode.abs, wire_be16,
        MptcpSpec.checksumBytes, MptcpSpec.IpAddr.bytes, be64_u64]
      try decide

/-! ## MP_CAPABLE -/

/-- An MP_CAPABLE the emitter writes: version 0 or 1, bit H alone, and in
version 0 one key or both and no C bit (`Capable::sendable`). -/
theorem write_capable (ver : U8) (csr nns : Bool) (keys : mptcp.Keys) (bytes : Slice U8)
    (hv : ver = 0#u8 ∨ ver = 1#u8)
    (h0 : ver = 0#u8 → nns = false ∧ ((∃ k, keys = .Sender k) ∨ ∃ k r, keys = .Both k r)) :
    Writes (.Capable ⟨ver, csr, nns, 1#u8, keys⟩) bytes := by
  rcases hv with rfl | rfl
  · obtain ⟨hn, hk⟩ := h0 rfl
    subst hn
    rcases hk with ⟨k, rfl⟩ | ⟨k, r, rfl⟩ <;> cases csr <;>
    · unfold Writes
      refine ⟨?_, ?_, ?_, ?_⟩
      rotate_left
      · unfold mptcp.MptcpOption.emitter mptcp.Capable.sendable
        simp only [lift, bind_ok, enc_nil]
        simp [put_enc, core.result.Result.Insts.CoreOpsTry.branch, finish_enc, mptcp.VERSION,
          mptcp.algorithm.HMAC_SHA256]
        try rfl
      · simp
      · rintro ⟨syn, ack, rst⟩ hf hs
        cases ack <;>
        · apply encodes_of _ (by simp_all [MptcpSpec.SenderForm, MptcpOptionDecode.abs,
              MptcpOptionDecode.capable, Fits])
            (by simp [MptcpSpec.senderValueOk, MptcpSpec.capableSenderOk, MptcpOptionDecode.abs,
              MptcpOptionDecode.capable, MptcpOptionDecode.flags0]) hs
          simp [mptcp.KIND, MptcpSpec.optionBytes, MptcpSpec.optionBody, MptcpOptionDecode.abs,
            MptcpOptionDecode.capable, MptcpOptionDecode.flags0, MptcpSpec.flagsByteV0, wire_be64,
            mptcp.CAPABLE_A]
          try decide
  · rcases keys with _ | k | ⟨k, r⟩ | ⟨k, r, n, _ | cs⟩ <;> cases csr <;> cases nns <;>
    · unfold Writes
      refine ⟨?_, ?_, ?_, ?_⟩
      rotate_left
      · unfold mptcp.MptcpOption.emitter mptcp.Capable.sendable
        simp only [lift, bind_ok, enc_nil]
        simp [put_enc, core.result.Result.Insts.CoreOpsTry.branch, finish_enc, mptcp.VERSION,
          mptcp.algorithm.HMAC_SHA256]
        try rfl
      · simp
      · rintro ⟨syn, ack, rst⟩ hf hs
        apply encodes_of _ (by simp_all [MptcpSpec.SenderForm, MptcpOptionDecode.abs,
            MptcpOptionDecode.capable, Fits])
          (by simp [MptcpSpec.senderValueOk, MptcpSpec.capableSenderOk, MptcpOptionDecode.abs,
            MptcpOptionDecode.capable, MptcpOptionDecode.flags1]) hs
        simp [mptcp.KIND, MptcpSpec.optionBytes, MptcpSpec.optionBody, MptcpOptionDecode.abs,
          MptcpOptionDecode.capable, MptcpOptionDecode.flags1, MptcpSpec.flagsByteV1, wire_be64,
          wire_be16, MptcpSpec.checksumBytes, mptcp.CAPABLE_A, mptcp.CAPABLE_C]
        try decide

/-! ## DSS -/

theorem u16_bne_zero (x : U16) : (x != 0#u16) = !decide (x.val = 0) := by
  by_cases e : x.val = 0
  · have : x = 0#u16 := UScalar.eq_of_val_eq (by rw [e]; rfl)
    simp [this, e]
  · have : x ≠ 0#u16 := fun he => e (by rw [he]; rfl)
    simp [this, e]

theorem ofNat16_ne (x : U16) (h : x.val ≠ 0) : UInt16.ofNat x.val ≠ 0 := by
  have hx : x.val < 65536 := by have := x.hBounds; simpa using this
  intro e
  have := congrArg UInt16.toNat e
  simp [UInt16.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
  exact h this

/-- A DSS the emitter may write: a DATA_FIN sits in a mapping with room for it
(RFC 8684 §3.3.3). -/
def FinOk (d : mptcp.Dss) : Prop :=
  d.data_fin = true → ∃ m, d.mapping = some m ∧ m.data_level_length.val ≠ 0

theorem write_dss (d : mptcp.Dss) (bytes : Slice U8) (hv : FinOk d) : Writes (.Dss d) bytes := by
  rcases d with ⟨ack, mp, fin⟩
  unfold FinOk at hv
  simp only at hv
  rcases mp with _ | ⟨dsn, ssn, dll, cs⟩
  · cases fin
    · rcases ack with _ | ⟨x | x⟩ <;>
      · unfold Writes
        refine ⟨?_, ?_, ?_, ?_⟩
        rotate_left
        · unfold mptcp.MptcpOption.emitter mptcp.Dss.valid_fin mptcp.Encoder.sequence
          simp only [lift, bind_ok, enc_nil]
          simp [put_enc, core.result.Result.Insts.CoreOpsTry.branch, finish_enc, mptcp.Sequence.width]
          try rfl
        · simp
        · intro ctx _ hs
          apply encodes_of _ (by simp [MptcpSpec.SenderForm, MptcpOptionDecode.abs])
            (by simp [MptcpSpec.senderValueOk, MptcpOptionDecode.abs]) hs
          simp [mptcp.KIND, MptcpSpec.optionBytes, MptcpSpec.optionBody, MptcpOptionDecode.abs,
            wire_be32, wire_be64, MptcpSpec.SeqField.bytes, MptcpOptionDecode.seq, mptcp.DSS_DATA_FIN,
            mptcp.DSS_ACK, mptcp.DSS_LONG_ACK, mptcp.DSS_MAPPING, mptcp.DSS_LONG_DSN]
          try decide
    · exfalso
      obtain ⟨m, hm, -⟩ := hv rfl
      cases hm
  · have hdll : fin = true → dll.val ≠ 0 := fun hf => by
      obtain ⟨m, hm, h⟩ := hv hf
      simp at hm
      subst hm
      exact h
    cases fin
    · rcases ack with _ | ⟨x | x⟩ <;> rcases dsn with y | y <;> rcases cs with _ | c <;>
      · unfold Writes
        refine ⟨?_, ?_, ?_, ?_⟩
        rotate_left
        · unfold mptcp.MptcpOption.emitter mptcp.Dss.valid_fin mptcp.Encoder.sequence
          simp only [lift, bind_ok, enc_nil]
          simp [put_enc, core.result.Result.Insts.CoreOpsTry.branch, finish_enc, mptcp.Sequence.width]
          try rfl
        · simp
        · intro ctx _ hs
          apply encodes_of _ (by simp [MptcpSpec.SenderForm, MptcpOptionDecode.abs])
            (by simp [MptcpSpec.senderValueOk, MptcpOptionDecode.abs]) hs
          simp [mptcp.KIND, MptcpSpec.optionBytes, MptcpSpec.optionBody, MptcpOptionDecode.abs, wire_be16,
            wire_be32, wire_be64, MptcpSpec.checksumBytes, MptcpSpec.SeqField.bytes,
            MptcpOptionDecode.seq, MptcpOptionDecode.mapping, mptcp.DSS_DATA_FIN, mptcp.DSS_ACK,
            mptcp.DSS_LONG_ACK, mptcp.DSS_MAPPING, mptcp.DSS_LONG_DSN]
          try decide
    · have hd : dll.val ≠ 0 := hdll rfl
      have hd16 : UInt16.ofNat dll.val ≠ 0 := ofNat16_ne dll hd
      rcases ack with _ | ⟨x | x⟩ <;> rcases dsn with y | y <;> rcases cs with _ | c <;>
      · unfold Writes
        refine ⟨?_, ?_, ?_, ?_⟩
        rotate_left
        · unfold mptcp.MptcpOption.emitter mptcp.Dss.valid_fin mptcp.Encoder.sequence
          simp only [lift, bind_ok, enc_nil]
          simp [put_enc, core.result.Result.Insts.CoreOpsTry.branch, finish_enc, u16_bne_zero,
            mptcp.Sequence.width, hd]
          try rfl
        · simp
        · intro ctx _ hs
          apply encodes_of _ (by simp [MptcpSpec.SenderForm, MptcpOptionDecode.abs])
            (by simp [MptcpSpec.senderValueOk, MptcpOptionDecode.abs, MptcpOptionDecode.mapping, hd16]) hs
          simp [mptcp.KIND, MptcpSpec.optionBytes, MptcpSpec.optionBody, MptcpOptionDecode.abs, wire_be16,
            wire_be32, wire_be64, MptcpSpec.checksumBytes, MptcpSpec.SeqField.bytes,
            MptcpOptionDecode.seq, MptcpOptionDecode.mapping, mptcp.DSS_DATA_FIN, mptcp.DSS_ACK,
            mptcp.DSS_LONG_ACK, mptcp.DSS_MAPPING, mptcp.DSS_LONG_DSN]
          try decide

end MptcpOptionWrite
