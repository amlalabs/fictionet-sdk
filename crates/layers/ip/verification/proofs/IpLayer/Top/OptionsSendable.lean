import Ip.Witnesses.HostRules
import Ipv4EncodeComplete
import IpLayer.Effect.Options4.HeaderOf
import IpLayer.Lemmas.Options4.Built
import IpLayer.Lemmas.Options4.OfBuilt

/-! # `OptionsSendable` depends on the options alone

`OptionsSendable` asks for some host, some time and some request whose datagram carries the options. It makes no
difference which: the options then go with every request, of every host and at every time, for which IP builds a datagram
without them, as long as Total Length holds both. -/

open Aeneas Aeneas.Std Result
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole IpLayerWire IpLayerOptions

set_option autoImplicit false

namespace IpLayer

/-- Options fit to be sent go with every datagram that has room for them. -/
private theorem built_with {options : Bytes} (ok : AreaOk options) (room : ¬ NoRoom options) (short : options.length ≤ 40)
    (words : options.length % 4 = 0) {cfg : HostConfig} {clockMs : Nat} {req : Send} {d : Ipv4Datagram} {floorHeld : Bool}
    (plain : Ipv4Built cfg clockMs req d floorHeld) (fits : 20 + options.length + req.payload.length ≤ 65535) :
    ∃ d', Ipv4Built cfg clockMs { req with options } d' floorHeld := by
  have facts := plain.fields
  let source := (Ipv4EncodeComplete.hdr d []).source
  have me : (core.num.U32.from_be_bytes source).bv = d.header.src := by
    refine BitVec.eq_of_toNat_eq ?_
    show (core.num.U32.from_be_bytes source).val = _
    rw [u32_from_be_bytes_val]
    exact Ipv4Write.ip_beNat4 _ _ rfl d.header.src.isLt
  have same : wire (toWire options) = options := Ipv4EncodeComplete.wire_toWire options
  obtain ⟨r, -, answer⟩ := ok_of_spec (IpEffect.header_of_spec
    (Slice.from (toWire options) (by simp [toWire]; scalar_tac)) source 0#u64 (by simp [toWire]; scalar_tac))
  rw [Slice.from_val, same] at answer
  match r, answer with
  | .Err .TooLong, long => exact absurd short (by simpa [toWire] using long)
  | .Err .Invalid, ⟨_, bad⟩ => exact absurd ok bad
  | .Err .NoRoomForTime, ⟨_, _, full⟩ => exact absurd full room
  | .Ok _, ⟨_, _, sent, long, _, origin⟩ =>
    rw [me] at origin
    replace long : sent.length = options.length := by simpa [toWire] using long
    let held : Slice U8 := Slice.from sent (by scalar_tac)
    have size : d.payload.length < 65536 := by rw [facts.payload_eq]; omega
    have fields : FieldsOf { Ipv4EncodeComplete.hdr d [] with options := ⟨0#usize, held.len⟩ } d :=
      { tos := rfl, identification := rfl, df := rfl, ttl := rfl, protocol := rfl
        mf := rfl
        offset := by
          show (d.header.fragmentOffset.setWidth 16).toNat = _
          rw [BitVec.toNat_setWidth, facts.offset_zero]
        src := Ipv4Write.ip_beNat4 _ _ rfl d.header.src.isLt
        dst := Ipv4Write.ip_beNat4 _ _ rfl d.header.dst.isLt
        payload := by
          show (BitVec.ofNat 16 d.payload.length).toNat = _
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt size] }
    obtain ⟨_, -, _, d', -, -, -, -, -, built⟩ := ok_of_spec (put_with_options (sent := sent) (backing := held) fields ⟨facts.mf_clear, facts.offset_zero⟩
      (by simp [held]) (by simp [held, Wire.Span.of, Wire.Span.len]) ok origin (by omega) (by omega) long.symm (by rw [facts.payload_eq]; omega))
    exact ⟨d', built plain⟩

theorem optionsSendable_of {options : Bytes} (ok : AreaOk options) (room : ¬ NoRoom options)
    (short : options.length ≤ 40) (words : options.length % 4 = 0) : OptionsSendable options := by
  obtain ⟨d, built⟩ := built_with ok room short words TxFragWitnesses.rfc6864_pos_built_atomic_when_want_unheld (by
    have : TxFragWitnesses.pay12.length = 12 := rfl
    simp only [this]; omega)
  exact ⟨_, _, _, d, rfl, built⟩

theorem optionsSendable_every {options : Bytes} (sendable : OptionsSendable options) {cfg : HostConfig} {clockMs : Nat}
    {req : Send} {d : Ipv4Datagram} {floorHeld : Bool} (plain : Ipv4Built cfg clockMs req d floorHeld)
    (fits : 20 + options.length + req.payload.length ≤ 65535) :
    ∃ d', Ipv4Built cfg clockMs { req with options } d' floorHeld := by
  obtain ⟨⟨short, words⟩, ok, room⟩ := of_sendable sendable
  exact built_with ok room short words plain fits

end IpLayer
