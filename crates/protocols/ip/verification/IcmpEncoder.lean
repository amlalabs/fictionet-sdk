import IcmpEncoder.V4
import IcmpEncoder.V6

open Aeneas Aeneas.Std Result
open fictionet_proto_ip fictionet_codec CodecMeaning FictionetSpec.Ip
open Ipv4Write (wr wr_length)
open IcmpChecksum (toWire_wire natBytes_wire overwrite_wire wr_same wr_append byteAt_wr pseudo pseudo_wire
  pseudo_length pseudo_mod seal_form)
open IcmpWrite (fieldsOf write_ok_cases checksum_verifies_of_withChecksum be16_eq be32_eq
  beNat_append_left beNat_append_right be16_wire_beBytes be32_wire_beBytes be16_fields be32_fields
  sent_code_v4 sent_code_v6 byteAt_lt u8_val_lt u16_val_lt u32_val_lt wire_toWire)

set_option autoImplicit false

namespace IcmpEncoder

/-- The octets of translated bytes, as the spec reads them. -/
local notation:max "wire" l:arg => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l


theorem slice_take60_le (q : FictionetSpec.Ip.Bytes) : (toWire (q.take 60)).length ≤ Usize.max := by
  have h1 : (toWire (q.take 60)).length ≤ 60 := by simp [toWire]
  scalar_tac


private def finishEncode4 (msg : icmp.Message) (body : FictionetSpec.Ip.Bytes) :
    Result (Option FictionetSpec.Ip.Bytes) := do
  let (r, buf) ← icmp.write { checksum := 0#u16, message := msg }
    (Array.to_slice (Std.Array.repeat 20#usize 0#u8))
  match r with
  | .Err _ => ok none
  | .Ok n => do
    let cs ← (do
      let st ← fictionet_codec.checksum.Internet.new
      let st1 ← (buf.val.take n.val ++ toWire body).foldlM
        fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte st
      fictionet_codec.checksum.Internet.value st1)
    let buf' ← icmp.put16 buf 2#usize cs
    ok (some ((wire (buf'.val.take n.val)) ++ body))


private def finishEncode6 (s d : BitVec 128) (msg : icmp.Message) (body : FictionetSpec.Ip.Bytes) :
    Result (Option FictionetSpec.Ip.Bytes) := do
  let (r, buf) ← icmp.write { checksum := 0#u16, message := msg }
    (Array.to_slice (Std.Array.repeat 20#usize 0#u8))
  match r with
  | .Err _ => ok none
  | .Ok n => do
    let cs ← (do
      let st ← icmp.pseudo6 (UScalar.mk s) (UScalar.mk d)
        (UScalar.mk (BitVec.ofNat 32 (n.val + body.length)))
      let st1 ← (buf.val.take n.val ++ toWire body).foldlM
        fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte st
      fictionet_codec.checksum.Internet.value st1)
    let buf' ← icmp.put16 buf 2#usize cs
    ok (some ((wire (buf'.val.take n.val)) ++ body))


private def runEncode4 (x : Icmp4Message) : Result (Option FictionetSpec.Ip.Bytes) := do
  let prepared : Option (icmp.Message × FictionetSpec.Ip.Bytes) ←
    match x with
    | .echoReply c id sq data =>
      ok (if c = 0 then some (.V4EchoReply { identifier := UScalar.mk id, sequence := UScalar.mk sq }, data)
        else none)
    | .destinationUnreachable c mtu orig => do
      let okq ← icmp.valid_v4_quote (Slice.from (toWire (orig.take 60)) (slice_take60_le orig))
      ok (if okq then
        some (.V4DestinationUnreachable (UScalar.mk c)
          (match mtu with | none => .Unused | some v => .Mtu (UScalar.mk v)), orig)
        else none)
    | .sourceQuench _ orig => ok (some (.V4SourceQuench, orig))
    | .redirect c gw orig => do
      let okq ← icmp.valid_v4_quote (Slice.from (toWire (orig.take 60)) (slice_take60_le orig))
      ok (if okq then
        some (.V4Redirect (UScalar.mk c)
          (Std.Array.make 4#usize (Wire.beBytes 4 gw.toNat) (by simp [Wire.length_beBytes])), orig)
        else none)
    | .echo c id sq data =>
      ok (if c = 0 then some (.V4EchoRequest 0#u8 { identifier := UScalar.mk id, sequence := UScalar.mk sq }, data)
        else none)
    | .timeExceeded c orig => do
      let okq ← icmp.valid_v4_quote (Slice.from (toWire (orig.take 60)) (slice_take60_le orig))
      ok (if okq then some (.V4TimeExceeded (UScalar.mk c), orig) else none)
    | .parameterProblem c ptr orig => do
      let qslice := Slice.from (toWire (orig.take 60)) (slice_take60_le orig)
      let okq ← icmp.valid_v4_quote qslice
      if okq then ok (some (.V4ParameterProblem (UScalar.mk c) (UScalar.mk ptr), orig))
      else if c = 0 ∧ ptr = 0 then do
        let okr ← icmp.reportable_v4_bad_ihl qslice
        ok (if okr then some (.V4ParameterProblem (UScalar.mk c) (UScalar.mk ptr), orig) else none)
      else ok none
    | .timestamp c id sq o r t =>
      ok (if c = 0 then
        some (.V4TimestampRequest
          { echo := { identifier := UScalar.mk id, sequence := UScalar.mk sq },
            originate := UScalar.mk o, receive := UScalar.mk r, transmit := UScalar.mk t }, [])
        else none)
    | .timestampReply c id sq o r t =>
      ok (if c = 0 then
        some (.V4TimestampReply
          { echo := { identifier := UScalar.mk id, sequence := UScalar.mk sq },
            originate := UScalar.mk o, receive := UScalar.mk r, transmit := UScalar.mk t }, [])
        else none)
    | .informationRequest c id sq =>
      ok (if c = 0 then
        some (.V4InformationRequest { identifier := UScalar.mk id, sequence := UScalar.mk sq }, [])
        else none)
    | .informationReply c id sq =>
      ok (if c = 0 then
        some (.V4InformationReply { identifier := UScalar.mk id, sequence := UScalar.mk sq }, [])
        else none)
    | .unknown t c body => ok (some (.V4Unknown (UScalar.mk t) (UScalar.mk c), body))
  match prepared with
  | none => ok none
  | some (msg, body) => finishEncode4 msg body


private def runEncode6 (s d : BitVec 128) (x : Icmp6Message) : Result (Option FictionetSpec.Ip.Bytes) := do
  let prepared : Option (icmp.Message × FictionetSpec.Ip.Bytes) :=
    match x with
    | .destinationUnreachable c inv => some (.V6DestinationUnreachable (UScalar.mk c), inv)
    | .packetTooBig mtu inv => some (.V6PacketTooBig (UScalar.mk mtu), inv)
    | .timeExceeded c inv => some (.V6TimeExceeded (UScalar.mk c), inv)
    | .parameterProblem c ptr inv => some (.V6ParameterProblem (UScalar.mk c) (UScalar.mk ptr), inv)
    | .echoRequest c id sq data =>
      if c = 0 then some (.V6EchoRequest 0#u8 { identifier := UScalar.mk id, sequence := UScalar.mk sq }, data)
      else none
    | .echoReply c id sq data =>
      if c = 0 then some (.V6EchoReply { identifier := UScalar.mk id, sequence := UScalar.mk sq }, data)
      else none
    | .otherError t c body =>
      if t.toNat < 128 then some (.V6Unknown (UScalar.mk t) (UScalar.mk c), body)
      else none
    | .otherInformational t c body =>
      if 128 ≤ t.toNat then some (.V6Unknown (UScalar.mk t) (UScalar.mk c), body)
      else none
  match prepared with
  | none => ok none
  | some (msg, body) => finishEncode6 s d msg body



private theorem finishEncode4_eq (msg : icmp.Message) (body : FictionetSpec.Ip.Bytes) :
    finishEncode4 msg body = IcmpEncoderInternal.finishEncode4 msg body := by
  unfold finishEncode4 IcmpEncoderInternal.finishEncode4
  rfl

private theorem finishEncode6_eq (s d : BitVec 128) (msg : icmp.Message) (body : FictionetSpec.Ip.Bytes) :
    finishEncode6 s d msg body = IcmpEncoderInternal.finishEncode6 s d msg body := by
  unfold finishEncode6 IcmpEncoderInternal.finishEncode6
  rfl

private theorem runEncode4_eq (x : Icmp4Message) :
    runEncode4 x = IcmpEncoderInternal.runEncode4 x := by
  unfold runEncode4 IcmpEncoderInternal.runEncode4
  rfl

private theorem runEncode6_eq (s d : BitVec 128) (x : Icmp6Message) :
    runEncode6 s d x = IcmpEncoderInternal.runEncode6 s d x := by
  unfold runEncode6 IcmpEncoderInternal.runEncode6
  rfl

/-! ## The top theorems: `Icmp4EncoderContract` and `Icmp6EncoderContract` -/

/-- RFC 792, RFC 1122 3.2.2, RFC 1191 4, RFC 1812 5.2.2 & 5.2.7.1, RFC 6633 3:
the ICMP encoder built from `icmp::write`, `icmp::put16`, `icmp::valid_v4_quote`,
`icmp::reportable_v4_bad_ihl` and `checksum::Internet` realizes an encoder
meeting `Icmp4EncoderContract`: every output it returns satisfies
`Icmp4Encodes`, and every representable `Icmp4Message` produces an output. -/
theorem icmp4_encoder_contract :
    ∃ encode : Icmp4Message → Option FictionetSpec.Ip.Bytes,
      Icmp4EncoderContract encode ∧
      ∀ x : Icmp4Message,
        (do
          let prepared : Option (icmp.Message × FictionetSpec.Ip.Bytes) ←
            match x with
            | .echoReply c id sq data =>
              ok (if c = 0 then some (.V4EchoReply { identifier := UScalar.mk id, sequence := UScalar.mk sq }, data)
                else none)
            | .destinationUnreachable c mtu orig => do
              let okq ← icmp.valid_v4_quote (Slice.from (toWire (orig.take 60)) (slice_take60_le orig))
              ok (if okq then
                some (.V4DestinationUnreachable (UScalar.mk c)
                  (match mtu with | none => .Unused | some v => .Mtu (UScalar.mk v)), orig)
                else none)
            | .sourceQuench _ orig => ok (some (.V4SourceQuench, orig))
            | .redirect c gw orig => do
              let okq ← icmp.valid_v4_quote (Slice.from (toWire (orig.take 60)) (slice_take60_le orig))
              ok (if okq then
                some (.V4Redirect (UScalar.mk c)
                  (Std.Array.make 4#usize (Wire.beBytes 4 gw.toNat) (by simp [Wire.length_beBytes])), orig)
                else none)
            | .echo c id sq data =>
              ok (if c = 0 then some (.V4EchoRequest 0#u8 { identifier := UScalar.mk id, sequence := UScalar.mk sq }, data)
                else none)
            | .timeExceeded c orig => do
              let okq ← icmp.valid_v4_quote (Slice.from (toWire (orig.take 60)) (slice_take60_le orig))
              ok (if okq then some (.V4TimeExceeded (UScalar.mk c), orig) else none)
            | .parameterProblem c ptr orig => do
              let qslice := Slice.from (toWire (orig.take 60)) (slice_take60_le orig)
              let okq ← icmp.valid_v4_quote qslice
              if okq then ok (some (.V4ParameterProblem (UScalar.mk c) (UScalar.mk ptr), orig))
              else if c = 0 ∧ ptr = 0 then do
                let okr ← icmp.reportable_v4_bad_ihl qslice
                ok (if okr then some (.V4ParameterProblem (UScalar.mk c) (UScalar.mk ptr), orig) else none)
              else ok none
            | .timestamp c id sq o r t =>
              ok (if c = 0 then
                some (.V4TimestampRequest
                  { echo := { identifier := UScalar.mk id, sequence := UScalar.mk sq },
                    originate := UScalar.mk o, receive := UScalar.mk r, transmit := UScalar.mk t }, [])
                else none)
            | .timestampReply c id sq o r t =>
              ok (if c = 0 then
                some (.V4TimestampReply
                  { echo := { identifier := UScalar.mk id, sequence := UScalar.mk sq },
                    originate := UScalar.mk o, receive := UScalar.mk r, transmit := UScalar.mk t }, [])
                else none)
            | .informationRequest c id sq =>
              ok (if c = 0 then
                some (.V4InformationRequest { identifier := UScalar.mk id, sequence := UScalar.mk sq }, [])
                else none)
            | .informationReply c id sq =>
              ok (if c = 0 then
                some (.V4InformationReply { identifier := UScalar.mk id, sequence := UScalar.mk sq }, [])
                else none)
            | .unknown t c body => ok (some (.V4Unknown (UScalar.mk t) (UScalar.mk c), body))
          match prepared with
          | none => ok none
          | some (msg, body) => do
            let (r, buf) ← icmp.write { checksum := 0#u16, message := msg }
              (Array.to_slice (Std.Array.repeat 20#usize 0#u8))
            match r with
            | .Err _ => ok none
            | .Ok n => do
              let cs ← (do
                let st ← fictionet_codec.checksum.Internet.new
                let st1 ← (buf.val.take n.val ++ toWire body).foldlM
                  fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte st
                fictionet_codec.checksum.Internet.value st1)
              let buf' ← icmp.put16 buf 2#usize cs
              ok (some (List.map (fun (b : U8) => UInt8.ofBitVec b.bv) (buf'.val.take n.val) ++ body)))
        ⦃ res => res = encode x ⦄ := by
  have hex : ∀ x, ∃ res, runEncode4 x = ok res ∧
      (∀ b, res = some b → Icmp4Encodes x b) ∧ ((∃ b, Icmp4Encodes x b) → ∃ b, res = some b) :=
    fun x => by rw [runEncode4_eq]; exact ok_of_spec (IcmpEncoderInternal.runEncode4_spec x)
  refine ⟨fun x => Classical.choose (hex x), ⟨fun x b hb => ?_, fun x h => ?_⟩, fun x => ?_⟩
  · exact (Classical.choose_spec (hex x)).2.1 b hb
  · exact (Classical.choose_spec (hex x)).2.2 h
  · let r := Classical.choose (hex x)
    have hr : runEncode4 x = ok r := (Classical.choose_spec (hex x)).1
    change runEncode4 x ⦃ res => res = r ⦄
    rw [hr, WP.spec_ok]

/-- RFC 4443 sections 2.1, 2.3, 3 and 4, RFC 7112: the ICMPv6 encoder built from
`icmp::write`, `icmp::put16`, `icmp::pseudo6` and `checksum::Internet` realizes
an encoder meeting `Icmp6EncoderContract`: every output it returns satisfies
`Icmp6Encodes`, and every representable `Icmp6Message` produces an output. -/
theorem icmp6_encoder_contract :
    ∃ encode : BitVec 128 → BitVec 128 → Icmp6Message → Option FictionetSpec.Ip.Bytes,
      Icmp6EncoderContract encode ∧
      ∀ (s d : BitVec 128) (x : Icmp6Message),
        (do
          let prepared : Option (icmp.Message × FictionetSpec.Ip.Bytes) :=
            match x with
            | .destinationUnreachable c inv => some (.V6DestinationUnreachable (UScalar.mk c), inv)
            | .packetTooBig mtu inv => some (.V6PacketTooBig (UScalar.mk mtu), inv)
            | .timeExceeded c inv => some (.V6TimeExceeded (UScalar.mk c), inv)
            | .parameterProblem c ptr inv => some (.V6ParameterProblem (UScalar.mk c) (UScalar.mk ptr), inv)
            | .echoRequest c id sq data =>
              if c = 0 then some (.V6EchoRequest 0#u8 { identifier := UScalar.mk id, sequence := UScalar.mk sq }, data)
              else none
            | .echoReply c id sq data =>
              if c = 0 then some (.V6EchoReply { identifier := UScalar.mk id, sequence := UScalar.mk sq }, data)
              else none
            | .otherError t c body =>
              if t.toNat < 128 then some (.V6Unknown (UScalar.mk t) (UScalar.mk c), body)
              else none
            | .otherInformational t c body =>
              if 128 ≤ t.toNat then some (.V6Unknown (UScalar.mk t) (UScalar.mk c), body)
              else none
          match prepared with
          | none => ok none
          | some (msg, body) => do
            let (r, buf) ← icmp.write { checksum := 0#u16, message := msg }
              (Array.to_slice (Std.Array.repeat 20#usize 0#u8))
            match r with
            | .Err _ => ok none
            | .Ok n => do
              let cs ← (do
                let st ← icmp.pseudo6 (UScalar.mk s) (UScalar.mk d)
                  (UScalar.mk (BitVec.ofNat 32 (n.val + body.length)))
                let st1 ← (buf.val.take n.val ++ toWire body).foldlM
                  fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte st
                fictionet_codec.checksum.Internet.value st1)
              let buf' ← icmp.put16 buf 2#usize cs
              ok (some (List.map (fun (b : U8) => UInt8.ofBitVec b.bv) (buf'.val.take n.val) ++ body)))
        ⦃ res => res = encode s d x ⦄ := by
  have hex : ∀ s d x, ∃ res, runEncode6 s d x = ok res ∧
      (∀ b, res = some b → Icmp6Encodes s d x b) ∧ ((∃ b, Icmp6Encodes s d x b) → ∃ b, res = some b) :=
    fun s d x => by rw [runEncode6_eq]; exact ok_of_spec (IcmpEncoderInternal.runEncode6_spec s d x)
  refine ⟨fun s d x => Classical.choose (hex s d x),
    ⟨fun s d x b hb => ?_, fun s d x h => ?_⟩, fun s d x => ?_⟩
  · exact (Classical.choose_spec (hex s d x)).2.1 b hb
  · exact (Classical.choose_spec (hex s d x)).2.2 h
  · let r := Classical.choose (hex s d x)
    have hr : runEncode6 s d x = ok r := (Classical.choose_spec (hex s d x)).1
    change runEncode6 s d x ⦃ res => res = r ⦄
    rw [hr, WP.spec_ok]

end IcmpEncoder
