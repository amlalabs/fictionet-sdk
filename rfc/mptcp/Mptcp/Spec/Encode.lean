import Mptcp.Spec.Core
import Mptcp.Spec.Core.Crypto

section

/-! Canonical sender layouts from RFC 8684 sections 3.1 to 3.7. -/
namespace MptcpSpec

@[simp] theorem beBytes_length (w n : Nat) : (beBytes w n).length = w := by
  simp [beBytes]

theorem beNat_beBytes (w n : Nat) : beNat (beBytes w n) = n % 256 ^ w := by
  simp only [beNat, beBytes, List.map_map]
  change Wire.beNat ((Wire.beBytes w n).map id) = _
  rw [List.map_id, Wire.beNat_beBytes]

@[simp] theorem u16_be16 (v : UInt16) : u16 (be16 v) = v := by
  simp [u16, be16, beNat_beBytes, UInt16.ofNat_toNat]

@[simp] theorem u32_be32 (v : UInt32) : u32 (be32 v) = v := by
  simp [u32, be32, beNat_beBytes, UInt32.ofNat_toNat]

@[simp] theorem u64_be64 (v : UInt64) : u64 (be64 v) = v := by
  simp [u64, be64, beNat_beBytes, UInt64.ofNat_toNat]

def SeqField.bytes : SeqField → Bytes
  | .short v => be32 v
  | .long v => be64 v

def checksumBytes : Option UInt16 → Bytes
  | none => []
  | some v => be16 v

def flagsByteV1 (f : FlagsV1) : UInt8 :=
  UInt8.ofNat ((if f.checksumRequired then 128 else 0) +
    (if f.noNewSubflowsToSource then 32 else 0) + f.crypto)

def flagsByteV0 (f : FlagsV0) : UInt8 :=
  UInt8.ofNat ((if f.checksumRequired then 128 else 0) + f.crypto)

/-- The subtype octet followed by the option's body, before Kind and Length. -/
def optionBody : MptcpOption → Bytes
  | .capable (.synV1 v f) => [UInt8.ofNat v, flagsByteV1 f]
  | .capable (.synAckV1 f k) => [1, flagsByteV1 f] ++ be64 k
  | .capable (.ackV1 f k r) => [1, flagsByteV1 f] ++ be64 k ++ be64 r
  | .capable (.ackDataV1 f k r n cs) =>
      [1, flagsByteV1 f] ++ be64 k ++ be64 r ++ be16 n ++ checksumBytes cs
  | .capable (.synV0 f k) | .capable (.synAckV0 f k) => [0, flagsByteV0 f] ++ be64 k
  | .capable (.ackV0 f k r) => [0, flagsByteV0 f] ++ be64 k ++ be64 r
  | .joinSyn b id token nonce => [if b then 0x11 else 0x10, id] ++ be32 token ++ be32 nonce
  | .joinSynAck b id mac nonce => [if b then 0x11 else 0x10, id] ++ be64 mac ++ be32 nonce
  | .joinAck mac => [0x10, 0] ++ mac
  | .dss d =>
      let a := match d.dataAck with
        | none => 0
        | some (.short _) => 1
        | some (.long _) => 3
      let m := match d.mapping with
        | none => 0
        | some m => match m.dsn with | .short _ => 4 | .long _ => 12
      [0x20, UInt8.ofNat (a + m + if d.dataFin then 16 else 0)] ++
        (match d.dataAck with | none => [] | some v => v.bytes) ++
        (match d.mapping with
          | none => []
          | some m => m.dsn.bytes ++ be32 m.ssn ++ be16 m.dataLevelLength ++ checksumBytes m.checksum)
  | .addAddr a =>
      [if a.echo then 0x31 else 0x30, a.addrId] ++ a.addr.bytes ++
        checksumBytes a.port ++ (match a.truncHmac with | none => [] | some h => be64 h)
  | .removeAddr ids => [0x40] ++ ids
  | .prio b => [if b then 0x51 else 0x50]
  | .fail n => [0x60, 0] ++ be64 n
  | .fastClose k => [0x70, 0] ++ be64 k
  | .tcpRst t r => [if t then 0x81 else 0x80, r.code]
  | .experimental lo payload => [UInt8.ofNat (0xf0 + lo)] ++ payload

/- RFC 8684 §3.3, verbatim:

   The "F" flag indicates "Data FIN".  If present, this means that this
   mapping covers the final data from the sender.  This is the
   connection-level equivalent of the FIN flag in single-path TCP.  A
   connection is not closed unless there has been a Data FIN exchange,
   an MP_FASTCLOSE (Section 3.5) message, or an implementation-specific
   connection-level send timeout.  The purpose of the Data FIN and the
   interactions between this flag, the subflow-level FIN flag, and the
   Data Sequence Mapping are described in Section 3.3.3.  The remaining
   reserved bits MUST be set to 0 by an implementation of this
   specification.
-/
/-- Canonical network bytes. Values must meet the form and sender restrictions. -/
def optionBytes (m : MptcpOption) : Bytes :=
  let body := optionBody m
  [30, UInt8.ofNat (body.length + 2)] ++ body

/-- Structural restrictions not expressible by the unbounded lists in wire values.
Handshake contexts are fixed by their leg; other flags are sender obligations. -/
def SenderForm (ctx : SegFlags) : MptcpOption → Prop
  | .capable c =>
      match c with
      | .synV1 .. | .synV0 .. => ctx.syn = true ∧ ctx.ack = false
      | .synAckV1 .. | .synAckV0 .. => ctx.syn = true ∧ ctx.ack = true
      | .ackV1 .. | .ackDataV1 .. | .ackV0 .. => ctx.syn = false ∧ ctx.ack = true
  | .joinSyn .. => ctx.syn = true ∧ ctx.ack = false
  | .joinSynAck .. => ctx.syn = true ∧ ctx.ack = true
  | .joinAck h => ctx.syn = false ∧ ctx.ack = true ∧ h.length = 20
  | .addAddr a => a.addr.Valid ∧ (if a.echo then a.truncHmac = none else a.truncHmac.isSome = true)
  | .removeAddr ids => 1 ≤ ids.length ∧ ids.length ≤ 37
  | .tcpRst _ (.other c) => 6 < c.toNat
  | .experimental lo p => lo < 16 ∧ p.length ≤ 37
  | _ => True

@[simp] theorem be16_length (v : UInt16) : (be16 v).length = 2 := by simp [be16]
@[simp] theorem be32_length (v : UInt32) : (be32 v).length = 4 := by simp [be32]
@[simp] theorem be64_length (v : UInt64) : (be64 v).length = 8 := by simp [be64]

@[simp] theorem take_be16 (v : UInt16) : (be16 v).take 2 = be16 v := by
  rw [← be16_length v, List.take_length]
@[simp] theorem take_be32 (v : UInt32) : (be32 v).take 4 = be32 v := by
  rw [← be32_length v, List.take_length]
@[simp] theorem take_be64 (v : UInt64) : (be64 v).take 8 = be64 v := by
  rw [← be64_length v, List.take_length]

instance (ctx : SegFlags) (m : MptcpOption) : Decidable (SenderForm ctx m) := by
  cases m with
  | capable c => cases c <;> unfold SenderForm <;> infer_instance
  | tcpRst t r => cases r <;> unfold SenderForm <;> infer_instance
  | addAddr a =>
    rcases a with ⟨echo, id, addr, port, mac⟩
    cases addr <;> cases echo <;> dsimp only [SenderForm, IpAddr.Valid] <;> infer_instance
  | _ => unfold SenderForm; infer_instance

instance (m : MptcpOption) : Decidable (senderValueOk m) := by
  cases m with
  | capable c => cases c <;> unfold senderValueOk capableSenderOk <;> infer_instance
  | dss d =>
    cases hm : d.mapping with
    | none => exact decidable_of_iff (d.dataFin ≠ true) (by simp [senderValueOk, hm])
    | some m =>
      exact decidable_of_iff (d.dataFin = true → m.dataLevelLength ≠ 0)
        (by simp [senderValueOk, hm])
  | _ => unfold senderValueOk; infer_instance

instance (ctx : SegFlags) (m : MptcpOption) : Decidable (senderSegmentOk ctx m) := by
  cases m <;> unfold senderSegmentOk <;> infer_instance

/- RFC 8684 §3.3, verbatim:

   The "F" flag indicates "Data FIN".  If present, this means that this
   mapping covers the final data from the sender.  This is the
   connection-level equivalent of the FIN flag in single-path TCP.  A
   connection is not closed unless there has been a Data FIN exchange,
   an MP_FASTCLOSE (Section 3.5) message, or an implementation-specific
   connection-level send timeout.  The purpose of the Data FIN and the
   interactions between this flag, the subflow-level FIN flag, and the
   Data Sequence Mapping are described in Section 3.3.3.  The remaining
   reserved bits MUST be set to 0 by an implementation of this
   specification.
-/
/-- The executable spec encoder refuses values outside their wire form or sender
rules. It constructs bytes directly, without searching for an encoding witness. -/
def encode (ctx : SegFlags) (m : MptcpOption) : Option Bytes :=
  if SenderForm ctx m ∧ senderValueOk m ∧ senderSegmentOk ctx m
    then some (optionBytes m) else none

/- RFC 9293 §3.1, verbatim:

     The number of 32-bit words in the TCP header.  This indicates where
     the data begins.  The TCP header (even one including options) is an
     integer multiple of 32 bits long.

   Options:  [TCP Option]; size(Options) == (DOffset-5)*32; present only
     when DOffset > 5.  Note that this size expression also includes any
     padding trailing the actual options present.
-/
/-- RFC 9293 section 3.1: pad the joint option area, after the ordinary TCP
options. No NOP is charged to MPTCP separately from TCP's options. -/
def optionPadding (used : Nat) : Bytes := List.replicate ((4 - used % 4) % 4) 0

end MptcpSpec

end
