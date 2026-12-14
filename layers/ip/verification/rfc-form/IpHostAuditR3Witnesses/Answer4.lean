import IpHostAuditR3Witnesses.Shared

/-! # `Answer4` outbound reply key and reduced-PMTU echo reply witnesses -/

namespace FictionetSpec.Ip.Host.Whole.AuditR3Witnesses

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines.Rfc

/-! ## `Answer4` outbound reply key & `Carries4Reply` / `Step.out` IPv4 fragmentation -/

/-- Outbound path key from host `H` to peer `P` (TOS 0). -/
def kOutHP : PathKey := ⟨false, hostIp4, peerIp4, 0⟩

/-- Host paths with reduced PMTU = 576 cached on the outbound key `kOutHP` (while
the reversed inbound key `⟨false, peerIp4, hostIp4, 0⟩` still defaults to 1500). -/
def pmtu576Paths : HostPaths :=
  ⟨[], [], [], [⟨kOutHP, 576, some 0, none, false⟩]⟩

def pmtu576State : State := { initState with paths := pmtu576Paths }

/-- Helper: appending `2 * k` zero wire octets leaves `(Wire.words16 _).sum` unchanged. -/
theorem words16_sum_append_zeros :
    ∀ (xs : Wire.Bytes) (k : Nat), xs.length % 2 = 0 →
      (Wire.words16 (xs ++ List.replicate (2 * k) ⟨0#8⟩)).sum = (Wire.words16 xs).sum
  | [], 0, _ => rfl
  | [], k + 1, _ => by
    have hrep : List.replicate (2 * (k + 1)) (⟨0#8⟩ : Wire.Byte) =
        ⟨0#8⟩ :: ⟨0#8⟩ :: List.replicate (2 * k) ⟨0#8⟩ := by
      have : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
      rw [this]; rfl
    have h0 : (⟨0#8⟩ : Wire.Byte).val = 0 := rfl
    simp only [List.nil_append, hrep, Wire.words16, List.sum_cons, h0, Nat.zero_mul,
      Nat.add_zero, Nat.zero_add]
    exact words16_sum_append_zeros [] k rfl
  | [_], _, h => by simp at h
  | a :: b :: rest, k, h => by
    have hrest : rest.length % 2 = 0 := by simp at h; omega
    simp only [List.cons_append, Wire.words16, List.sum_cons]
    rw [words16_sum_append_zeros rest k hrest]

/-- Helper: appending `2 * k` zero octets leaves `Wire.onesSum (toWire _)` unchanged. -/
theorem onesSum_append_zeros (xs : List UInt8) (k : Nat) (heven : xs.length % 2 = 0) :
    Wire.onesSum (toWire (xs ++ List.replicate (2 * k) 0)) = Wire.onesSum (toWire xs) := by
  have htw : toWire (xs ++ List.replicate (2 * k) 0) =
      toWire xs ++ List.replicate (2 * k) ⟨0#8⟩ := by
    unfold toWire
    rw [List.map_append, List.map_replicate]
    rfl
  unfold Wire.onesSum
  rw [htw, words16_sum_append_zeros (toWire xs) k (by unfold toWire; simp [heven])]

/-- Helper: `overwrite` inside prefix `hdr` distributes over `hdr ++ tail`. -/
theorem overwrite_append_left (hdr tail v : List UInt8) (off : Nat)
    (h : off + v.length ≤ hdr.length) :
    overwrite (hdr ++ tail) off v = overwrite hdr off v ++ tail := by
  unfold overwrite
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length h]
  simp only [List.append_assoc]

/-- Helper: `withChecksum` on an 8-byte header followed by `2 * k` zero octets. -/
theorem withChecksum_echo_zeros (hdr : List UInt8) (k : Nat)
    (hlen : hdr.length = 8) (hck : hdr = withChecksum hdr 2) :
    hdr ++ List.replicate (2 * k) 0 = withChecksum (hdr ++ List.replicate (2 * k) 0) 2 := by
  have hz : overwrite (hdr ++ List.replicate (2 * k) 0) 2 [0, 0] =
      overwrite hdr 2 [0, 0] ++ List.replicate (2 * k) 0 :=
    overwrite_append_left hdr _ [0, 0] 2 (by simp [hlen])
  have hlenZ : (overwrite hdr 2 [0, 0]).length = 8 := by
    unfold overwrite; simp [hlen]
  have hsum :
      Wire.internetChecksum (toWire (overwrite (hdr ++ List.replicate (2 * k) 0) 2 [0, 0])) =
      Wire.internetChecksum (toWire (overwrite hdr 2 [0, 0])) := by
    unfold Wire.internetChecksum
    rw [hz, onesSum_append_zeros _ k (by omega)]
  have hnatLen : (natBytes 2 (Wire.internetChecksum (toWire (overwrite hdr 2 [0, 0])))).length = 2 := by
    simp [natBytes]
  unfold withChecksum at hck ⊢
  dsimp only at hck ⊢
  rw [hsum, hz, overwrite_append_left _ _ _ 2 (by rw [hlenZ, hnatLen]; omega)]
  exact congrArg (· ++ List.replicate (2 * k) 0) hck

/-- 600-byte IPv4 Echo Request from peer `P` to host `H` (20-byte header + 8-byte ICMP + 572 zeros). -/
def echoReqHdr600 : List UInt8 :=
  withChecksum [0x45, 0, 0x02, 0x58, 0, 61, 0, 0, 64, 1, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10

def echoReqIcmpHdr : List UInt8 := withChecksum [8, 0, 0, 0, 0, 1, 0, 1] 2

def echoReq600 : List UInt8 := echoReqHdr600 ++ echoReqIcmpHdr ++ List.replicate 572 0

/-- 576-byte truncated IPv4 Echo Reply from host `H` to peer `P` (20-byte header + 8-byte ICMP + 548 zeros). -/
def echoRepHdr576 : List UInt8 :=
  withChecksum [0x45, 0, 0x02, 0x40, 0, 62, 0, 0, 64, 1, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10

def echoRepIcmpHdr : List UInt8 := withChecksum [0, 0, 0, 0, 0, 1, 0, 1] 2

def echoRep576 : List UInt8 := echoRepHdr576 ++ echoRepIcmpHdr ++ List.replicate 548 0

def echoRepFrame576 : StackBoundary.Frame := ⟨peerIp4, echoRep576, 0⟩

/-- Positive witness 1: on reduced-PMTU (`576`) outbound path `kOutHP`
(while inbound key misses at `1500`), peer `P`'s 600-byte Echo Request is answered
by `Step.icmp4` with a 576-byte truncated Echo Reply that THEN succeeds in `Step.out`
with zero deadlock! -/
theorem r3_c6_positive_reduced_pmtu_echo_reply_and_out :
    pmtu576Paths.sendLimit testCfg ⟨false, peerIp4, hostIp4, 0⟩ = 1500 ∧
    pmtu576Paths.sendLimit testCfg kOutHP = 576 ∧
    ∃ dRep,
      Step testCfg testCh pmtu576State
        (.icmp4 10 echoReq600 .unicast .none (.reply dRep) [echoRepFrame576])
        { pmtu576State with owed := [echoRepFrame576] } ∧
      Step testCfg testCh { pmtu576State with owed := [echoRepFrame576] }
        (.out 11 echoRepFrame576)
        { pmtu576State with sent4 := [(11, dRep)] } := by
  have hlimIn : pmtu576Paths.sendLimit testCfg ⟨false, peerIp4, hostIp4, 0⟩ = 1500 := by
    unfold HostPaths.sendLimit HostPaths.estimate HostPaths.pmtuOf pmtuKey HostPaths.pathOf discovers firstHopMtu
      pmtu576Paths kOutHP testCfg peerIp4 hostIp4
    decide +kernel
  have hlimOut : pmtu576Paths.sendLimit testCfg kOutHP = 576 := by
    unfold HostPaths.sendLimit HostPaths.estimate HostPaths.pmtuOf pmtuKey HostPaths.pathOf discovers firstHopMtu
      pmtu576Paths kOutHP testCfg peerIp4 hostIp4
    decide +kernel
  have hreqBodyLen : (echoReqIcmpHdr ++ List.replicate 572 0).length = 580 := by
    have h8 : echoReqIcmpHdr.length = 8 := by unfold echoReqIcmpHdr; decide +kernel
    rw [List.length_append, List.length_replicate, h8]
  have hrepBodyLen : (echoRepIcmpHdr ++ List.replicate 548 0).length = 556 := by
    have h8 : echoRepIcmpHdr.length = 8 := by unfold echoRepIcmpHdr; decide +kernel
    rw [List.length_append, List.length_replicate, h8]
  have hreqEq : echoReq600 = echoReqHdr600 ++ (echoReqIcmpHdr ++ List.replicate 572 0) := by
    simp only [echoReq600, List.append_assoc]
  have hrepEq : echoRep576 = echoRepHdr576 ++ (echoRepIcmpHdr ++ List.replicate 548 0) := by
    simp only [echoRep576, List.append_assoc]
  let dReq : Ipv4Datagram :=
    ⟨⟨5#4, 0#8, 600#16, 61#16, false, false, false, 0#13, 64#8, 1#8,
      BitVec.ofNat 16 (v4Checksum echoReqHdr600), addr4 peerIp4, addr4 hostIp4, []⟩,
     echoReqIcmpHdr ++ List.replicate 572 0⟩
  let dRep : Ipv4Datagram :=
    ⟨⟨5#4, 0#8, 576#16, 62#16, false, false, false, 0#13, 64#8, 1#8,
      BitVec.ofNat 16 (v4Checksum echoRepHdr576), addr4 hostIp4, addr4 peerIp4, []⟩,
     echoRepIcmpHdr ++ List.replicate 548 0⟩
  have hreqMean : ipv4Meaning echoReq600 false testCh.timestampOption = some dReq := by
    rw [hreqEq]
    have hm := ipv4Meaning_hdr20 echoReqHdr600 (echoReqIcmpHdr ++ List.replicate 572 0)
      false testCh.timestampOption
      (by unfold echoReqHdr600; decide +kernel)
      (by unfold echoReqHdr600; decide +kernel)
      (by unfold echoReqHdr600; decide +kernel)
      (by rw [hreqBodyLen]; unfold echoReqHdr600; decide +kernel)
    have hfields :
        v4Tos echoReqHdr600 = 0 ∧ v4Identification echoReqHdr600 = 61 ∧
        v4ReservedFlag echoReqHdr600 = false ∧ v4DF echoReqHdr600 = false ∧
        v4MF echoReqHdr600 = false ∧ v4FragmentOffset echoReqHdr600 = 0 ∧
        v4Ttl echoReqHdr600 = 64 ∧ v4Protocol echoReqHdr600 = 1 ∧
        BitVec.ofNat 32 (v4Src echoReqHdr600) = addr4 peerIp4 ∧
        BitVec.ofNat 32 (v4Dst echoReqHdr600) = addr4 hostIp4 := by
      unfold echoReqHdr600 peerIp4 hostIp4; decide +kernel
    rcases hfields with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩
    rw [hreqBodyLen, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10] at hm
    exact hm
  have hrepMean : ∀ orig ts, ipv4Meaning echoRep576 orig ts = some dRep := by
    intro orig ts
    rw [hrepEq]
    have hm := ipv4Meaning_hdr20 echoRepHdr576 (echoRepIcmpHdr ++ List.replicate 548 0) orig ts
      (by unfold echoRepHdr576; decide +kernel)
      (by unfold echoRepHdr576; decide +kernel)
      (by unfold echoRepHdr576; decide +kernel)
      (by rw [hrepBodyLen]; unfold echoRepHdr576; decide +kernel)
    have hfields :
        v4Tos echoRepHdr576 = 0 ∧ v4Identification echoRepHdr576 = 62 ∧
        v4ReservedFlag echoRepHdr576 = false ∧ v4DF echoRepHdr576 = false ∧
        v4MF echoRepHdr576 = false ∧ v4FragmentOffset echoRepHdr576 = 0 ∧
        v4Ttl echoRepHdr576 = 64 ∧ v4Protocol echoRepHdr576 = 1 ∧
        BitVec.ofNat 32 (v4Src echoRepHdr576) = addr4 hostIp4 ∧
        BitVec.ofNat 32 (v4Dst echoRepHdr576) = addr4 peerIp4 := by
      unfold echoRepHdr576 peerIp4 hostIp4; decide +kernel
    rcases hfields with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩
    rw [hrepBodyLen, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10] at hm
    exact hm
  have hrepEnc : Ipv4Encodes dRep echoRep576 := by
    refine ⟨?_, ?_, ?_, (fun _ h => nomatch h), hrepMean true true⟩
    · rw [hrepEq]
      exact ipv4Valid_hdr20 echoRepHdr576 (echoRepIcmpHdr ++ List.replicate 548 0) true
        (by unfold echoRepHdr576; decide +kernel)
        (by unfold echoRepHdr576; decide +kernel)
        (by unfold echoRepHdr576; decide +kernel)
        (by rw [hrepBodyLen]; unfold echoRepHdr576; decide +kernel)
        (by unfold echoRepHdr576; decide +kernel)
        (Or.inl (by unfold echoRepHdr576; decide +kernel))
        (by unfold ChecksumVerifies echoRepHdr576; decide +kernel)
    · rw [hrepEq, List.length_append, hrepBodyLen]
      have hl : echoRepHdr576.length = 20 := by unfold echoRepHdr576; decide +kernel
      have htl : v4TotalLength (echoRepHdr576 ++ (echoRepIcmpHdr ++ List.replicate 548 0)) = 576 := by
        unfold v4TotalLength be16
        rw [beNat_append_left echoRepHdr576 _ 2 2 (by omega)]
        unfold echoRepHdr576; decide +kernel
      rw [hl, htl]
    · rw [hrepEq]
      have hhl : v4HeaderLen (echoRepHdr576 ++ (echoRepIcmpHdr ++ List.replicate 548 0)) = 20 := by
        unfold v4HeaderLen v4Ihl byteAt
        rw [List.getElem?_append_left (by unfold echoRepHdr576; decide +kernel)]
        unfold echoRepHdr576; decide +kernel
      rw [hhl, List.take_left' (by unfold echoRepHdr576; decide +kernel)]
      unfold echoRepHdr576; decide +kernel
  have hreqAcc : Accepted4 testCfg echoReq600 .unicast testCh.timestampOption := by
    rw [hreqEq]
    exact accepted4_hdr20 testCfg echoReqHdr600 (echoReqIcmpHdr ++ List.replicate 572 0)
      .unicast testCh.timestampOption
      (by unfold echoReqHdr600; decide +kernel)
      (by unfold echoReqHdr600; decide +kernel)
      (by unfold echoReqHdr600; decide +kernel)
      (by rw [hreqBodyLen]; unfold echoReqHdr600; decide +kernel)
      (by unfold echoReqHdr600; decide +kernel)
      (by unfold echoReqHdr600; decide +kernel)
      (by unfold ChecksumVerifies echoReqHdr600; decide +kernel)
      (by unfold Addressed4 testCfg echoReqHdr600 hostIp4 dirBcast4; decide +kernel)
  have hreqProto : v4Protocol echoReq600 = 1 := by
    rw [hreqEq]; unfold v4Protocol byteAt
    rw [List.getElem?_append_left (by unfold echoReqHdr600; decide +kernel)]
    unfold echoReqHdr600; decide +kernel
  have hreqPayload : payload4 echoReq600 = echoReqIcmpHdr ++ List.replicate 572 0 := by
    rw [hreqEq]; unfold payload4 slice
    have hihl : v4Ihl (echoReqHdr600 ++ (echoReqIcmpHdr ++ List.replicate 572 0)) = 5 := by
      unfold v4Ihl byteAt
      rw [List.getElem?_append_left (by unfold echoReqHdr600; decide +kernel)]
      unfold echoReqHdr600; decide +kernel
    have htl : v4TotalLength (echoReqHdr600 ++ (echoReqIcmpHdr ++ List.replicate 572 0)) = 600 := by
      unfold v4TotalLength be16
      rw [beNat_append_left echoReqHdr600 _ 2 2 (by unfold echoReqHdr600; decide +kernel)]
      unfold echoReqHdr600; decide +kernel
    rw [hihl, htl, List.drop_left' (by unfold echoReqHdr600; decide +kernel)]
    exact List.take_of_length_le (by rw [hreqBodyLen])
  have hreqCk : ChecksumVerifies (echoReqIcmpHdr ++ List.replicate 572 0) := by
    unfold ChecksumVerifies
    have h := onesSum_append_zeros echoReqIcmpHdr 286
      (by unfold echoReqIcmpHdr; decide +kernel)
    change Wire.onesSum (toWire (echoReqIcmpHdr ++ List.replicate (2 * 286) 0)) = 65535
    rw [h]
    unfold echoReqIcmpHdr; decide +kernel
  have hrepCk : ChecksumVerifies (echoRepIcmpHdr ++ List.replicate 548 0) := by
    unfold ChecksumVerifies
    have h := onesSum_append_zeros echoRepIcmpHdr 274
      (by unfold echoRepIcmpHdr; decide +kernel)
    change Wire.onesSum (toWire (echoRepIcmpHdr ++ List.replicate (2 * 274) 0)) = 65535
    rw [h]
    unfold echoRepIcmpHdr; decide +kernel
  have hreqIcmpMean : icmp4Meaning (echoReqIcmpHdr ++ List.replicate 572 0) =
      some (.echo 0#8 1#16 1#16 (List.replicate 572 0)) := by
    have hlen8 : echoReqIcmpHdr.length = 8 := by unfold echoReqIcmpHdr; decide +kernel
    have ht : icmpType (echoReqIcmpHdr ++ List.replicate 572 0) = 8 := by
      unfold icmpType byteAt; rw [List.getElem?_append_left (by omega)]
      unfold echoReqIcmpHdr; decide +kernel
    have hc : icmpCode (echoReqIcmpHdr ++ List.replicate 572 0) = 0 := by
      unfold icmpCode byteAt; rw [List.getElem?_append_left (by omega)]
      unfold echoReqIcmpHdr; decide +kernel
    have hid : be16 (echoReqIcmpHdr ++ List.replicate 572 0) 4 = 1 := by
      unfold be16; rw [beNat_append_left echoReqIcmpHdr _ 4 2 (by omega)]
      unfold echoReqIcmpHdr; decide +kernel
    have hsq : be16 (echoReqIcmpHdr ++ List.replicate 572 0) 6 = 1 := by
      unfold be16; rw [beNat_append_left echoReqIcmpHdr _ 6 2 (by omega)]
      unfold echoReqIcmpHdr; decide +kernel
    unfold icmp4Meaning
    simp only [hreqBodyLen, ht, hc, hid, hsq, List.drop_left' hlen8]
    rfl
  have hrepIcmpMean : icmp4Meaning (echoRepIcmpHdr ++ List.replicate 548 0) =
      some (.echoReply 0#8 1#16 1#16 (List.replicate 548 0)) := by
    have hlen8 : echoRepIcmpHdr.length = 8 := by unfold echoRepIcmpHdr; decide +kernel
    have ht : icmpType (echoRepIcmpHdr ++ List.replicate 548 0) = 0 := by
      unfold icmpType byteAt; rw [List.getElem?_append_left (by omega)]
      unfold echoRepIcmpHdr; decide +kernel
    have hc : icmpCode (echoRepIcmpHdr ++ List.replicate 548 0) = 0 := by
      unfold icmpCode byteAt; rw [List.getElem?_append_left (by omega)]
      unfold echoRepIcmpHdr; decide +kernel
    have hid : be16 (echoRepIcmpHdr ++ List.replicate 548 0) 4 = 1 := by
      unfold be16; rw [beNat_append_left echoRepIcmpHdr _ 4 2 (by omega)]
      unfold echoRepIcmpHdr; decide +kernel
    have hsq : be16 (echoRepIcmpHdr ++ List.replicate 548 0) 6 = 1 := by
      unfold be16; rw [beNat_append_left echoRepIcmpHdr _ 6 2 (by omega)]
      unfold echoRepIcmpHdr; decide +kernel
    unfold icmp4Meaning
    simp only [hrepBodyLen, ht, hc, hid, hsq, List.drop_left' hlen8]
    rfl
  have hrepIcmpEnc : Icmp4Encodes (.echoReply 0#8 1#16 1#16 (List.replicate 548 0))
      (echoRepIcmpHdr ++ List.replicate 548 0) := by
    have hlen8 : echoRepIcmpHdr.length = 8 := by unfold echoRepIcmpHdr; decide +kernel
    have ht0 : icmpType (echoRepIcmpHdr ++ List.replicate 548 0) = 0 := by
      unfold icmpType byteAt; rw [List.getElem?_append_left (by omega)]
      unfold echoRepIcmpHdr; decide +kernel
    have hc0 : icmpCode (echoRepIcmpHdr ++ List.replicate 548 0) = 0 := by
      unfold icmpCode byteAt; rw [List.getElem?_append_left (by omega)]
      unfold echoRepIcmpHdr; decide +kernel
    refine ⟨fun e => ?_, hrepIcmpMean, ?_, ?_, trivial, trivial⟩
    · cases e with
      | truncated =>
        simp only [Icmp4HasError, hrepBodyLen, ht0, icmp4MinLength]
        decide
      | badChecksum => intro h; exact h.2 hrepCk
      | trailingOctets =>
        simp only [Icmp4HasError, ht0, icmp4FixedLength]
        decide
      | undefinedCode =>
        simp only [Icmp4HasError, hrepBodyLen, ht0, hc0, icmp4CodeZeroTypes]
        decide
      | shortQuote =>
        simp only [Icmp4HasError, ht0]
        intro h; rcases h.1 with hc | hc | hc | hc | hc <;> cases hc
    · exact withChecksum_echo_zeros echoRepIcmpHdr 274 hlen8
        (by unfold echoRepIcmpHdr; decide +kernel)
    · intro k hk
      simp only [ht0, hc0, icmp4UnusedOctets] at hk
      cases hk
  have hkeyRep : key4Datagram dRep = kOutHP := by
    unfold key4Datagram kOutHP dRep hostIp4 peerIp4; decide +kernel
  have hkeyRepBytes : key4 echoRep576 = kOutHP := by
    rw [hrepEq]
    have hlen : echoRepHdr576.length = 20 := by unfold echoRepHdr576; decide +kernel
    have hs : source4 (echoRepHdr576 ++ (echoRepIcmpHdr ++ List.replicate 548 0)) = hostIp4 := by
      unfold source4 slice
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hlen])]
      unfold echoRepHdr576 hostIp4; decide +kernel
    have hd : destination4 (echoRepHdr576 ++ (echoRepIcmpHdr ++ List.replicate 548 0)) = peerIp4 := by
      unfold destination4 slice
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hlen])]
      unfold echoRepHdr576 peerIp4; decide +kernel
    have ht : v4Tos (echoRepHdr576 ++ (echoRepIcmpHdr ++ List.replicate 548 0)) = 0 := by
      unfold v4Tos byteAt; rw [List.getElem?_append_left (by omega)]
      unfold echoRepHdr576; decide +kernel
    unfold Whole.key4 kOutHP; rw [hs, hd, ht]
  have hdstReq : destination4 echoReq600 = hostIp4 := by
    rw [hreqEq]
    have hlen : echoReqHdr600.length = 20 := by unfold echoReqHdr600; decide +kernel
    unfold destination4 slice
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hlen])]
    unfold echoReqHdr600 hostIp4; decide +kernel
  refine ⟨hlimIn, hlimOut, dRep, ?_, ?_⟩
  · have hrecvIcmp : RecvIcmp4 testCfg echoReq600 .unicast .none testCh.timestampOption := by
      rintro ⟨_, q, prot, hq, _⟩
      rw [hreqPayload] at hq
      have hm : icmp4Message (echoReqIcmpHdr ++ List.replicate 572 0) =
          .echo 0#8 1#16 1#16 (List.replicate 572 0) := by
        unfold icmp4Message
        have hlen8 : echoReqIcmpHdr.length = 8 := by unfold echoReqIcmpHdr; decide +kernel
        have ht : byteAt (echoReqIcmpHdr ++ List.replicate 572 0) 0 = 8 := by
          unfold byteAt; rw [List.getElem?_append_left (by omega)]
          unfold echoReqIcmpHdr; decide +kernel
        have hc : byteAt (echoReqIcmpHdr ++ List.replicate 572 0) 1 = 0 := by
          unfold byteAt; rw [List.getElem?_append_left (by omega)]
          unfold echoReqIcmpHdr; decide +kernel
        have hid : be16 (echoReqIcmpHdr ++ List.replicate 572 0) 4 = 1 := by
          unfold be16; rw [beNat_append_left echoReqIcmpHdr _ 4 2 (by omega)]
          unfold echoReqIcmpHdr; decide +kernel
        have hsq : be16 (echoReqIcmpHdr ++ List.replicate 572 0) 6 = 1 := by
          unfold be16; rw [beNat_append_left echoReqIcmpHdr _ 6 2 (by omega)]
          unfold echoReqIcmpHdr; decide +kernel
        simp only [ht, hc, hid, hsq, List.drop_left' hlen8]
      rw [hm] at hq; cases hq
    have hiacc : IcmpAccepted4 testCfg echoReq600 .unicast testCh.timestampOption := by
      have ht8 : byteAt (echoReqIcmpHdr ++ List.replicate 572 0) 0 = 8 := by
        unfold byteAt
        rw [List.getElem?_append_left (by unfold echoReqIcmpHdr; decide +kernel)]
        unfold echoReqIcmpHdr; decide +kernel
      refine ⟨hreqAcc, hreqProto, fun spec => ?_⟩
      unfold ValidIcmp ValidChecksum Control.checksumBytes control4
      dsimp only
      rw [hreqPayload, hreqBodyLen]
      exact ⟨hreqCk, by decide, Or.inr (Or.inr (Or.inl ht8))⟩
    have hnoErrReq : ∀ e, ¬ Icmp4HasError dReq.payload e := by
      have hlen : (echoReqIcmpHdr ++ List.replicate 572 0).length = 580 := by
        rw [List.length_append, show echoReqIcmpHdr.length = 8 by decide, List.length_replicate]
      have h0 : icmpType (echoReqIcmpHdr ++ List.replicate 572 0) = 8 := by
        unfold icmpType byteAt; rw [List.getElem?_append_left (by decide)]; decide
      have h1 : icmpCode (echoReqIcmpHdr ++ List.replicate 572 0) = 0 := by
        unfold icmpCode byteAt; rw [List.getElem?_append_left (by decide)]; decide
      have hck : ChecksumVerifies (echoReqIcmpHdr ++ List.replicate 572 0) := by
        unfold ChecksumVerifies
        have h := onesSum_append_zeros echoReqIcmpHdr 286
          (by unfold echoReqIcmpHdr; decide +kernel)
        change Wire.onesSum (toWire (echoReqIcmpHdr ++ List.replicate (2 * 286) 0)) = 65535
        rw [h]; unfold echoReqIcmpHdr; decide +kernel
      intro e; cases e with
      | truncated =>
        intro h
        have hm8 : icmp4MinLength 8 = 8 := by decide
        simp only [Icmp4HasError, dReq, hlen, h0, hm8] at h; omega
      | badChecksum =>
        intro h; exact h.2 hck
      | trailingOctets =>
        intro h; simp only [Icmp4HasError, dReq, h0, icmp4FixedLength] at h; exact Bool.noConfusion h.1
      | undefinedCode =>
        intro h; simp only [Icmp4HasError, dReq, h1] at h; exact h.2.2 rfl
      | shortQuote =>
        intro h; simp only [Icmp4HasError, dReq, h0] at h; omega
    refine ⟨hreqProto, ⟨hreqAcc, trivial⟩, hrecvIcmp, pmtu576Paths, [], ⟨fun _ => ?_, fun h => absurd hiacc h⟩,
      List.Forall₂.nil,
      by
        have hk : icmpType (payload4 echoReq600) ≠ 3 := by rw [hreqPayload]; decide +kernel
        simp [pmtu576State, initState, Pmtu4Cache.observeIcmp, hk]⟩
    refine ⟨dReq, hreqMean, ⟨fun _ => ?_, fun ⟨e, he⟩ => absurd he (hnoErrReq e)⟩⟩
    refine ⟨.echo 0#8 1#16 1#16 (List.replicate 572 0), some hostIp4,
      hreqIcmpMean, by rw [hdstReq]; exact specDest_hostIp4,
      false, none, none, 0, 0, ?_, Or.inl ⟨?_, (fun h => nomatch h)⟩, rfl⟩
    · refine ⟨?_, ?_, hreqIcmpMean, Or.inl ⟨dRep, rfl, ?_, ?_, ?_⟩⟩
      · intro _; unfold hostAddresses testCfg hostIp4; decide +kernel
      · intro _; rfl
      · dsimp only [Ipv4HostMaySend, dRep]
        refine ⟨by decide,
          Or.inl (by
            unfold hostAddresses testCfg v4IsThisNetwork v4IsLimitedBroadcast v4IsMulticast
              hostIp4 dirBcast4
            decide +kernel),
          by unfold v4IsThisNetwork peerIp4; decide +kernel,
          (fun _ => by unfold v4IsLoopback hostIp4 peerIp4; decide +kernel),
          (fun h => nomatch h)⟩
      · dsimp only [dRep]; unfold hostAddresses testCfg dirBcast4 peerIp4; decide +kernel
      · dsimp only [EchoReplyFor, dRep, dReq]
        refine ⟨⟨echoRep576, hrepEnc⟩, ⟨rfl, rfl⟩, by decide,
          by unfold v4IsThisNetwork peerIp4; decide +kernel,
          by unfold v4IsThisNetwork peerIp4; decide +kernel,
          by unfold v4IsLoopback peerIp4; decide +kernel,
          by unfold v4IsLimitedBroadcast peerIp4; decide +kernel,
          by unfold v4IsMulticast peerIp4; decide +kernel,
          by unfold v4IsClassE v4IsLimitedBroadcast peerIp4; decide +kernel,
          0#8, 1#16, 1#16, List.replicate 572 0, List.replicate 548 0,
          hreqIcmpMean, rfl, rfl, hrepIcmpEnc, ?_, rfl⟩
        have hkEq : ∀ (d : Ipv4Datagram), d.header.src = addr4 hostIp4 →
            d.header.dst = addr4 peerIp4 → d.header.tos = 0#8 → key4Datagram d = kOutHP := by
          intro d hs hd ht
          unfold key4Datagram
          rw [hs, hd, ht]
          unfold kOutHP hostIp4 peerIp4; decide +kernel
        have hpathsEq : pmtu576State.paths = pmtu576Paths := rfl
        rw [hpathsEq, hkEq]
        · rw [hlimOut]
          have hmin : min testCfg.mtu4 576 = 576 := by unfold testCfg; decide
          rw [hmin]
          have hgt : ¬ ((5#4).toNat * 4 + 8 + (List.replicate 572 (0 : UInt8)).length ≤ 576) := by
            simp only [List.length_replicate]; decide
          simp only [Bool.false_eq_true, ↓reduceIte, hgt]
          refine ⟨⟨List.replicate 24 0, by rw [← List.replicate_add]⟩, by decide⟩
        · rfl
        · rfl
        · rfl
    · have hmin : min testCfg.mtu4 (pmtu576Paths.sendLimit testCfg (key4Datagram dRep)) = 576 := by
        rw [hkeyRep, hlimOut]; unfold testCfg; decide
      change Carries4Reply (min testCfg.mtu4 (pmtu576Paths.sendLimit testCfg (key4Datagram dRep)))
        dRep [echoRepFrame576]
      rw [hmin]
      refine Or.inl ⟨echoRepFrame576, rfl, ⟨hrepEnc, rfl⟩, ?_⟩
      have hlen576 : echoRep576.length = 576 := by
        have h20 : echoRepHdr576.length = 20 := by unfold echoRepHdr576; decide +kernel
        rw [hrepEq, List.length_append, h20, hrepBodyLen]
      simp only [echoRepFrame576, hlen576, Nat.le_refl]
  · have hlen576 : echoRep576.length = 576 := by
      have h20 : echoRepHdr576.length = 20 := by unfold echoRepHdr576; decide +kernel
      rw [hrepEq, List.length_append, h20, hrepBodyLen]
    have hnot6 : decide (echoRepFrame576.bytes.length ≥ 40 ∧
        FictionetSpec.Ip.byteAt echoRepFrame576.bytes 0 / 16 = 6) = false := by
      rw [decide_eq_false_iff_not]
      rintro ⟨_, h6⟩
      have hb0 : FictionetSpec.Ip.byteAt echoRepFrame576.bytes 0 = 0x45 := by
        simp only [echoRepFrame576]
        rw [hrepEq]; unfold FictionetSpec.Ip.byteAt
        rw [List.getElem?_append_left (by unfold echoRepHdr576; decide +kernel)]
        unfold echoRepHdr576; decide +kernel
      rw [hb0] at h6
      cases h6
    have hdir : direct testCfg kOutHP.ipv6 kOutHP.source kOutHP.destination = true := by
      unfold direct kOutHP testCfg hostIp4 peerIp4; decide +kernel
    refine ⟨[], pmtu576Paths, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hnot6]
      simp only [Bool.false_eq_true, ↓reduceIte, echoRepFrame576, hlen576]
      unfold testCfg; decide
    · change echoRepFrame576.bytes.length ≤ pmtu576Paths.sendLimit testCfg
        (if decide (echoRepFrame576.bytes.length ≥ 40 ∧
            FictionetSpec.Ip.byteAt echoRepFrame576.bytes 0 / 16 = 6) then
          key6 echoRepFrame576.bytes else key4 echoRepFrame576.bytes)
      rw [hnot6]
      simp only [Bool.false_eq_true, ↓reduceIte, echoRepFrame576, hkeyRepBytes, hlimOut, hlen576]
      exact Nat.le_refl 576
    · change FirstHop testCfg pmtu576Paths
        (if decide (echoRepFrame576.bytes.length ≥ 40 ∧
            FictionetSpec.Ip.byteAt echoRepFrame576.bytes 0 / 16 = 6) then
          key6 echoRepFrame576.bytes else key4 echoRepFrame576.bytes)
        echoRepFrame576.nextHop
      rw [hnot6]
      simp only [Bool.false_eq_true, ↓reduceIte, echoRepFrame576, hkeyRepBytes]
      exact FirstHop.onLink hdir
    · change CacheAfterSend testCfg pmtu576Paths
        (if decide (echoRepFrame576.bytes.length ≥ 40 ∧
            FictionetSpec.Ip.byteAt echoRepFrame576.bytes 0 / 16 = 6) then
          key6 echoRepFrame576.bytes else key4 echoRepFrame576.bytes)
        echoRepFrame576.nextHop pmtu576Paths
      rw [hnot6]
      simp only [Bool.false_eq_true, ↓reduceIte, echoRepFrame576, hkeyRepBytes]
      exact cacheAfterSend_direct testCfg pmtu576Paths kOutHP peerIp4 hdir
    · rw [hnot6]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨dRep, hrepMean false testCh.timestampOption, ?_,
        by simp only [pmtu576State, initState, dRep, BitVec.toNat_ofNat, Nat.reducePow,
          Nat.zero_mod, ↓reduceIte, List.nil_append]⟩
      refine ⟨by unfold testCfg; decide, fun i j t1 t2 d1 d2 hij hi hj => ?_⟩
      exfalso
      cases i with
      | zero =>
        cases j with
        | zero => exact hij rfl
        | succ j' =>
          simp only [pmtu576State, initState, dRep, BitVec.toNat_ofNat, Nat.reducePow,
            Nat.zero_mod, ↓reduceIte, List.nil_append, List.getElem?_cons_succ,
            List.getElem?_nil] at hj
          cases hj
      | succ i' =>
        simp only [pmtu576State, initState, dRep, BitVec.toNat_ofNat, Nat.reducePow,
          Nat.zero_mod, ↓reduceIte, List.nil_append, List.getElem?_cons_succ,
          List.getElem?_nil] at hi
        cases hi

end FictionetSpec.Ip.Host.Whole.AuditR3Witnesses
