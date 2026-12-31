import IpHostAuditR3Witnesses.Shared
import IpHostAuditR3Witnesses.Reassembly

/-! # Fragmented ICMPv4/ICMPv6, RFC 6980 ND, and RFC 3168 ECN drop witnesses -/

namespace FictionetSpec.Ip.Host.Whole.AuditR3Witnesses

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines.Rfc

/-! ## Fragmented ICMPv4/ICMPv6 delivery, RFC 6980 §5 ND, & RFC 3168 §5.3 ECN drop -/

/-- 16-byte ICMPv4 Echo Request (type 8, code 0, id 1, seq 1, 8-byte data). -/
def icmp4EchoReqMsg : List UInt8 :=
  withChecksum [8, 0, 0, 0, 0, 1, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8] 2

/-- 16-byte ICMPv4 Echo Reply matching `icmp4EchoReqMsg`. -/
def icmp4EchoRepMsg : List UInt8 :=
  withChecksum [0, 0, 0, 0, 0, 1, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8] 2

def icmp4Frag0Hdr : List UInt8 :=
  withChecksum [0x45, 0, 0, 28, 0, 55, 0x20, 0, 64, 1, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10

def icmp4Frag0 : List UInt8 := icmp4Frag0Hdr ++ icmp4EchoReqMsg.take 8

def icmp4Frag1Hdr : List UInt8 :=
  withChecksum [0x45, 0, 0, 28, 0, 55, 0x00, 1, 64, 1, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10

def icmp4Frag1 : List UInt8 := icmp4Frag1Hdr ++ icmp4EchoReqMsg.drop 8

def fullIcmp4Echo : List UInt8 :=
  reassembledEcn4 (header4 icmp4Frag0) 16 0 ++ icmp4EchoReqMsg

def icmp4ReplyHdr : List UInt8 :=
  withChecksum [0x45, 0, 0, 36, 0, 56, 0, 0, 64, 1, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10

def icmp4ReplyBytes : List UInt8 := icmp4ReplyHdr ++ icmp4EchoRepMsg

def icmp4ReplyFrame : StackBoundary.Frame := ⟨peerIp4, icmp4ReplyBytes, 0⟩

def rIcmp4a : Reassembly :=
  { first := 0
    deadline := 60000
    fragments := [piece4 icmp4Frag0]
    last := none
    zero := zeroIf4 testCfg icmp4Frag0 .unicast (piece4 icmp4Frag0)
    abandoned := false }

def qIcmp4a : State := { initState with reasm := [(Host.key4 icmp4Frag0, rIcmp4a)] }

def rIcmp4ab : Reassembly :=
  { first := 0
    deadline := 60000
    fragments := [piece4 icmp4Frag0, piece4 icmp4Frag1]
    last := some 16
    zero := zeroIf4 testCfg icmp4Frag0 .unicast (piece4 icmp4Frag0)
    abandoned := false }

def qIcmp4ab : State := { initState with reasm := [(Host.key4 icmp4Frag0, rIcmp4ab)] }

def qIcmp4abHeld : State := { qIcmp4ab with held := some (Host.key4 icmp4Frag0) }

theorem zeroIf4_icmp4Frag0 : zeroIf4 testCfg icmp4Frag0 .unicast (piece4 icmp4Frag0) =
    some (zero4of testCfg icmp4Frag0 .unicast) := by
  have hs0 : (piece4 icmp4Frag0).start = 0 := by
    unfold piece4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel
  simp [zeroIf4, hs0]

theorem finished_rIcmp4ab : Finished rIcmp4ab 16 (zero4of testCfg icmp4Frag0 .unicast) := by
  refine ⟨rfl, ?_, zeroIf4_icmp4Frag0⟩
  exact complete_two_8 (piece4 icmp4Frag0) (piece4 icmp4Frag1)
    (by unfold piece4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel)
    (by unfold piece4 Fragment.finish icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel)
    (by unfold piece4 icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel)
    (by unfold piece4 Fragment.finish icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel)

/-- Positive witness 1: a concrete 2-fragment IPv4 ICMP Echo Request
reassembles and completes via `Step.completeReasmIcmp4`, queueing an Echo Reply. -/
theorem r3_c4_positive_frag_icmp4_echo_reply :
    Step testCfg testCh initState (.frag4 0 icmp4Frag0 .unicast) qIcmp4a ∧
    Step testCfg testCh qIcmp4a (.frag4 5 icmp4Frag1 .unicast) qIcmp4abHeld ∧
    ∃ outDg, Step testCfg testCh qIcmp4abHeld
      (.completeReasmIcmp4 10 (Host.key4 icmp4Frag0) fullIcmp4Echo .unicast .none
        (.reply outDg) [icmp4ReplyFrame])
      { initState with owed := [icmp4ReplyFrame] } := by
  have hzeroI4 : zeroIf4 testCfg icmp4Frag0 .unicast (piece4 icmp4Frag0) =
      some (zero4of testCfg icmp4Frag0 .unicast) := by
    have hs0 : (piece4 icmp4Frag0).start = 0 := by
      unfold piece4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel
    simp [zeroIf4, hs0]
  have hstep1 : Step testCfg testCh initState (.frag4 0 icmp4Frag0 .unicast) qIcmp4a := by
    have hwf : WellFormed4 icmp4Frag0 := by
      unfold WellFormed4 ChecksumVerifies icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel
    have hcl : Clean4 icmp4Frag0 testCh.timestampOption := by
      unfold Clean4 optionsFault4 routeOpen4 testCh icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg
      decide +kernel
    have had : Addressed4 testCfg icmp4Frag0 .unicast := by
      unfold Addressed4 testCfg icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg hostIp4 dirBcast4
      decide +kernel
    have hnw : ¬ Whole4 icmp4Frag0 := by
      unfold Whole4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel
    have hal : Aligned (piece4 icmp4Frag0) ∧ (piece4 icmp4Frag0).bytes ≠ [] := by
      unfold Aligned piece4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel
    have hm : (piece4 icmp4Frag0).more = true := by
      unfold piece4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel
    refine ⟨rfl, hwf, ⟨hcl, trivial⟩, had, hnw, hal, rIcmp4a, Or.inl ⟨(fun _ hr => nomatch hr), ⟨by decide, fun _ _ he => nomatch he⟩, ?_⟩, Or.inl ⟨not_finished_of_last_none rIcmp4a rfl, rfl⟩⟩
    simp [rIcmp4a, hm, timeout, testCfg]; split <;> rfl
  have hstep2 : Step testCfg testCh qIcmp4a (.frag4 5 icmp4Frag1 .unicast) qIcmp4abHeld := by
    have hwf : WellFormed4 icmp4Frag1 := by
      unfold WellFormed4 ChecksumVerifies icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel
    have hcl : Clean4 icmp4Frag1 testCh.timestampOption := by
      unfold Clean4 optionsFault4 routeOpen4 testCh icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg
      decide +kernel
    have had : Addressed4 testCfg icmp4Frag1 .unicast := by
      unfold Addressed4 testCfg icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg hostIp4 dirBcast4
      decide +kernel
    have hnw : ¬ Whole4 icmp4Frag1 := by
      unfold Whole4 icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel
    have hal : Aligned (piece4 icmp4Frag1) ∧ (piece4 icmp4Frag1).bytes ≠ [] := by
      unfold Aligned piece4 icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel
    have hkeq : Host.key4 icmp4Frag1 = Host.key4 icmp4Frag0 := by
      unfold Host.key4 icmp4Frag0 icmp4Frag0Hdr icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg
      decide +kernel
    have hm : (piece4 icmp4Frag1).more = false := by
      unfold piece4 icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel
    have hf : (piece4 icmp4Frag1).finish = 16 := by
      unfold piece4 Fragment.finish icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel
    refine ⟨rfl, hwf, ⟨hcl, trivial⟩, had, hnw, hal, rIcmp4ab, Or.inr ⟨rIcmp4a, ?_, ?_, by simp [testCh], ?_⟩,
      Or.inr ⟨⟨16, zero4of testCfg icmp4Frag0 .unicast, finished_rIcmp4ab⟩, ?_⟩⟩
    · simp [qIcmp4a, hkeq]
    · decide +kernel
    · simp [rIcmp4ab, rIcmp4a, hm, hf, hzeroI4]
    · simp [qIcmp4abHeld, qIcmp4ab, qIcmp4a, hkeq, State.keep]
  cases hmReq : ipv4Meaning fullIcmp4Echo false testCh.timestampOption with
  | none =>
    exfalso; revert hmReq
    unfold fullIcmp4Echo reassembledEcn4 reassembled4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg testCh
    decide +kernel
  | some dReq =>
    cases hmRep : ipv4Meaning icmp4ReplyBytes true with
    | none =>
      exfalso; revert hmRep
      unfold icmp4ReplyBytes icmp4ReplyHdr icmp4EchoRepMsg; decide +kernel
    | some dRep =>
      refine ⟨hstep1, hstep2, dRep, ?_⟩
      have hfin : Finished rIcmp4ab 16 (zero4of testCfg icmp4Frag0 .unicast) := by
        refine ⟨rfl, ?_, hzeroI4⟩
        exact complete_two_8 (piece4 icmp4Frag0) (piece4 icmp4Frag1)
          (by unfold piece4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel)
          (by unfold piece4 Fragment.finish icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel)
          (by unfold piece4 icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel)
          (by unfold piece4 Fragment.finish icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel)
      have hreasm : Reassembles rIcmp4ab.fragments 16 icmp4EchoReqMsg :=
        reassembles_two_8 (piece4 icmp4Frag0) (piece4 icmp4Frag1) icmp4EchoReqMsg
          (by unfold icmp4EchoReqMsg; decide +kernel)
          (by unfold piece4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel)
          (by unfold piece4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel)
          (by unfold piece4 icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel)
          (by unfold piece4 icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel)
      have hecn : ReassemblyEcn rIcmp4ab.fragments 0 := by
        unfold ReassemblyEcn EcnReassembly rIcmp4ab piece4 icmp4Frag0 icmp4Frag0Hdr icmp4Frag1
          icmp4Frag1Hdr icmp4EchoReqMsg
        decide +kernel
      have hlim : (zero4of testCfg icmp4Frag0 .unicast).header.length + 16 ≤ limit4 testCfg := by
        unfold zero4of limit4 testCfg icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel
      have hacc : Accepted4 testCfg fullIcmp4Echo .unicast testCh.timestampOption := by
        unfold Accepted4 WellFormed4 Whole4 Addressed4 Clean4 optionsFault4 routeOpen4
          ChecksumVerifies testCfg testCh fullIcmp4Echo reassembledEcn4 reassembled4
          icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg hostIp4 dirBcast4
        decide +kernel
      have hproto : v4Protocol fullIcmp4Echo = 1 := by
        unfold fullIcmp4Echo reassembledEcn4 reassembled4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg
        decide +kernel
      have hrecvIcmp : RecvIcmp4 testCfg fullIcmp4Echo .unicast .none testCh.timestampOption := by
        rintro ⟨_, q, prot, hq, _⟩
        have hnone : errorQuote4 (icmp4Message (payload4 fullIcmp4Echo)) = none := by
          unfold fullIcmp4Echo reassembledEcn4 reassembled4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg
          decide +kernel
        rw [hnone] at hq; cases hq
      have hvalidIcmp : ∀ spec, ValidIcmp (control4 fullIcmp4Echo spec) := by
        have hck : ChecksumVerifies (payload4 fullIcmp4Echo) := by
          unfold ChecksumVerifies fullIcmp4Echo reassembledEcn4 reassembled4
            icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg
          decide +kernel
        have hlen8 : 8 ≤ (payload4 fullIcmp4Echo).length := by
          unfold fullIcmp4Echo reassembledEcn4 reassembled4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg
          decide +kernel
        have ht8 : byteAt (payload4 fullIcmp4Echo) 0 = 8 := by
          unfold fullIcmp4Echo reassembledEcn4 reassembled4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg
          decide +kernel
        intro spec
        exact ⟨hck, hlen8, Or.inr (Or.inr (Or.inl ht8))⟩
      have hiacc : IcmpAccepted4 testCfg fullIcmp4Echo .unicast testCh.timestampOption :=
        ⟨hacc, hproto, hvalidIcmp⟩
      have hdst : destination4 fullIcmp4Echo = hostIp4 := by
        unfold fullIcmp4Echo reassembledEcn4 reassembled4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg
          hostIp4
        decide +kernel
      have hrepEnc : Ipv4Encodes dRep icmp4ReplyBytes := by
        refine ⟨?_, ?_, ?_, ?_, hmRep⟩
        · exact ipv4Valid_hdr20 icmp4ReplyHdr icmp4EchoRepMsg true
            (by unfold icmp4ReplyHdr; decide +kernel)
            (by unfold icmp4ReplyHdr; decide +kernel)
            (by unfold icmp4ReplyHdr; decide +kernel)
            (by unfold icmp4ReplyHdr icmp4EchoRepMsg; decide +kernel)
            (by unfold icmp4ReplyHdr; decide +kernel)
            (Or.inl (by unfold icmp4ReplyHdr; decide +kernel))
            (by unfold ChecksumVerifies icmp4ReplyHdr; decide +kernel)
        · unfold icmp4ReplyBytes icmp4ReplyHdr icmp4EchoRepMsg; decide +kernel
        · unfold icmp4ReplyBytes icmp4ReplyHdr icmp4EchoRepMsg; decide +kernel
        · have hno : dRep.header.options = [] := by
            have h1 : (ipv4Meaning icmp4ReplyBytes true).map (·.header.options.isEmpty) = some true := by
              unfold icmp4ReplyBytes icmp4ReplyHdr icmp4EchoRepMsg; decide +kernel
            rw [hmRep] at h1
            simp only [Option.map_some, Option.some.injEq, List.isEmpty_iff] at h1
            exact h1
          rw [hno]; intro _ hm; cases hm
      have hReqProps : dReq.header.src = addr4 peerIp4 ∧ dReq.header.dst = addr4 hostIp4 ∧
          dReq.header.options = [] ∧ dReq.payload = icmp4EchoReqMsg := by
        have h1 : (ipv4Meaning fullIcmp4Echo false testCh.timestampOption).map
            (fun d => (d.header.src == addr4 peerIp4, d.header.dst == addr4 hostIp4,
              d.header.options.isEmpty, d.payload == icmp4EchoReqMsg)) =
            some (true, true, true, true) := by
          unfold fullIcmp4Echo reassembledEcn4 reassembled4 icmp4Frag0 icmp4Frag0Hdr
            icmp4EchoReqMsg testCh peerIp4 hostIp4
          decide +kernel
        rw [hmReq] at h1
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq,
          List.isEmpty_iff] at h1
        exact h1
      have hRepProps : dRep.header.src = addr4 hostIp4 ∧ dRep.header.dst = addr4 peerIp4 ∧
          dRep.header.protocol.toNat = 1 ∧ dRep.header.ttl.toNat = 64 ∧
          dRep.header.tos.toNat = 0 ∧ dRep.header.ihl.toNat = 5 ∧
          dRep.header.totalLength.toNat = 36 ∧ dRep.header.mf = false ∧
          dRep.header.fragmentOffset.toNat = 0 ∧ dRep.header.options = [] ∧
          dRep.payload = icmp4EchoRepMsg := by
        have h1 : (ipv4Meaning icmp4ReplyBytes true).map
            (fun d => (d.header.src == addr4 hostIp4 && d.header.dst == addr4 peerIp4 &&
              d.header.protocol.toNat == 1 && d.header.ttl.toNat == 64 &&
              d.header.tos.toNat == 0 && d.header.ihl.toNat == 5 &&
              d.header.totalLength.toNat == 36 && d.header.mf == false &&
              d.header.fragmentOffset.toNat == 0 && d.header.options.isEmpty &&
              d.payload == icmp4EchoRepMsg)) = some true := by
          unfold icmp4ReplyBytes icmp4ReplyHdr icmp4EchoRepMsg hostIp4 peerIp4; decide +kernel
        rw [hmRep] at h1
        simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq,
          List.isEmpty_iff] at h1
        exact ⟨h1.1.1.1.1.1.1.1.1.1.1, h1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.2,
          h1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.2, h1.1.1.1.1.1.2, h1.1.1.1.1.2,
          h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
      have hReqIcmp : icmp4Meaning dReq.payload =
          some (.echo 0#8 1#16 1#16 [1, 2, 3, 4, 5, 6, 7, 8]) := by
        rw [hReqProps.2.2.2]
        unfold icmp4EchoReqMsg; decide +kernel
      have hRepIcmpEnc : Icmp4Encodes (.echoReply 0#8 1#16 1#16 [1, 2, 3, 4, 5, 6, 7, 8])
          dRep.payload := by
        rw [hRepProps.2.2.2.2.2.2.2.2.2.2]
        refine ⟨fun e => ?_, by unfold icmp4EchoRepMsg; decide +kernel,
          by unfold icmp4EchoRepMsg; decide +kernel,
          by unfold icmp4EchoRepMsg; decide +kernel, trivial, trivial⟩
        cases e <;> (unfold Icmp4HasError ChecksumVerifies icmp4EchoRepMsg; decide +kernel)
      have hlim2 : min testCfg.mtu4 (initPaths.sendLimit testCfg (key4Datagram dRep)) = 1500 := by
        have hk : key4Datagram dRep = ⟨false, hostIp4, peerIp4, 0⟩ := by
          unfold key4Datagram; rw [hRepProps.1, hRepProps.2.1, hRepProps.2.2.2.2.1]
          unfold hostIp4 peerIp4; decide +kernel
        rw [hk]
        unfold HostPaths.sendLimit HostPaths.estimate HostPaths.pmtuOf pmtuKey HostPaths.pathOf discovers firstHopMtu
          initPaths testCfg
        simp
      have hnoErr4 : ∀ e, ¬ Icmp4HasError dReq.payload e := by
        rw [hReqProps.2.2.2]
        intro e; cases e <;> (unfold Icmp4HasError ChecksumVerifies icmp4EchoReqMsg; decide +kernel)
      have hAns : Answer4 testCfg testCh 10 initPaths initState.pmtu4 (emtu4Of testCfg initState.reassembly_data4 - 20) fullIcmp4Echo .unicast
          (.reply dRep) [icmp4ReplyFrame] initPaths := by
        refine ⟨fun _ => ?_, fun h => absurd hiacc h⟩
        refine ⟨dReq, hmReq, ⟨fun _ => ?_, fun ⟨e, he⟩ => absurd he (hnoErr4 e)⟩⟩
        refine ⟨.echo 0#8 1#16 1#16 [1, 2, 3, 4, 5, 6, 7, 8], some hostIp4,
          hReqIcmp, by rw [hdst]; exact specDest_hostIp4,
          none, none, 0, 0, ?_, Or.inl ?_, rfl⟩
        · refine ⟨?_, ?_, hReqIcmp, Or.inl ⟨dRep, rfl, ?_, ?_, ?_⟩⟩
          · intro _; unfold hostAddresses testCfg hostIp4; decide +kernel
          · intro _; exact hReqProps.2.1.symm
          · unfold Ipv4HostMaySend
            rw [hRepProps.1, hRepProps.2.1]
            have httl : dRep.header.ttl.toNat ≠ 0 := by omega
            refine ⟨httl, Or.inl ?_, ?_, (fun _ => ?_), (fun h => nomatch h)⟩
            · unfold hostAddresses testCfg v4IsThisNetwork v4IsLimitedBroadcast v4IsMulticast
                hostIp4 dirBcast4
              decide +kernel
            · unfold v4IsThisNetwork peerIp4; decide +kernel
            · unfold v4IsLoopback hostIp4 peerIp4; decide +kernel
          · rw [hRepProps.2.1]; unfold hostAddresses testCfg dirBcast4 peerIp4; decide +kernel
          · refine ⟨⟨icmp4ReplyBytes, hrepEnc⟩,
              ⟨hRepProps.2.2.2.2.2.2.2.2.1, hRepProps.2.2.2.2.2.2.2.1⟩,
              by omega, ?_, ?_, ?_, ?_, ?_,
              0#8, 1#16, 1#16, [1, 2, 3, 4, 5, 6, 7, 8], [1, 2, 3, 4, 5, 6, 7, 8],
              hReqIcmp, hRepProps.1, hRepProps.2.2.1, hRepIcmpEnc, ?_, ?_⟩
            · rw [hReqProps.1]; unfold v4IsThisNetwork peerIp4; decide +kernel
            · rw [hRepProps.2.1]; unfold v4IsThisNetwork peerIp4; decide +kernel
            · rw [hRepProps.2.1]; unfold v4IsLoopback peerIp4; decide +kernel
            · rw [hRepProps.2.1]; unfold v4IsLimitedBroadcast peerIp4; decide +kernel
            · rw [hRepProps.2.1]; unfold v4IsMulticast peerIp4; decide +kernel
            · dsimp only
              rw [ite_eq_left (by rfl : testCfg.discover4 = true), hlim2, hRepProps.2.2.2.2.2.1]
              simp [testCh]
            · unfold ReturnRouteRule
              rw [hReqProps.2.2.1, hRepProps.2.1, hReqProps.1]
              rfl
        · refine Or.inl ⟨icmp4ReplyFrame, rfl, ⟨hrepEnc, by rw [hRepProps.2.2.2.2.1]; rfl⟩, ?_⟩
          rw [ite_eq_left (by rfl : testCfg.discover4 = true), hlim2]
          unfold icmp4ReplyFrame icmp4ReplyBytes icmp4ReplyHdr icmp4EchoRepMsg; decide +kernel
      refine ⟨rIcmp4ab, 16, zero4of testCfg icmp4Frag0 .unicast, icmp4EchoReqMsg, 0,
        by simp [qIcmp4abHeld, qIcmp4ab],
        ⟨source4 icmp4Frag0, destination4 icmp4Frag0, v4Protocol icmp4Frag0,
          v4Identification icmp4Frag0, rfl⟩,
        hfin, hlim, hreasm, hecn, rfl, rfl, hproto, hacc, hrecvIcmp,
        initPaths, [], hAns, ⟨[], rfl, .nil⟩, ?_⟩
      have hk : icmpType (payload4 fullIcmp4Echo) ≠ 3 := by decide +kernel
      simp [qIcmp4abHeld, qIcmp4ab, initState, Pmtu4Cache.observeIcmp, hk]

/-- 16-byte ICMPv6 Echo Request (type 128, code 0, id 1, seq 1, 8-byte data). -/
def icmp6EchoReqMsg : List UInt8 :=
  withIcmp6Checksum peerIp6 hostIp6 [128, 0, 0, 0, 0, 1, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8]

/-- 16-byte ICMPv6 Echo Reply matching `icmp6EchoReqMsg`. -/
def icmp6EchoRepMsg : List UInt8 :=
  withIcmp6Checksum hostIp6 peerIp6 [129, 0, 0, 0, 0, 1, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8]

def icmp6Frag0 : List UInt8 :=
  [0x60, 0, 0, 0, 0, 16, 44, 64] ++ peerIp6 ++ hostIp6 ++
    [58, 0, 0, 1, 0, 0, 0, 9] ++ icmp6EchoReqMsg.take 8

def icmp6Frag1 : List UInt8 :=
  [0x60, 0, 0, 0, 0, 16, 44, 64] ++ peerIp6 ++ hostIp6 ++
    [58, 0, 0, 8, 0, 0, 0, 9] ++ icmp6EchoReqMsg.drop 8

def kIcmp6Echo : Key := Key.v6 peerIp6 hostIp6 9

def rIcmp6a : Reassembly :=
  { first := 0
    deadline := 60000
    fragments := [piece6 icmp6Frag0 (limit6 icmp6Frag0) 40]
    last := none
    zero := zeroIf6 testCfg icmp6Frag0 (limit6 icmp6Frag0) 40 6 false
      (piece6 icmp6Frag0 (limit6 icmp6Frag0) 40)
    abandoned := false }

def qIcmp6a : State := { initState with reasm := [(kIcmp6Echo, rIcmp6a)] }

def rIcmp6ab : Reassembly :=
  { first := 0
    deadline := 60000
    fragments := [piece6 icmp6Frag0 (limit6 icmp6Frag0) 40,
                  piece6 icmp6Frag1 (limit6 icmp6Frag1) 40]
    last := some 16
    zero := zeroIf6 testCfg icmp6Frag0 (limit6 icmp6Frag0) 40 6 false
      (piece6 icmp6Frag0 (limit6 icmp6Frag0) 40)
    abandoned := false }

def qIcmp6ab : State := { initState with reasm := [(kIcmp6Echo, rIcmp6ab)] }

def qIcmp6abHeld : State := { qIcmp6ab with held := some kIcmp6Echo }

theorem zeroIf6_icmp6Frag0 : zeroIf6 testCfg icmp6Frag0 (limit6 icmp6Frag0) 40 6 false
      (piece6 icmp6Frag0 (limit6 icmp6Frag0) 40) =
    some (zero6of testCfg icmp6Frag0 (limit6 icmp6Frag0) 40 6 false) := by
  have hs0 : (piece6 icmp6Frag0 (limit6 icmp6Frag0) 40).start = 0 := by
    unfold piece6 icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel
  simp [zeroIf6, hs0]

theorem finished_rIcmp6ab :
    Finished rIcmp6ab 16 (zero6of testCfg icmp6Frag0 (limit6 icmp6Frag0) 40 6 false) := by
  refine ⟨rfl, ?_, zeroIf6_icmp6Frag0⟩
  exact complete_two_8 (piece6 icmp6Frag0 (limit6 icmp6Frag0) 40)
    (piece6 icmp6Frag1 (limit6 icmp6Frag1) 40)
    (by unfold piece6 icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
    (by unfold piece6 Fragment.finish icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
    (by unfold piece6 icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
    (by unfold piece6 Fragment.finish icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)

def fullIcmp6Echo : List UInt8 :=
  rebuildEcn6 (zero6of testCfg icmp6Frag0 (limit6 icmp6Frag0) 40 6 false) icmp6EchoReqMsg 0

def icmp6ReplyBytes : List UInt8 :=
  [0x60, 0, 0, 0, 0, 16, 58, 64] ++ hostIp6 ++ peerIp6 ++ icmp6EchoRepMsg

def icmp6ReplyFrame : StackBoundary.Frame := ⟨peerIp6, icmp6ReplyBytes, 0⟩

/-- Positive witness 2: a concrete 2-fragment IPv6 ICMPv6 Echo Request
reassembles and completes via `Step.completeReasmIcmp6`, queueing an Echo Reply. -/
theorem r3_c4_positive_frag_icmp6_echo_reply :
    Step testCfg testCh initState (.frag6 0 icmp6Frag0 false 40 6) qIcmp6a ∧
    Step testCfg testCh qIcmp6a (.frag6 5 icmp6Frag1 false 40 6) qIcmp6abHeld ∧
    Step testCfg testCh qIcmp6abHeld
      (.completeReasmIcmp6 10 kIcmp6Echo fullIcmp6Echo false .none
        (.reply icmp6ReplyBytes) [icmp6ReplyFrame])
      { initState with owed := [icmp6ReplyFrame] } := by
  have hzeroI6 : zeroIf6 testCfg icmp6Frag0 (limit6 icmp6Frag0) 40 6 false
      (piece6 icmp6Frag0 (limit6 icmp6Frag0) 40) =
      some (zero6of testCfg icmp6Frag0 (limit6 icmp6Frag0) 40 6 false) := by
    have hs0 : (piece6 icmp6Frag0 (limit6 icmp6Frag0) 40).start = 0 := by
      unfold piece6 icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel
    simp [zeroIf6, hs0]
  have hk0 : Key.v6 (source6 icmp6Frag0) (destination6 icmp6Frag0) (fragId icmp6Frag0 40) =
      kIcmp6Echo := by
    unfold kIcmp6Echo icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel
  have hk1 : Key.v6 (source6 icmp6Frag1) (destination6 icmp6Frag1) (fragId icmp6Frag1 40) =
      kIcmp6Echo := by
    unfold kIcmp6Echo icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel
  have hstep1 : Step testCfg testCh initState (.frag6 0 icmp6Frag0 false 40 6) qIcmp6a := by
    have hwf : WellFormed6 icmp6Frag0 := by
      unfold WellFormed6 icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel
    have had : Addressed6 testCfg icmp6Frag0 := by
      unfold Addressed6 testCfg icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6
        allNodes1 allNodes2 solicitedHost6
      decide +kernel
    have hwalk : walkFrom testCfg icmp6Frag0 (limit6 icmp6Frag0) (byteAt icmp6Frag0 6) 40 6 true =
        .fragment 40 6 := by
      unfold testCfg icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel
    have hq : Queueable testCfg icmp6Frag0 (limit6 icmp6Frag0) 40 := by
      unfold Queueable Aligned testCfg icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6
      decide +kernel
    have hm : (piece6 icmp6Frag0 (limit6 icmp6Frag0) 40).more = true := by
      unfold piece6 icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel
    refine ⟨rfl, hwf, had, hwalk, hq, rIcmp6a, Or.inl ⟨(fun _ hr => nomatch hr), ⟨by decide, fun _ _ he => nomatch he⟩, ?_⟩,
      Or.inl ⟨not_finished_of_last_none rIcmp6a rfl, ?_⟩⟩
    · simp [rIcmp6a, hm, timeout, testCfg]
    · simp [qIcmp6a, initState, hk0, State.keep]
  have hstep2 : Step testCfg testCh qIcmp6a (.frag6 5 icmp6Frag1 false 40 6) qIcmp6abHeld := by
    have hwf : WellFormed6 icmp6Frag1 := by
      unfold WellFormed6 icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel
    have had : Addressed6 testCfg icmp6Frag1 := by
      unfold Addressed6 testCfg icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6
        allNodes1 allNodes2 solicitedHost6
      decide +kernel
    have hwalk : walkFrom testCfg icmp6Frag1 (limit6 icmp6Frag1) (byteAt icmp6Frag1 6) 40 6 true =
        .fragment 40 6 := by
      unfold testCfg icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel
    have hq : Queueable testCfg icmp6Frag1 (limit6 icmp6Frag1) 40 := by
      unfold Queueable Aligned testCfg icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6
      decide +kernel
    have hm : (piece6 icmp6Frag1 (limit6 icmp6Frag1) 40).more = false := by
      unfold piece6 icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel
    have hf : (piece6 icmp6Frag1 (limit6 icmp6Frag1) 40).finish = 16 := by
      unfold piece6 Fragment.finish icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6
      decide +kernel
    have hnobad : ¬ (rIcmp6a.abandoned = true ∨ ∃ h ∈ rIcmp6a.fragments,
        Overlap (piece6 icmp6Frag1 (limit6 icmp6Frag1) 40) h ∧
        (testCh.dropDuplicates6 = true ∨ ¬ SameFragment (piece6 icmp6Frag1 (limit6 icmp6Frag1) 40) h)) := by
      rintro (hc | ⟨h, hh, hov, _⟩)
      · cases hc
      · simp only [rIcmp6a, List.mem_singleton] at hh; subst hh
        revert hov
        unfold Overlap piece6 Fragment.finish icmp6Frag0 icmp6Frag1 icmp6EchoReqMsg
          withIcmp6Checksum peerIp6 hostIp6
        decide +kernel
    refine ⟨rfl, hwf, had, hwalk, hq, rIcmp6ab,
      Or.inr ⟨rIcmp6a, ?_, ?_, Or.inr ⟨hnobad, ?_⟩⟩,
      Or.inr ⟨⟨16, zero6of testCfg icmp6Frag0 (limit6 icmp6Frag0) 40 6 false, finished_rIcmp6ab⟩, ?_⟩⟩
    · simp [qIcmp6a, hk1]
    · decide +kernel
    · simp only [rIcmp6ab, rIcmp6a, hm, hf, hzeroI6, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append]
    · simp [qIcmp6abHeld, qIcmp6ab, qIcmp6a, hk1, State.keep]
  refine ⟨hstep1, hstep2, ?_⟩
  have hntoolong : ¬ rIcmp6ab.TooLong := by
    unfold Reassembly.TooLong Reassembly.reach rIcmp6ab piece6 Fragment.finish
      icmp6Frag0 icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6
    decide +kernel
  have hfin : Finished rIcmp6ab 16 (zero6of testCfg icmp6Frag0 (limit6 icmp6Frag0) 40 6 false) := by
    refine ⟨rfl, ?_, hzeroI6⟩
    exact complete_two_8 (piece6 icmp6Frag0 (limit6 icmp6Frag0) 40)
      (piece6 icmp6Frag1 (limit6 icmp6Frag1) 40)
      (by unfold piece6 icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
      (by unfold piece6 Fragment.finish icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
      (by unfold piece6 icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
      (by unfold piece6 Fragment.finish icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
  have hreasm : Reassembles rIcmp6ab.fragments 16 icmp6EchoReqMsg :=
    reassembles_two_8 (piece6 icmp6Frag0 (limit6 icmp6Frag0) 40)
      (piece6 icmp6Frag1 (limit6 icmp6Frag1) 40) icmp6EchoReqMsg
      (by unfold icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
      (by unfold piece6 icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
      (by unfold piece6 icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
      (by unfold piece6 icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
      (by unfold piece6 icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
  have hecn : ReassemblyEcn rIcmp6ab.fragments 0 := by
    unfold ReassemblyEcn EcnReassembly rIcmp6ab piece6 icmp6Frag0 icmp6Frag1 icmp6EchoReqMsg
      withIcmp6Checksum peerIp6 hostIp6
    decide +kernel
  have hacc6 : Accepted6 testCfg fullIcmp6Echo 58 40 := by
    unfold Accepted6 WellFormed6 Addressed6 testCfg fullIcmp6Echo rebuildEcn6 rebuild zero6of
      icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6 allNodes1 allNodes2 solicitedHost6
    decide +kernel
  have hnoerr : ∀ e, ¬ Icmp6HasError (addr6 (source6 fullIcmp6Echo))
      (addr6 (destination6 fullIcmp6Echo))
      (slice fullIcmp6Echo 40 (limit6 fullIcmp6Echo - 40)) e := by
    intro e
    cases e <;> (
      unfold Icmp6HasError Icmp6ChecksumVerifies ChecksumVerifies fullIcmp6Echo rebuildEcn6 rebuild
        zero6of icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6
      decide +kernel)
  have hAns6 : Answer6 testCfg testCh 10 initPaths [] [] (room6 testCfg initState) fullIcmp6Echo 40
      (.reply icmp6ReplyBytes) [icmp6ReplyFrame] [] initPaths true
        (heldSource := fun src => initState.six.held.any (fun a => src == a.1)) := by
    refine ⟨fun _ => ?_, fun ⟨e, he⟩ => absurd he (hnoerr e)⟩
    have hm6 : icmp6Meaning (slice fullIcmp6Echo 40 (limit6 fullIcmp6Echo - 40)) =
        some (.echoRequest 0#8 1#16 1#16 [1, 2, 3, 4, 5, 6, 7, 8]) := by
      unfold fullIcmp6Echo rebuildEcn6 rebuild zero6of icmp6Frag0 icmp6EchoReqMsg
        withIcmp6Checksum peerIp6 hostIp6
      decide +kernel
    refine ⟨.echoRequest 0#8 1#16 1#16 [1, 2, 3, 4, 5, 6, 7, 8], false, hm6,
      (fun h => nomatch h), ?_, Or.inl ⟨none, Or.inl ⟨rfl, icmp6ReplyFrame, rfl, rfl, ?_, ?_⟩,
      rfl, (fun h => nomatch h)⟩, rfl⟩
    · unfold Icmp6AllowedAction Icmp6MessageAction
      have hnd : icmp6NdNoFragmentType
          (icmpType (slice fullIcmp6Echo 40 (limit6 fullIcmp6Echo - 40))) = false := by
        unfold fullIcmp6Echo rebuildEcn6 rebuild zero6of icmp6Frag0 icmp6EchoReqMsg
          withIcmp6Checksum peerIp6 hostIp6
        decide +kernel
      simp only [hnd, Bool.false_eq_true, and_false, ↓reduceIte]
      refine ⟨hm6, Or.inl ⟨icmp6ReplyBytes, rfl, ?_⟩⟩
      have hsrc : addr6 (source6 fullIcmp6Echo) = addr6 peerIp6 := by
        unfold fullIcmp6Echo rebuildEcn6 rebuild zero6of icmp6Frag0 icmp6EchoReqMsg
          withIcmp6Checksum peerIp6 hostIp6
        decide +kernel
      have hdst : addr6 (destination6 fullIcmp6Echo) = addr6 hostIp6 := by
        unfold fullIcmp6Echo rebuildEcn6 rebuild zero6of icmp6Frag0 icmp6EchoReqMsg
          withIcmp6Checksum peerIp6 hostIp6
        decide +kernel
      unfold Icmp6EchoReplyFor
      rw [hsrc, hdst]
      refine ⟨by unfold peerIp6; decide +kernel, by unfold peerIp6; decide +kernel,
        (fun _ => by unfold peerIp6; decide +kernel),
        0#8, 1#16, 1#16, [1, 2, 3, 4, 5, 6, 7, 8], hm6, ?_,
        by unfold icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel,
        (fun h => by exfalso; revert h; unfold nodeAddresses testCfg hostIp6; decide +kernel),
        (fun _ => by
          unfold icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel)⟩
      cases hmOut : ipv6Meaning (protocolConfig6 testCfg).withIpsec icmp6ReplyBytes with
      | none =>
        exfalso; revert hmOut
        unfold testCfg icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6
        decide +kernel
      | some pkOut =>
        have hpkOut : pkOut.exts = [] ∧ pkOut.tail = .upper nhIcmpv6 40 ∧
            pkOut.header.src = addr6 hostIp6 ∧ pkOut.header.dst = addr6 peerIp6 ∧
            pkOut.body = icmp6EchoRepMsg := by
          have h1 : (ipv6Meaning (protocolConfig6 testCfg).withIpsec icmp6ReplyBytes).map
              (fun p => p.exts.isEmpty && (p.tail == .upper nhIcmpv6 40) &&
                (p.header.src == addr6 hostIp6) && (p.header.dst == addr6 peerIp6) &&
                (p.body == icmp6EchoRepMsg)) = some true := by
            unfold testCfg icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6
            decide +kernel
          rw [hmOut] at h1
          simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, List.isEmpty_iff,
            beq_iff_eq] at h1
          exact ⟨h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
        refine ⟨pkOut, 40, ?_, ?_, hpkOut.2.1, ?_⟩
        · have hwalkOut : ipv6Walk (protocolConfig6 testCfg).withIpsec icmp6ReplyBytes =
              { exts := [], soft := [], result := .ok (.upper nhIcmpv6 40) } := by
            have hpl : v6PayloadLength icmp6ReplyBytes = 16 := by
              unfold icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel
            have hnh : v6NextHeader icmp6ReplyBytes = 58 := by
              unfold icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel
            unfold ipv6Walk
            simp only [hpl, hnh, Nat.reduceEqDiff, false_and, ↓reduceIte]
            unfold walkChain
            simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth, nhIcmpv6]
          exact ipv6Encodes_plain (protocolConfig6 testCfg) pkOut icmp6ReplyBytes nhIcmpv6
            (ipv6Valid_plain (protocolConfig6 testCfg).withIpsec icmp6ReplyBytes nhIcmpv6
              (by unfold icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel)
              (by unfold icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel)
              (by unfold icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel)
              hwalkOut)
            (by unfold icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel)
            hmOut hpkOut.1 hpkOut.2.1
            (by unfold icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel)
            (by decide)
        · unfold Ipv6NodeMaySend
          rw [hpkOut.2.2.1, hpkOut.2.2.2.1]
          unfold nodeAddresses testCfg hostIp6 peerIp6; decide +kernel
        · rw [hpkOut.2.2.2.2]
          have hv6src : BitVec.ofNat 128 (v6Src icmp6ReplyBytes) = addr6 hostIp6 := by
            unfold icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel
          rw [hv6src]
          refine ⟨fun e => ?_,
            by unfold icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel,
            by unfold icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel,
            (fun h => by exfalso; revert h; unfold icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel),
            (fun h => by exfalso; revert h; unfold icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel),
            (fun h => by exfalso; revert h; unfold icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel),
            (fun h => by exfalso; revert h; unfold icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel),
            (fun h => by exfalso; revert h; unfold icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6; decide +kernel)⟩
          cases e <;> (
            unfold Icmp6HasError Icmp6ChecksumVerifies ChecksumVerifies icmp6EchoRepMsg
              withIcmp6Checksum hostIp6 peerIp6
            decide +kernel)
    · have hlim6 : min testCfg.mtu6 (initPaths.sendLimit testCfg (key6 icmp6ReplyBytes)) = 1280 := by
        unfold HostPaths.sendLimit HostPaths.estimate HostPaths.pmtuOf pmtuKey HostPaths.pathOf discovers firstHopMtu
          initPaths testCfg key6
        simp
      rw [hlim6]
      unfold icmp6ReplyFrame icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6
      decide +kernel
    · unfold icmp6ReplyFrame icmp6ReplyBytes icmp6EchoRepMsg withIcmp6Checksum hostIp6 peerIp6
      decide +kernel
  refine ⟨rIcmp6ab, 16, zero6of testCfg icmp6Frag0 (limit6 icmp6Frag0) 40 6 false,
    icmp6EchoReqMsg, 0, by simp [qIcmp6abHeld, qIcmp6ab], ⟨peerIp6, hostIp6, 9, rfl⟩,
    rfl, hntoolong, hfin, hreasm, hecn, rfl, rfl, rfl,
    40, initPaths, [], hacc6, hAns6, by simp [qIcmp6abHeld, qIcmp6ab, initState]⟩

/-- 2-fragment IPv4 datagram with Fragment 0 `Not-ECT` (`0`) and Fragment 1 `CE` (`3`). -/
def ecnFrag0Hdr : List UInt8 :=
  withChecksum [0x45, 0x00, 0, 28, 0, 77, 0x20, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10

def ecnFrag0 : List UInt8 := ecnFrag0Hdr ++ udp16Payload.take 8

def ecnFrag1Hdr : List UInt8 :=
  withChecksum [0x45, 0x03, 0, 28, 0, 77, 0x00, 1, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10

def ecnFrag1 : List UInt8 := ecnFrag1Hdr ++ udp16Payload.drop 8

def rEcn0 : Reassembly :=
  { first := 0
    deadline := 60000
    fragments := [piece4 ecnFrag0]
    last := none
    zero := zeroIf4 testCfg ecnFrag0 .unicast (piece4 ecnFrag0)
    abandoned := false }

def qEcn0 : State := { initState with reasm := [(Host.key4 ecnFrag0, rEcn0)] }

def rEcn01 : Reassembly :=
  { first := 0
    deadline := 60000
    fragments := [piece4 ecnFrag0, piece4 ecnFrag1]
    last := some 16
    zero := zeroIf4 testCfg ecnFrag0 .unicast (piece4 ecnFrag0)
    abandoned := false }

def qEcn01 : State := { initState with reasm := [(Host.key4 ecnFrag0, rEcn01)] }

def qEcn01Held : State := { qEcn01 with held := some (Host.key4 ecnFrag0) }

theorem zeroIf4_ecnFrag0 : zeroIf4 testCfg ecnFrag0 .unicast (piece4 ecnFrag0) =
    some (zero4of testCfg ecnFrag0 .unicast) := by
  have hs0 : (piece4 ecnFrag0).start = 0 := by
    unfold piece4 ecnFrag0 ecnFrag0Hdr udp16Payload; decide +kernel
  simp [zeroIf4, hs0]

theorem finished_rEcn01 : Finished rEcn01 16 (zero4of testCfg ecnFrag0 .unicast) := by
  refine ⟨rfl, ?_, zeroIf4_ecnFrag0⟩
  exact complete_two_8 (piece4 ecnFrag0) (piece4 ecnFrag1)
    (by unfold piece4 ecnFrag0 ecnFrag0Hdr udp16Payload; decide +kernel)
    (by unfold piece4 Fragment.finish ecnFrag0 ecnFrag0Hdr udp16Payload; decide +kernel)
    (by unfold piece4 ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel)
    (by unfold piece4 Fragment.finish ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel)

/-- Helper: `Not-ECT` (`0`) + `CE` (`3`) has no valid `ReassemblyEcn` codepoint (RFC 3168 §5.3). -/
private theorem no_ecn_notect_ce : ¬ ∃ code, ReassemblyEcn rEcn01.fragments code := by
  rintro ⟨code, hecn⟩
  unfold ReassemblyEcn EcnReassembly at hecn
  have hmap : rEcn01.fragments.map Fragment.ecn = [0, 3] := by
    unfold rEcn01 piece4 ecnFrag0 ecnFrag0Hdr ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel
  rw [hmap] at hecn
  exact (hecn.2.1 (by simp)).1 (by simp)

/-- Positive witness 3: a `Not-ECT` (`0`) + `CE` (`3`) 2-fragment IPv4
datagram is silently dropped via `Step.dropReasm4` (clearing `q.reasm` with
`owed = []` — NO spurious ICMPv4 Time Exceeded!). -/
theorem r3_c4_positive_ecn_notect_ce_silent_drop :
    Step testCfg testCh initState (.frag4 0 ecnFrag0 .unicast) qEcn0 ∧
    Step testCfg testCh qEcn0 (.frag4 5 ecnFrag1 .unicast) qEcn01Held ∧
    Step testCfg testCh qEcn01Held (.dropReasm4 (Host.key4 ecnFrag0)) initState := by
  have hzeroEcn : zeroIf4 testCfg ecnFrag0 .unicast (piece4 ecnFrag0) =
      some (zero4of testCfg ecnFrag0 .unicast) := by
    have hs0 : (piece4 ecnFrag0).start = 0 := by
      unfold piece4 ecnFrag0 ecnFrag0Hdr udp16Payload; decide +kernel
    simp [zeroIf4, hs0]
  have hstep1 : Step testCfg testCh initState (.frag4 0 ecnFrag0 .unicast) qEcn0 := by
    have hwf : WellFormed4 ecnFrag0 := by
      unfold WellFormed4 ChecksumVerifies ecnFrag0 ecnFrag0Hdr udp16Payload; decide +kernel
    have hcl : Clean4 ecnFrag0 testCh.timestampOption := by
      unfold Clean4 optionsFault4 routeOpen4 testCh ecnFrag0 ecnFrag0Hdr udp16Payload; decide +kernel
    have had : Addressed4 testCfg ecnFrag0 .unicast := by
      unfold Addressed4 testCfg ecnFrag0 ecnFrag0Hdr udp16Payload hostIp4 dirBcast4; decide +kernel
    have hnw : ¬ Whole4 ecnFrag0 := by
      unfold Whole4 ecnFrag0 ecnFrag0Hdr udp16Payload; decide +kernel
    have hal : Aligned (piece4 ecnFrag0) ∧ (piece4 ecnFrag0).bytes ≠ [] := by
      unfold Aligned piece4 ecnFrag0 ecnFrag0Hdr udp16Payload; decide +kernel
    have hm : (piece4 ecnFrag0).more = true := by
      unfold piece4 ecnFrag0 ecnFrag0Hdr udp16Payload; decide +kernel
    refine ⟨rfl, hwf, ⟨hcl, trivial⟩, had, hnw, hal, rEcn0, Or.inl ⟨(fun _ hr => nomatch hr), ⟨by decide, fun _ _ he => nomatch he⟩, ?_⟩, Or.inl ⟨not_finished_of_last_none rEcn0 rfl, rfl⟩⟩
    simp [rEcn0, hm, timeout, testCfg]; split <;> rfl
  have hstep2 : Step testCfg testCh qEcn0 (.frag4 5 ecnFrag1 .unicast) qEcn01Held := by
    have hwf : WellFormed4 ecnFrag1 := by
      unfold WellFormed4 ChecksumVerifies ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel
    have hcl : Clean4 ecnFrag1 testCh.timestampOption := by
      unfold Clean4 optionsFault4 routeOpen4 testCh ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel
    have had : Addressed4 testCfg ecnFrag1 .unicast := by
      unfold Addressed4 testCfg ecnFrag1 ecnFrag1Hdr udp16Payload hostIp4 dirBcast4; decide +kernel
    have hnw : ¬ Whole4 ecnFrag1 := by
      unfold Whole4 ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel
    have hal : Aligned (piece4 ecnFrag1) ∧ (piece4 ecnFrag1).bytes ≠ [] := by
      unfold Aligned piece4 ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel
    have hkeq : Host.key4 ecnFrag1 = Host.key4 ecnFrag0 := by
      unfold Host.key4 ecnFrag0 ecnFrag0Hdr ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel
    have hm : (piece4 ecnFrag1).more = false := by
      unfold piece4 ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel
    have hf : (piece4 ecnFrag1).finish = 16 := by
      unfold piece4 Fragment.finish ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel
    refine ⟨rfl, hwf, ⟨hcl, trivial⟩, had, hnw, hal, rEcn01, Or.inr ⟨rEcn0, ?_, ?_, by simp [testCh], ?_⟩,
      Or.inr ⟨⟨16, zero4of testCfg ecnFrag0 .unicast, finished_rEcn01⟩, ?_⟩⟩
    · simp [qEcn0, hkeq]
    · decide +kernel
    · simp [rEcn01, rEcn0, hm, hf, hzeroEcn]
    · simp [qEcn01Held, qEcn01, qEcn0, hkeq, State.keep]
  have hfin : Finished rEcn01 16 (zero4of testCfg ecnFrag0 .unicast) := by
    refine ⟨rfl, ?_, hzeroEcn⟩
    exact complete_two_8 (piece4 ecnFrag0) (piece4 ecnFrag1)
      (by unfold piece4 ecnFrag0 ecnFrag0Hdr udp16Payload; decide +kernel)
      (by unfold piece4 Fragment.finish ecnFrag0 ecnFrag0Hdr udp16Payload; decide +kernel)
      (by unfold piece4 ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel)
      (by unfold piece4 Fragment.finish ecnFrag1 ecnFrag1Hdr udp16Payload; decide +kernel)
  refine ⟨hstep1, hstep2, rEcn01, by simp [qEcn01Held, qEcn01],
    ⟨source4 ecnFrag0, destination4 ecnFrag0, v4Protocol ecnFrag0, v4Identification ecnFrag0, rfl⟩,
    Or.inr (Or.inl no_ecn_notect_ce), by simp [qEcn01Held, qEcn01, initState]⟩

/-- Negative witness 1: the fragmented IPv4 Echo Request CANNOT be silently
swallowed via `Step.completeReasm4` with `out = .none`. -/
theorem r3_c4_negative_frag_icmp4_swallow_rejected :
    ¬ ∃ q', Step testCfg testCh qIcmp4ab
      (.completeReasm4 (Host.key4 icmp4Frag0) fullIcmp4Echo .unicast .none) q' := by
  rintro ⟨q', _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnotIcmp, _, _⟩
  have hproto : v4Protocol fullIcmp4Echo = 1 := by
    unfold fullIcmp4Echo reassembledEcn4 reassembled4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg
    decide +kernel
  have hacc : Accepted4 testCfg fullIcmp4Echo .unicast testCh.timestampOption := by
    unfold Accepted4 WellFormed4 Whole4 Addressed4 Clean4 optionsFault4 routeOpen4
      ChecksumVerifies testCfg testCh fullIcmp4Echo reassembledEcn4 reassembled4
      icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg hostIp4 dirBcast4
    decide +kernel
  exact hnotIcmp ⟨hproto, hacc⟩

/-- 24-byte ICMPv6 Neighbor Solicitation (type 135, code 0, RFC 6980 §5). -/
def ndNsMsg6 : List UInt8 :=
  withIcmp6Checksum peerIp6 hostIp6 ([135, 0, 0, 0, 0, 0, 0, 0] ++ hostIp6)

def ndFrag0 : List UInt8 :=
  [0x60, 0, 0, 0, 0, 24, 44, 255] ++ peerIp6 ++ hostIp6 ++
    [58, 0, 0, 1, 0, 0, 0, 11] ++ ndNsMsg6.take 16

def ndFrag1 : List UInt8 :=
  [0x60, 0, 0, 0, 0, 16, 44, 255] ++ peerIp6 ++ hostIp6 ++
    [58, 0, 0, 16, 0, 0, 0, 11] ++ ndNsMsg6.drop 16

def kNd6 : Key := Key.v6 peerIp6 hostIp6 11

def rNd6 : Reassembly :=
  { first := 0
    deadline := 60000
    fragments := [piece6 ndFrag0 (limit6 ndFrag0) 40, piece6 ndFrag1 (limit6 ndFrag1) 40]
    last := some 24
    zero := zeroIf6 testCfg ndFrag0 (limit6 ndFrag0) 40 6 false (piece6 ndFrag0 (limit6 ndFrag0) 40)
    abandoned := false }

def qNd6 : State := { initState with reasm := [(kNd6, rNd6)] }

def fullNd6 : List UInt8 :=
  rebuildEcn6 (zero6of testCfg ndFrag0 (limit6 ndFrag0) 40 6 false) ndNsMsg6 0

/-- Negative witness 2: a reassembled IPv6 Neighbor Solicitation (type 135,
RFC 6980 §5) passed to `Step.completeReasmIcmp6` — even when `ch.recognizes6 135 = true` —
CANNOT be passed to an upper layer, type handler, or replied to; only `act = .discard`
is allowed. -/
theorem r3_c4_negative_reasm_nd6_rfc6980_rejected :
    (∀ out act owe q',
      Step testCfg testChRec135 qNd6
        (.completeReasmIcmp6 10 kNd6 fullNd6 false out act owe) q' →
      act = .discard) ∧
    (¬ ∃ out p x owe q',
      Step testCfg testChRec135 qNd6
        (.completeReasmIcmp6 10 kNd6 fullNd6 false out (.toUpperLayer p x) owe) q') ∧
    (¬ ∃ out x owe q',
      Step testCfg testChRec135 qNd6
        (.completeReasmIcmp6 10 kNd6 fullNd6 false out (.toTypeHandler x) owe) q') := by
  have hforce : ∀ out act owe q',
      Step testCfg testChRec135 qNd6
        (.completeReasmIcmp6 10 kNd6 fullNd6 false out act owe) q' →
      act = .discard := by
    intro out act owe q' hstep
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pos, _, _, hacc, hans, _⟩ := hstep
    have hpos : pos = 40 := by
      have hw := hacc.2.2
      have h40 : walkFrom testCfg fullNd6 (limit6 fullNd6) (byteAt fullNd6 6) 40 6 true =
          .upper 58 40 := by
        unfold testCfg fullNd6 rebuildEcn6 rebuild zero6of ndFrag0 ndNsMsg6
          withIcmp6Checksum peerIp6 hostIp6
        decide +kernel
      rw [h40] at hw
      cases hw; rfl
    subst hpos
    have hnoerr : ∀ e, ¬ Icmp6HasError (addr6 (source6 fullNd6)) (addr6 (destination6 fullNd6))
        (slice fullNd6 40 (limit6 fullNd6 - 40)) e := by
      intro e
      cases e <;> (
        unfold Icmp6HasError Icmp6ChecksumVerifies ChecksumVerifies fullNd6 rebuildEcn6 rebuild
          zero6of ndFrag0 ndNsMsg6 withIcmp6Checksum peerIp6 hostIp6
        decide +kernel)
    obtain ⟨x, refused, hx, _, hact, _⟩ := hans.1 hnoerr
    have hxEq : x = .otherInformational 135#8 0#8 (ndNsMsg6.drop 4) := by
      have h1 : icmp6Meaning (slice fullNd6 40 (limit6 fullNd6 - 40)) =
          some (.otherInformational 135#8 0#8 (ndNsMsg6.drop 4)) := by
        unfold fullNd6 rebuildEcn6 rebuild zero6of ndFrag0 ndNsMsg6
          withIcmp6Checksum peerIp6 hostIp6
        decide +kernel
      rw [h1] at hx; cases hx; rfl
    subst hxEq
    unfold Icmp6AllowedAction Icmp6MessageAction at hact
    have hnd : icmp6NdNoFragmentType (icmpType (slice fullNd6 40 (limit6 fullNd6 - 40))) = true := by
      unfold fullNd6 rebuildEcn6 rebuild zero6of ndFrag0 ndNsMsg6
        withIcmp6Checksum peerIp6 hostIp6
      decide +kernel
    simpa [hnd] using hact.2
  refine ⟨hforce, ?_, ?_⟩
  · rintro ⟨out, p, x, owe, q', h⟩
    have hc := hforce out (.toUpperLayer p x) owe q' h
    cases hc
  · rintro ⟨out, x, owe, q', h⟩
    have hc := hforce out (.toTypeHandler x) owe q' h
    cases hc

/-- Negative witness 3: the `Not-ECT + CE` IPv4 fragment set CANNOT be
delivered via `Step.completeReasm4`. -/
theorem r3_c4_negative_ecn_notect_ce_complete_rejected :
    ¬ ∃ full link out q',
      Step testCfg testCh qEcn01 (.completeReasm4 (Host.key4 ecnFrag0) full link out) q' := by
  rintro ⟨full, link, out, q', r, _, _, _, code, hmem, _, _, _, _, hecn, _⟩
  simp only [qEcn01, List.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, rfl⟩
  exact no_ecn_notect_ce ⟨code, hecn⟩


end FictionetSpec.Ip.Host.Whole.AuditR3Witnesses
