import IpHostAuditR3Witnesses.Answer4

/-! # `Carries4Reply` / `Step.out` IPv4 fragmentation witnesses -/

namespace FictionetSpec.Ip.Host.Whole.AuditR3Witnesses

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines.Rfc

/-- Minimum-MTU (`cfg.mtu4 = 68`) host config. -/
def cfg68 : HostConfig := { testCfg with mtu4 := 68 }

/-- 76-byte ICMPv4 Port Unreachable payload (8-byte ICMP header + 68-byte quote of
a 60-byte-header + 8-byte-data offending datagram). -/
def errPayload76 : List UInt8 :=
  withChecksum ([3, 3, 0, 0, 0, 0, 0, 0, 0x4F, 0, 0, 68, 0, 1, 0, 0, 64, 17, 0, 0,
    192, 0, 2, 1, 192, 0, 2, 2] ++ List.replicate 48 0) 2

def errOrigHdr96 : List UInt8 :=
  withChecksum [0x45, 0, 0, 96, 0, 88, 0, 0, 64, 1, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10

def errOrig96 : List UInt8 := errOrigHdr96 ++ errPayload76

/-- Fragment 0 of `errOrig96`: 20-byte header (TL=68, ID=88, MF=1, off=0) + 48 bytes. -/
def errFrag0Hdr : List UInt8 :=
  withChecksum [0x45, 0, 0, 68, 0, 88, 0x20, 0, 64, 1, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10

def errFrag0Bytes : List UInt8 := errFrag0Hdr ++ errPayload76.take 48

/-- Fragment 1 of `errOrig96`: 20-byte header (TL=48, ID=88, MF=0, off=6) + 28 bytes. -/
def errFrag1Hdr : List UInt8 :=
  withChecksum [0x45, 0, 0, 48, 0, 88, 0x00, 6, 64, 1, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10

def errFrag1Bytes : List UInt8 := errFrag1Hdr ++ errPayload76.drop 48

def errFrag0Frame : StackBoundary.Frame := ⟨peerIp4, errFrag0Bytes, 0⟩
def errFrag1Frame : StackBoundary.Frame := ⟨peerIp4, errFrag1Bytes, 0⟩

/-- Positive witness 2: on a 68-octet minimum-MTU link (`cfg68`), a 96-byte
IPv4 ICMP error fragments via `Carries4Reply 68` into 2 fragments `≤ 68` bytes, and
BOTH fragments leave sequentially via `Step.out` (the second fragment has
`fragmentOffset = 6 > 0`, so `Ipv4IdentificationUnique` does NOT falsely reject it!). -/
theorem r3_c6_positive_mtu68_carries4reply_frag_and_out :
    ∃ (errDg f0Dg f1Dg : Ipv4Datagram),
      Carries4Reply 68 errDg [errFrag0Frame, errFrag1Frame] ∧
      f1Dg.header.fragmentOffset.toNat = 6 ∧
      Step cfg68 testCh { initState with owed := [errFrag0Frame, errFrag1Frame] }
        (.out 10 errFrag0Frame)
        { initState with owed := [errFrag1Frame], sent4 := [(10, f0Dg)] } ∧
      Step cfg68 testCh { initState with owed := [errFrag1Frame], sent4 := [(10, f0Dg)] }
        (.out 11 errFrag1Frame)
        { initState with owed := [], sent4 := [(10, f0Dg)] } := by
  cases hmOrig : ipv4Meaning errOrig96 true with
  | none => exfalso; revert hmOrig; unfold errOrig96 errOrigHdr96 errPayload76; decide +kernel
  | some errDg =>
    cases hm0 : ipv4Meaning errFrag0Bytes true with
    | none => exfalso; revert hm0; unfold errFrag0Bytes errFrag0Hdr errPayload76; decide +kernel
    | some f0Dg =>
      cases hm1 : ipv4Meaning errFrag1Bytes true with
      | none => exfalso; revert hm1; unfold errFrag1Bytes errFrag1Hdr errPayload76; decide +kernel
      | some f1Dg =>
        have hEncOrig : Ipv4Encodes errDg errOrig96 := by
          refine ⟨?_,
            by unfold errOrig96 errOrigHdr96 errPayload76; decide +kernel,
            by unfold errOrig96 errOrigHdr96 errPayload76; decide +kernel, ?_, hmOrig⟩
          · exact ipv4Valid_hdr20 errOrigHdr96 errPayload76 true
              (by unfold errOrigHdr96; decide +kernel)
              (by unfold errOrigHdr96; decide +kernel)
              (by unfold errOrigHdr96; decide +kernel)
              (by unfold errOrigHdr96 errPayload76; decide +kernel)
              (by unfold errOrigHdr96; decide +kernel)
              (Or.inl (by unfold errOrigHdr96; decide +kernel))
              (by unfold ChecksumVerifies errOrigHdr96; decide +kernel)
          · have hno : errDg.header.options = [] := by
              have h1 : (ipv4Meaning errOrig96 true).map (·.header.options.isEmpty) = some true := by
                unfold errOrig96 errOrigHdr96 errPayload76; decide +kernel
              rw [hmOrig] at h1
              simp only [Option.map_some, Option.some.injEq, List.isEmpty_iff] at h1
              exact h1
            rw [hno]; intro _ hm; cases hm
        have hEnc0 : Ipv4Encodes f0Dg errFrag0Bytes := by
          refine ⟨?_,
            by unfold errFrag0Bytes errFrag0Hdr errPayload76; decide +kernel,
            by unfold errFrag0Bytes errFrag0Hdr errPayload76; decide +kernel, ?_, hm0⟩
          · exact ipv4Valid_hdr20 errFrag0Hdr (errPayload76.take 48) true
              (by unfold errFrag0Hdr; decide +kernel)
              (by unfold errFrag0Hdr; decide +kernel)
              (by unfold errFrag0Hdr; decide +kernel)
              (by unfold errFrag0Hdr errPayload76; decide +kernel)
              (by unfold errFrag0Hdr; decide +kernel)
              (Or.inr (by unfold errPayload76; decide +kernel))
              (by unfold ChecksumVerifies errFrag0Hdr; decide +kernel)
          · have hno : f0Dg.header.options = [] := by
              have h1 : (ipv4Meaning errFrag0Bytes true).map (·.header.options.isEmpty) = some true := by
                unfold errFrag0Bytes errFrag0Hdr errPayload76; decide +kernel
              rw [hm0] at h1
              simp only [Option.map_some, Option.some.injEq, List.isEmpty_iff] at h1
              exact h1
            rw [hno]; intro _ hm; cases hm
        have hEnc1 : Ipv4Encodes f1Dg errFrag1Bytes := by
          refine ⟨?_,
            by unfold errFrag1Bytes errFrag1Hdr errPayload76; decide +kernel,
            by unfold errFrag1Bytes errFrag1Hdr errPayload76; decide +kernel, ?_, hm1⟩
          · exact ipv4Valid_hdr20 errFrag1Hdr (errPayload76.drop 48) true
              (by unfold errFrag1Hdr; decide +kernel)
              (by unfold errFrag1Hdr; decide +kernel)
              (by unfold errFrag1Hdr; decide +kernel)
              (by unfold errFrag1Hdr errPayload76; decide +kernel)
              (by unfold errFrag1Hdr; decide +kernel)
              (Or.inl (by unfold errFrag1Hdr; decide +kernel))
              (by unfold ChecksumVerifies errFrag1Hdr; decide +kernel)
          · have hno : f1Dg.header.options = [] := by
              have h1 : (ipv4Meaning errFrag1Bytes true).map (·.header.options.isEmpty) = some true := by
                unfold errFrag1Bytes errFrag1Hdr errPayload76; decide +kernel
              rw [hm1] at h1
              simp only [Option.map_some, Option.some.injEq, List.isEmpty_iff] at h1
              exact h1
            rw [hno]; intro _ hm; cases hm
        have hOrigProps : errDg.header.df = false ∧ errDg.header.totalLength.toNat = 96 ∧
            errDg.header.fragmentOffset.toNat = 0 ∧ errDg.header.mf = false ∧
            errDg.header.tos = 0#8 ∧ errDg.header.identification = 88#16 ∧
            errDg.header.ttl = 64#8 ∧ errDg.header.protocol = 1#8 ∧
            errDg.header.src = addr4 hostIp4 ∧ errDg.header.dst = addr4 peerIp4 ∧
            errDg.header.options = [] ∧ errDg.payload = errPayload76 := by
          have h1 : (ipv4Meaning errOrig96 true).map
              (fun d => (d.header.df == false) && (d.header.totalLength.toNat == 96) &&
                (d.header.fragmentOffset.toNat == 0) && (d.header.mf == false) &&
                (d.header.tos == 0#8) && (d.header.identification == 88#16) &&
                (d.header.ttl == 64#8) && (d.header.protocol == 1#8) &&
                (d.header.src == addr4 hostIp4) && (d.header.dst == addr4 peerIp4) &&
                d.header.options.isEmpty && (d.payload == errPayload76)) = some true := by
            unfold errOrig96 errOrigHdr96 errPayload76 hostIp4 peerIp4; decide +kernel
          rw [hmOrig] at h1
          simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq,
            List.isEmpty_iff] at h1
          exact ⟨h1.1.1.1.1.1.1.1.1.1.1.1, h1.1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.1.2,
            h1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.2, h1.1.1.1.1.1.2,
            h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
        have h0Props : f0Dg.header.df = false ∧ f0Dg.header.reservedFlag = false ∧
            f0Dg.header.totalLength.toNat = 68 ∧ f0Dg.header.ihl.toNat = 5 ∧
            f0Dg.header.fragmentOffset.toNat = 0 ∧ f0Dg.header.mf = true ∧
            f0Dg.header.tos = 0#8 ∧ f0Dg.header.identification = 88#16 ∧
            f0Dg.header.ttl = 64#8 ∧ f0Dg.header.protocol = 1#8 ∧
            f0Dg.header.src = addr4 hostIp4 ∧ f0Dg.header.dst = addr4 peerIp4 ∧
            f0Dg.header.options = [] ∧ f0Dg.payload = errPayload76.take 48 := by
          have h1 : (ipv4Meaning errFrag0Bytes true).map
              (fun d => (d.header.df == false) && (d.header.reservedFlag == false) &&
                (d.header.totalLength.toNat == 68) && (d.header.ihl.toNat == 5) &&
                (d.header.fragmentOffset.toNat == 0) && (d.header.mf == true) &&
                (d.header.tos == 0#8) && (d.header.identification == 88#16) &&
                (d.header.ttl == 64#8) && (d.header.protocol == 1#8) &&
                (d.header.src == addr4 hostIp4) && (d.header.dst == addr4 peerIp4) &&
                d.header.options.isEmpty && (d.payload == errPayload76.take 48)) = some true := by
            unfold errFrag0Bytes errFrag0Hdr errPayload76 hostIp4 peerIp4; decide +kernel
          rw [hm0] at h1
          simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq,
            List.isEmpty_iff] at h1
          exact ⟨h1.1.1.1.1.1.1.1.1.1.1.1.1.1, h1.1.1.1.1.1.1.1.1.1.1.1.1.2,
            h1.1.1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.1.2,
            h1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.2, h1.1.1.1.1.1.2,
            h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
        have h1Props : f1Dg.header.df = false ∧ f1Dg.header.reservedFlag = false ∧
            f1Dg.header.totalLength.toNat = 48 ∧ f1Dg.header.ihl.toNat = 5 ∧
            f1Dg.header.fragmentOffset.toNat = 6 ∧ f1Dg.header.mf = false ∧
            f1Dg.header.tos = 0#8 ∧ f1Dg.header.identification = 88#16 ∧
            f1Dg.header.ttl = 64#8 ∧ f1Dg.header.protocol = 1#8 ∧
            f1Dg.header.src = addr4 hostIp4 ∧ f1Dg.header.dst = addr4 peerIp4 ∧
            f1Dg.header.options = [] ∧ f1Dg.payload = errPayload76.drop 48 := by
          have h1 : (ipv4Meaning errFrag1Bytes true).map
              (fun d => (d.header.df == false) && (d.header.reservedFlag == false) &&
                (d.header.totalLength.toNat == 48) && (d.header.ihl.toNat == 5) &&
                (d.header.fragmentOffset.toNat == 6) && (d.header.mf == false) &&
                (d.header.tos == 0#8) && (d.header.identification == 88#16) &&
                (d.header.ttl == 64#8) && (d.header.protocol == 1#8) &&
                (d.header.src == addr4 hostIp4) && (d.header.dst == addr4 peerIp4) &&
                d.header.options.isEmpty && (d.payload == errPayload76.drop 48)) = some true := by
            unfold errFrag1Bytes errFrag1Hdr errPayload76 hostIp4 peerIp4; decide +kernel
          rw [hm1] at h1
          simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq,
            List.isEmpty_iff] at h1
          exact ⟨h1.1.1.1.1.1.1.1.1.1.1.1.1.1, h1.1.1.1.1.1.1.1.1.1.1.1.1.2,
            h1.1.1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.1.2,
            h1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.2, h1.1.1.1.1.1.2,
            h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
        have h0MeanFalse : ipv4Meaning errFrag0Bytes false testCh.timestampOption = some f0Dg := by
          have heq : ipv4Meaning errFrag0Bytes false testCh.timestampOption =
              ipv4Meaning errFrag0Bytes true := by
            unfold errFrag0Bytes errFrag0Hdr errPayload76 testCh; decide +kernel
          rw [heq, hm0]
        have h1MeanFalse : ipv4Meaning errFrag1Bytes false testCh.timestampOption = some f1Dg := by
          have heq : ipv4Meaning errFrag1Bytes false testCh.timestampOption =
              ipv4Meaning errFrag1Bytes true := by
            unfold errFrag1Bytes errFrag1Hdr errPayload76 testCh; decide +kernel
          rw [heq, hm1]
        refine ⟨errDg, f0Dg, f1Dg, ?_, h1Props.2.2.2.2.1, ?_, ?_⟩
        · refine Or.inr ⟨by omega, [f0Dg, f1Dg], ?_, rfl, ?_⟩
          · refine ⟨hOrigProps.1, by simp, Nat.le_refl 68, ⟨errOrig96, hEncOrig⟩, ?_, ?_⟩
            · simp only [List.map, List.foldr, List.append_nil, h0Props.2.2.2.2.2.2.2.2.2.2.2.2.2,
                h1Props.2.2.2.2.2.2.2.2.2.2.2.2.2, hOrigProps.2.2.2.2.2.2.2.2.2.2.2,
                List.take_append_drop]
            · intro i f hget
              cases i with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
                have hpl0 : f0Dg.payload.length = 48 := by
                  rw [h0Props.2.2.2.2.2.2.2.2.2.2.2.2.2]; unfold errPayload76; decide +kernel
                refine ⟨⟨errFrag0Bytes, hEnc0⟩,
                  (fun _ hc => by rw [hc] at hpl0; cases hpl0),
                  by simp, by simp [h0Props.2.2.2.2.1, hOrigProps.2.2.1],
                  (fun _ => ⟨h0Props.2.2.2.2.2.1, by omega⟩), (fun h => by simp at h),
                  by omega, by omega, by rw [h0Props.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.1],
                  by rw [h0Props.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.1],
                  by rw [h0Props.1, hOrigProps.1], h0Props.2.1,
                  by rw [h0Props.2.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.2.1],
                  by rw [h0Props.2.2.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.2.2.1],
                  by rw [h0Props.2.2.2.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.2.2.2.1],
                  by rw [h0Props.2.2.2.2.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.2.2.2.2.1],
                  (fun _ => by rw [h0Props.2.2.2.2.2.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.2.2.2.2.2.1]),
                  (fun h => absurd rfl h)⟩
              | succ j =>
                cases j with
                | zero =>
                  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget
                  subst hget
                  have hpl0 : f0Dg.payload.length = 48 := by
                    rw [h0Props.2.2.2.2.2.2.2.2.2.2.2.2.2]; unfold errPayload76; decide +kernel
                  have hpl1 : f1Dg.payload.length = 28 := by
                    rw [h1Props.2.2.2.2.2.2.2.2.2.2.2.2.2]; unfold errPayload76; decide +kernel
                  refine ⟨⟨errFrag1Bytes, hEnc1⟩,
                    (fun _ hc => by rw [hc] at hpl1; cases hpl1),
                    by simp [hpl0], by simp [hpl0, h1Props.2.2.2.2.1, hOrigProps.2.2.1],
                    (fun h => by simp at h), (fun _ => by rw [h1Props.2.2.2.2.2.1, hOrigProps.2.2.2.1]),
                    by omega, by omega, by rw [h1Props.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.1],
                    by rw [h1Props.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.1],
                    by rw [h1Props.1, hOrigProps.1], h1Props.2.1,
                    by rw [h1Props.2.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.2.1],
                    by rw [h1Props.2.2.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.2.2.1],
                    by rw [h1Props.2.2.2.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.2.2.2.1],
                    by rw [h1Props.2.2.2.2.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.2.2.2.2.1],
                    (fun h => nomatch h),
                    (fun _ => by
                      rw [h1Props.2.2.2.2.2.2.2.2.2.2.2.2.1, hOrigProps.2.2.2.2.2.2.2.2.2.2.1]
                      rfl)⟩
                | succ k => simp at hget
          · intro p hp
            simp only [List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exact ⟨⟨hEnc0, by rw [h0Props.2.2.2.2.2.2.1]; rfl⟩,
                by dsimp only; unfold errFrag0Frame errFrag0Bytes errFrag0Hdr errPayload76; decide +kernel⟩
            · exact ⟨⟨hEnc1, by rw [h1Props.2.2.2.2.2.2.1]; rfl⟩,
                by dsimp only; unfold errFrag1Frame errFrag1Bytes errFrag1Hdr errPayload76; decide +kernel⟩
        · have hnot6 : decide (errFrag0Frame.bytes.length ≥ 40 ∧
              FictionetSpec.Ip.byteAt errFrag0Frame.bytes 0 / 16 = 6) = false := by
            unfold errFrag0Frame errFrag0Bytes errFrag0Hdr errPayload76; decide +kernel
          have hk : Whole.key4 errFrag0Bytes = kOutHP := by
            unfold Whole.key4 kOutHP errFrag0Bytes errFrag0Hdr errPayload76 hostIp4 peerIp4
            decide +kernel
          have hdir : direct cfg68 kOutHP.ipv6 kOutHP.source kOutHP.destination = true := by
            unfold direct cfg68 kOutHP testCfg hostIp4 peerIp4; decide +kernel
          refine ⟨[errFrag1Frame], initPaths, rfl, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hnot6]
            simp only [Bool.false_eq_true, ↓reduceIte]
            unfold cfg68 errFrag0Frame errFrag0Bytes errFrag0Hdr errPayload76; decide +kernel
          · rw [hnot6]
            simp only [Bool.false_eq_true, ↓reduceIte, errFrag0Frame, hk]
            have hl68 : initPaths.sendLimit cfg68 kOutHP = 68 := by
              unfold HostPaths.sendLimit HostPaths.estimate HostPaths.pmtuOf pmtuKey HostPaths.pathOf discovers firstHopMtu
                initPaths cfg68 testCfg kOutHP
              simp
            change errFrag0Bytes.length ≤ initPaths.sendLimit cfg68 kOutHP
            rw [hl68]
            unfold errFrag0Bytes errFrag0Hdr errPayload76; decide +kernel
          · rw [hnot6]
            simp only [Bool.false_eq_true, ↓reduceIte, errFrag0Frame, hk]
            exact FirstHop.onLink hdir
          · rw [hnot6]
            simp only [Bool.false_eq_true, ↓reduceIte, errFrag0Frame, hk]
            exact cacheAfterSend_direct cfg68 initPaths kOutHP peerIp4 hdir
          · rw [hnot6]
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨f0Dg, h0MeanFalse, ?_, ?_⟩
            · simp only [h0Props.2.2.2.2.1, ↓reduceIte]
              refine ⟨by unfold cfg68 testCfg; decide, fun i j t1 t2 d1 d2 hij hi hj => ?_⟩
              exfalso
              cases i with
              | zero =>
                cases j with
                | zero => exact hij rfl
                | succ j' => simp [initState] at hj
              | succ i' => simp [initState] at hi
            · simp [h0Props.2.2.2.2.1, initState]
        · have hnot6 : decide (errFrag1Frame.bytes.length ≥ 40 ∧
              FictionetSpec.Ip.byteAt errFrag1Frame.bytes 0 / 16 = 6) = false := by
            unfold errFrag1Frame errFrag1Bytes errFrag1Hdr errPayload76; decide +kernel
          have hk : Whole.key4 errFrag1Bytes = kOutHP := by
            unfold Whole.key4 kOutHP errFrag1Bytes errFrag1Hdr errPayload76 hostIp4 peerIp4
            decide +kernel
          have hdir : direct cfg68 kOutHP.ipv6 kOutHP.source kOutHP.destination = true := by
            unfold direct cfg68 kOutHP testCfg hostIp4 peerIp4; decide +kernel
          refine ⟨[], initPaths, rfl, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hnot6]
            simp only [Bool.false_eq_true, ↓reduceIte]
            unfold cfg68 errFrag1Frame errFrag1Bytes errFrag1Hdr errPayload76; decide +kernel
          · rw [hnot6]
            simp only [Bool.false_eq_true, ↓reduceIte, errFrag1Frame, hk]
            have hl68 : initPaths.sendLimit cfg68 kOutHP = 68 := by
              unfold HostPaths.sendLimit HostPaths.estimate HostPaths.pmtuOf pmtuKey HostPaths.pathOf discovers firstHopMtu
                initPaths cfg68 testCfg kOutHP
              simp
            change errFrag1Bytes.length ≤ initPaths.sendLimit cfg68 kOutHP
            rw [hl68]
            unfold errFrag1Bytes errFrag1Hdr errPayload76; decide +kernel
          · rw [hnot6]
            simp only [Bool.false_eq_true, ↓reduceIte, errFrag1Frame, hk]
            exact FirstHop.onLink hdir
          · rw [hnot6]
            simp only [Bool.false_eq_true, ↓reduceIte, errFrag1Frame, hk]
            exact cacheAfterSend_direct cfg68 initPaths kOutHP peerIp4 hdir
          · rw [hnot6]
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨f1Dg, h1MeanFalse, ?_, ?_⟩
            · simp only [h1Props.2.2.2.2.1, Nat.reduceEqDiff, ↓reduceIte, List.append_nil]
              refine ⟨by unfold cfg68 testCfg; decide, fun i j t1 t2 d1 d2 hij hi hj => ?_⟩
              exfalso
              cases i with
              | zero =>
                cases j with
                | zero => exact hij rfl
                | succ j' => simp at hj
              | succ i' => simp at hi
            · simp only [h1Props.2.2.2.2.1, Nat.reduceEqDiff, ↓reduceIte, List.append_nil]; rfl

/-- Unfragmented 600-byte Echo Reply (exceeding reduced PMTU = 576 on `kOutHP`). -/
def echoRepHdr600 : List UInt8 :=
  withChecksum [0x45, 0, 0x02, 0x58, 0, 63, 0, 0, 64, 1, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10

def echoRep600 : List UInt8 := echoRepHdr600 ++ echoRepIcmpHdr ++ List.replicate 572 0

def echoRepFrame600 : StackBoundary.Frame := ⟨peerIp4, echoRep600, 0⟩

/-- Negative witness: on the reduced-PMTU (`576`) path `kOutHP`, queuing
an unfragmented 600-byte Echo Reply fails `Carries4Reply 576`, fails `Answer4`,
AND fails `Step.out`. -/
theorem r3_c6_negative_unfrag600_rejected :
    (∀ d600, ¬ Carries4Reply 576 d600 [echoRepFrame600]) ∧
    (∀ d600, key4Datagram d600 = kOutHP →
      ¬ Answer4 testCfg testCh 10 pmtu576Paths echoReq600 .unicast
          (.reply d600) [echoRepFrame600] pmtu576Paths) ∧
    (¬ ∃ q', Step testCfg testCh { pmtu576State with owed := [echoRepFrame600] }
      (.out 11 echoRepFrame600) q') := by
  have hlen600 : echoRep600.length = 600 := by
    have h1 : echoRepHdr600.length = 20 := by unfold echoRepHdr600; decide +kernel
    have h2 : echoRepIcmpHdr.length = 8 := by unfold echoRepIcmpHdr; decide +kernel
    rw [echoRep600, List.length_append, List.length_append, List.length_replicate, h1, h2]
  have hnoCarries : ∀ d600, ¬ Carries4Reply 576 d600 [echoRepFrame600] := by
    intro d600 hc
    rcases hc with ⟨f, hfs, _, hle⟩ | ⟨_, dgs, _, hlen, hall⟩
    · simp only [List.cons.injEq, and_true] at hfs; subst hfs
      simp only [echoRepFrame600, hlen600] at hle
      omega
    · cases dgs with
      | nil => simp at hlen
      | cons d0 ds =>
        cases ds with
        | nil =>
          have hmem : (d0, echoRepFrame600) ∈ List.zip [d0] [echoRepFrame600] := by simp
          have hle := (hall _ hmem).2
          simp only [echoRepFrame600, hlen600] at hle
          omega
        | cons _ _ => simp at hlen
  have hlimOut : pmtu576Paths.sendLimit testCfg kOutHP = 576 := by
    unfold HostPaths.sendLimit HostPaths.estimate HostPaths.pmtuOf pmtuKey HostPaths.pathOf discovers firstHopMtu
      pmtu576Paths kOutHP testCfg peerIp4 hostIp4
    decide +kernel
  refine ⟨hnoCarries, ?_, ?_⟩
  · intro d600 hk hans
    have hreqEq : echoReq600 = echoReqHdr600 ++ (echoReqIcmpHdr ++ List.replicate 572 0) := by
      simp only [echoReq600, List.append_assoc]
    have hreqBodyLen : (echoReqIcmpHdr ++ List.replicate 572 0).length = 580 := by
      have h8 : echoReqIcmpHdr.length = 8 := by unfold echoReqIcmpHdr; decide +kernel
      rw [List.length_append, List.length_replicate, h8]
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
    have hiacc : IcmpAccepted4 testCfg echoReq600 .unicast testCh.timestampOption := by
      have hreqCk : ChecksumVerifies (echoReqIcmpHdr ++ List.replicate 572 0) := by
        unfold ChecksumVerifies
        have h := onesSum_append_zeros echoReqIcmpHdr 286
          (by unfold echoReqIcmpHdr; decide +kernel)
        change Wire.onesSum (toWire (echoReqIcmpHdr ++ List.replicate (2 * 286) 0)) = 65535
        rw [h]; unfold echoReqIcmpHdr; decide +kernel
      have ht8 : byteAt (echoReqIcmpHdr ++ List.replicate 572 0) 0 = 8 := by
        unfold byteAt
        rw [List.getElem?_append_left (by unfold echoReqIcmpHdr; decide +kernel)]
        unfold echoReqIcmpHdr; decide +kernel
      refine ⟨hreqAcc, hreqProto, fun spec => ?_⟩
      unfold ValidIcmp ValidChecksum Control.checksumBytes control4
      dsimp only
      rw [hreqPayload, hreqBodyLen]
      exact ⟨hreqCk, by decide, Or.inr (Or.inr (Or.inl ht8))⟩
    obtain ⟨dReq', hmReq', hans_ok, hans_err⟩ := hans.1 hiacc
    have hpay_eq : dReq'.payload = echoReqIcmpHdr ++ List.replicate 572 0 := by
      have hpay4 : dReq'.payload = payload4 echoReq600 := by
        unfold ipv4Meaning at hmReq'
        dsimp only at hmReq'
        split at hmReq'
        · split at hmReq'
          · cases hmReq'; rfl
          · cases hmReq'
        · cases hmReq'
      rw [hpay4, hreqPayload]
    have hnoErr600 : ∀ e, ¬ Icmp4HasError dReq'.payload e := by
      rw [hpay_eq]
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
        simp only [Icmp4HasError, hreqBodyLen, h0, hm8] at h; omega
      | badChecksum => intro h; exact h.2 hck
      | trailingOctets => intro h; simp only [Icmp4HasError, h0, icmp4FixedLength] at h; exact Bool.noConfusion h.1
      | undefinedCode => intro h; simp only [Icmp4HasError, h1] at h; exact h.2.2 rfl
      | shortQuote => intro h; simp only [Icmp4HasError, h0] at h; omega
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hcar_or, _⟩ := hans_ok hnoErr600
    rcases hcar_or with ⟨hcar, _⟩ | ⟨hne, _⟩
    · simp only [hk, hlimOut] at hcar
      have hmin : min testCfg.mtu4 576 = 576 := by unfold testCfg; decide
      rw [hmin] at hcar
      exact hnoCarries d600 hcar
    · cases hne
  · rintro ⟨q', rest, paths, _, _, hle, _⟩
    have hrepEq : echoRep600 = echoRepHdr600 ++ (echoRepIcmpHdr ++ List.replicate 572 0) := by
      simp only [echoRep600, List.append_assoc]
    have hnot6 : decide (echoRepFrame600.bytes.length ≥ 40 ∧
        FictionetSpec.Ip.byteAt echoRepFrame600.bytes 0 / 16 = 6) = false := by
      rw [decide_eq_false_iff_not]
      rintro ⟨_, h6⟩
      have hb0 : FictionetSpec.Ip.byteAt echoRepFrame600.bytes 0 = 0x45 := by
        simp only [echoRepFrame600]
        rw [hrepEq]; unfold FictionetSpec.Ip.byteAt
        rw [List.getElem?_append_left (by unfold echoRepHdr600; decide +kernel)]
        unfold echoRepHdr600; decide +kernel
      rw [hb0] at h6
      cases h6
    have hkey600 : Whole.key4 echoRep600 = kOutHP := by
      rw [hrepEq]
      have hlen : echoRepHdr600.length = 20 := by unfold echoRepHdr600; decide +kernel
      have hs : source4 (echoRepHdr600 ++ (echoRepIcmpHdr ++ List.replicate 572 0)) = hostIp4 := by
        unfold source4 slice
        rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hlen])]
        unfold echoRepHdr600 hostIp4; decide +kernel
      have hd : destination4 (echoRepHdr600 ++ (echoRepIcmpHdr ++ List.replicate 572 0)) = peerIp4 := by
        unfold destination4 slice
        rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hlen])]
        unfold echoRepHdr600 peerIp4; decide +kernel
      have ht : v4Tos (echoRepHdr600 ++ (echoRepIcmpHdr ++ List.replicate 572 0)) = 0 := by
        unfold v4Tos byteAt; rw [List.getElem?_append_left (by omega)]
        unfold echoRepHdr600; decide +kernel
      unfold Whole.key4 kOutHP; rw [hs, hd, ht]
    rw [hnot6] at hle
    simp only [Bool.false_eq_true, ↓reduceIte, echoRepFrame600, pmtu576State, initState, State.cfg6,
      HostConfig.withLinkMtu6, Option.getD_none, hkey600, hlimOut, hlen600] at hle
    omega


end FictionetSpec.Ip.Host.Whole.AuditR3Witnesses
