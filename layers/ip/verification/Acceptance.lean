import RfcAcceptance
import IpLayerReassemble
import IpLayerTop

/-! # RFC acceptance: the IP layer

The top theorems of `layers/ip`, each checked against the IP spec (`rfc/ip`,
`IpProtoSpec`, `IpHostRules`, `IpHostPaths`). See `core/verification/README.md`,
"The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_layer_ip

namespace IpLayerAcceptance

-- RFC 3168 section 5.3. The witness: one fragment, Not-ECT. The mutant
-- keeps the offset-zero fragment's codepoint even when another fragment
-- carried CE; the claim refutes it on ECT(0) and CE, where RFC 3168
-- requires CE.
#rfc_acceptance IpLayerReassemble.ecn_rfc
  (witness := ⟨[0], 1#u8, 0#u8, by decide, by decide, by decide, trivial⟩)
  (mutant reasm.ecn_of := fun _ first => ok (first &&& 3#u8))
  (refutes := fun claim => by
    obtain ⟨r, hr, _, ce, _⟩ := claim [2, 3] 12#u8 2#u8 (by decide) (by decide) (by decide)
    have h := (ce (by decide)).2
    rw [Result.ok.injEq] at hr
    subst hr
    revert h
    decide)
  (pin := 9800907475279527712)

/-! ## Whole-host IP layer acceptance (`IpLayerTop.ip_meets_rfc`)

Concrete fixed-array memory witness (`mtu = 1280`, `hop_limit = 64`,
`192.0.2.1/24`, `2001:db8::1/64`, 2-slot × 1280-byte ICMP queue, empty
reassembly). The mutant makes `Ip.wrap` return the caller's buffer untouched;
the claim refutes it on a concrete IPv4 UDP send (`192.0.2.1 -> 192.0.2.2`,
8-byte payload) where an all-zero 28-byte buffer violates `Ipv4Encodes` /
`ipv4Meaning` (`v4Ihl = 0 < 5`). -/

/-- Concrete fixed-array `memory.Memory` instance for the acceptance witness. -/
def arrayMem : memory.Memory Unit
    (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
    (Std.Array reasm.Slot 4#usize) (Std.Array U8 0#usize)
    (Std.Array icmp.Message 2#usize) (Std.Array U8 2560#usize) where
  coreconvertAsRefSelf_Addresses4SliceCidr4Inst := Array.Insts.CoreConvertAsRefSlice Cidr4 4#usize
  coreconvertAsMutSelf_Addresses4SliceCidr4Inst := Array.Insts.CoreConvertAsMutSlice Cidr4 4#usize
  coreconvertAsRefSelf_Addresses6SliceCidr6Inst := Array.Insts.CoreConvertAsRefSlice Cidr6 4#usize
  coreconvertAsMutSelf_Addresses6SliceCidr6Inst := Array.Insts.CoreConvertAsMutSlice Cidr6 4#usize
  coreconvertAsRefSelf_SlotsSliceSlotInst := Array.Insts.CoreConvertAsRefSlice reasm.Slot 4#usize
  coreconvertAsMutSelf_SlotsSliceSlotInst := Array.Insts.CoreConvertAsMutSlice reasm.Slot 4#usize
  coreconvertAsRefSelf_ReassemblySliceU8Inst := Array.Insts.CoreConvertAsRefSlice U8 0#usize
  coreconvertAsMutSelf_ReassemblySliceU8Inst := Array.Insts.CoreConvertAsMutSlice U8 0#usize
  coreconvertAsRefSelf_MessagesSliceMessageInst := Array.Insts.CoreConvertAsRefSlice icmp.Message 2#usize
  coreconvertAsMutSelf_MessagesSliceMessageInst := Array.Insts.CoreConvertAsMutSlice icmp.Message 2#usize
  coreconvertAsRefSelf_MessageBytesSliceU8Inst := Array.Insts.CoreConvertAsRefSlice U8 2560#usize
  coreconvertAsMutSelf_MessageBytesSliceU8Inst := Array.Insts.CoreConvertAsMutSlice U8 2560#usize

/-- Host configuration: MTU 1280, default hop limit 64, 60 s reassembly timeout. -/
def hostCfg : Config :=
  { gateway4 := 0#u32
    gateway6 := 0#u128
    hop_limit := 64#u8
    mtu := 1280#usize
    reassembly_timeout_ms := 60000#u64 }

/-- `192.0.2.1/24` (RFC 5737 TEST-NET-1). -/
def hostV4 : Cidr4 := { address := 3221225985#u32, «prefix» := 24#u8 }

/-- `2001:db8::1/64` (RFC 3849 documentation prefix). -/
def hostV6 : Cidr6 := { address := 42540766411282592856903984951653826561#u128, «prefix» := 64#u8 }

/-- Configured non-reassembling `Ip` host over `arrayMem`. -/
def hostIp : Ip Unit
    (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
    (Std.Array reasm.Slot 4#usize) (Std.Array U8 0#usize)
    (Std.Array icmp.Message 2#usize) (Std.Array U8 2560#usize) :=
  { host :=
      { config := hostCfg
        v4 := Std.Array.make 4#usize [hostV4, NO_CIDR4, NO_CIDR4, NO_CIDR4]
        v4_len := 1#usize
        v6 := Std.Array.make 4#usize [hostV6, NO_CIDR6, NO_CIDR6, NO_CIDR6]
        v6_len := 1#usize
        last4 := (0#u32, none)
        identification := 0#u16
        limit := { tokens := 10000#u64, last := 0#u64 }
        icmp :=
          { queue := Std.Array.repeat 2#usize icmp.NO_MESSAGE
            bytes := Std.Array.repeat 2560#usize 0#u8
            count := 2#usize
            size := 1280#usize
            start := 0#usize
            len := 0#usize }
        payload_max := (1260#u32, 1240#u32) }
    reasm :=
      { memory := Std.Array.repeat 0#usize 0#u8
        slots := Std.Array.repeat 4#usize reasm.FREE
        count := 0#usize
        data_max := 0#usize
        holding := 0#usize
        earliest := core.num.U64.MAX } }

private theorem array_mut_law {T : Type} {N : Usize} (a : Std.Array T N) (s : Slice T)
    (h : Array.Insts.CoreConvertAsRefSlice.as_ref a = ok s) :
    ∃ back, Array.Insts.CoreConvertAsMutSlice.as_mut a = ok (s, back) ∧
      ∀ s' : Slice T, s'.length = s.length →
        Array.Insts.CoreConvertAsRefSlice.as_ref (back s') = ok s' := by
  obtain ⟨⟨s0, back⟩, hmut, hs0_val, hs0_len, hback⟩ :=
    IpLayerWire.ok_of_spec (Array.Insts.CoreConvertAsMutSlice.as_mut.spec a)
  simp only [Array.Insts.CoreConvertAsRefSlice.as_ref, ok.injEq] at h
  have hs_eq : s0 = s := by subst h; exact Slice.ext _ _ (hs0_val.trans (Slice.from_val _ _).symm)
  subst hs_eq
  refine ⟨back, hmut, fun s' hs' => ?_⟩
  simp only [Array.Insts.CoreConvertAsRefSlice.as_ref, ok.injEq]
  exact Slice.ext _ _ ((Slice.from_val _ _).trans (hback s' (hs'.trans hs0_len)))

open scoped IpLayerTop

private theorem host_mem_ok : ipMemOk arrayMem :=
  ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩,
   fun _ => ⟨_, rfl⟩, fun a s h => array_mut_law a s h,
   fun _ => ⟨_, rfl⟩, fun a s h => array_mut_law a s h⟩

private theorem host_cfg_ok : ipConfigOk hostCfg [hostV4] [hostV6] := by
  refine ⟨rfl, by decide, ?_, by decide, ?_, by decide⟩
  · intro e he
    simp only [List.mem_singleton] at he; subst he
    refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
    intro f hf
    simp only [List.mem_singleton] at hf; subst hf
    intro _; decide
  · intro e he
    simp only [List.mem_singleton] at he; subst he
    refine ⟨by decide, by decide, by decide, by decide⟩

private theorem host_init_ok : ipInitOk arrayMem hostCfg [hostV4] [hostV6] hostIp := by
  refine ⟨rfl, rfl,
    ⟨_, rfl, by decide, rfl⟩,
    ⟨_, rfl, by decide, rfl⟩,
    rfl, rfl, rfl, rfl, by decide, rfl, rfl, rfl, by simp only [hostIp]; scalar_tac,
    ⟨_, _, rfl, rfl,
      by rw [Slice.length, Slice.from_val, hostIp.host.icmp.queue.property]; decide,
      by rw [Slice.length, Slice.from_val, hostIp.host.icmp.bytes.property]; decide⟩,
    by decide⟩

/-- Concrete IPv4 UDP send request: `192.0.2.1 -> 192.0.2.2`, 8-byte payload. -/
private def testRq : fictionet_interface_datagrams.IpSend U32 Unit :=
  { source := .V4 (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8])
    destination := .V4 (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 2#u8])
    protocol := 17#u8
    tos := 0#u8
    hop_limit := none
    dont_fragment := false
    options := ()
    payload := 8#u32
    receiver_limit := none
    initializing := false }

/-- Concrete 28-byte all-zero output buffer (`20 + 8`). -/
private def zeroBuf : Slice U8 :=
  Slice.from (List.replicate 28 0#u8) (by simp only [List.length_replicate]; scalar_tac)

private theorem testRq_ok : ipSendOk hostCfg [hostV4] [hostV6] testRq := by
  have hsrc : core.num.U32.from_be_bytes (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8]) = 3221225985#u32 := by
    apply UScalar.eq_of_val_eq
    rw [IpLayerWire.u32_from_be_bytes_val]; decide
  have hdst : core.num.U32.from_be_bytes (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 2#u8]) = 3221225986#u32 := by
    apply UScalar.eq_of_val_eq
    rw [IpLayerWire.u32_from_be_bytes_val]; decide
  dsimp only [testRq]
  rw [hsrc, hdst]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro e he
  simp only [List.mem_singleton] at he; subst he
  intro _; decide

private theorem testRq_header :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header arrayMem hostIp testRq =
      ok (.Now ⟨20#usize,
        { next_hop := .V4 (core.num.U32.to_be_bytes 3221225986#u32)
          bytes := 28#u32
          tos := 0#u8 }, 0#usize⟩) := by
  have hsrc : core.num.U32.from_be_bytes (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8]) = 3221225985#u32 := by
    apply UScalar.eq_of_val_eq
    rw [IpLayerWire.u32_from_be_bytes_val]; decide
  have hdst : core.num.U32.from_be_bytes (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 2#u8]) = 3221225986#u32 := by
    apply UScalar.eq_of_val_eq
    rw [IpLayerWire.u32_from_be_bytes_val]; decide
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header Host.header_for
  dsimp only [testRq]
  rw [hsrc, hdst]
  have hholds : Host.holds4 arrayMem hostIp.host 3221225985#u32 = ok true := by
    have h := IpLayerHost.holds4_spec arrayMem hostIp.host _ rfl (by decide) 3221225985#u32
    obtain ⟨b, hb, hbv⟩ := IpLayerWire.ok_of_spec h
    rw [hb, hbv]; rfl
  have hroute : Host.route4 arrayMem hostIp.host 3221225986#u32 =
      ok (some (.V4 (core.num.U32.to_be_bytes 3221225986#u32))) := by
    unfold Host.route4
    change Host.next_hop4 arrayMem hostIp.host 3221225986#u32 = _
    have h := IpLayerHost.next_hop4_spec arrayMem hostIp.host _ rfl (by decide) 3221225986#u32
    obtain ⟨r, hr, hrv⟩ := IpLayerWire.ok_of_spec h
    rw [hr, hrv]
    have hhop : IpLayerHost.hop4Of 0#u32 [hostV4] 3221225986#u32 = some 3221225986#u32 := by decide
    change ok (Option.map _ (IpLayerHost.hop4Of 0#u32 [hostV4] 3221225986#u32)) = _
    rw [hhop]; rfl
  have hlen : fictionet_interface_datagrams.length v4.HEADER = ok 20#u32 := by
    have hv : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
    have hok := IpLayerQueue.length_u32_ok 20#usize (by scalar_tac)
    have hcast : UScalar.cast UScalarTy.U32 20#usize = 20#u32 :=
      UScalar.eq_of_val_eq (by rw [hok.2]; rfl)
    rw [hv, ← hcast]; exact hok.1
  have hadd : (20#u32 : U32) + 8#u32 = ok 28#u32 := by
    have h : (20#u32 : U32) + 8#u32 ⦃ x => x = 28#u32 ⦄ := by
      step as ⟨x, hx⟩; exact UScalar.eq_of_val_eq (by rw [hx]; rfl)
    obtain ⟨x, hx, rfl⟩ := IpLayerWire.ok_of_spec h; exact hx
  have hs24 : (3221225985#u32 : U32) >>> 24#i32 = ok 192#u32 := by
    have h : (3221225985#u32 : U32) >>> 24#i32 ⦃ x => x = 192#u32 ⦄ := by
      step as ⟨x, hx, _⟩; exact UScalar.eq_of_val_eq (by rw [hx, Nat.shiftRight_eq_div_pow]; rfl)
    obtain ⟨x, hx, rfl⟩ := IpLayerWire.ok_of_spec h; exact hx
  have hd24 : (3221225986#u32 : U32) >>> 24#i32 = ok 192#u32 := by
    have h : (3221225986#u32 : U32) >>> 24#i32 ⦃ x => x = 192#u32 ⦄ := by
      step as ⟨x, hx, _⟩; exact UScalar.eq_of_val_eq (by rw [hx, Nat.shiftRight_eq_div_pow]; rfl)
    obtain ⟨x, hx, rfl⟩ := IpLayerWire.ok_of_spec h; exact hx
  have hv4h : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  simp only [lift, bind_ok, hs24, hd24]
  change (do
    let b ← Host.holds4 arrayMem hostIp.host 3221225985#u32
    if b = true then do
      let hop ← Host.route4 arrayMem hostIp.host 3221225986#u32
      match hop with
      | none => ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.NoRoute)
      | some next_hop => do
        let i2 ← fictionet_interface_datagrams.length v4.HEADER
        let i3 ← i2 + 8#u32
        ok (fictionet_core.layer.Sending.Now
          ({ len := v4.HEADER,
             requested := ({ next_hop := next_hop, bytes := i3, tos := 0#u8 } : fictionet_interface_packets.Frame U32),
             least := 0#usize } : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)))
    else ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.Arguments)) = _
  rw [hholds, bind_tc_ok]; simp only [↓reduceIte]
  rw [hroute, bind_tc_ok]; dsimp only
  rw [hlen, bind_tc_ok, hadd, bind_tc_ok, hv4h]

private theorem runs_step_of_mem {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop}
    {es : List E} {q : Q} (hrun : Machines.Rfc.Runs init step es q) :
    ∀ e ∈ es, ∃ q1 q2, step q1 e q2 := by
  induction hrun with
  | nil _ => intro _ hm; cases hm
  | snoc _ hstep ih =>
    intro e hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with h1 | rfl
    · exact ih e h1
    · exact ⟨_, _, hstep⟩

#rfc_acceptance IpLayerTop.ip_meets_rfc
  (witness := ⟨Unit, Std.Array Cidr4 4#usize, Std.Array Cidr6 4#usize,
    Std.Array reasm.Slot 4#usize, Std.Array U8 0#usize,
    Std.Array icmp.Message 2#usize, Std.Array U8 2560#usize,
    arrayMem, hostCfg, [hostV4], [hostV6], hostIp,
    host_mem_ok, host_cfg_ok, host_init_ok, trivial⟩)
  (mutant Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap :=
    fun {M A4 A6 Sl Re Ms Mb} _ s _ _ out => ok (s, out))
  (refutes := fun claim => by
    obtain ⟨Rel, hrel0, hkept, _, _, hheader, _, _, _, _⟩ :=
      claim arrayMem hostCfg [hostV4] [hostV6] hostIp host_mem_ok host_cfg_ok host_init_ok
    obtain ⟨o, ho, _, hnow, _⟩ := hheader testRq hrel0 testRq_ok
    rw [testRq_header, ok.injEq] at ho
    subst ho
    obtain ⟨_, _, hwrap, _⟩ := hnow _ rfl
    obtain ⟨s', out', es, hweq, _, _, hrel', _, _⟩ :=
      hwrap 0#u64 zeroBuf (by simp [zeroBuf, Slice.length, testRq]) (fun _ _ hm => by cases hm)
    simp only [ok.injEq, Prod.mk.injEq] at hweq
    obtain ⟨_, rfl⟩ := hweq
    have hk := hkept hrel'
    obtain ⟨q', hrun⟩ := hk.allowed
    have hdwn := hk.down
    simp only [List.nil_append, Machines.Calls.downs, List.filterMap_cons, List.filterMap_nil,
      Machines.Calls.Ev.asDown, Machines.Calls.pad_of_le (show (0#usize).val ≤ zeroBuf.val.length from Nat.zero_le _),
      Machines.Rfc.madeDown] at hdwn
    rw [List.forall₂_cons_left_iff] at hdwn
    obtain ⟨d0, ds, hf, _, hflat_eq⟩ := hdwn
    -- `d0` is `.frame f` with `f.bytes = wire zeroBuf.val` (28 zero bytes)
    have hmem_d : d0 ∈ es.flatMap (FictionetSpec.Ip.Host.Whole.whole (ipHostOf hostCfg [hostV4] [hostV6]) ipHostChoices).down :=
      hflat_eq.symm ▸ List.mem_cons_self
    rw [List.mem_flatMap] at hmem_d
    obtain ⟨e, he_in, hd0_in⟩ := hmem_d
    obtain ⟨q1, q2, hstep⟩ := runs_step_of_mem hrun e he_in
    -- Extract `f.bytes = List.replicate 28 0`
    cases d0 with
    | request _ _ _ => exact hf.elim
    | frame f =>
      have hf_bytes : f.bytes = List.replicate 28 (0 : UInt8) := by
        rw [congrArg StackBoundary.Frame.bytes hf]; simp [zeroBuf]
      cases e with
      | send4 _ _ _ res frames _ =>
        simp only [FictionetSpec.Ip.Host.Whole.whole, Machines.Rfc.ofSteps, List.mem_map] at hd0_in
        obtain ⟨f', hf'_in, hfeq⟩ := hd0_in
        injection hfeq with hfeq; subst hfeq
        obtain ⟨_, _, _, hhands, _⟩ := hstep
        cases res with
        | refused | localError => rw [hhands] at hf'_in; cases hf'_in
        | sent _ dgs =>
          obtain ⟨hlen_zip, hzip⟩ := hhands
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hf'_in
          have hi_d : i < dgs.length := by omega
          have hmem_z : (dgs[i], frames[i]) ∈ dgs.zip frames := by
            rw [List.mem_iff_getElem]
            exact ⟨i, by rw [List.length_zip, hlen_zip, Nat.min_self]; exact hi_d, by simp⟩
          have henc := (hzip _ hmem_z).2.1
          rw [hget] at henc
          have htot := henc.2.1
          rw [hf_bytes] at htot
          revert htot; decide
      | send6 _ req _ _ =>
        have habv := hk.above
        rw [List.nil_append] at habv
        have hmem_a : FictionetSpec.Ip.Host.Whole.FromTransport.send req ∈
            Machines.Calls.tookAbove (ipReading) []
              ([] ++ [.above (.unit testRq (zeroBuf.val.drop (20#usize).val)),
                .down (.unit
                  { next_hop := .V4 (core.num.U32.to_be_bytes 3221225986#u32), bytes := 28#u32, tos := 0#u8 }
                  (Machines.Calls.pad (0#usize).val zeroBuf.val))]) :=
          habv ▸ List.mem_flatMap.mpr ⟨_, he_in, by simp [FictionetSpec.Ip.Host.Whole.whole, Machines.Rfc.ofSteps]⟩
        simp only [List.nil_append, Machines.Calls.tookAbove, List.append_nil, List.mem_singleton,
          FictionetSpec.Ip.Host.Whole.FromTransport.send.injEq] at hmem_a
        have hv6_t : req.ipv6 = true := hstep.1
        rw [hmem_a] at hv6_t
        simp [testRq] at hv6_t
      | out _ f' =>
        simp only [FictionetSpec.Ip.Host.Whole.whole, Machines.Rfc.ofSteps, List.mem_singleton,
          FictionetSpec.Ip.Host.Whole.Down.frame.injEq] at hd0_in
        subst hd0_in
        obtain ⟨_, _, _, _, _, _, _, hbr⟩ := hstep
        rw [hf_bytes] at hbr
        have hnot6 : decide ((List.replicate 28 (0 : UInt8)).length ≥ 40 ∧
            FictionetSpec.Ip.byteAt (List.replicate 28 (0 : UInt8)) 0 / 16 = 6) = false := by decide
        rw [hnot6] at hbr
        simp only [Bool.false_eq_true, ↓reduceIte] at hbr
        obtain ⟨d, hd_mean, _⟩ := hbr
        have hnone : FictionetSpec.Ip.ipv4Meaning (List.replicate 28 (0 : UInt8)) false true = none := by decide
        rw [hnone] at hd_mean; cases hd_mean
      | ipsecOut _ _ _ sa _ f' =>
        simp only [FictionetSpec.Ip.Host.Whole.whole, Machines.Rfc.ofSteps, List.mem_singleton,
          FictionetSpec.Ip.Host.Whole.Down.frame.injEq] at hd0_in
        subst hd0_in
        obtain ⟨_, _, _, outerHeader, sealed, _, hsend, hfb, _⟩ := hstep
        have hspi_ge : 256 ≤ sa.spi := hsend.1.2.1
        have hspi_eq : FictionetSpec.Ip.be32 sealed (if sa.protocol = 51 then 4 else 0) = sa.spi :=
          hsend.2.2.2.2.1
        have hzero : ∀ b ∈ sealed, b = (0 : UInt8) := by
          intro b hb
          have hm : b ∈ f.bytes := by rw [hfb]; exact List.mem_append_right _ hb
          rw [hf_bytes, List.mem_replicate] at hm
          exact hm.2
        have hbyte0 : ∀ i, FictionetSpec.Ip.byteAt sealed i = 0 := by
          intro i
          unfold FictionetSpec.Ip.byteAt
          cases hgi : sealed[i]? with
          | none => rfl
          | some x =>
            have hx := hzero x (List.mem_of_getElem? hgi)
            subst hx; rfl
        have hbe0 : ∀ off, FictionetSpec.Ip.be32 sealed off = 0 := by
          intro off
          unfold FictionetSpec.Ip.be32 FictionetSpec.Ip.beNat
          rw [show List.range 4 = [0, 1, 2, 3] from rfl]
          simp only [List.foldl_cons, List.foldl_nil, hbyte0]
        rw [hbe0] at hspi_eq
        omega
      | _ =>
        simp only [FictionetSpec.Ip.Host.Whole.whole, Machines.Rfc.ofSteps, List.mem_singleton,
          List.not_mem_nil, reduceCtorEq] at hd0_in)
  (pin := 13108357114218390220)

#rfc_coverage (spec := IpProtoSpec)
  FictionetSpec.Ip.EcnReassembly => IpLayerReassemble.ecn_rfc
  FictionetSpec.Ip.Ipv4Reassembly => not covered
  FictionetSpec.Ip.Ipv4FragmentsComplete => not covered
  FictionetSpec.Ip.Ipv4ReassemblyContract => not covered
  FictionetSpec.Ip.Ipv4TimedReassemblyContract => not covered
  FictionetSpec.Ip.Ipv4ReassemblyTimeoutReport => not covered
  FictionetSpec.Ip.Ipv6Reassembly => not covered
  FictionetSpec.Ip.Ipv6Overlap => not covered
  FictionetSpec.Ip.Ipv6ReassemblyContract => not covered
  FictionetSpec.Ip.Ipv6ReassemblyReport => not covered
  FictionetSpec.Ip.Icmp6RateLimited => IpLayerTop.ip_meets_rfc
  FictionetSpec.Ip.Icmp6ErrorForbidden => IpLayerTop.ip_meets_rfc
  FictionetSpec.Ip.Ipv6HasError => IpLayerTop.ip_meets_rfc
  FictionetSpec.Ip.Icmp6ChecksumVerifies => IpLayerTop.ip_meets_rfc
  FictionetSpec.Ip.ChecksumVerifies => IpLayerTop.ip_meets_rfc
  FictionetSpec.Ip.Host.WellFormed4 => IpLayerTop.ip_meets_rfc
  FictionetSpec.Ip.Host.Clean4 => IpLayerTop.ip_meets_rfc
  FictionetSpec.Ip.Host.Whole4 => IpLayerTop.ip_meets_rfc
  FictionetSpec.Ip.Host.IcmpAccepted4 => IpLayerTop.ip_meets_rfc
  FictionetSpec.Ip.Host.Addressed6 => IpLayerTop.ip_meets_rfc
  FictionetSpec.Ip.Host.Accepted6 => IpLayerTop.ip_meets_rfc
  FictionetSpec.Ip.Host.FirstHop => IpLayerTop.ip_meets_rfc

end IpLayerAcceptance
