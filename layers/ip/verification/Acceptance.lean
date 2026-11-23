import RfcAcceptance
import IpLayerReassemble
import IpLayerRoutes
import IpLayerTxFrag
import IpLayerTop

/-! # RFC acceptance: the IP layer

The top theorems of `layers/ip`, each checked against the IP spec (`rfc/ip`,
`IpProtoSpec`, `IpHostRules`, `IpHostPaths`, and `IpRoutingSpec`). See
`core/verification/README.md`, "The RFC acceptance test". -/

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
reassembly, empty static routing tables, `any_ip = false`). The mutant makes
`Ip.wrap` return the caller's buffer untouched; the claim refutes it on a
concrete IPv4 UDP send (`192.0.2.1 -> 192.0.2.2`, 8-byte payload) where an
all-zero 28-byte buffer violates `Ipv4Encodes` / `ipv4Meaning` (`v4Ihl = 0 < 5`). -/

/-- Concrete fixed-array `memory.Memory` instance for the acceptance witness. -/
def arrayMem : memory.Memory Unit
    (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
    (Std.Array routes.Route4 4#usize) (Std.Array routes.Route6 4#usize)
    (Std.Array reasm.Slot 4#usize) (Std.Array U8 0#usize)
    (Std.Array icmp.Message 2#usize) (Std.Array U8 2560#usize) where
  coreconvertAsRefSelf_Addresses4SliceCidr4Inst := Array.Insts.CoreConvertAsRefSlice Cidr4 4#usize
  coreconvertAsMutSelf_Addresses4SliceCidr4Inst := Array.Insts.CoreConvertAsMutSlice Cidr4 4#usize
  coreconvertAsRefSelf_Addresses6SliceCidr6Inst := Array.Insts.CoreConvertAsRefSlice Cidr6 4#usize
  coreconvertAsMutSelf_Addresses6SliceCidr6Inst := Array.Insts.CoreConvertAsMutSlice Cidr6 4#usize
  coreconvertAsRefSelf_Routes4SliceRoute4Inst := Array.Insts.CoreConvertAsRefSlice routes.Route4 4#usize
  coreconvertAsMutSelf_Routes4SliceRoute4Inst := Array.Insts.CoreConvertAsMutSlice routes.Route4 4#usize
  coreconvertAsRefSelf_Routes6SliceRoute6Inst := Array.Insts.CoreConvertAsRefSlice routes.Route6 4#usize
  coreconvertAsMutSelf_Routes6SliceRoute6Inst := Array.Insts.CoreConvertAsMutSlice routes.Route6 4#usize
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
    reassembly_timeout_ms := 60000#u64
    any_ip := false }

/-- `192.0.2.1/24` (RFC 5737 TEST-NET-1). -/
def hostV4 : Cidr4 := { address := 3221225985#u32, «prefix» := 24#u8 }

/-- `2001:db8::1/64` (RFC 3849 documentation prefix). -/
def hostV6 : Cidr6 := { address := 42540766411282592856903984951653826561#u128, «prefix» := 64#u8 }

/-- Configured non-reassembling `Ip` host over `arrayMem`. -/
def hostIp : Ip Unit
    (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
    (Std.Array routes.Route4 4#usize) (Std.Array routes.Route6 4#usize)
    (Std.Array reasm.Slot 4#usize) (Std.Array U8 0#usize)
    (Std.Array icmp.Message 2#usize) (Std.Array U8 2560#usize) :=
  { host :=
      { config := hostCfg
        v4 := Std.Array.make 4#usize [hostV4, NO_CIDR4, NO_CIDR4, NO_CIDR4]
        v4_len := 1#usize
        v6 := Std.Array.make 4#usize [hostV6, NO_CIDR6, NO_CIDR6, NO_CIDR6]
        v6_len := 1#usize
        routes4 := Std.Array.repeat 4#usize routes.NO_ROUTE4
        routes4_len := 0#usize
        routes6 := Std.Array.repeat 4#usize routes.NO_ROUTE6
        routes6_len := 0#usize
        now := 0#u64
        last4 := (0#u32, none)
        last4_until := core.num.U64.MAX
        last6 := (0#u128, 0#u128, none)
        last6_until := core.num.U64.MAX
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
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, rfl, rfl, rfl, by simp only [hostIp]; scalar_tac,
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
    have h := IpLayerHost.route4_spec arrayMem hostIp.host _ rfl (by decide) rfl
      (fun _ _ h => by cases h) 3221225986#u32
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
    Std.Array routes.Route4 4#usize, Std.Array routes.Route6 4#usize,
    Std.Array reasm.Slot 4#usize, Std.Array U8 0#usize,
    Std.Array icmp.Message 2#usize, Std.Array U8 2560#usize,
    arrayMem, hostCfg, [hostV4], [hostV6], hostIp,
    host_mem_ok, host_cfg_ok, host_init_ok, trivial⟩)
  (mutant Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap :=
    fun {M A4 A6 R4 R6 Sl Re Ms Mb} _ s _ _ out => ok (s, out))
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
  (pin := 9650821681257426489)

/-! ## Static CIDR routing, `any_ip`, RFC 6724 IPv6 source selection, and IPv4 source selection

Each `#rfc_acceptance` below uses a behavioral mutant implementing a realistic
bug class (first-match instead of LPM, ignoring route expiry, ignoring `any_ip`,
skipping own-address check on gateway, skipping RFC 6724 Rule 2 scope matching,
and skipping IPv4 connected-prefix matching). -/

private def slOf {α : Type} (l : List α) (h : l.length ≤ 4294967295 := by decide) : Slice α :=
  Slice.from l (by have := h; scalar_tac)

private def r4Ex : Slice routes.Route4 :=
  slOf [
    { «prefix» := 167772160#u32, prefix_len := 8#u8, gateway := 167772161#u32, expires_at := 100#u64 },
    { «prefix» := 167838208#u32, prefix_len := 24#u8, gateway := 167838209#u32, expires_at := 100#u64 }
  ]

private def r6Ex : Slice routes.Route6 :=
  slOf [{ «prefix» := 42540766411282592856903984951653826560#u128, prefix_len := 32#u8,
          gateway := 42540766411282592856903984951653826561#u128, expires_at := 50#u64 }]

private def r6ForeignEx : Slice routes.Route6 :=
  slOf [{ «prefix» := 42540766411282592856903984951653826560#u128, prefix_len := 32#u8,
          gateway := 42540766411282592856903984951653826713#u128, expires_at := 100#u64 }]

private def c4Ex : Slice Cidr4 :=
  slOf [
    { address := 167772161#u32, «prefix» := 24#u8 },
    { address := 3221225985#u32, «prefix» := 24#u8 }
  ]

private def c6Ex : Slice Cidr6 :=
  slOf [
    { address := 338288524927261089654018896841347694593#u128, «prefix» := 64#u8 }, -- fe80::1/64
    { address := 42540766411282592856903984951653826561#u128, «prefix» := 64#u8 }   -- 2001:db8::1/64
  ]

private def idAsRef (α : Type) : core.convert.AsRef (Slice α) (Slice α) :=
  { as_ref := fun s => ok s }

private def idAsMut (α : Type) : core.convert.AsMut (Slice α) (Slice α) :=
  { as_mut := fun s => ok (s, fun s' => s') }

private def testMem :
    memory.Memory Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
      (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) :=
  { coreconvertAsRefSelf_Addresses4SliceCidr4Inst := idAsRef _
    coreconvertAsMutSelf_Addresses4SliceCidr4Inst := idAsMut _
    coreconvertAsRefSelf_Addresses6SliceCidr6Inst := idAsRef _
    coreconvertAsMutSelf_Addresses6SliceCidr6Inst := idAsMut _
    coreconvertAsRefSelf_Routes4SliceRoute4Inst := idAsRef _
    coreconvertAsMutSelf_Routes4SliceRoute4Inst := idAsMut _
    coreconvertAsRefSelf_Routes6SliceRoute6Inst := idAsRef _
    coreconvertAsMutSelf_Routes6SliceRoute6Inst := idAsMut _
    coreconvertAsRefSelf_SlotsSliceSlotInst := idAsRef _
    coreconvertAsMutSelf_SlotsSliceSlotInst := idAsMut _
    coreconvertAsRefSelf_ReassemblySliceU8Inst := idAsRef _
    coreconvertAsMutSelf_ReassemblySliceU8Inst := idAsMut _
    coreconvertAsRefSelf_MessagesSliceMessageInst := idAsRef _
    coreconvertAsMutSelf_MessagesSliceMessageInst := idAsMut _
    coreconvertAsRefSelf_MessageBytesSliceU8Inst := idAsRef _
    coreconvertAsMutSelf_MessageBytesSliceU8Inst := idAsMut _ }

private def mkTestHost (anyIp : Bool) (r6 : Slice routes.Route6) :
    Host Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
      (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) :=
  { config := { gateway4 := 0#u32, gateway6 := 0#u128, hop_limit := 64#u8, mtu := 1280#usize,
                reassembly_timeout_ms := 60000#u64, any_ip := anyIp }
    v4 := c4Ex, v4_len := 2#usize
    v6 := c6Ex, v6_len := 2#usize
    routes4 := r4Ex, routes4_len := 2#usize
    routes6 := r6, routes6_len := 1#usize
    now := 0#u64
    last4 := (0#u32, none), last4_until := 0#u64
    last6 := (0#u128, 0#u128, none), last6_until := 0#u64
    identification := 0#u16
    limit := { tokens := 0#u64, last := 0#u64 }
    icmp := { queue := slOf [], bytes := slOf [], count := 0#usize, size := 0#usize, start := 0#usize, len := 0#usize }
    payload_max := (1260#u32, 1240#u32) }

-- Behavioral mutant 1: returns the FIRST active matching IPv4 route instead of
-- the longest-prefix match.
private def firstMatch4List (dst : U32) (now : U64) : List routes.Route4 → Option U32
  | [] => none
  | r :: rs =>
    if r.expires_at.val > now.val ∧ r.prefix_len.val ≤ 32 ∧ r.gateway ≠ 0#u32 ∧
       (r.«prefix».bv &&& FictionetSpec.Ip.cidrMask4 r.prefix_len.val) =
         (dst.bv &&& FictionetSpec.Ip.cidrMask4 r.prefix_len.val)
    then some r.gateway
    else firstMatch4List dst now rs

-- RFC 4632 §5.1 / RFC 1812 §5.2.4.3: IPv4 longest-prefix match with expiry.
-- Refutes first-match mutant on `[10.0.0.0/8 -> 10.0.0.1, 10.1.2.0/24 -> 10.1.2.1]`
-- for `dst = 10.1.2.5`, where LPM requires prefix length 24 (`10.1.2.1`), not 8.
#rfc_acceptance IpLayerRoutes.lookup4_rfc
  (witness := ⟨r4Ex, 2#usize, 167838213#u32, 0#u64, trivial⟩)
  (mutant routes.lookup4 := fun s len dst now =>
    ok (firstMatch4List dst now (s.val.take len.val)))
  (refutes := fun claim => by
    obtain ⟨res, hr, hlpm⟩ := claim r4Ex 2#usize 167838213#u32 0#u64
    dsimp only at hr
    have hval : firstMatch4List 167838213#u32 0#u64 (r4Ex.val.take (2#usize).val) = some 167772161#u32 := by
      decide
    rw [hval, Result.ok.injEq] at hr; subst hr
    obtain ⟨r, hr_mem, _, hgw, hmax⟩ := hlpm
    simp [r4Ex, slOf, Slice.from_val] at hr_mem
    rcases hr_mem with rfl | rfl
    · have h24 := hmax ⟨(167838208#u32).bv, 24, (167838209#u32).bv, 100⟩
        (by simp [r4Ex, slOf, Slice.from_val])
        ⟨by decide, by decide, by decide, by decide⟩
      revert h24; decide
    · revert hgw; decide)
  (pin := 12824168643639065348)

-- Behavioral mutant 2: performs full LPM on IPv6 routes but ignores `expires_at`.
private def lpmIgnoreExpiry6List (dst : U128) : List routes.Route6 → Option (Nat × U128)
  | [] => none
  | r :: rs =>
    let tail := lpmIgnoreExpiry6List dst rs
    if r.prefix_len.val ≤ 128 ∧ r.gateway ≠ 0#u128 ∧
       (r.«prefix».bv &&& FictionetSpec.Ip.cidrMask6 r.prefix_len.val) =
         (dst.bv &&& FictionetSpec.Ip.cidrMask6 r.prefix_len.val) then
      match tail with
      | none => some (r.prefix_len.val, r.gateway)
      | some (bl, bg) => if r.prefix_len.val ≥ bl then some (r.prefix_len.val, r.gateway) else some (bl, bg)
    else tail

-- RFC 4632 §5.1: IPv6 longest-prefix match with expiry.
-- Refutes ignore-expiry LPM mutant on an expired matching route (`expires_at = 50`,
-- `now = 100`) where `LongestPrefixRoute6` requires `none`.
#rfc_acceptance IpLayerRoutes.lookup6_rfc
  (witness := ⟨r6Ex, 1#usize, 42540766411282592856903984951653826562#u128, 0#u64, trivial⟩)
  (mutant routes.lookup6 := fun s len dst _ =>
    ok ((lpmIgnoreExpiry6List dst (s.val.take len.val)).map Prod.snd))
  (refutes := fun claim => by
    obtain ⟨res, hr, hlpm⟩ := claim r6Ex 1#usize 42540766411282592856903984951653826562#u128 100#u64
    dsimp only at hr
    have hval : (lpmIgnoreExpiry6List 42540766411282592856903984951653826562#u128
        (r6Ex.val.take (1#usize).val)).map Prod.snd = some 42540766411282592856903984951653826561#u128 := by
      decide
    rw [hval, Result.ok.injEq] at hr; subst hr
    obtain ⟨r, hr_mem, hmatch, _, _⟩ := hlpm
    simp [r6Ex, slOf, Slice.from_val] at hr_mem
    subst hr_mem
    have hexp := hmatch.1
    revert hexp; decide)
  (pin := 4588625135144574130)

-- Behavioral mutant 3: performs full unicast + LPM + own-gateway check but
-- ignores `self.config.any_ip` (accepts routed unicast even when `any_ip = false`).
private def anyIp4IgnoreFlagBool (now : U64) (s4 : List Cidr4) (sr4 : List routes.Route4) (dst : U32) : Bool :=
  if dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14 then
    let best := sr4.foldl (fun (acc : Option (Nat × U32)) (r : routes.Route4) =>
      if r.expires_at.val > now.val ∧ r.prefix_len.val ≤ 32 ∧ r.gateway ≠ 0#u32 ∧
         (r.«prefix».bv &&& FictionetSpec.Ip.cidrMask4 r.prefix_len.val) =
           (dst.bv &&& FictionetSpec.Ip.cidrMask4 r.prefix_len.val) then
        match acc with
        | none => some (r.prefix_len.val, r.gateway)
        | some (bl, bg) => if r.prefix_len.val > bl then some (r.prefix_len.val, r.gateway) else some (bl, bg)
      else acc) none
    match best with
    | none => false
    | some (_, gw) => s4.any (fun c => c.address == gw)
  else false

private def anyIp4IgnoreFlag {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) (dst : U32) : Result Bool := do
  let sr4 ← mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4
  let s4 ← mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4
  ok (anyIp4IgnoreFlagBool h.now (s4.val.take h.v4_len.val) (sr4.val.take h.routes4_len.val) dst)

-- RFC 1122 §3.2.1.3 + static route `any_ip` acceptance for IPv4 unicast.
-- Refutes ignore-`any_ip` mutant when `any_ip = false` on a valid unicast
-- destination whose route points to an own address.
#rfc_acceptance IpLayerRoutes.any_ip_ours4_rfc
  (witness := ⟨Unit, Slice Cidr4, Slice Cidr6, Slice routes.Route4, Slice routes.Route6,
    Slice reasm.Slot, Slice U8, Slice icmp.Message, Slice U8,
    testMem, mkTestHost true r6Ex, c4Ex, r4Ex, rfl, rfl,
    by simp [mkTestHost, c4Ex, slOf, Slice.length, Slice.from_val],
    167772162#u32, trivial⟩)
  (mutant v4.Host.any_ip_ours4 := fun {M A4 A6 R4 R6 Sl Re Ms Mb} mem h dst =>
    anyIp4IgnoreFlag mem h dst)
  (refutes := fun claim => by
    let hOff := mkTestHost false r6Ex
    obtain ⟨b, hb, hacc⟩ := claim testMem hOff c4Ex r4Ex rfl rfl
      (by simp [hOff, mkTestHost, c4Ex, slOf, Slice.length, Slice.from_val])
      167772162#u32
    dsimp only at hb
    have hres : anyIp4IgnoreFlag testMem hOff 167772162#u32 = ok true := by
      unfold anyIp4IgnoreFlag
      have h1 : testMem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref hOff.routes4 = ok r4Ex := rfl
      have h2 : testMem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref hOff.v4 = ok c4Ex := rfl
      rw [h1, bind_ok, h2, bind_ok]
      have hbt : anyIp4IgnoreFlagBool hOff.now (c4Ex.val.take hOff.v4_len.val)
          (r4Ex.val.take hOff.routes4_len.val) 167772162#u32 = true := by decide
      rw [hbt]
    rw [hres, Result.ok.injEq] at hb; subst hb
    have ha := (hacc.1 rfl).1
    exact Bool.noConfusion ha)
  (pin := 6664197365937870774)

-- Behavioral mutant 4: checks `any_ip`, IPv6 unicast validity, and active route
-- match, but skips verifying that the route gateway is one of this node's own
-- IPv6 addresses.
private def anyIp6SkipHoldsBool (anyIp : Bool) (now : U64) (sr6 : List routes.Route6) (dst : U128) : Bool :=
  if anyIp = true ∧ dst ≠ 0#u128 ∧ dst ≠ 1#u128 ∧ dst.val / 2 ^ 120 ≠ 255 then
    sr6.any (fun (r : routes.Route6) =>
      decide (r.expires_at.val > now.val ∧ r.prefix_len.val ≤ 128 ∧ r.gateway ≠ 0#u128 ∧
        (r.«prefix».bv &&& FictionetSpec.Ip.cidrMask6 r.prefix_len.val) =
          (dst.bv &&& FictionetSpec.Ip.cidrMask6 r.prefix_len.val)))
  else false

private def anyIp6SkipHolds {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) (dst : U128) : Result Bool := do
  let sr6 ← mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref h.routes6
  ok (anyIp6SkipHoldsBool h.config.any_ip h.now (sr6.val.take h.routes6_len.val) dst)

-- RFC 1122 §3.2.1.3 + static route `any_ip` acceptance for IPv6 unicast.
-- Refutes skip-`holds6` mutant when the matching route points to a foreign
-- gateway (`2001:db8::99`).
#rfc_acceptance IpLayerRoutes.any_ip_ours6_rfc
  (witness := ⟨Unit, Slice Cidr4, Slice Cidr6, Slice routes.Route4, Slice routes.Route6,
    Slice reasm.Slot, Slice U8, Slice icmp.Message, Slice U8,
    testMem, mkTestHost true r6Ex, c6Ex, r6Ex, rfl, rfl,
    by simp [mkTestHost, c6Ex, slOf, Slice.length, Slice.from_val],
    42540766411282592856903984951653826562#u128, trivial⟩)
  (mutant v6.Host.any_ip_ours6 := fun {M A4 A6 R4 R6 Sl Re Ms Mb} mem h dst =>
    anyIp6SkipHolds mem h dst)
  (refutes := fun claim => by
    let hFor := mkTestHost true r6ForeignEx
    obtain ⟨b, hb, hacc⟩ := claim testMem hFor c6Ex r6ForeignEx rfl rfl
      (by simp [hFor, mkTestHost, c6Ex, slOf, Slice.length, Slice.from_val])
      42540766411282592856903984951653826562#u128
    dsimp only at hb
    have hres : anyIp6SkipHolds testMem hFor 42540766411282592856903984951653826562#u128 = ok true := by
      unfold anyIp6SkipHolds
      have h1 : testMem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref hFor.routes6 = ok r6ForeignEx := rfl
      rw [h1, bind_ok]
      have hbt : anyIp6SkipHoldsBool hFor.config.any_ip hFor.now
          (r6ForeignEx.val.take hFor.routes6_len.val) 42540766411282592856903984951653826562#u128 = true := by
        decide
      rw [hbt]
    rw [hres, Result.ok.injEq] at hb; subst hb
    obtain ⟨_, _, gw, hgw_lpm, hgw_own⟩ := hacc.1 rfl
    obtain ⟨r, hr_mem, _, hgw_eq, _⟩ := hgw_lpm
    simp [hFor, mkTestHost, r6ForeignEx, slOf, Slice.from_val] at hr_mem
    subst hr_mem
    rw [← hgw_eq] at hgw_own
    simp [c6Ex, hFor, mkTestHost, slOf, Slice.from_val] at hgw_own)
  (pin := 8343336256062400322)

-- Behavioral mutant 5: validates IPv6 candidates and checks RFC 6724 Rule 1
-- (same address), but skips Rule 2 (scope matching) and picks the first valid
-- candidate instead.
private def firstValid6 (dst : U128) (cs : List Cidr6) : Option U128 :=
  let valid := cs.filter (fun c =>
    c.«prefix».val ≤ 128 ∧ c.address ≠ 0#u128 ∧ c.address ≠ 1#u128 ∧ c.address.val / 2 ^ 120 ≠ 255)
  match valid.find? (fun c => c.address == dst) with
  | some c => some c.address
  | none => valid.head?.map (·.address)

-- RFC 6724 §5 (Rules 1, 2, 8): IPv6 source address selection.
-- Refutes skip-Rule-2 mutant on `[fe80::1/64, 2001:db8::1/64]` for global
-- destination `2001:db8::2`, where Rule 2 requires preferring global `2001:db8::1`
-- over link-local `fe80::1`.
#rfc_acceptance IpLayerRoutes.select_source6_rfc
  (witness := ⟨c6Ex, 2#usize, 42540766411282592856903984951653826562#u128, trivial⟩)
  (mutant routes.select_source6 := fun s len dst =>
    ok (firstValid6 dst (s.val.take len.val)))
  (refutes := fun claim => by
    obtain ⟨res, hr, hsel⟩ := claim c6Ex 2#usize 42540766411282592856903984951653826562#u128
    dsimp only at hr
    have hval : firstValid6 42540766411282592856903984951653826562#u128 (c6Ex.val.take (2#usize).val) =
        some 338288524927261089654018896841347694593#u128 := by
      decide
    rw [hval, Result.ok.injEq] at hr; subst hr
    obtain ⟨c, hc_mem, _, hca, hmax⟩ := hsel
    simp [c6Ex, slOf, Slice.from_val] at hc_mem
    rcases hc_mem with rfl | rfl
    · have hnp := hmax ⟨(42540766411282592856903984951653826561#u128).bv, 64⟩
        (by simp [c6Ex, slOf, Slice.from_val])
        ⟨by decide, by decide⟩
      apply hnp
      unfold FictionetSpec.Ip.Rfc6724Prefer6
      decide
    · revert hca; decide)
  (pin := 8866743783161092637)

-- Behavioral mutant 6: validates IPv4 candidates and checks exact match, but
-- skips connected-prefix matching and returns the first valid unicast address.
private def firstValid4 (dst : U32) (cs : List Cidr4) : Option U32 :=
  let valid := cs.filter (fun c =>
    c.address.val / 2 ^ 24 ≠ 0 ∧ c.address.val / 2 ^ 24 ≠ 127 ∧ c.address.val / 2 ^ 28 < 14)
  match valid.find? (fun c => c.address == dst) with
  | some c => some c.address
  | none => valid.head?.map (·.address)

-- RFC 1122 §3.3.4.2: Multi-homed IPv4 source address selection.
-- Refutes skip-connected-prefix mutant on `[10.0.0.1/24, 192.0.2.1/24]` for
-- destination `192.0.2.5`, where `SourceSelect4` requires selecting `192.0.2.1`.
#rfc_acceptance IpLayerRoutes.select_source4_rfc
  (witness := ⟨c4Ex, 2#usize, 3221225989#u32, trivial⟩)
  (mutant routes.select_source4 := fun s len dst =>
    ok (firstValid4 dst (s.val.take len.val)))
  (refutes := fun claim => by
    obtain ⟨res, hr, hsel⟩ := claim c4Ex 2#usize 3221225989#u32
    dsimp only at hr
    have hval : firstValid4 3221225989#u32 (c4Ex.val.take (2#usize).val) = some 167772161#u32 := by
      decide
    rw [hval, Result.ok.injEq] at hr; subst hr
    obtain ⟨_, _, hpref⟩ := hsel
    have hnoexact : ¬ ∃ c ∈ (c4Ex.val.take (2#usize).val).map
        (fun c => (⟨c.address.bv, c.«prefix».val⟩ : FictionetSpec.Ip.Ip4Candidate)),
        FictionetSpec.Ip.validUnicast4 c.address ∧ c.address = (3221225989#u32).bv := by
      rintro ⟨c, hc, _, heq⟩
      simp [c4Ex, slOf, Slice.from_val] at hc
      rcases hc with rfl | rfl <;> (revert heq; decide)
    have hhaspref : ∃ c ∈ (c4Ex.val.take (2#usize).val).map
        (fun c => (⟨c.address.bv, c.«prefix».val⟩ : FictionetSpec.Ip.Ip4Candidate)),
        FictionetSpec.Ip.ip4PrefixMatches (3221225989#u32).bv c :=
      ⟨⟨(3221225985#u32).bv, 24⟩, by simp [c4Ex, slOf, Slice.from_val],
        ⟨⟨by decide, by decide, by decide⟩, by decide, by decide⟩⟩
    obtain ⟨c, hc_mem, hcm, hca, _⟩ := hpref hnoexact hhaspref
    simp [c4Ex, slOf, Slice.from_val] at hc_mem
    rcases hc_mem with rfl | rfl
    · exact absurd hcm.2.2 (by decide)
    · revert hca; decide)
  (pin := 3031260205718489124)

/-! ## IPv4 TX Fragmentation (RFC 791 section 3.2)

Behavioral mutant: computes the real fragment plan and copies the real slice,
but always passes `more_fragments := false` to `ipv4.write_fragment`. Refuted
on a 60-byte payload over MTU 68 (2 fragments: 48 B + 12 B), where RFC 791
section 3.2 requires fragment 0 to carry `MF = true`. -/

private def fragOutHdr : fictionet_proto_ip.ipv4.Outgoing :=
  { tos := 0#u8, identification := 1#u16, dont_fragment := false, ttl := 64#u8,
    protocol := 17#u8, source := 3221225985#u32, destination := 3221225986#u32 }

private def fragScratch68 : Slice U8 := slOf (List.replicate 68 0#u8) (by simp)

private def fragPay60 : Slice U8 := slOf (List.replicate 60 65#u8) (by simp)

private def fragOrigBuf80 : Slice U8 :=
  slOf (List.replicate 20 0#u8 ++ List.replicate 60 65#u8) (by simp)

private def txFragMutant (out : Slice U8) (header : fictionet_proto_ip.ipv4.Outgoing)
    (payload : Slice U8) (mtu index : Usize) : Result (Option Usize × Slice U8) := do
  if header.dont_fragment then ok (none, out)
  else
    let o ← tx_frag.plan_fragment (Slice.len payload) mtu index
    match o with
    | none => ok (none, out)
    | some plan =>
      let total ← fictionet_proto_ip.ipv4.HEADER_MIN + plan.data_len
      if Slice.len out < total then ok (none, out)
      else
        let chunk := (payload.val.drop plan.data_start.val).take plan.data_len.val
        let frameBytes := out.val.take 20 ++ chunk
        if hlen : frameBytes.length ≤ UScalar.cMax .Usize then
          let s3 : Slice U8 := Slice.from frameBytes (by
            have h32 : 4294967295 ≤ Usize.max := by scalar_tac
            have hcmax : UScalar.cMax .Usize = 4294967295 := by decide
            omega)
          -- BUG: always passes `more_fragments := false` instead of `plan.more_fragments`.
          let (b, s4) ← fictionet_proto_ip.ipv4.write_fragment s3 header false plan.offset_units
          let out2 : Slice U8 := Slice.from (out.val.setSlice! 0 s4.val)
            (by rw [List.length_setSlice!]; exact out.property)
          if b then ok (some total, out2) else ok (none, out2)
        else ok (none, out)

private theorem fragOrig_exists :
    ∃ orig : FictionetSpec.Ip.Ipv4Datagram,
      (∃ b, FictionetSpec.Ip.Ipv4Encodes orig b) ∧
      orig.header.df = false ∧ orig.header.mf = false ∧
      orig.header.fragmentOffset.toNat = 0 ∧
      orig.header.tos.toNat = fragOutHdr.tos.val ∧
      orig.header.identification.toNat = fragOutHdr.identification.val ∧
      orig.header.ttl.toNat = fragOutHdr.ttl.val ∧
      orig.header.protocol.toNat = fragOutHdr.protocol.val ∧
      orig.header.src.toNat = fragOutHdr.source.val ∧
      orig.header.dst.toNat = fragOutHdr.destination.val ∧
      orig.header.options = [] ∧
      orig.payload = List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) fragPay60.val := by
  obtain ⟨⟨b, out'⟩, _, hspec⟩ :=
    Ipv4Write.ok_of_spec (Ipv4Write.ipv4_header_write fragOrigBuf80 fragOutHdr)
  cases b with
  | false =>
    exact absurd ⟨by simp [fragOrigBuf80, slOf, Slice.length, Slice.from_val],
      by simp [fragOrigBuf80, slOf, Slice.length, Slice.from_val]⟩ hspec.2
  | true =>
    obtain ⟨_, _, _, _, d, henc, _, _, dtos, did, _, ddf, dmf, dfo, dttl, dproto, dsrc, ddst, dopts, dpay⟩ := hspec
    refine ⟨d, ⟨_, henc⟩, ddf, dmf, dfo, dtos, did, dttl, dproto, dsrc, ddst, dopts, ?_⟩
    rw [dpay, ← List.map_drop]
    simp [fragOrigBuf80, fragPay60, slOf, Slice.from_val]

#rfc_acceptance IpLayerTxFrag.tx_frag_rfc
  (witness :=
    let orig := Classical.choose fragOrig_exists
    let h := Classical.choose_spec fragOrig_exists
    ⟨fragScratch68, fragOutHdr, fragPay60, 68#usize, orig,
      rfl, by decide, by simp [fragPay60, slOf, Slice.length, Slice.from_val],
      by simp [fragScratch68, slOf, Slice.length, Slice.from_val],
      h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2, trivial⟩)
  (mutant tx_frag.write_fragment_at := txFragMutant)
  (refutes := fun claim => by
    obtain ⟨orig, henc, hdf, hmf, hoff, htos, hid, httl, hproto, hsrc, hdst, hopts, hpay⟩ :=
      fragOrig_exists
    obtain ⟨frags, hcalls, hfrag⟩ :=
      claim fragScratch68 fragOutHdr fragPay60 68#usize orig
        rfl (by decide) (by simp [fragPay60, slOf, Slice.length, Slice.from_val])
        (by simp [fragScratch68, slOf, Slice.length, Slice.from_val])
        henc hdf hmf hoff htos hid httl hproto hsrc hdst hopts hpay
    -- `Ipv4Fragmentation 68 orig frags` forces `frags.length ≥ 2` on a 60-byte payload!
    have hflen_ge2 : 2 ≤ frags.length := by
      cases frags with
      | nil => exact absurd rfl hfrag.2.1
      | cons f0 rest =>
        cases rest with
        | nil =>
          have hcat := hfrag.2.2.2.2.1
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, List.append_nil] at hcat
          have hf0 := hfrag.2.2.2.2.2 0 f0 rfl
          have hmtu68 : f0.header.totalLength.toNat ≤ 68 := hf0.2.2.2.2.2.2.1
          have htl_eq : f0.header.totalLength.toNat = f0.header.ihl.toNat * 4 + f0.payload.length :=
            hf0.2.2.2.2.2.2.2.1
          have hpay60 : f0.payload.length = 60 := by
            rw [hcat, hpay]; simp [fragPay60, slOf, Slice.from_val]
          obtain ⟨b0, hb0⟩ := hf0.1
          have hihl5 : 5 ≤ f0.header.ihl.toNat := by
            have hmean := hb0.2.2.2.2
            unfold FictionetSpec.Ip.ipv4Meaning at hmean
            dsimp only at hmean
            split at hmean
            · rename_i hge
              split at hmean
              · cases hmean
                have hlt16 : FictionetSpec.Ip.v4Ihl b0 < 16 := Nat.mod_lt _ (by decide)
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt16]
                exact hge.2.1
              · cases hmean
            · cases hmean
          omega
        | cons _ _ => simp
    have h0lt : 0 < frags.length := by omega
    obtain ⟨total, out', hfit, hcall0, htle, henc0⟩ := hcalls 0 h0lt
    have hmf_req : (frags[0]'h0lt).header.mf = true := by
      have hf0 := hfrag.2.2.2.2.2 0 (frags[0]'h0lt) (List.getElem?_eq_getElem h0lt)
      exact (hf0.2.2.2.2.1 (by omega)).1
    have hidx0 : UScalar.ofNat 0 hfit = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
    rw [hidx0] at hcall0
    have hmut_spec : txFragMutant fragScratch68 fragOutHdr fragPay60 68#usize 0#usize ⦃ res =>
        ∀ tot o', res = (some tot, o') → tot.val ≤ o'.length →
          ∃ d', FictionetSpec.Ip.Ipv4Encodes d' (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) (o'.val.take tot.val)) ∧
            d'.header.mf = false ⦄ := by
      unfold txFragMutant
      have hdf_f : fragOutHdr.dont_fragment = false := rfl
      simp only [hdf_f, Bool.false_eq_true, ↓reduceIte]
      have hplen_eq : (Slice.len fragPay60).val = 60 := by simp [fragPay60, slOf, Slice.from_val]
      step with IpLayerTxFrag.plan_fragment_spec (Slice.len fragPay60) 68#usize 0#usize
        (by decide) (by omega) (by rw [hplen_eq]; decide) as ⟨o, plan, ho, hstart, hoff8, hoffle, hdlen, _, hendle, _, _, hfit_p⟩
      rw [ho]
      have hmin : fictionet_proto_ip.ipv4.HEADER_MIN = 20#usize := by
        unfold fictionet_proto_ip.ipv4.HEADER_MIN; rfl
      rw [hmin]
      step as ⟨tot, htot⟩
      have hsc_len : (Slice.len fragScratch68).val = 68 := by simp [fragScratch68, slOf, Slice.from_val]
      have hnsh : ¬ Slice.len fragScratch68 < tot := by scalar_tac
      simp only [hnsh, ↓reduceIte]
      have hdlen_eq : plan.data_len.val = 48 := by
        rw [hdlen, hplen_eq]; decide
      have hstart_eq : plan.data_start.val = 0 := by rw [hstart]; rfl
      have hfb_len : (fragScratch68.val.take 20 ++ (fragPay60.val.drop plan.data_start.val).take plan.data_len.val).length = 68 := by
        simp [fragScratch68, fragPay60, slOf, Slice.from_val, hstart_eq, hdlen_eq]
      have hfit_fb : (fragScratch68.val.take 20 ++ (fragPay60.val.drop plan.data_start.val).take plan.data_len.val).length ≤
          UScalar.cMax .Usize := by rw [hfb_len]; decide
      simp only [hfit_fb, ↓reduceDIte]
      set s3 : Slice U8 := Slice.from (fragScratch68.val.take 20 ++
        (fragPay60.val.drop plan.data_start.val).take plan.data_len.val)
        (by
          have h32 : 4294967295 ≤ Usize.max := by scalar_tac
          omega)
      step with Ipv4WriteFrag.ipv4_fragment_write s3 fragOutHdr false plan.offset_units as ⟨b, s4, hwf⟩
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        intro _ _ hne; cases hne
      | true =>
        obtain ⟨_, _, _, _, _, hs4len, _, d', henc', _, _, _, _, _, _, dmf', _⟩ := hwf
        simp only [↓reduceIte, WP.spec_ok]
        intro tot' o' heq _
        injection heq with h1 h2; injection h1 with h1; subst h1; subst h2
        have hout2_take : (Slice.from (fragScratch68.val.setSlice! 0 s4.val)
            (by rw [List.length_setSlice!]; exact fragScratch68.property)).val.take tot.val = s4.val := by
          rw [Slice.from_val]
          have hs3l : s3.length = 68 := by show s3.val.length = 68; rw [Slice.from_val]; exact hfb_len
          have hs4v : s4.val.length = 68 := hs4len.trans hs3l
          have htot68 : tot.val = 68 := by omega
          have hfv : fragScratch68.val.length = 68 := by simp [fragScratch68, slOf, Slice.from_val]
          rw [Ipv4Write.setSlice_wr _ _ _ (by omega), Ipv4Write.wr_zero,
            htot68, List.take_left' hs4v]
        rw [hout2_take]
        exact ⟨d', henc', dmf'⟩
    rw [hcall0, WP.spec_ok] at hmut_spec
    obtain ⟨d', henc', dmf'⟩ := hmut_spec total out' rfl htle
    have hm1 := henc0.2.2.2.2
    have hm2 := henc'.2.2.2.2
    rw [hm1, Option.some.injEq] at hm2
    rw [hm2, dmf'] at hmf_req
    exact Bool.noConfusion hmf_req)
  (pin := 12837191417883432582)

#rfc_coverage (spec := IpProtoSpec, IpRoutingSpec)
  FictionetSpec.Ip.EcnReassembly => IpLayerReassemble.ecn_rfc
  FictionetSpec.Ip.Ipv4Fragmentation => IpLayerTxFrag.tx_frag_rfc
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
  FictionetSpec.Ip.LongestPrefixRoute4 => IpLayerRoutes.lookup4_rfc
  FictionetSpec.Ip.LongestPrefixRoute6 => IpLayerRoutes.lookup6_rfc
  FictionetSpec.Ip.AnyIpAccepts4 => IpLayerRoutes.any_ip_ours4_rfc
  FictionetSpec.Ip.AnyIpAccepts6 => IpLayerRoutes.any_ip_ours6_rfc
  FictionetSpec.Ip.Rfc6724SourceSelect6 => IpLayerRoutes.select_source6_rfc
  FictionetSpec.Ip.SourceSelect4 => IpLayerRoutes.select_source4_rfc
  FictionetSpec.Ip.routeMatches4 => not covered
  FictionetSpec.Ip.routeMatches6 => not covered
  FictionetSpec.Ip.validUnicast4 => not covered
  FictionetSpec.Ip.validUnicast6 => not covered
  FictionetSpec.Ip.rfc6724CandidateValid6 => not covered
  FictionetSpec.Ip.Rfc6724Prefer6 => not covered
  FictionetSpec.Ip.ip4PrefixMatches => not covered

end IpLayerAcceptance

/-! The shape of the top theorem (`#stack_shape`, checks B and C of
`crm/ideas/stack-acceptance-proposal-fable-20261123.md`): refused, with
every reason. `#guard_msgs` fails this file if a reason changes. -/

/--
error: #stack_shape IpLayerTop.ip_meets_rfc refused:
B1 (hypotheses): no hypothesis is the constructor's answer `new cfg = ok (some s₀)` of a function of an Aeneas translation on binders, so the start state is assumed, not built
B1 (hypotheses): hmem names [mem] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: (∀ (a : A4), ∃ s, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref a = ok s) ∧ (∀ (a : A6), ∃ s, mem.coreconvert …
B1 (hypotheses): hcfg names [c, e4, e6] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: ↑c.mtu = 1280 ∧ 0 < ↑c.hop_limit ∧ (∀ e ∈ e4, ↑e.prefix ≤ 32 ∧ ↑e.address / 16777216 ≠ 0 ∧ ↑e.address / 16777216 ≠ 127 ∧ …
B1 (hypotheses): hinit names [mem, c, e4, e6, s₀] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: s₀.host.config = c ∧ s₀.host.payload_max = (1260#u32, 1240#u32) ∧ (∃ s4, mem.coreconvertAsRefSelf_Addresses4SliceCidr4In …
B2 (a configuration the constructor accepts): no theorem is named in `(starts := …)` that the constructor accepts the default configuration
C1 (form): the conclusion is not `∃ Rel, Rel s₀ [] [] ∧ F …` with F one of [Machines.Calls.MeetsRfc, Machines.Calls.StackMeetsRfc]: it is written by hand, with 19 antecedents of its own
   antecedent: fictionet_interface_packets.IpInput.casesOn b (fun a a_1 => (FictionetSpec.Ip.Host.WellFormed4 (List.map (fun x => { toBitVec := x.bv }) ↑a) ∧ Fiction …
   antecedent: a = fictionet_core.layer.Arrival.Up x
   antecedent: why = fictionet_core.layer.PairRefusal.Neither x ∨ ∃ pr d, x = fictionet_interface_datagrams.Up.Upward (fictionet_interface_datagrams.Upward.Transport …
-/
#guard_msgs in
#stack_shape IpLayerTop.ip_meets_rfc
