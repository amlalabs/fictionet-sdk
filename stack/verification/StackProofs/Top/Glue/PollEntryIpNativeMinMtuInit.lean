import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv
import StackProofs.Top.Glue.PollInitialIface
import IpLayer.Lemmas.LimitsValid
import IpLayer.Step.Build

/-! # Unconditional native `Ip.new` and `InterfaceOf.new` constructor readbacks

Proves direct initialization of `IpNativeEvolvedInv`, `ReasmV6Inv`, RFC 1122
section 3.3.2 reassembly capacity (`max 576 mtu ≤ data_max + 20`),
`IpPayloadFitsMtu`, and `IpEgressMtu` from `Stack::new`'s `Ip::new` +
`Ip::configured` and from `InterfaceOf::new` across all supported media
(IPv6-capable Ethernet, IPv6-disabled Ethernet, and Bare IP) with zero caller
MTU guard, automatically recovering `IpEvolvedInv` whenever `576 ≤ device_ip_mtu`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerBuild IpLayerLimitsValid
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeConstructors

variable {R MB : Usize}

private theorem ip_native_evolved_inv_of_stack_ip_new_core
    (mtu : Usize) (loopback : Bool) (limits : memory.Limits)
    (ip0 ipCfg : StackEffect.StackIp R MB)
    (hMtu68 : 68 ≤ mtu.val)
    (hValid : memory.limits_valid limits mtu = ok true)
    (hNew : Ip.new (ipMem R MB) (initStackIpConfig mtu loopback) limits
      (StackEffect.stackIpArenas R MB) = ok (some ip0))
    (hCfg : Ip.configured (ipMem R MB) ip0 = ok ipCfg) :
    let cfg := initStackIpConfig mtu loopback
    let s := { ipCfg with host := { ipCfg.host with six := { ipCfg.host.six with changes := 1#u64 } } }
    let q₀ := initialWholeState s.reasm.count.val s.host.icmp.count.val
      s.host.path_mtu_entries.1.val s.host.path_mtu_entries.2.val (some s.reasm.data_max.val)
      (RfcFormIpReading.ipSixOf 0#u128 [])
    IpNativeEvolvedInv cfg [] [] [] [] [] [] s q₀ ∧
      ReasmV6Inv (hostOf cfg [] [] [] []) [] ∧
      s.host.now = 0#u64 ∧
      0 < s.host.icmp.count.val ∧
      0 < s.reasm.count.val ∧
      max 576 mtu.val ≤ s.reasm.data_max.val + 20 := by
  intro cfg s q₀
  have hlaws : MemLaws (ipMem R MB) := StackDriven.ipMem_laws (R := R) (MB := MB)
  obtain ⟨halfU, layout, dataPlusHdr, limOk⟩ := limits_valid_true.mp hValid
  have hMtuHi : cfg.mtu.val ≤ 65535 := by
    have : mtu.val ≤ LENGTH_MAX.val := limOk.mtuHi
    rw [IpEffect.LENGTH_MAX_eq] at this; exact this
  have h2usize : (2#usize : Usize).val = 2 := rfl
  have hmaxU : core.num.Usize.MAX.val = Usize.max := by
    unfold core.num.Usize.MAX; simp only [UScalar.ofNatCore_val_eq]
  obtain ⟨halfU', hhalfU', hhalfUv⟩ := Library.ok_of_spec
    (Usize.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide))
  rw [limOk.halfUsizeCall, Result.ok.injEq] at hhalfU'
  have hmsg_pos : 0 < limits.messages.val := by
    have : limits.messages.val ≠ 0 := fun e => limOk.messagesPos (UScalar.eq_of_val_eq (by rw [e]; rfl))
    omega
  have hmsg_half : limits.messages.val + limits.messages.val ≤ Usize.max := by
    have : limits.messages.val ≤ halfU.val := limOk.messagesBound
    rw [hhalfU', hhalfUv, hmaxU, h2usize] at this; omega
  have hmb_lo : cfg.mtu.val ≤ limits.message_bytes.val := limOk.msgBytesLo
  have hmb_hi : limits.message_bytes.val ≤ 65535 := by
    have : limits.message_bytes.val ≤ LENGTH_MAX.val := limOk.msgBytesHi
    rw [IpEffect.LENGTH_MAX_eq] at this; exact this
  have hslots_pos : 0 < limits.slots.val := by
    have : limits.slots.val ≠ 0 := fun e => limOk.slotsPos (UScalar.eq_of_val_eq (by rw [e]; rfl))
    omega
  have hroom : max cfg.mtu.val 576 ≤ layout.data_max.val + 20 := by
    have hfits : max mtu.val 576 ≤ dataPlusHdr.val := limOk.dataFits
    have h20 : (20#usize : Usize).val = 20 := rfl
    rw [usize_add_ok_val limOk.dataPlusHdrCall, IpEffect.v4_HEADER_eq, h20] at hfits
    exact hfits
  obtain ⟨lw, lay⟩ := (IpEffect.layout_effect limits layout).mp limOk.layoutCall
  have hneed_sl : layout.slots = limits.slots := lay.slotsEq
  have hneed_msg : layout.messages = limits.messages := lay.messagesEq
  have hneed_mbytes : layout.message_bytes = limits.message_bytes := lay.messageBytesEq
  have hneed_mb : layout.messages_bytes.val = limits.messages.val * limits.message_bytes.val :=
    usize_mul_ok_val lay.messagesBytesCall
  have hneed_dm_le : layout.data_max.val ≤ 65472 := lay.data_max_le
  have hneed_dm_mod : layout.data_max.val % 8 = 0 := lay.data_max_aligned
  have hneed_rb : layout.reassembly_bytes.val = limits.slots.val * slotBytesNat layout.data_max.val := by
    obtain ⟨sb, hsb, hsbv⟩ := slot_bytes_spec layout.data_max hneed_dm_le
    rw [lay.slotBytesCall, Result.ok.injEq] at hsb
    rw [usize_mul_ok_val lay.reassemblyBytesCall, hsb, hsbv]
  let arenas := StackEffect.stackIpArenas R MB
  have newRun := (IpEffect.ip_new_effect (ipMem R MB) cfg limits arenas (some ip0)).mp hNew
  generalize hmade : (some ip0 : Option (StackEffect.StackIp R MB)) = made at newRun
  cases newRun with
  | invalid _ => cases hmade
  | unfit _ _ _ => cases hmade
  | @created need owed hostState reasmState ip _ layoutCall fit icmpNew hostNew reasmNew hostEq
      reasmEq =>
  have hip : ip0 = ip := Option.some.inj hmade
  rw [← hip] at hostEq reasmEq
  have hneed : need = layout := by
    rw [limOk.layoutCall, Result.ok.injEq] at layoutCall; exact layoutCall.symm
  rw [hneed] at fit icmpNew reasmNew hostEq
  subst reasmEq
  cases (IpEffect.arenas_fit_effect (ipMem R MB) arenas layout true).mp fit with
  | @fits s4 s6 _ _ sl re ms mb cache4 cache6 ref4 _ ref6 _ _ _ _ _ refSl roomSl refRe roomRe refMs roomMs refMb
      roomMb refCache4 roomCache4 refCache6 roomCache6 =>
  have hssl_len : layout.slots.val ≤ sl.length := by have := roomSl; scalar_tac
  have hsre_len : layout.reassembly_bytes.val ≤ re.length := by have := roomRe; scalar_tac
  have hsms_len : layout.messages.val ≤ ms.length := by have := roomMs; scalar_tac
  have hsmb_len : layout.messages_bytes.val ≤ mb.length := by have := roomMb; scalar_tac
  obtain ⟨wI, rI⟩ :=
    (IpEffect.icmp_new_effect (ipMem R MB) arenas.messages arenas.message_bytes layout owed).mp icmpNew
  obtain ⟨backMs, hmutMs, hbackMs⟩ := hlaws.mutM arenas.messages ms refMs
  have hqueue := rI.queueMut.symm.trans hmutMs
  simp only [Result.ok.injEq, Prod.mk.injEq] at hqueue
  obtain ⟨hqs, hqb⟩ := hqueue
  obtain ⟨sms1, hfillMs, hsms1_len⟩ :=
    slice_fill_len icmp.Message.Insts.CoreCloneClone (fun _ => rfl) ms icmp.NO_MESSAGE
  have hqfill := rI.queueFill
  rw [hqs, hfillMs, Result.ok.injEq] at hqfill
  have howes0 : Owes (ipMem R MB) owed [] :=
    { count_pos := by rw [rI.countEq, hneed_msg]; exact hmsg_pos
      start_lt := by rw [rI.startEq, rI.countEq, hneed_msg]; exact hmsg_pos
      len_le := by rw [rI.lenEq]; simp
      arena_bound := by
        rw [rI.countEq, rI.sizeEq, hneed_msg, hneed_mbytes, ← hneed_mb]; scalar_tac
      size_le := by
        rw [rI.sizeEq, hneed_mbytes]
        exact Nat.le_trans hmb_hi (by simp [U32.max, U32.numBits])
      frames_len := by rw [rI.lenEq]; rfl
      slices := ⟨sms1, mb,
        { queue_ref := by rw [rI.queueEq, hqb, ← hqfill]; exact hbackMs sms1 hsms1_len
          bytes_ref := by rw [rI.bytesEq]; exact refMb
          message_room := by rw [rI.countEq, hsms1_len]; exact hsms_len
          byte_room := by
            rw [rI.countEq, rI.sizeEq, hneed_msg, hneed_mbytes, ← hneed_mb]; exact hsmb_len
          slots := fun _ hi => by simp at hi }⟩ }
  obtain ⟨wH, rH⟩ := (IpEffect.host_new_effect (ipMem R MB) cfg arenas.addresses4 arenas.addresses6
    arenas.routes4 arenas.routes6 owed (arenas.path_mtu4, arenas.path_mtu6) hostState).mp hostNew
  obtain ⟨hlim_new, hlimInv0⟩ := limitInv_new
  have hlimit : wH.limit = { tokens := 10#u64, last := 0#u64 } := by
    have := rH.limitCall.symm.trans hlim_new; rw [Result.ok.injEq] at this; exact this
  obtain ⟨back4, hmut4, hback4⟩ := hlaws.mut4 arenas.addresses4 s4 ref4
  have hv4 := rH.v4Mut.symm.trans hmut4; simp only [Result.ok.injEq, Prod.mk.injEq] at hv4
  obtain ⟨hv4s, hv4b⟩ := hv4
  obtain ⟨sa4', hfill4, hsa4'_len⟩ :=
    slice_fill_len Cidr4.Insts.CoreCloneClone (fun _ => rfl) s4 NO_CIDR4
  have hv4fill := rH.v4Fill; rw [hv4s, hfill4, Result.ok.injEq] at hv4fill
  obtain ⟨back6, hmut6, hback6⟩ := hlaws.mut6 arenas.addresses6 s6 ref6
  have hv6 := rH.v6Mut.symm.trans hmut6; simp only [Result.ok.injEq, Prod.mk.injEq] at hv6
  obtain ⟨hv6s, hv6b⟩ := hv6
  obtain ⟨sa6', hfill6, hsa6'_len⟩ :=
    slice_fill_len Cidr6.Insts.CoreCloneClone (fun _ => rfl) s6 NO_CIDR6
  have hv6fill := rH.v6Fill; rw [hv6s, hfill6, Result.ok.injEq] at hv6fill
  obtain ⟨read4, backP4, law4⟩ := hlaws.lawP4.fields_at arenas.path_mtu4
  obtain ⟨read6, backP6, law6⟩ := hlaws.lawP6.fields_at arenas.path_mtu6
  have hcache4 := law4.ref_eq.symm.trans refCache4
  have hcache6 := law6.ref_eq.symm.trans refCache6
  simp only [Result.ok.injEq] at hcache4 hcache6
  subst read4 read6
  have hmutCache4 := rH.pmtu4Mut.symm.trans law4.mut_eq
  have hmutCache6 := rH.pmtu6Mut.symm.trans law6.mut_eq
  simp only [Result.ok.injEq, Prod.mk.injEq] at hmutCache4 hmutCache6
  obtain ⟨slice4, write4⟩ := hmutCache4
  obtain ⟨slice6, write6⟩ := hmutCache6
  obtain ⟨cache4Init, fill4, size4⟩ := slice_fill_len PathMtu4.Insts.CoreCloneClone
    (fun _ => rfl) cache4 NO_PMTU4
  obtain ⟨cache6Init, fill6, size6, empty6⟩ := Library.ok_of_spec
    (core.slice.Slice.fill.spec Pmtu6.Insts.CoreCloneClone cache6 NO_PMTU6
      (by change (ok NO_PMTU6 : Result Pmtu6) ⦃ e => e = NO_PMTU6 ⦄; simp))
  have cache4Eq := rH.pmtu4Fill; rw [slice4, fill4, Result.ok.injEq] at cache4Eq
  have cache6Eq := rH.pmtu6Fill; rw [slice6, fill6, Result.ok.injEq] at cache6Eq
  obtain ⟨r0, hnew0⟩ := reasm_new_spec (ipMem R MB) ⟨hlaws.lawSl, hlaws.lawRe⟩
    arenas.reassembly arenas.slots layout hneed_dm_le hneed_dm_mod ⟨sl, refSl, hssl_len⟩
    ⟨re, refRe, by rw [hneed_sl, ← hneed_rb]; exact hsre_len⟩ (hostOf cfg [] [] [] [])
  have hr0 : ip0.reasm = r0 := Result.ok_injective (reasmNew.symm.trans hnew0.ok_eq)
  obtain ⟨wC, rC⟩ := (IpEffect.configured_effect (ipMem R MB) ip0 ipCfg).mp hCfg
  obtain ⟨prior4, configuredBack4, configured4⟩ := hlaws.lawP4.fields_at ip0.host.pmtu4
  have configuredArena := rC.cacheMut.symm.trans configured4.mut_eq
  simp only [Result.ok.injEq, Prod.mk.injEq] at configuredArena
  obtain ⟨configuredRead, configuredWrite⟩ := configuredArena
  have keptArena4 : ip0.host.pmtu4 = backP4 cache4Init := by
    rw [hostEq, rH.outEq]; dsimp only [IpEffect.hostNewState]; rw [write4, ← cache4Eq]
  have keptArena6 : ip0.host.pmtu6 = backP6 cache6Init := by
    rw [hostEq, rH.outEq]; dsimp only [IpEffect.hostNewState]; rw [write6, ← cache6Eq]
  have priorSize : prior4.length = cache4.length := by
    have same := configured4.ref_eq
    rw [keptArena4, law4.back_ref cache4Init size4, Result.ok.injEq] at same
    rw [← same, size4]
  obtain ⟨cleared4, clear4, clearedSize, empty4⟩ := Library.ok_of_spec
    (core.slice.Slice.fill.spec PathMtu4.Insts.CoreCloneClone prior4 NO_PMTU4
      (by change (ok NO_PMTU4 : Result PathMtu4) ⦃ e => e = NO_PMTU4 ⦄; simp))
  have clearedEq := rC.cacheFill; rw [configuredRead, clear4, Result.ok.injEq] at clearedEq
  obtain ⟨m6, hm6, hm6v⟩ :=
    IpLayerPmtu.host_mtu6_spec (ipMem R MB) (IpEffect.clearedHost ip0.host (wC.back wC.cleared))
  have hmtu6 : wC.mtu6.val = cfg.mtu.val := by
    have hcall := rC.mtu6Call.symm.trans hm6; rw [Result.ok.injEq] at hcall
    rw [hcall, hm6v]; unfold IpLayerPmtu.hostMtu6
    simp only [IpEffect.clearedHost, hostEq, rH.outEq, IpEffect.hostNewState, ↓reduceIte]
  obtain ⟨p4, hp4, hp4v⟩ := Library.ok_of_spec (payload_limits_spec_ge_68 cfg.mtu hMtu68 hMtuHi)
  have hpay4 := rC.payload4Call
  rw [hostEq, rH.outEq] at hpay4; dsimp only [IpEffect.hostNewState] at hpay4
  rw [hp4, Result.ok.injEq] at hpay4
  obtain ⟨p6, hp6, hp6v⟩ := Library.ok_of_spec
    (payload_limits_spec_ge_68 wC.mtu6 (by rw [hmtu6]; exact hMtu68) (by rw [hmtu6]; exact hMtuHi))
  have hpay6 := rC.payload6Call; rw [hp6, Result.ok.injEq] at hpay6
  have hpay4Eq : wC.p4 = p4.1 := (congrArg Prod.fst hpay4).symm
  have hpay6Eq : wC.p6 = p6.2 := (congrArg Prod.snd hpay6).symm
  have hout := rC.outEq; dsimp only [IpEffect.clearedHost] at hout
  have hsEq : s = { ip0 with
      host := { IpEffect.hostNewState cfg owed wH with
        path_mtu_entries := layout.path_mtu_entries,
        address_limits := (layout.addresses4, layout.addresses6),
        route_limits := (layout.routes4, layout.routes6),
        last4 := (0#u32, none), last6 := (0#u128, 0#u128, none),
        last4_until := core.num.U64.MAX, last6_until := core.num.U64.MAX,
        redirect4_set := false, pmtu4 := wC.back wC.cleared, has_pmtu4 := false,
        payload_max := (p4.1, p6.2),
        six := { NO_CONFIGURED6 with gateway := cfg.gateway6, changes := 1#u64 } } } := by
    dsimp only [s]; rw [hout, hostEq, rH.outEq, hpay4Eq, hpay6Eq]; rfl
  have hcfgOk : NativeConfigOk cfg [] [] [] [] :=
    { mtu_ge := by simpa [cfg, initStackIpConfig] using hMtu68
      mtu_le := hMtuHi
      hop_limit_pos := by show 0 < (64#u8 : U8).val; decide
      reassembly_timeout_pos := by show 0 < (60000#u64 : U64).val; decide
      any_ip_off := rfl
      addrs4_ok := fun _ h => nomatch h
      addrs6_ok := fun _ h => nomatch h
      groups4_ok := fun _ h => nomatch h
      groups6_ok := fun _ h => nomatch h }
  have hDataRoom : max 576 mtu.val ≤ s.reasm.data_max.val + 20 := by
    rw [hsEq]; change max 576 mtu.val ≤ ip0.reasm.data_max.val + 20
    rw [hr0, hnew0.data_max_eq]
    have hroom' : max mtu.val 576 ≤ layout.data_max.val + 20 := hroom
    omega
  refine ⟨?_, (fun _ _ h => by cases h), by rw [hsEq]; rfl,
    by rw [hsEq]; show 0 < owed.count.val; rw [rI.countEq, hneed_msg]; exact hmsg_pos,
    by rw [hsEq]; show 0 < ip0.reasm.count.val; rw [hr0, hnew0.count_eq, hneed_sl]; exact hslots_pos,
    hDataRoom⟩
  exact
    { memLaws := hlaws
      cfgEq := by rw [hsEq]; rfl
      cfgOk := hcfgOk
      pmax := by
        refine { payload4 := by rw [hsEq]; exact hp4v.1, payload6 := ?_, mtu6_eq := ?_,
                 mtu6_floor := Nat.min_le_left _ _, mtu6_le := le_rfl }
        · rw [hsEq]; change p6.2.val = min (cfg.mtu.val - 40) 65535
          rw [Nat.min_eq_left (by omega), ← hmtu6]; exact hp6v.2
        · rw [hsEq]; unfold IpLayerPmtu.hostMtu6; simp [hostOf, RfcFormIpReading.ipHostOf]; rfl
      addr4 := by
        rw [hsEq]; refine ⟨sa4', ?_, Nat.zero_le _, rfl⟩
        show (ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref (wH.v4Back wH.v4Filled) = ok sa4'
        rw [hv4b, ← hv4fill]; exact hback4 sa4' hsa4'_len
      addr6 := by
        rw [hsEq]; refine ⟨sa6', ?_, Nat.zero_le _, rfl⟩
        show (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref (wH.v6Back wH.v6Filled) = ok sa6'
        rw [hv6b, ← hv6fill]; exact hback6 sa6' hsa6'_len
      groups4Len := by rw [hsEq]; show (0#usize : Usize).val ≤ 8; decide
      groups4Take := by rw [hsEq]; rfl
      groups6Len := by rw [hsEq]; show (0#usize : Usize).val ≤ 8; decide
      groups6Take := by rw [hsEq]; rfl
      last4 := fun _ _ h => by rw [hsEq] at h; cases h
      last4Redir := fun h => by rw [hsEq] at h; cases h
      redirGateway := fun h => by rw [hsEq] at h; cases h
      routeCache := IpConfiguredRouteCache.of_cleared (by rw [hsEq]) (by rw [hsEq])
      reasm := ⟨hostOf cfg [] [] [] [], fun _ => rfl, by
        rw [hsEq]; show ReasmInv (ipMem R MB) _ ip0.reasm []; rw [hr0]; exact hnew0.inv⟩
      owed := by rw [hsEq]; exact howes0
      icmpCountHalf := by rw [hsEq]; show owed.count.val + owed.count.val ≤ Usize.max; rw [rI.countEq, hneed_msg]; exact hmsg_half
      icmpSizeMtu := by rw [hsEq]; show cfg.mtu.val ≤ owed.size.val; rw [rI.sizeEq, hneed_mbytes]; exact hmb_lo
      icmpSizeMax := by rw [hsEq]; show owed.size.val ≤ 65535; rw [rI.sizeEq, hneed_mbytes]; exact hmb_hi
      owedWire := fun _ h => nomatch h
      limit := by rw [hsEq]; show LimitInv wH.limit []; rw [hlimit]; exact hlimInv0
      limit4 := by rw [hsEq]; show wH.limit.tokens.val ≤ 10; rw [hlimit]; decide
      limitLeNow := by rw [hsEq]; show wH.limit.last.val ≤ (0#u64 : U64).val; rw [hlimit]
      nowBelowMax := by rw [hsEq]; show (0#u64 : U64).val < U64.max; simp [U64.max, U64.numBits]
      paths := by
        have hRedir : redirOf s.host = none := by rw [hsEq]; rfl
        rw [hRedir]
        exact pathsInv_initial cfg q₀.paths
          (initialWholeState_initial (slots := s.reasm.count.val) (ring := s.host.icmp.count.val)
            (by rw [hsEq]; show 0 < ip0.reasm.count.val; rw [hr0, hnew0.count_eq, hneed_sl]; exact hslots_pos)
            (by rw [hsEq]; show 0 < owed.count.val; rw [rI.countEq, hneed_msg]; exact hmsg_pos)).1
      ident4Valid := by rw [hsEq]; exact IpLayerId4.valid_new
      ident4Clock := by rw [hsEq]; exact IpLayerId4.TableAt.new _ _
      ident4Deadline := by rw [hsEq]; exact Nat.zero_le _
      sent4Ids := Ipv4IdHistory.empty (by simp [hostOf, RfcFormIpReading.ipHostOf])
      heldNone := rfl
      anyIpOff := rfl
      routes4Len := by rw [hsEq]; show (0#usize : Usize).val ≤ 8; decide
      routes4Take := by rw [hsEq]; show (wH.rt4Back wH.rt4Filled).val.take (0#usize : Usize).val = []; rfl
      routes6Len := by rw [hsEq]; show (0#usize : Usize).val ≤ 8; decide
      routes6Take := by rw [hsEq]; show (wH.rt6Back wH.rt6Filled).val.take (0#usize : Usize).val = []; rfl
      expiry6Min := by show 300000 ≤ PATH_MTU_EXPIRY_MS.val; unfold PATH_MTU_EXPIRY_MS; decide
      expiry4Min := by show 600000 ≤ PATH_MTU_EXPIRY_MS.val; unfold PATH_MTU_EXPIRY_MS; decide
      agedLe := Nat.zero_le _
      slotsFrozen := rfl
      ringFrozen := rfl
      dataRoom := by
        unfold FictionetSpec.Ip.Host.limit4 hostOf RfcFormIpReading.ipHostOf ipv4MinReassembly
        dsimp only
        have hMtuHi' : mtu.val ≤ 65535 := hMtuHi
        change min (max 576 mtu.val) 65535 ≤ s.reasm.data_max.val + 20
        omega
      reassemblyData4 := rfl
      sound := fun _ _ h => nomatch h
      v4Live := fun _ _ _ _ _ h => nomatch h
      pmtu := by
        dsimp only [q₀, initialWholeState]
        refine ⟨cache6Init, ?_, rfl, ?_, ?_⟩
        · refine ⟨?_, ?_, ?_⟩
          · rw [hsEq]; show (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref (wH.pmtu6Back wH.pmtu6Filled) = _
            rw [write6, ← cache6Eq]; exact law6.back_ref _ size6
          · rw [hsEq]; show layout.path_mtu_entries.2.val ≤ cache6Init.length
            rw [size6]; have := roomCache6; scalar_tac
          · intro _ row present
            have inArena := List.mem_of_mem_take present
            rw [empty6, List.mem_replicate] at inArena; simp [inArena.2, NO_PMTU6]
        · rw [empty6, List.take_replicate, IpLayerPmtu.pmtuPaths_held6_of_unlearned _
            (fun e he => by rw [List.mem_replicate] at he; rw [he.2]; simp [NO_PMTU6])]
          exact (pmtuPathsFrom_none _ 0).symm
        · rw [empty6, List.take_replicate]; exact tableOk_none _ _
      pmtu4 := by
        dsimp only [q₀, initialWholeState]
        refine ⟨cleared4, ?_, ?_, ?_, ?_⟩
        · refine ⟨?_, ?_, (by rw [hsEq]; intro h; cases h), ?_⟩
          · rw [hsEq]; show (ipMem R MB).coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst.as_ref (wC.back wC.cleared) = _
            rw [configuredWrite, ← clearedEq]; exact configured4.back_ref _ clearedSize
          · rw [hsEq]; show layout.path_mtu_entries.1.val ≤ cleared4.length
            rw [clearedSize, priorSize]; have := roomCache4; scalar_tac
          · intro _ row present
            have inArena := List.mem_of_mem_take present
            rw [empty4, List.mem_replicate] at inArena; simp [inArena.2, NO_PMTU4]
        · simp only [IpLayerPmtu.estimates4, IpLayerPmtu.ipv4CacheAtN, Pmtu4Cache.empty]
          congr 1 <;> funext index <;>
            simp only [empty4, List.take_replicate, List.getElem?_replicate, NO_PMTU4, Nat.lt_min] <;>
            split <;> simp
        · intro row present; rw [empty4, List.mem_replicate] at present; simp [present.2, NO_PMTU4]
        · refine IpLayerPmtu.times4_of_unlearned (fun row present => ?_)
          rw [empty4, List.mem_replicate] at present; simp [present.2, NO_PMTU4]
      acquiring4 := by rw [hsEq]; rfl
      sixLen := by rw [hsEq]; show NO_CONFIGURED6.len.val ≤ 8; unfold NO_CONFIGURED6; decide
      six := by
        rw [hsEq]
        exact IpLayerSix.sixRel_held6 (addrs6 := initEmptySlice Cidr6) (gw := 0#u128)
          (by decide)
          (by unfold NO_CONFIGURED6; rfl)
          (by unfold NO_CONFIGURED6; rfl)
          (by unfold NO_CONFIGURED6; rfl)
          (by unfold NO_CONFIGURED6; rfl)
          (by unfold NO_CONFIGURED6; rfl)
          (by unfold NO_CONFIGURED6; rfl)
      sixValid := by
        intro e h
        rw [hsEq] at h
        change e ∈ NO_CONFIGURED6.addresses.val.take NO_CONFIGURED6.len.val at h
        unfold NO_CONFIGURED6 at h
        simp at h
      holdNone := by rw [hsEq]; show ip0.reasm.holding = ip0.reasm.count; rw [hr0, hnew0.holding_eq, hnew0.count_eq] }

/-- Direct initialization of `IpNativeEvolvedInv` from `Stack::new`'s `Ip::new`
and `Ip::configured` with zero `576 ≤ mtu` assumption (only native `68 ≤ mtu`). -/
theorem ip_native_evolved_inv_of_stack_ip_new
    (mtu : Usize) (loopback : Bool) (limits : memory.Limits)
    (ip0 ipCfg : StackEffect.StackIp R MB)
    (hMtu68 : 68 ≤ mtu.val)
    (hValid : memory.limits_valid limits mtu = ok true)
    (hNew : Ip.new (ipMem R MB) (initStackIpConfig mtu loopback) limits
      (StackEffect.stackIpArenas R MB) = ok (some ip0))
    (hCfg : Ip.configured (ipMem R MB) ip0 = ok ipCfg) :
    let cfg := initStackIpConfig mtu loopback
    let s := { ipCfg with host := { ipCfg.host with six := { ipCfg.host.six with changes := 1#u64 } } }
    let q₀ := initialWholeState s.reasm.count.val s.host.icmp.count.val
      s.host.path_mtu_entries.1.val s.host.path_mtu_entries.2.val (some s.reasm.data_max.val)
      (RfcFormIpReading.ipSixOf 0#u128 [])
    IpNativeEvolvedInv cfg [] [] [] [] [] [] s q₀ ∧
      ReasmV6Inv (hostOf cfg [] [] [] []) [] ∧
      IpEgressMtu mtu s ∧
      max 576 mtu.val ≤ s.reasm.data_max.val + 20 ∧
      s.host.now = 0#u64 ∧
      0 < s.host.icmp.count.val ∧
      0 < s.reasm.count.val := by
  intro cfg s q₀
  obtain ⟨hInv, hV6, hNow, hIcmpPos, hSlotsPos, hRoom⟩ :=
    ip_native_evolved_inv_of_stack_ip_new_core mtu loopback limits ip0 ipCfg hMtu68 hValid hNew hCfg
  exact ⟨hInv, hV6, IpEgressMtu.of_nativeInv hInv (by rw [hInv.cfgEq]; rfl), hRoom,
    hNow, hIcmpPos, hSlotsPos⟩

/-- **Unconditional `InterfaceOf::new` native IP constructor readback** with
zero caller MTU guard across all media (IPv6-capable Ethernet, IPv6-disabled
Ethernet, and Bare IP):
* derives exact native link MTU bounds `68 ≤ s.cx.device_ip_mtu.val ≤ 65535`;
* derives exact RFC 1122 section 3.3.2 reassembly capacity `max 576 mtu ≤ data_max + 20`;
* derives `IpNativeEvolvedInv`, `ReasmV6Inv`, `IpPayloadFitsMtu`, and `IpEgressMtu`;
* derives `now = 0`, positive ICMP ring count, and positive reassembly slot count;
* automatically recovers full `IpEvolvedInv` whenever `576 ≤ s.cx.device_ip_mtu.val`
  (in particular unconditionally on IPv6-capable Ethernet and IPv6-capable Bare IP). -/
theorem ip_native_evolved_inv_of_iface_new {D : Type}
    (driver : device.Device D) (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource)
    (dev dev' : D) (now : time.Instant) (s : iface.InterfaceOf R MB)
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev')) :
    ∃ (mtu : Usize) (loopback : Bool),
      s.cx.device_ip_mtu.val = mtu.val ∧
      68 ≤ mtu.val ∧ mtu.val ≤ 65535 ∧
      max 576 mtu.val ≤ s.stack.ip.reasm.data_max.val + 20 ∧
      s.stack.ip.host.now = 0#u64 ∧
      0 < s.stack.ip.host.icmp.count.val ∧
      0 < s.stack.ip.reasm.count.val ∧
      IpPayloadFitsMtu s.stack.ip ∧
      IpEgressMtu mtu s.stack.ip ∧
      let cfg := initStackIpConfig mtu loopback
      let q₀ := initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
        s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
        (some s.stack.ip.reasm.data_max.val) (RfcFormIpReading.ipSixOf 0#u128 [])
      IpNativeEvolvedInv cfg [] [] [] [] [] [] s.stack.ip q₀ ∧
      ReasmV6Inv (hostOf cfg [] [] [] []) [] ∧
      (576 ≤ s.cx.device_ip_mtu.val → IpEvolvedInv cfg [] [] [] [] [] [] s.stack.ip q₀) := by
  have f := iface_new_initial_facts driver address linkSources ports dev dev' now s hNew
  obtain ⟨caps, medium, linkAddr, mtu, larenas, link0, limits, ip0, ipCfg,
      _, _, _, hLinkNew, _, _, _, hMtuVal, _, hLimValid, hIpNew, hIpCfg, hIpEq, _, _⟩ :=
    f.readback
  have hMtuBounds : 68 ≤ s.cx.device_ip_mtu.val ∧ s.cx.device_ip_mtu.val ≤ 65535 := by
    match LinkEffect.link_new_to_run linkMem fictionet_layer_link.memory.Config.DEFAULT
        larenas medium linkAddr linkSources s.cx.device_ip_mtu (some link0) hLinkNew with
    | .created (mtuMin := hLo) (mtuLe := hHi) .. => exact ⟨hLo, hHi⟩
  have hMtu68 : 68 ≤ mtu.val := by omega
  have hMtuHi : mtu.val ≤ 65535 := by omega
  obtain ⟨hInv, hV6, hEgress, hRoom, hNow, hIcmpPos, hSlotsPos⟩ :=
    ip_native_evolved_inv_of_stack_ip_new mtu caps.loopback limits ip0 ipCfg hMtu68 hLimValid hIpNew hIpCfg
  rw [← hIpEq] at hInv hEgress hRoom hNow hIcmpPos hSlotsPos
  refine ⟨mtu, caps.loopback, hMtuVal, hMtu68, hMtuHi, hRoom, hNow, hIcmpPos, hSlotsPos,
    hEgress.payload, hEgress, hInv, hV6,
    fun h576 => hInv.toEvolved (Or.inl (by show 576 ≤ mtu.val; rw [← hMtuVal]; exact h576))⟩

end NativeConstructors

#print axioms ip_native_evolved_inv_of_stack_ip_new
#print axioms ip_native_evolved_inv_of_iface_new

end StackGlue.Poll
