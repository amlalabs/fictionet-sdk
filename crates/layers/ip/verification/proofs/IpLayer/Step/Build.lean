import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Lemmas.Build
import IpLayer.Lemmas.BuildRoom
import IpLayer.Lemmas.V6.Reasm.ReasmNotAccOfDecodeErr
import IpLayer.Lemmas.SpecFields.Whole
import IpLayer.Effect.New
import IpLayer.Effect.HostNew
import IpLayer.Effect.IcmpNew
import IpLayer.Effect.Configured
import IpLayer.Effect.Constants
import IpLayer.Effect.MemoryLayout
import IpLayer.Effect.ArenasFit
import IpLayer.Lemmas.LayoutFits
import IpLayer.Lemmas.SpecFields.HostStep
import IpLayer.Effect.Held6
import IpLayer.Inv.SixBuild

/-! # IP layer initialization (`Ip.build`)

This file: `ip_build_spec`. It reads `Ip.build` and each call
it makes (`memory.layout`, `memory.Arenas.fit`, `icmp.Icmp.new`, `Host.new`, the four install loops,
`Ip.configured`) through their effect lemmas. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerBuild

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What `Ip.build` gives: the host it configures is `rfc/ip`'s host of the configuration, related to the
initial formal state, with nothing reassembled, owed, held or waiting, a clock at 0, and a reassembly
timeout at most half of `u64::MAX`. -/
structure IpBuilt
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (config : Config) (limits : memory.Limits)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (s₀ : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (g4' : List U32) (g6' : List U128) : Prop where
  host_eq : hostOf config addrs4.val ⟨addrs6.val, addrs6.val, []⟩ g4' g6' =
    RfcFormIpReading.ipHostOf config.gateway4 config.gateway6 config.hop_limit config.mtu
      config.reassembly_timeout_ms config.loopback
      (addrs4.val.map fun e => (e.address, e.«prefix»))
      (addrs6.val.map fun e => (e.address, e.«prefix»))
      groups4.val groups6.val
  inv : IpInv mem config addrs4.val ⟨addrs6.val, addrs6.val, []⟩ g4' g6' s₀
    { initialWholeState s₀.reasm.count.val s₀.host.icmp.most.val
        s₀.host.path_mtu_entries.1.val s₀.host.path_mtu_entries.2.val (some s₀.reasm.data_max.val)
        (RfcFormIpReading.ipSixOf config.gateway6 (addrs6.val.map fun e => (e.address, e.«prefix»))) with
      gateway4 := RfcFormIpReading.ipGateway4 config.gateway4, loopback := config.loopback,
      timeout4 := config.reassembly_timeout_ms.val }
  v6_inv : ReasmV6Inv (hostOf config addrs4.val ⟨addrs6.val, addrs6.val, []⟩ g4' g6') []
  now_zero : s₀.host.now = 0#u64
  want_max : s₀.host.want_wake = core.num.U64.MAX
  icmp_pos : 0 < s₀.host.icmp.most.val
  slots_eq : s₀.reasm.count = limits.slots
  slots_pos : 0 < s₀.reasm.count.val
  hold_none : s₀.reasm.holding = s₀.reasm.count
  /-- The reassembly timeout is one the IP layer takes (`RfcFormIpReading.reassemblyTimeoutOk`),
  the same range a call setting it is read against. -/
  timeout_ok : RfcFormIpReading.reassemblyTimeoutOk config.reassembly_timeout_ms.val = true
  /-- The counters start at zero, under the configured key. -/
  ident4_new : s₀.host.ident4 =
    ⟨EndpointsProofs.foldKey config.ipv4_id_key, Std.Array.repeat 64#usize 0#u16,
      Std.Array.repeat 64#usize 0#u64, 0#u64⟩
  groups4_any : ∀ x, g4'.any (fun g => decide (g = x)) = groups4.val.any (fun g => decide (g = x))
  groups6_any : ∀ x, g6'.any (fun g => decide (g = x)) = groups6.val.any (fun g => decide (g = x))

/-- Full initialization specification of `Ip.build` over arbitrary valid configurations. -/
theorem ip_build_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hlaws : MemLaws mem)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (s₀ : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (start : Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 = ok (some s₀)) :
    ∃ (g4' : List U32) (g6' : List U128),
      IpBuilt mem config limits addrs4 addrs6 groups4 groups6 s₀ g4' g6' := by
  cases (IpEffect.ip_build_effect mem config limits arenas addrs4 addrs6 groups4 groups6
    (some s₀)).mp start with
  | @built layout w ip0 ip1 ip2 ip3 ip4 _ ok1 ok2 ok3 checks addrsValid few6 new add4 add6 group4 group6
      six heldSix configured =>
  -- The configuration checks
  have h2u64 : (2#u64 : U64).val = 2 := rfl
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  obtain ⟨half64, hhalf64, hhalf64v⟩ := ok_of_spec
    (U64.div_spec (x := core.num.U64.MAX) (y := 2#u64) (by decide))
  rw [checks.halfU64Call, Result.ok.injEq] at hhalf64
  have hhop_pos : 0 < config.hop_limit.val := by
    have : config.hop_limit.val ≠ 0 :=
      fun e => checks.hopPos (UScalar.eq_of_val_eq (by rw [e]; rfl))
    omega
  have hto_pos : 0 < config.reassembly_timeout_ms.val := by
    have : config.reassembly_timeout_ms.val ≠ 0 :=
      fun e => checks.timeoutPos (UScalar.eq_of_val_eq (by rw [e]; rfl))
    omega
  have hto_half : config.reassembly_timeout_ms.val ≤ U64.max / 2 := by
    have : config.reassembly_timeout_ms.val ≤ w.halfU64.val := checks.timeoutBound
    rw [hhalf64, hhalf64v, hmax64, h2u64] at this; exact this
  have hmtu_lo : (if addrs6.val = [] then 576 else 1280) ≤ config.mtu.val := by
    rw [← IpEffect.buildMinMtu_val]; exact checks.mtuLo
  have hmtu_576 : 576 ≤ config.mtu.val := by split_ifs at hmtu_lo <;> omega
  have hmtu_hi : config.mtu.val ≤ 65535 := by
    have : config.mtu.val ≤ LENGTH_MAX.val := checks.mtuHi
    rw [IpEffect.LENGTH_MAX_eq] at this; exact this
  have h2usize : (2#usize : Usize).val = 2 := rfl
  have hmaxU : core.num.Usize.MAX.val = Usize.max := by
    unfold core.num.Usize.MAX; simp only [UScalar.ofNatCore_val_eq]
  obtain ⟨halfU, hhalfU, hhalfUv⟩ := ok_of_spec
    (Usize.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide))
  rw [checks.halfUsizeCall, Result.ok.injEq] at hhalfU
  have hmsg_pos : 0 < limits.messages.val := by
    have : limits.slots.val < limits.messages.val := checks.messagesPast
    omega
  have hmsg_half : limits.messages.val + limits.messages.val ≤ Usize.max := by
    have : limits.messages.val ≤ w.halfUsize.val := checks.messagesBound
    rw [hhalfU, hhalfUv, hmaxU, h2usize] at this; omega
  have hslots_pos : 0 < limits.slots.val := by
    have : limits.slots.val ≠ 0 :=
      fun e => checks.slotsPos (UScalar.eq_of_val_eq (by rw [e]; rfl))
    omega
  have hroom : max config.mtu.val 576 ≤ layout.data_max.val + 20 := by
    have hfits : (IpEffect.buildEmtuR config.mtu).val ≤ w.dataPlusHdr.val := checks.dataFits
    have h20 : (20#usize : Usize).val = 20 := rfl
    rw [IpEffect.buildEmtuR_val, usize_add_ok_val checks.dataPlusHdrCall, IpEffect.v4_HEADER_eq,
      h20] at hfits
    exact hfits
  have hany : config.any_ip = false := checks.notAnyIp
  -- The arena sizes the limits ask for
  obtain ⟨lw, lay⟩ := (IpEffect.layout_effect limits layout).mp checks.layoutCall
  have hneed_sl : layout.slots = limits.slots := lay.slotsEq
  have hneed_msg : layout.messages = limits.messages := lay.messagesEq
  have hneed_mbytes := lay.message_bytes_val
  have hneed_dm_le : layout.data_max.val ≤ 65536 := lay.data_max_le
  have hneed_dm_mod : layout.data_max.val % 8 = 0 := lay.data_max_aligned
  -- The addresses are valid
  obtain ⟨b1, hb1_ok, hb1_spec⟩ := ok_of_spec (addrs_valid_spec mem addrs4 addrs6)
  rw [addrsValid, Result.ok.injEq] at hb1_ok
  obtain ⟨hv4_ok, hv6_ok⟩ := hb1_spec.mp hb1_ok.symm
  -- `Ip.new` made the ring, the host and the reassembly table
  have newRun := (IpEffect.ip_new_effect mem config limits arenas (some ip0)).mp new
  generalize hmade : (some ip0 : Option (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)) = made at newRun
  cases newRun with
  | badConfig _ => cases hmade
  | invalid _ _ => cases hmade
  | unfit _ _ _ _ => cases hmade
  | @created need owed hostState reasmState ip _ layoutCall fit icmpNew hostNew reasmNew hostEq
      reasmEq =>
  have hip : ip0 = ip := Option.some.inj hmade
  rw [← hip] at hostEq reasmEq
  have hneed : need = layout := by
    rw [checks.layoutCall, Result.ok.injEq] at layoutCall; exact layoutCall.symm
  rw [hneed] at fit icmpNew reasmNew hostEq
  subst reasmEq
  cases (IpEffect.arenas_fit_effect mem arenas layout true).mp fit with
  | @fits s4 s6 _ _ sl re ms mb cache4 cache6 ref4 _ ref6 _ _ _ _ _ refSl roomSl refRe roomRe refMs roomMs refMb
      roomMb refCache4 roomCache4 refCache6 roomCache6 =>
  have hssl_len : layout.slots.val ≤ sl.length := by have := roomSl; scalar_tac
  obtain ⟨hsre_len, hsmb_len⟩ := IpLayerLayoutFits.layout_fits checks.layoutCall fit refRe refMb
  have hsms_len : layout.messages.val ≤ ms.length := by have := roomMs; scalar_tac
  -- The ICMP ring owes nothing
  obtain ⟨wI, rI⟩ :=
    (IpEffect.icmp_new_effect mem arenas.messages arenas.message_bytes layout owed).mp icmpNew
  obtain ⟨backMs, hmutMs, hbackMs⟩ := hlaws.mutM arenas.messages ms refMs
  have hmost : 0 < owed.most.val ∧ owed.count.val = owed.most.val + layout.slots.val := by
    have past : limits.slots.val < limits.messages.val := checks.messagesPast
    obtain ⟨most, run, value⟩ := ok_of_spec (Usize.sub_spec (x := layout.messages) (y := layout.slots)
      (by rw [hneed_msg, hneed_sl]; omega))
    cases Library.ok_inj (run.symm.trans rI.mostEq)
    rw [rI.countEq]; rw [hneed_msg, hneed_sl] at value ⊢; omega
  have hqueue := rI.queueMut.symm.trans hmutMs
  simp only [Result.ok.injEq, Prod.mk.injEq] at hqueue
  obtain ⟨hqs, hqb⟩ := hqueue
  obtain ⟨sms1, hfillMs, hsms1_len⟩ :=
    slice_fill_len icmp.Message.Insts.CoreCloneClone (fun _ => rfl) ms icmp.NO_MESSAGE
  have hqfill := rI.queueFill
  rw [hqs, hfillMs, Result.ok.injEq] at hqfill
  have howes0 : Owes mem owed [] :=
    ⟨[], {
      count_pos := by rw [rI.countEq, hneed_msg]; exact hmsg_pos
      start_lt := by rw [rI.startEq, rI.countEq, hneed_msg]; exact hmsg_pos
      len_le := by rw [rI.lenEq]; simp
      arena_bound := by
        rw [rI.countEq, rI.sizeEq, hneed_msg]; scalar_tac
      size_ge := by rw [rI.sizeEq, hneed_mbytes]; scalar_tac
      size_le := by
        rw [rI.sizeEq, hneed_mbytes]
        scalar_tac
      held_len := by rw [rI.lenEq]; rfl
      sound := by simp
      begun := by simp
      slices := ⟨sms1, mb,
        { queue_ref := by rw [rI.queueEq, hqb, ← hqfill]; exact hbackMs sms1 hsms1_len
          bytes_ref := by rw [rI.bytesEq]; exact refMb
          message_room := by rw [rI.countEq, hsms1_len]; exact hsms_len
          byte_room := by
            rw [rI.countEq, rI.sizeEq, hneed_msg]; exact hsmb_len
          slots := fun _ hi => by simp at hi }⟩ }, rfl⟩
  -- The host starts with no address, route or group
  obtain ⟨wH, rH⟩ := (IpEffect.host_new_effect mem config arenas.addresses4 arenas.addresses6
    arenas.routes4 arenas.routes6 owed (arenas.path_mtu4, arenas.path_mtu6) hostState).mp hostNew
  obtain ⟨hlim_new, hlimInv0⟩ := limitInv_new
  have hlimit : wH.limit = { tokens := 10#u64, last := 0#u64 } := by
    have := rH.limitCall.symm.trans hlim_new
    rw [Result.ok.injEq] at this; exact this
  obtain ⟨back4, hmut4, hback4⟩ := hlaws.mut4 arenas.addresses4 s4 ref4
  have hv4 := rH.v4Mut.symm.trans hmut4
  simp only [Result.ok.injEq, Prod.mk.injEq] at hv4
  obtain ⟨hv4s, hv4b⟩ := hv4
  obtain ⟨sa4', hfill4, hsa4'_len⟩ :=
    slice_fill_len Cidr4.Insts.CoreCloneClone (fun _ => rfl) s4 NO_CIDR4
  have hv4fill := rH.v4Fill
  rw [hv4s, hfill4, Result.ok.injEq] at hv4fill
  obtain ⟨back6, hmut6, hback6⟩ := hlaws.mut6 arenas.addresses6 s6 ref6
  have hv6 := rH.v6Mut.symm.trans hmut6
  simp only [Result.ok.injEq, Prod.mk.injEq] at hv6
  obtain ⟨hv6s, hv6b⟩ := hv6
  obtain ⟨sa6', hfill6, hsa6'_len⟩ :=
    slice_fill_len Cidr6.Insts.CoreCloneClone (fun _ => rfl) s6 NO_CIDR6
  have hv6fill := rH.v6Fill
  rw [hv6s, hfill6, Result.ok.injEq] at hv6fill
  have v4Eq : ip0.host.v4 = wH.v4Back wH.v4Filled := by
    rw [hostEq, rH.outEq]
    rfl
  have v6Eq : ip0.host.v6 = wH.v6Back wH.v6Filled := by
    rw [hostEq, rH.outEq]
    rfl
  have v4LenEq : ip0.host.v4_len = 0#usize := by
    rw [hostEq, rH.outEq]
    rfl
  have v6LenEq : ip0.host.v6_len = 0#usize := by
    rw [hostEq, rH.outEq]
    rfl
  have groups4LenEq : ip0.host.groups4_len = 0#usize := by
    rw [hostEq, rH.outEq]
    rfl
  have groups6LenEq : ip0.host.groups6_len = 0#usize := by
    rw [hostEq, rH.outEq]
    rfl
  have configEq : ip0.host.config = config := by
    rw [hostEq, rH.outEq]
    rfl
  have linkMtu6Eq : ip0.host.link_mtu6 = 0#u32 := by
    rw [hostEq, rH.outEq]
    rfl
  have icmpEq : ip0.host.icmp = owed := by
    rw [hostEq, rH.outEq]
    rfl
  have limitEq : ip0.host.limit = wH.limit := by
    rw [hostEq, rH.outEq]
    rfl
  have limit4Eq : ip0.host.limit4 = wH.limit := by
    rw [hostEq, rH.outEq]
    rfl
  have nowEq : ip0.host.now = 0#u64 := by
    rw [hostEq, rH.outEq]
    rfl
  have wantWakeEq : ip0.host.want_wake = core.num.U64.MAX := by
    rw [hostEq, rH.outEq]
    rfl
  have routes4LenEq : ip0.host.routes4_len = 0#usize := by
    rw [hostEq, rH.outEq]
    rfl
  have routes6LenEq : ip0.host.routes6_len = 0#usize := by
    rw [hostEq, rH.outEq]
    rfl
  have acquiring4Eq : ip0.host.acquiring4 = Acquiring.No := by
    rw [hostEq, rH.outEq]
    rfl
  -- The four install loops
  have post0 := build_add4_post mem hlaws add4 []
    ⟨sa4', by rw [v4Eq, hv4b, ← hv4fill]; exact hback4 sa4' hsa4'_len,
      by rw [v4LenEq]; simp, by rw [v4LenEq]; simp⟩
  have post1 := build_add6_post mem hlaws add6 []
    ⟨sa6', by rw [post0.v6_eq, v6Eq, hv6b, ← hv6fill]; exact hback6 sa6' hsa6'_len,
      by rw [post0.v6_len_eq, v6LenEq]; simp, by rw [post0.v6_len_eq, v6LenEq]; simp⟩
  have room6 := build_add6_room mem hlaws add6
    ⟨sa6', by rw [post0.v6_eq, v6Eq, hv6b, ← hv6fill]; exact hback6 sa6' hsa6'_len,
      by rw [post0.v6_len_eq, v6LenEq]; simp⟩
    (by rw [post0.v6_len_eq, v6LenEq]; simp)
  have post2 := build_group4_post mem group4 []
    (by rw [post1.groups4_len_eq, post0.groups4_len_eq, groups4LenEq]; simp)
    (by intro x; rw [post1.groups4_len_eq, post0.groups4_len_eq, groups4LenEq]; simp)
  have post3 := build_group6_post mem group6 []
    (by rw [post2.groups6_len_eq, post1.groups6_len_eq, post0.groups6_len_eq, groups6LenEq]; simp)
    (by
      intro x
      rw [post2.groups6_len_eq, post1.groups6_len_eq, post0.groups6_len_eq, groups6LenEq]; simp)
  obtain ⟨hok3, hgrp6_ok, hgrp6_any⟩ := post3.joined rfl
  obtain ⟨hok2, hgrp4_ok, hgrp4_any⟩ := post2.joined hok3
  obtain ⟨hok1, haddr6_fin⟩ := post1.added hok2
  obtain ⟨_, haddr4_fin⟩ := post0.added hok1
  have hz0 : (0#usize : Usize).val = 0 := rfl
  simp only [hz0, List.drop_zero, List.nil_append] at hgrp6_ok hgrp6_any hgrp4_ok hgrp4_any haddr6_fin haddr4_fin
  -- What the loops keep
  have hcfg4 : ip4.host.config = config :=
    post3.config_mtu.1.trans (post2.config_mtu.1.trans (post1.config_mtu.1.trans
      (post0.config_mtu.1.trans configEq)))
  have hlink4 : ip4.host.link_mtu6 = 0#u32 :=
    post3.config_mtu.2.trans (post2.config_mtu.2.trans (post1.config_mtu.2.trans
      (post0.config_mtu.2.trans linkMtu6Eq)))
  have hicmp_eq : ip4.host.icmp = owed :=
    post3.icmp_eq.trans (post2.icmp_eq.trans (post1.icmp_eq.trans (post0.icmp_eq.trans icmpEq)))
  have hlim_eq : ip4.host.limit = { tokens := 10#u64, last := 0#u64 } :=
    post3.limit_eq.trans (post2.limit_eq.trans (post1.limit_eq.trans
      (post0.limit_eq.trans (limitEq.trans hlimit))))
  have hlim4_eq : ip4.host.limit4 = { tokens := 10#u64, last := 0#u64 } :=
    post3.limit4_eq.trans (post2.limit4_eq.trans (post1.limit4_eq.trans
      (post0.limit4_eq.trans (limit4Eq.trans hlimit))))
  have hnow_eq : ip4.host.now = 0#u64 :=
    post3.now_eq.trans (post2.now_eq.trans (post1.now_eq.trans (post0.now_eq.trans nowEq)))
  have hww_eq : ip4.host.want_wake = core.num.U64.MAX :=
    post3.want_wake_eq.trans (post2.want_wake_eq.trans (post1.want_wake_eq.trans
      (post0.want_wake_eq.trans wantWakeEq)))
  have hr4l_eq : ip4.host.routes4_len = 0#usize :=
    post3.routes4_len_eq.trans (post2.routes4_len_eq.trans (post1.routes4_len_eq.trans
      (post0.routes4_len_eq.trans routes4LenEq)))
  have hr6l_eq : ip4.host.routes6_len = 0#usize :=
    post3.routes6_len_eq.trans (post2.routes6_len_eq.trans (post1.routes6_len_eq.trans
      (post0.routes6_len_eq.trans routes6LenEq)))
  have stable := post3.path_mtu_eq.trans (post2.path_mtu_eq.trans
    (post1.path_mtu_eq.trans post0.path_mtu_eq))
  have keptCounts : ip4.host.path_mtu_entries = layout.path_mtu_entries :=
    (congrArg (fun (_, _, counts, _, _) => counts) stable).trans (by rw [hostEq]; rfl)
  have keptArena4 : ip4.host.pmtu4 = wH.pmtu4Back wH.pmtu4Filled :=
    (congrArg (fun (arena, _, _, _, _) => arena) stable).trans (by rw [hostEq, rH.outEq]; rfl)
  have keptArena6 : ip4.host.pmtu6 = wH.pmtu6Back wH.pmtu6Filled :=
    (congrArg (fun (_, arena, _, _, _) => arena) stable).trans (by rw [hostEq, rH.outEq]; rfl)
  have keptFlag4 : ip4.host.has_pmtu4 = false :=
    (congrArg (fun (_, _, _, learned, _) => learned) stable).trans (by rw [hostEq, rH.outEq]; rfl)
  have keptFlag6 : ip4.host.has_pmtu6 = false :=
    (congrArg (fun (_, _, _, _, learned) => learned) stable).trans (by rw [hostEq, rH.outEq]; rfl)
  obtain ⟨read4, back4, law4⟩ := hlaws.lawP4.fields_at arenas.path_mtu4
  obtain ⟨read6, back6, law6⟩ := hlaws.lawP6.fields_at arenas.path_mtu6
  have hcache4 := law4.ref_eq.symm.trans refCache4
  have hcache6 := law6.ref_eq.symm.trans refCache6
  simp only [Result.ok.injEq] at hcache4 hcache6
  subst read4 read6
  have hmutCache4 := rH.pmtu4Mut.symm.trans law4.mut_eq
  have hmutCache6 := rH.pmtu6Mut.symm.trans law6.mut_eq
  simp only [Result.ok.injEq, Prod.mk.injEq] at hmutCache4 hmutCache6
  obtain ⟨slice4, write4⟩ := hmutCache4
  obtain ⟨slice6, write6⟩ := hmutCache6
  obtain ⟨cache4Init, fill4, size4, empty4⟩ := ok_of_spec
    (core.slice.Slice.fill.spec PathMtu4.Insts.CoreCloneClone cache4 NO_PMTU4
      (by change (ok NO_PMTU4 : Result PathMtu4) ⦃ e => e = NO_PMTU4 ⦄; simp))
  obtain ⟨cache6Init, fill6, size6, empty6⟩ := ok_of_spec
    (core.slice.Slice.fill.spec Pmtu6.Insts.CoreCloneClone cache6 NO_PMTU6
      (by change (ok NO_PMTU6 : Result Pmtu6) ⦃ e => e = NO_PMTU6 ⦄; simp))
  have cache4Eq := rH.pmtu4Fill
  have cache6Eq := rH.pmtu6Fill
  rw [slice4, fill4, Result.ok.injEq] at cache4Eq
  rw [slice6, fill6, Result.ok.injEq] at cache6Eq
  rw [write4, ← cache4Eq] at keptArena4
  rw [write6, ← cache6Eq] at keptArena6
  have hacquiring_eq : ip4.host.acquiring4 = Acquiring.No :=
    post3.acquiring4_eq.trans (post2.acquiring4_eq.trans (post1.acquiring4_eq.trans
      (post0.acquiring4_eq.trans acquiring4Eq)))
  have hreasm_eq : ip4.reasm = ip0.reasm :=
    post3.reasm_eq.trans (post2.reasm_eq.trans (post1.reasm_eq.trans post0.reasm_eq))
  -- `Ip.configured` sets the payload limits
  obtain ⟨wC, rC⟩ := (IpEffect.configured_effect mem { ip4 with host := { ip4.host with six } } _).mp configured
  obtain ⟨m6, hm6, hm6v⟩ :=
    IpLayerPmtu.host_mtu6_spec mem (IpEffect.clearedHost ip4.host)
  have hmtu6 : wC.mtu6.val = config.mtu.val := by
    have hcall := rC.mtu6Call.symm.trans hm6
    rw [Result.ok.injEq] at hcall
    rw [hcall, hm6v]
    unfold IpLayerPmtu.hostMtu6
    simp only [IpEffect.clearedHost, hlink4, hcfg4, ↓reduceIte]
  obtain ⟨p4, hp4, hp4v⟩ := ok_of_spec (payload_limits_spec config.mtu hmtu_576 hmtu_hi)
  have hpay4 := rC.payload4Call
  rw [hcfg4, hp4, Result.ok.injEq] at hpay4
  subst hpay4
  obtain ⟨p6, hp6, hp6v⟩ := ok_of_spec (payload_limits_spec wC.mtu6 (by rw [hmtu6]; exact hmtu_576)
    (by rw [hmtu6]; exact hmtu_hi))
  have hpay6 := rC.payload6Call
  rw [hp6, Result.ok.injEq] at hpay6
  subst hpay6
  have hout := rC.outEq
  dsimp only [IpEffect.clearedHost] at hout
  subst hout
  -- The groups joined and the RFC host
  let g4' : List U32 := ip4.host.groups4.val.take ip4.host.groups4_len.val
  let g6' : List U128 := ip4.host.groups6.val.take ip4.host.groups6_len.val
  have hg4'_any : ∀ x, g4'.any (fun g => decide (g = x)) = groups4.val.any (fun g => decide (g = x)) := by
    intro x; dsimp only [g4']; rw [post3.groups4_eq, post3.groups4_len_eq]; exact hgrp4_any x
  have hg6'_any : ∀ x, g6'.any (fun g => decide (g = x)) = groups6.val.any (fun g => decide (g = x)) :=
    hgrp6_any
  have hcfg_eq_host : hostOf config addrs4.val ⟨addrs6.val, addrs6.val, []⟩ g4' g6' =
      RfcFormIpReading.ipHostOf config.gateway4 config.gateway6 config.hop_limit config.mtu
        config.reassembly_timeout_ms config.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val :=
    (hostOf_groups_congr config addrs4.val ⟨addrs6.val, addrs6.val, []⟩ g4' groups4.val g6' groups6.val
      hg4'_any hg6'_any).trans (hostOf_all_held ..)
  have hcfgOk : ConfigOk config addrs4.val ⟨addrs6.val, addrs6.val, []⟩ g4' g6' :=
    { mtu_ge := hmtu_lo, mtu_le := hmtu_hi, hop_limit_pos := hhop_pos,
      reassembly_timeout_pos := hto_pos, addrs4_ok := hv4_ok,
      addrs6_ok := hv6_ok, groups4_ok := fun g hg => hgrp4_ok g ((mem_of_any_eq hg4'_any g).mp hg),
      groups6_ok := fun g hg => by
        have := hgrp6_ok g ((mem_of_any_eq hg6'_any g).mp hg)
        rwa [← post3.config_mtu.1, hcfg4] at this }
  -- The reassembly table holds nothing
  obtain ⟨r0, hnew0⟩ := reasm_new_spec mem ⟨hlaws.lawSl, hlaws.lawRe⟩ arenas.reassembly arenas.slots
    layout hneed_dm_le hneed_dm_mod (by rw [hneed_sl]; exact hslots_pos) ⟨sl, refSl, hssl_len⟩
    ⟨re, refRe, by rw [hneed_sl]; exact Nat.succ_mul .. ▸ hsre_len⟩ (hostOf config addrs4.val ⟨addrs6.val, addrs6.val, []⟩ g4' g6')
  have hr0 : ip0.reasm = r0 := by
    have hcall := reasmNew.symm.trans hnew0.ok_eq
    rw [Result.ok.injEq] at hcall; exact hcall
  have hr4_eq : ip4.reasm = r0 := hreasm_eq.trans hr0
  have ids : ip4.host.ident4 =
      ⟨EndpointsProofs.foldKey config.ipv4_id_key, Std.Array.repeat 64#usize 0#u16,
      Std.Array.repeat 64#usize 0#u64, 0#u64⟩ := by
    rw [post3.ident4_eq, post2.ident4_eq, post1.ident4_eq, post0.ident4_eq, hostEq, rH.outEq]
    rfl
  have ids6 : ip4.host.ident6 = ⟨EndpointsProofs.foldKey config.ipv4_id_key, 0#u32⟩ := by
    rw [post3.ident6_eq, post2.ident6_eq, post1.ident6_eq, post0.ident6_eq, hostEq, rH.outEq]
    rfl
  refine ⟨g4', g6',
    { host_eq := hcfg_eq_host, inv := ?_, v6_inv := (fun _ _ h => by cases h), now_zero := hnow_eq,
      want_max := hww_eq,
      icmp_pos := by
        show 0 < ip4.host.icmp.most.val; rw [hicmp_eq]; exact hmost.1
      slots_eq := by
        show ip4.reasm.count = limits.slots; rw [hr4_eq, hnew0.count_eq, hneed_sl]
      slots_pos := by
        show 0 < ip4.reasm.count.val; rw [hr4_eq, hnew0.count_eq, hneed_sl]; exact hslots_pos
      hold_none := by
        show ip4.reasm.holding = ip4.reasm.count; rw [hr4_eq, hnew0.holding_eq, hnew0.count_eq]
      timeout_ok := decide_eq_true ⟨hto_pos, hto_half⟩, ident4_new := ids, groups4_any := hg4'_any, groups6_any := hg6'_any }⟩
  exact
    { memLaws := hlaws
      cfgEq := hcfg4
      cfgOk := hcfgOk
      pmax := by
        refine { payload4 := hp4v.1, payload6 := ?_, mtu6_eq := ?_, mtu6_floor := Nat.min_le_left _ _,
                 mtu6_le := le_rfl }
        · change _ = min (config.mtu.val - 40) 65535
          rw [Nat.min_eq_left (by omega), ← hmtu6]
          exact hp6v.2
        · change config.mtu.val =
            (if ip4.host.link_mtu6 = 0#u32 then ip4.host.config.mtu.val else ip4.host.link_mtu6.val)
          simp only [hlink4, hcfg4, ↓reduceIte]
      addr4 := by
        show ∃ s4 : Slice Cidr4, _ ∧ ip4.host.v4_len.val ≤ s4.length ∧ _
        rw [post3.v4_eq, post2.v4_eq, post1.v4_eq, post3.v4_len_eq, post2.v4_len_eq, post1.v4_len_eq]
        exact haddr4_fin
      addr6 := by
        show ∃ s6 : Slice Cidr6, _ ∧ ip4.host.v6_len.val ≤ s6.length ∧ _
        rw [post3.v6_eq, post2.v6_eq, post3.v6_len_eq, post2.v6_len_eq]
        exact haddr6_fin
      groups4Len := by rw [post3.groups4_len_eq]; exact post2.groups4_len_le
      groups4Take := rfl
      groups6Len := post3.groups6_len_le
      groups6Take := rfl
      last4 := fun _ _ h => by cases h
      last4Redir := fun h => by cases h
      redirGateway := fun h => by cases h
      redirStands := fun h => by cases h
      last6 := fun _ _ _ h => by cases h
      reasm := by show ReasmInv mem _ ip4.reasm []; rw [hr4_eq]; exact hnew0.inv
      reasmV4Ok := fun _ _ h => nomatch h
      owed := by show Owes mem ip4.host.icmp []; rw [hicmp_eq]; exact howes0
      icmpCountHalf := by
        show ip4.host.icmp.count.val + ip4.host.icmp.count.val ≤ Usize.max
        rw [hicmp_eq, rI.countEq, hneed_msg]; exact hmsg_half
      icmpSizeData := by
        show ip4.host.icmp.size.val = ip4.reasm.data_max.val + 40
        rw [hicmp_eq, rI.sizeEq, hneed_mbytes, hr4_eq, hnew0.data_max_eq]
      owedOk := .nil
      limit := by show LimitInv ip4.host.limit []; rw [hlim_eq]; exact hlimInv0
      limit4 := by show ip4.host.limit4.tokens.val ≤ 10; rw [hlim4_eq]; decide
      limitLeNow := by show ip4.host.limit.last.val ≤ ip4.host.now.val; rw [hlim_eq, hnow_eq]
      nowBelowMax := by show ip4.host.now.val < U64.max; rw [hnow_eq]; simp [U64.max, U64.numBits]
      paths := pathsInv_initial config (initialWholeState _ _).paths
        (initialWholeState_initial (slots := ip4.reasm.count.val) (ring := ip4.host.icmp.most.val)
          (by rw [hr4_eq, hnew0.count_eq, hneed_sl]; exact hslots_pos)
          (by rw [hicmp_eq]; exact hmost.1)).1
      ident4Key := by rw [ids]
      counts6 := ids6 ▸ .none _
      heldNone := rfl
      holdNone := by
        show ip4.reasm.holding = ip4.reasm.count; rw [hr4_eq, hnew0.holding_eq, hnew0.count_eq]
      anyIp := hany.symm
      routes4Empty := hr4l_eq
      routes6Empty := hr6l_eq
      noReports := by
        show ip4.host.reports.len = 0#usize
        rw [post3.reports_eq, post2.reports_eq, post1.reports_eq, post0.reports_eq, hostEq, rH.outEq]
        simp [IpEffect.hostNewState, reports.GroupReports.NONE]
      agedLe := Nat.zero_le _
      expiry6Min := by
        have h6 : PATH_MTU_EXPIRY_MIN6_MS.val ≤ config.path_mtu_expiry_ms.2.val := checks.expiry6Lo
        have hv6 : PATH_MTU_EXPIRY_MIN6_MS.val = 300000 := by rw [IpEffect.PATH_MTU_EXPIRY_MIN6_MS_eq]; rfl
        omega
      expiry4Min := by
        have h4 : PATH_MTU_EXPIRY_MS.val ≤ config.path_mtu_expiry_ms.1.val := checks.expiry4Lo
        have hv4 : PATH_MTU_EXPIRY_MS.val = 600000 := by rw [IpEffect.PATH_MTU_EXPIRY_MS_eq]; rfl
        omega
      slotsFrozen := rfl
      reassemblyData4 := rfl
      ringFrozen := rfl
      placesFrozen := by
        show ip4.host.icmp.count.val = ip4.host.icmp.most.val + ip4.reasm.count.val
        rw [hicmp_eq, hr4_eq, hnew0.count_eq]; exact hmost.2
      ringPos := by show 0 < ip4.host.icmp.most.val; rw [hicmp_eq]; exact hmost.1
      waits := by simp [State.taken, State.waiting, State.messages, initialWholeState]
      dataRoom := by
        show _ ≤ ip4.reasm.data_max.val + 20 ∧ (_ → _ ≤ ip4.reasm.data_max.val)
        rw [hr4_eq, hnew0.data_max_eq]
        have six : IpLayerReassembles.data6Of config.mtu.val ≤ layout.data_max.val := checks.data6Fits
        refine ⟨?_, fun runs => by rwa [IpLayerReassembles.data6Of, ite_eq_right (by omega)] at six⟩
        unfold FictionetSpec.Ip.Host.limit4 hostOf RfcFormIpReading.ipHostOf
        dsimp only [ipv4MinReassembly]
        omega
      sound := fun _ _ h => nomatch h
      v4Live := fun _ _ _ _ _ h => nomatch h
      pmtu := by
        simp only [initialWholeState]
        refine ⟨cache6Init, ?_, rfl, ?_, ?_⟩
        · refine ⟨by rw [keptArena6]; exact law6.back_ref _ size6, ?_, ?_⟩
          · rw [keptCounts, size6]; have := roomCache6; scalar_tac
          · intro flag row present
            rw [keptFlag6] at flag
            have inArena := List.mem_of_mem_take present
            rw [empty6, List.mem_replicate] at inArena
            simp [inArena.2, NO_PMTU6]
        · rw [empty6, List.take_replicate, IpLayerPmtu.pmtuPaths_held6_of_unlearned _
            (fun e he => by rw [List.mem_replicate] at he; rw [he.2]; simp [NO_PMTU6])]
          exact (pmtuPathsFrom_none _ 0).symm
        · rw [empty6, List.take_replicate]
          exact tableOk_none _ _
      pmtu4 := by
        simp only [initialWholeState]
        refine ⟨cache4Init, ?_, ?_, ?_, ?_⟩
        · refine ⟨?_, ?_, by simp [keptFlag4], ?_⟩
          · rw [keptArena4]; exact law4.back_ref _ size4
          · rw [keptCounts, size4]; have := roomCache4; scalar_tac
          · intro _ row present
            have inArena := List.mem_of_mem_take present
            rw [empty4, List.mem_replicate] at inArena
            simp [inArena.2, NO_PMTU4]
        · simp only [IpLayerPmtu.estimates4, IpLayerPmtu.ipv4CacheAtN, Pmtu4Cache.empty]
          congr 1 <;> funext index <;>
            simp only [empty4, List.take_replicate, List.getElem?_replicate, NO_PMTU4, Nat.lt_min] <;>
            split <;> simp
        · intro row present
          rw [empty4, List.mem_replicate] at present
          simp [present.2, NO_PMTU4]
        · refine IpLayerPmtu.times4_of_unlearned (fun row present => ?_)
          rw [empty4, List.mem_replicate] at present
          simp [present.2, NO_PMTU4]
      loopback := rfl
      gateway4 := rfl
      timeout4 := rfl
      timeoutHalf := hto_half
      acquiring4 := by
        change _ = (match ip4.host.acquiring4 with | .No => false | .OnLink => true)
        simp only [hacquiring_eq, initialWholeState]
      sixLen := by
        show six.len.val ≤ 8
        have := (IpLayerSix.held6_spec heldSix).1
        omega
      six := by
        obtain ⟨hlen, haddr, hasg, hdep, hdup, hgw, hrt⟩ := IpLayerSix.held6_spec heldSix
        have hgw' : six.gateway = config.gateway6 := by rw [hgw, hcfg4]
        show SixRel six ⟨addrs6.val, addrs6.val, []⟩ config.gateway6
          (RfcFormIpReading.ipSixOf config.gateway6 (addrs6.val.map fun e => (e.address, e.«prefix»)))
        exact IpLayerSix.sixRel_held6 few6 hlen haddr hasg hdep hdup hgw' hrt
      sixFit := by
        obtain ⟨hlen, haddr, -, -, -, -, -⟩ := IpLayerSix.held6_spec heldSix
        obtain ⟨s6f, hs6f, hlef, htakef⟩ := haddr6_fin
        have hlen6 : addrs6.length = ip2.host.v6_len.val := by
          have l := congrArg List.length htakef
          simp only [List.length_take] at l
          have : s6f.val.length = s6f.length := rfl
          have : addrs6.val.length = addrs6.length := rfl
          omega
        have hlimits : ip4.host.address_limits = ip2.host.address_limits :=
          (build_group6_limits mem group6).trans (build_group4_limits mem group4)
        have hv6 : ip4.host.v6 = ip2.host.v6 := post3.v6_eq.trans post2.v6_eq
        refine ⟨?_, ?_, ?_, ?_⟩
        · show ∀ e ∈ six.addresses.val.take six.len.val, _
          rw [haddr]
          intro e he
          exact hv6_ok e (List.mem_of_mem_take he)
        · show six.len.val ≤ ip4.host.address_limits.2.val
          rw [hlimits]
          have := room6.2
          omega
        · intro s6 hs6
          change mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref ip4.host.v6 = ok s6 at hs6
          rw [hv6, hs6f, Result.ok.injEq] at hs6
          subst hs6
          show six.len.val ≤ s6f.length
          omega
        · intro hne
          show 1280 ≤ ip4.host.config.mtu.val
          rw [hcfg4]
          have hne6 : addrs6.val ≠ [] := by
            intro e
            rw [hlen] at hne
            simp [Slice.length, e] at hne
          simpa [hne6] using hmtu_lo }

/-- Any configuration accepted by `Ip.build` enforces the per-family path MTU
expiry minima (`600_000` ms for IPv4, `300_000` ms for IPv6). -/
theorem ip_build_expiry_minima
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (s₀ : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (start : Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 = ok (some s₀)) :
    600000 ≤ config.path_mtu_expiry_ms.1.val ∧ 300000 ≤ config.path_mtu_expiry_ms.2.val := by
  cases (IpEffect.ip_build_effect mem config limits arenas addrs4 addrs6 groups4 groups6
    (some s₀)).mp start with
  | @built _ _ _ _ _ _ _ _ _ _ _ checks _ _ _ _ _ _ _ _ =>
    have h4 : PATH_MTU_EXPIRY_MS.val ≤ config.path_mtu_expiry_ms.1.val := checks.expiry4Lo
    have h6 : PATH_MTU_EXPIRY_MIN6_MS.val ≤ config.path_mtu_expiry_ms.2.val := checks.expiry6Lo
    have hv4 : PATH_MTU_EXPIRY_MS.val = 600000 := by rw [IpEffect.PATH_MTU_EXPIRY_MS_eq]; rfl
    have hv6 : PATH_MTU_EXPIRY_MIN6_MS.val = 300000 := by rw [IpEffect.PATH_MTU_EXPIRY_MIN6_MS_eq]; rfl
    rw [hv4] at h4
    rw [hv6] at h6
    exact ⟨h4, h6⟩

end IpLayerBuild
