import IpLayer.Lemmas.Build
import IpLayer.Lemmas.V6.Reasm.ReasmNotAccOfDecodeErr
import IpLayer.Lemmas.SpecFields.Whole
import IpLayer.Effect.New
import IpLayer.Effect.HostNew
import IpLayer.Effect.IcmpNew
import IpLayer.Effect.Configured
import IpLayer.Effect.MemoryLayout
import IpLayer.Effect.ArenasFit

/-! # IP layer initialization (`Ip.build`) and initial recoverability

This file: `ip_recoverable_empty`, `ip_build_spec`. `ip_build_spec` reads `Ip.build` and each call
it makes (`memory.layout`, `memory.Arenas.fit`, `icmp.Icmp.new`, `Host.new`, the four install loops,
`Ip.configured`) through their effect lemmas. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerBuild

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}

/-- The empty log is recoverable from time `0` under `Whole.whole` for any host
configuration and choices. -/
theorem ip_recoverable_empty (cfg : HostConfig) (ch : Whole.Choices) :
    (Whole.whole cfg ch).Recoverable [] 0 :=
  ⟨[], (fun _ h => by cases h), (fun _ h => by cases h),
    Whole.WholeFinished.finished (q := initialWholeState 1 1)
      { runs := Machines.Rfc.Runs.nil (initialWholeState_initial le_rfl le_rfl), owed_nil := rfl,
        reasm_nil := rfl, held_none := rfl, on_time := IpLayerRuns.onTimeLog_nil }⟩

/-- What `Ip.build` gives: the host it configures is `rfc/ip`'s host of the configuration, related to the
initial formal state, with nothing reassembled, owed, held or waiting, a clock at 0, and a reassembly
timeout at most half of `u64::MAX`. -/
structure IpBuilt
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (config : Config)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (s₀ : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (g4' : List U32) (g6' : List U128) : Prop where
  host_eq : hostOf config addrs4.val addrs6.val g4' g6' =
    RfcFormIpReading.ipHostOf config.gateway4 config.gateway6 config.hop_limit config.mtu
      config.reassembly_timeout_ms
      (addrs4.val.map fun e => (e.address, e.«prefix»))
      (addrs6.val.map fun e => (e.address, e.«prefix»))
      groups4.val groups6.val
  inv : IpInv mem config addrs4.val addrs6.val g4' g6' s₀
    (initialWholeState s₀.reasm.count.val s₀.host.icmp.count.val)
  v6_inv : ReasmV6Inv (hostOf config addrs4.val addrs6.val g4' g6') []
  now_zero : s₀.host.now = 0#u64
  want_max : s₀.host.want_wake = core.num.U64.MAX
  icmp_pos : 0 < s₀.host.icmp.count.val
  slots_pos : 0 < s₀.reasm.count.val
  hold_none : s₀.reasm.holding = s₀.reasm.count
  timeout_half : config.reassembly_timeout_ms.val ≤ U64.max / 2

/-- Full initialization specification of `Ip.build` over arbitrary valid configurations. -/
theorem ip_build_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (hlaws : MemLaws mem)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (s₀ : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
    (start : Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 = ok (some s₀)) :
    ∃ (g4' : List U32) (g6' : List U128),
      IpBuilt mem config addrs4 addrs6 groups4 groups6 s₀ g4' g6' := by
  cases (IpEffect.ip_build_effect mem config limits arenas addrs4 addrs6 groups4 groups6
    (some s₀)).mp start with
  | @built layout w ip0 ip1 ip2 ip3 ip4 _ ok1 ok2 ok3 checks addrsValid new add4 add6 group4 group6
      configured =>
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
    have : limits.messages.val ≠ 0 :=
      fun e => checks.messagesPos (UScalar.eq_of_val_eq (by rw [e]; rfl))
    omega
  have hmsg_half : limits.messages.val + limits.messages.val ≤ Usize.max := by
    have : limits.messages.val ≤ w.halfUsize.val := checks.messagesBound
    rw [hhalfU, hhalfUv, hmaxU, h2usize] at this; omega
  have hmb_lo : config.mtu.val ≤ limits.message_bytes.val := checks.msgBytesLo
  have hmb_hi : limits.message_bytes.val ≤ 65535 := by
    have : limits.message_bytes.val ≤ LENGTH_MAX.val := checks.msgBytesHi
    rw [IpEffect.LENGTH_MAX_eq] at this; exact this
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
  have hneed_mbytes : layout.message_bytes = limits.message_bytes := lay.messageBytesEq
  have hneed_mb : layout.messages_bytes.val = limits.messages.val * limits.message_bytes.val :=
    usize_mul_ok_val lay.messagesBytesCall
  have hneed_dm_le : layout.data_max.val ≤ 65472 := lay.data_max_le
  have hneed_dm_mod : layout.data_max.val % 8 = 0 := lay.data_max_aligned
  have hneed_rb : layout.reassembly_bytes.val = limits.slots.val * slotBytesNat layout.data_max.val := by
    obtain ⟨sb, hsb, hsbv⟩ := slot_bytes_spec layout.data_max hneed_dm_le
    rw [lay.slotBytesCall, Result.ok.injEq] at hsb
    rw [usize_mul_ok_val lay.reassemblyBytesCall, hsb, hsbv]
  -- The addresses are valid
  obtain ⟨b1, hb1_ok, hb1_spec⟩ := ok_of_spec (addrs_valid_spec mem addrs4 addrs6)
  rw [addrsValid, Result.ok.injEq] at hb1_ok
  obtain ⟨hv4_ok, hv6_ok⟩ := hb1_spec hb1_ok.symm
  -- `Ip.new` made the ring, the host and the reassembly table
  have newRun := (IpEffect.ip_new_effect mem config limits arenas (some ip0)).mp new
  generalize hmade : (some ip0 : Option (Ip M A4 A6 R4 R6 Sl Re Ms Mb)) = made at newRun
  cases newRun with
  | unfit _ _ => cases hmade
  | @created need owed hostState reasmState ip layoutCall fit icmpNew hostNew reasmNew hostEq
      reasmEq =>
  have hip : ip0 = ip := Option.some.inj hmade
  rw [← hip] at hostEq reasmEq
  have hneed : need = layout := by
    rw [checks.layoutCall, Result.ok.injEq] at layoutCall; exact layoutCall.symm
  rw [hneed] at fit icmpNew reasmNew
  subst hostEq reasmEq
  cases (IpEffect.arenas_fit_effect mem arenas layout true).mp fit with
  | @fits s4 s6 _ _ sl re ms mb ref4 _ ref6 _ _ _ _ _ refSl roomSl refRe roomRe refMs roomMs refMb
      roomMb =>
  have hssl_len : layout.slots.val ≤ sl.length := by have := roomSl; scalar_tac
  have hsre_len : layout.reassembly_bytes.val ≤ re.length := by have := roomRe; scalar_tac
  have hsms_len : layout.messages.val ≤ ms.length := by have := roomMs; scalar_tac
  have hsmb_len : layout.messages_bytes.val ≤ mb.length := by have := roomMb; scalar_tac
  -- The ICMP ring owes nothing
  obtain ⟨wI, rI⟩ :=
    (IpEffect.icmp_new_effect mem arenas.messages arenas.message_bytes layout owed).mp icmpNew
  obtain ⟨backMs, hmutMs, hbackMs⟩ := hlaws.mutM arenas.messages ms refMs
  have hqueue := rI.queueMut.symm.trans hmutMs
  simp only [Result.ok.injEq, Prod.mk.injEq] at hqueue
  obtain ⟨hqs, hqb⟩ := hqueue
  obtain ⟨sms1, hfillMs, hsms1_len⟩ :=
    slice_fill_len icmp.Message.Insts.CoreCloneClone (fun _ => rfl) ms icmp.NO_MESSAGE
  have hqfill := rI.queueFill
  rw [hqs, hfillMs, Result.ok.injEq] at hqfill
  have howes0 : Owes mem owed [] :=
    { count_pos := by rw [rI.countEq, hneed_msg]; exact hmsg_pos
      start_lt := by rw [rI.startEq, rI.countEq, hneed_msg]; exact hmsg_pos
      len_le := by rw [rI.lenEq]; simp
      arena_bound := by
        rw [rI.countEq, rI.sizeEq, hneed_msg, hneed_mbytes, ← hneed_mb]; scalar_tac
      size_le := by
        rw [rI.sizeEq, hneed_mbytes]
        have h32 : 65535 ≤ U32.max := by simp [U32.max, U32.numBits]
        exact Nat.le_trans hmb_hi h32
      frames_len := by rw [rI.lenEq]; rfl
      slices := ⟨sms1, mb,
        { queue_ref := by rw [rI.queueEq, hqb, ← hqfill]; exact hbackMs sms1 hsms1_len
          bytes_ref := by rw [rI.bytesEq]; exact refMb
          message_room := by rw [rI.countEq, hsms1_len]; exact hsms_len
          byte_room := by
            rw [rI.countEq, rI.sizeEq, hneed_msg, hneed_mbytes, ← hneed_mb]; exact hsmb_len
          slots := fun _ hi => by simp at hi }⟩ }
  -- The host starts with no address, route or group
  obtain ⟨wH, rH⟩ := (IpEffect.host_new_effect mem config arenas.addresses4 arenas.addresses6
    arenas.routes4 arenas.routes6 owed ip0.host).mp hostNew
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
  -- The four install loops
  have post0 := build_add4_post mem hlaws add4 []
    ⟨sa4', by rw [rH.v4Eq, hv4b, ← hv4fill]; exact hback4 sa4' hsa4'_len,
      by rw [rH.v4LenEq]; simp, by rw [rH.v4LenEq]; simp⟩
  have post1 := build_add6_post mem hlaws add6 []
    ⟨sa6', by rw [post0.v6_eq, rH.v6Eq, hv6b, ← hv6fill]; exact hback6 sa6' hsa6'_len,
      by rw [post0.v6_len_eq, rH.v6LenEq]; simp, by rw [post0.v6_len_eq, rH.v6LenEq]; simp⟩
  have post2 := build_group4_post mem group4 []
    (by rw [post1.groups4_len_eq, post0.groups4_len_eq, rH.groups4LenEq]; simp)
    (by intro x; rw [post1.groups4_len_eq, post0.groups4_len_eq, rH.groups4LenEq]; simp)
  have post3 := build_group6_post mem group6 []
    (by rw [post2.groups6_len_eq, post1.groups6_len_eq, post0.groups6_len_eq, rH.groups6LenEq]; simp)
    (by
      intro x
      rw [post2.groups6_len_eq, post1.groups6_len_eq, post0.groups6_len_eq, rH.groups6LenEq]; simp)
  obtain ⟨hok3, hgrp6_ok, hgrp6_any⟩ := post3.joined rfl
  obtain ⟨hok2, hgrp4_ok, hgrp4_any⟩ := post2.joined hok3
  obtain ⟨hok1, haddr6_fin⟩ := post1.added hok2
  obtain ⟨_, haddr4_fin⟩ := post0.added hok1
  have hz0 : (0#usize : Usize).val = 0 := rfl
  simp only [hz0, List.drop_zero, List.nil_append] at hgrp6_ok hgrp6_any hgrp4_ok hgrp4_any haddr6_fin haddr4_fin
  -- What the loops keep
  have hcfg4 : ip4.host.config = config :=
    post3.config_mtu.1.trans (post2.config_mtu.1.trans (post1.config_mtu.1.trans
      (post0.config_mtu.1.trans rH.configEq)))
  have hlink4 : ip4.host.link_mtu6 = 0#u32 :=
    post3.config_mtu.2.trans (post2.config_mtu.2.trans (post1.config_mtu.2.trans
      (post0.config_mtu.2.trans rH.linkMtu6Eq)))
  have hicmp_eq : ip4.host.icmp = owed :=
    post3.icmp_eq.trans (post2.icmp_eq.trans (post1.icmp_eq.trans (post0.icmp_eq.trans rH.icmpEq)))
  have hlim_eq : ip4.host.limit = { tokens := 10#u64, last := 0#u64 } :=
    post3.limit_eq.trans (post2.limit_eq.trans (post1.limit_eq.trans
      (post0.limit_eq.trans (rH.limitEq.trans hlimit))))
  have hlim4_eq : ip4.host.limit4 = { tokens := 10#u64, last := 0#u64 } :=
    post3.limit4_eq.trans (post2.limit4_eq.trans (post1.limit4_eq.trans
      (post0.limit4_eq.trans (rH.limit4Eq.trans hlimit))))
  have hnow_eq : ip4.host.now = 0#u64 :=
    post3.now_eq.trans (post2.now_eq.trans (post1.now_eq.trans (post0.now_eq.trans rH.nowEq)))
  have hww_eq : ip4.host.want_wake = core.num.U64.MAX :=
    post3.want_wake_eq.trans (post2.want_wake_eq.trans (post1.want_wake_eq.trans
      (post0.want_wake_eq.trans rH.wantWakeEq)))
  have hr4l_eq : ip4.host.routes4_len = 0#usize :=
    post3.routes4_len_eq.trans (post2.routes4_len_eq.trans (post1.routes4_len_eq.trans
      (post0.routes4_len_eq.trans rH.routes4LenEq)))
  have hr6l_eq : ip4.host.routes6_len = 0#usize :=
    post3.routes6_len_eq.trans (post2.routes6_len_eq.trans (post1.routes6_len_eq.trans
      (post0.routes6_len_eq.trans rH.routes6LenEq)))
  have hpm_eq : ip4.host.pmtu6 = Array.repeat 61#usize NO_PMTU6 :=
    post3.pmtu6_eq.trans (post2.pmtu6_eq.trans (post1.pmtu6_eq.trans
      (post0.pmtu6_eq.trans rH.pmtu6Eq)))
  have hacquiring_eq : ip4.host.acquiring4 = Acquiring.No :=
    post3.acquiring4_eq.trans (post2.acquiring4_eq.trans (post1.acquiring4_eq.trans
      (post0.acquiring4_eq.trans rH.acquiring4Eq)))
  have hreasm_eq : ip4.reasm = ip0.reasm :=
    post3.reasm_eq.trans (post2.reasm_eq.trans (post1.reasm_eq.trans post0.reasm_eq))
  -- `Ip.configured` sets the payload limits
  obtain ⟨wC, rC⟩ := (IpEffect.configured_effect mem ip4 _).mp configured
  obtain ⟨m6, hm6, hm6v⟩ := IpLayerPmtu.host_mtu6_spec mem (IpEffect.clearedHost ip4.host)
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
  have hcfg_eq_host : hostOf config addrs4.val addrs6.val g4' g6' =
      RfcFormIpReading.ipHostOf config.gateway4 config.gateway6 config.hop_limit config.mtu
        config.reassembly_timeout_ms
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val :=
    hostOf_groups_congr config addrs4.val addrs6.val g4' groups4.val g6' groups6.val hg4'_any hg6'_any
  have hcfgOk : ConfigOk config addrs4.val addrs6.val g4' g6' :=
    { mtu_ge := hmtu_lo, mtu_le := hmtu_hi, hop_limit_pos := hhop_pos,
      reassembly_timeout_pos := hto_pos, any_ip_off := hany, addrs4_ok := hv4_ok,
      addrs6_ok := hv6_ok, groups4_ok := fun g hg => hgrp4_ok g ((mem_of_any_eq hg4'_any g).mp hg),
      groups6_ok := fun g hg => hgrp6_ok g ((mem_of_any_eq hg6'_any g).mp hg) }
  -- The reassembly table holds nothing
  obtain ⟨r0, hnew0⟩ := reasm_new_spec mem ⟨hlaws.lawSl, hlaws.lawRe⟩ arenas.reassembly arenas.slots
    layout hneed_dm_le hneed_dm_mod ⟨sl, refSl, hssl_len⟩
    ⟨re, refRe, by rw [hneed_sl, ← hneed_rb]; exact hsre_len⟩ (hostOf config addrs4.val addrs6.val g4' g6')
  have hr0 : ip0.reasm = r0 := by
    have hcall := reasmNew.symm.trans hnew0.ok_eq
    rw [Result.ok.injEq] at hcall; exact hcall
  have hr4_eq : ip4.reasm = r0 := hreasm_eq.trans hr0
  refine ⟨g4', g6',
    { host_eq := hcfg_eq_host, inv := ?_, v6_inv := (fun _ _ h => by cases h), now_zero := hnow_eq,
      want_max := hww_eq,
      icmp_pos := by
        show 0 < ip4.host.icmp.count.val; rw [hicmp_eq, rI.countEq, hneed_msg]
        exact hmsg_pos
      slots_pos := by
        show 0 < ip4.reasm.count.val; rw [hr4_eq, hnew0.count_eq, hneed_sl]; exact hslots_pos
      hold_none := by
        show ip4.reasm.holding = ip4.reasm.count; rw [hr4_eq, hnew0.holding_eq, hnew0.count_eq]
      timeout_half := hto_half }⟩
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
      last6 := fun _ _ _ h => by cases h
      reasm := by show ReasmInv mem _ ip4.reasm []; rw [hr4_eq]; exact hnew0.inv
      reasmV4Ok := fun _ _ h => nomatch h
      owed := by show Owes mem ip4.host.icmp []; rw [hicmp_eq]; exact howes0
      icmpCountHalf := by
        show ip4.host.icmp.count.val + ip4.host.icmp.count.val ≤ Usize.max
        rw [hicmp_eq, rI.countEq, hneed_msg]; exact hmsg_half
      icmpSizeMtu := by
        show config.mtu.val ≤ ip4.host.icmp.size.val
        rw [hicmp_eq, rI.sizeEq, hneed_mbytes]; exact hmb_lo
      icmpSizeMax := by
        show ip4.host.icmp.size.val ≤ 65535
        rw [hicmp_eq, rI.sizeEq, hneed_mbytes]; exact hmb_hi
      owedOk := fun _ h => nomatch h
      limit := by show LimitInv ip4.host.limit []; rw [hlim_eq]; exact hlimInv0
      limit4 := by show ip4.host.limit4.tokens.val ≤ 10; rw [hlim4_eq]; decide
      limitLeNow := by show ip4.host.limit.last.val ≤ ip4.host.now.val; rw [hlim_eq, hnow_eq]
      nowBelowMax := by show ip4.host.now.val < U64.max; rw [hnow_eq]; simp [U64.max, U64.numBits]
      paths := pathsInv_initial config (initialWholeState _ _).paths
        (initialWholeState_initial (slots := ip4.reasm.count.val) (ring := ip4.host.icmp.count.val)
          (by rw [hr4_eq, hnew0.count_eq, hneed_sl]; exact hslots_pos)
          (by rw [hicmp_eq, rI.countEq, hneed_msg]; exact hmsg_pos)).1
      sent4Atomic := fun _ h => nomatch h
      heldNone := rfl
      holdNone := by
        show ip4.reasm.holding = ip4.reasm.count; rw [hr4_eq, hnew0.holding_eq, hnew0.count_eq]
      anyIpOff := hany
      routes4Empty := hr4l_eq
      routes6Empty := hr6l_eq
      slotsFrozen := rfl
      ringFrozen := rfl
      dataRoom := by
        show _ ≤ ip4.reasm.data_max.val + 20
        rw [hr4_eq, hnew0.data_max_eq]
        unfold FictionetSpec.Ip.Host.limit4 hostOf RfcFormIpReading.ipHostOf
        dsimp only [ipv4MinReassembly]
        omega
      sound := fun _ _ h => nomatch h
      v4Live := fun _ _ _ _ _ h => nomatch h
      pmtu6Paths := by
        show (initialWholeState ip4.reasm.count.val ip4.host.icmp.count.val).paths.paths =
          IpLayerPmtu.pmtuPaths ip4.host.pmtu6.val
        rw [hpm_eq, Array.repeat_val]
        exact (pmtuPathsFrom_none _ 0).symm
      pmtu6Table := by
        show IpLayerPmtu.TableOk config.mtu.val ip4.host.pmtu6.val
        rw [hpm_eq, Array.repeat_val]
        exact tableOk_none _ _
      pmtu4Cache := by
        change (fun _ => none) = IpLayerPmtu.ipv4CacheOf (Array.repeat 61#usize NO_PMTU4)
        funext j
        simp only [IpLayerPmtu.ipv4CacheOf, Array.repeat_val, List.getElem_replicate, NO_PMTU4,
          ↓reduceIte]
      pmtu4Floor := by
        change ∀ row ∈ (Array.repeat 61#usize NO_PMTU4).val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val
        intro row hrow
        rw [Array.repeat_val, List.mem_replicate] at hrow
        simp [hrow.2, NO_PMTU4]
      acquiring4 := by
        change _ = (match ip4.host.acquiring4 with | .No => false | .OnLink => true)
        simp only [hacquiring_eq, initialWholeState] }

end IpLayerBuild
