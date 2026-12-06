import IpLayer.Lemmas.Build
import IpLayer.Lemmas.Send.HeaderSpecV4
import IpLayer.Lemmas.V6.Reasm.ReasmNotAccOfDecodeErr
import IpLayer.Lemmas.SpecFields.Whole

/-! # IP layer initialization (`Ip.build`) and initial recoverability

This file: `ip_recoverable_empty`, `ip_build_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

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

/-- The arena sizes `memory.layout` asks for (`need`) from the limits `limits`. -/
private structure LayoutFacts (limits : memory.Limits) (need : memory.Layout) : Prop where
  slots_eq : need.slots = limits.slots
  data_max_le : need.data_max.val ≤ 65472
  data_max_aligned : need.data_max.val % 8 = 0
  reassembly_bytes_eq : need.reassembly_bytes.val = limits.slots.val * slotBytesNat need.data_max.val
  messages_eq : need.messages = limits.messages
  message_bytes_eq : need.message_bytes = limits.message_bytes
  messages_bytes_eq : need.messages_bytes.val = limits.messages.val * limits.message_bytes.val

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
  unfold Ip.build at start
  obtain ⟨half64, hhalf64, hhalf64v⟩ := ok_of_spec
    (U64.div_spec (x := core.num.U64.MAX) (y := 2#u64) (by decide))
  have hmax64 : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  rw [hhalf64, bind_ok] at start
  by_cases h1 : (((config.hop_limit = 0#u8) || (config.reassembly_timeout_ms = 0#u64)) ||
      (config.reassembly_timeout_ms > half64)) = true
  · simp only [h1, ↓reduceIte] at start; rw [Result.ok.injEq] at start; cases start
  have h1f : (((config.hop_limit = 0#u8) || (config.reassembly_timeout_ms = 0#u64)) ||
      (config.reassembly_timeout_ms > half64)) = false := Bool.eq_false_iff.mpr h1
  simp only [h1f, Bool.false_eq_true, ↓reduceIte] at start
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1f
  have hhop_pos : 0 < config.hop_limit.val := by
    have : config.hop_limit.val ≠ 0 := fun e => h1f.1.1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    omega
  have hto_pos : 0 < config.reassembly_timeout_ms.val := by
    have : config.reassembly_timeout_ms.val ≠ 0 := fun e => h1f.1.2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    omega
  have hto_half : config.reassembly_timeout_ms.val ≤ U64.max / 2 := by
    have : config.reassembly_timeout_ms.val ≤ half64.val := by scalar_tac
    have h2v : (2#u64 : U64).val = 2 := rfl
    rw [hhalf64v, hmax64, h2v] at this; exact this
  -- Slice.is_empty addrs6
  have his_empty : core.slice.Slice.is_empty addrs6 = ok addrs6.val.isEmpty := by
    unfold core.slice.Slice.is_empty
    simp only [Slice.len, Slice.length, Result.ok.injEq]
    have haux : ∀ l : List Cidr6, decide (l.length = 0) = l.isEmpty := fun l => by cases l <;> rfl
    exact haux addrs6.val
  rw [his_empty, bind_ok] at start
  let min_mtu : Usize := if addrs6.val.isEmpty then 576#usize else v6.MTU_MIN
  have hmin_mtu_ok : (if addrs6.val.isEmpty = true then ok 576#usize else ok v6.MTU_MIN) = ok min_mtu := by
    dsimp only [min_mtu]; split_ifs <;> rfl
  rw [hmin_mtu_ok, bind_ok] at start
  by_cases h2 : ((config.mtu < min_mtu) || (config.mtu > LENGTH_MAX)) = true
  · simp only [h2, ↓reduceIte] at start; rw [Result.ok.injEq] at start; cases start
  have h2f : ((config.mtu < min_mtu) || (config.mtu > LENGTH_MAX)) = false := Bool.eq_false_iff.mpr h2
  simp only [h2f, Bool.false_eq_true, ↓reduceIte] at start
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h2f
  have hv6mtu : v6.MTU_MIN = 1280#usize := by unfold v6.MTU_MIN; rfl
  have hlmax : LENGTH_MAX = 65535#usize := by unfold LENGTH_MAX; rfl
  have hmtu_lo : (if addrs6.val = [] then 576 else 1280) ≤ config.mtu.val := by
    have hge : min_mtu.val ≤ config.mtu.val := by scalar_tac
    by_cases he : addrs6.val = []
    · simp only [he, ↓reduceIte]; simp only [min_mtu, he, List.isEmpty_nil, ↓reduceIte] at hge; exact hge
    · simp only [he, ↓reduceIte]
      have hne : addrs6.val.isEmpty = false := List.isEmpty_eq_false_iff.mpr he
      simp only [min_mtu, hne, Bool.false_eq_true, ↓reduceIte, hv6mtu] at hge; exact hge
  have hmtu_576 : 576 ≤ config.mtu.val := by split_ifs at hmtu_lo <;> omega
  have hmtu_hi : config.mtu.val ≤ 65535 := by
    have : config.mtu.val ≤ LENGTH_MAX.val := by scalar_tac
    rw [hlmax] at this; exact this
  -- messages limits
  obtain ⟨halfU, hhalfU, hhalfUv⟩ := ok_of_spec
    (Usize.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide))
  have hmaxU : core.num.Usize.MAX.val = Usize.max := by
    unfold core.num.Usize.MAX; simp only [UScalar.ofNatCore_val_eq]
  rw [hhalfU, bind_ok] at start
  by_cases h3 : ((limits.messages = 0#usize) || (limits.messages > halfU)) = true
  · simp only [h3, ↓reduceIte] at start; rw [Result.ok.injEq] at start; cases start
  have h3f : ((limits.messages = 0#usize) || (limits.messages > halfU)) = false := Bool.eq_false_iff.mpr h3
  simp only [h3f, Bool.false_eq_true, ↓reduceIte] at start
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h3f
  have hmsg_pos : 0 < limits.messages.val := by
    have : limits.messages.val ≠ 0 := fun e => h3f.1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    omega
  have hmsg_half : limits.messages.val + limits.messages.val ≤ Usize.max := by
    have : limits.messages.val ≤ halfU.val := by scalar_tac
    have h2u : (2#usize : Usize).val = 2 := rfl
    rw [hhalfUv, hmaxU, h2u] at this; omega
  -- message_bytes limits
  by_cases h4 : ((limits.message_bytes < config.mtu) || (limits.message_bytes > LENGTH_MAX)) = true
  · simp only [h4, ↓reduceIte] at start; rw [Result.ok.injEq] at start; cases start
  have h4f : ((limits.message_bytes < config.mtu) || (limits.message_bytes > LENGTH_MAX)) = false :=
    Bool.eq_false_iff.mpr h4
  simp only [h4f, Bool.false_eq_true, ↓reduceIte] at start
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h4f
  have hmb_lo : config.mtu.val ≤ limits.message_bytes.val := by scalar_tac
  have hmb_hi : limits.message_bytes.val ≤ 65535 := by
    have : limits.message_bytes.val ≤ LENGTH_MAX.val := by scalar_tac
    rw [hlmax] at this; exact this
  -- room to reassemble a datagram of `EMTU_R` octets, and at least one slot (RFC 1122 3.3.2)
  have hmtu576 : (576#usize : Usize).val = 576 := rfl
  obtain ⟨emtu, hemtu, hemtu_v⟩ : ∃ emtu : Usize,
      (if config.mtu > 576#usize then ok config.mtu else ok 576#usize) = ok emtu ∧
      emtu.val = max config.mtu.val 576 := by
    by_cases hgt : config.mtu > 576#usize
    · have : 576 < config.mtu.val := by scalar_tac
      exact ⟨config.mtu, by simp only [hgt, ↓reduceIte], by omega⟩
    · have : config.mtu.val ≤ 576 := by scalar_tac
      exact ⟨576#usize, by simp only [hgt, ↓reduceIte], by rw [hmtu576]; omega⟩
  rw [hemtu, bind_ok] at start
  obtain ⟨lay0, hlay0, start⟩ := bind_eq_ok_elim start
  obtain ⟨i2, hi2, start⟩ := bind_eq_ok_elim start
  by_cases h5 : ((limits.slots = 0#usize) || (i2 < emtu)) = true
  · simp only [h5, ↓reduceIte] at start; rw [Result.ok.injEq] at start; cases start
  have h5f : ((limits.slots = 0#usize) || (i2 < emtu)) = false := Bool.eq_false_iff.mpr h5
  simp only [h5f, Bool.false_eq_true, ↓reduceIte] at start
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h5f
  have hslots_pos : 0 < limits.slots.val := by
    have : limits.slots.val ≠ 0 := fun e => h5f.1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    omega
  have hi2_val : i2.val = lay0.data_max.val + 20 := by
    have hh20 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
    have hh : v4.HEADER.val = 20 := by rw [hh20]; rfl
    rw [usize_add_ok_val hi2, hh]
  have hroom : max config.mtu.val 576 ≤ lay0.data_max.val + 20 := by
    have : emtu.val ≤ i2.val := by scalar_tac
    rw [hemtu_v, hi2_val] at this; exact this
  -- any_ip = false
  cases hany : config.any_ip with
  | true => simp only [hany, ↓reduceIte] at start; rw [Result.ok.injEq] at start; cases start
  | false =>
  simp only [hany, Bool.false_eq_true, ↓reduceIte] at start
  -- addrs_valid
  obtain ⟨b1, hb1_ok, hb1_spec⟩ := ok_of_spec (addrs_valid_spec mem addrs4 addrs6)
  rw [hb1_ok, bind_ok] at start
  cases b1 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at start; rw [Result.ok.injEq] at start; cases start
  | true =>
  simp only [↓reduceIte] at start
  obtain ⟨hv4_ok, hv6_ok⟩ := hb1_spec rfl
  -- Unpack `Ip.new`
  obtain ⟨opt_ip, hnew, start⟩ := bind_eq_ok_elim start
  cases opt_ip with
  | none => rw [Result.ok.injEq] at start; cases start
  | some ip0 =>
  -- Extract layout, fit, owed, host, reasm from `Ip.new = ok (some ip0)`
  unfold Ip.new at hnew
  obtain ⟨need, hlay, hnew⟩ := bind_eq_ok_elim hnew
  have hlay_eq : need = lay0 := by
    have := hlay0.symm.trans hlay
    rw [Result.ok.injEq] at this
    exact this.symm
  subst hlay_eq
  obtain ⟨bfit, hfit, hnew⟩ := bind_eq_ok_elim hnew
  cases bfit with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at hnew; rw [Result.ok.injEq] at hnew; cases hnew
  | true =>
  simp only [↓reduceIte] at hnew
  -- Unpack `memory.layout`
  have hlay_facts : LayoutFacts limits need := by
    unfold memory.layout at hlay
    have hdmax : reasm.DATA_MAX = 65472#usize := by unfold reasm.DATA_MAX; rfl
    let capped : Usize := if limits.data_max > reasm.DATA_MAX then reasm.DATA_MAX else limits.data_max
    have hcap_ok : (if limits.data_max > reasm.DATA_MAX then ok reasm.DATA_MAX else ok limits.data_max) = ok capped := by
      dsimp only [capped]; split_ifs <;> rfl
    have hcap_le : capped.val ≤ 65472 := by
      dsimp only [capped]; split_ifs with hgt
      · rw [hdmax]; decide
      · have : limits.data_max.val ≤ reasm.DATA_MAX.val := by scalar_tac
        rw [hdmax] at this; exact this
    rw [hcap_ok, bind_ok] at hlay
    obtain ⟨q8, hq8, hq8v⟩ := ok_of_spec (Usize.div_spec (x := capped) (y := 8#usize) (by decide))
    rw [hq8, bind_ok] at hlay
    obtain ⟨dm, hdm, hdmv⟩ := ok_of_spec (Usize.mul_spec (x := q8) (y := 8#usize) (by scalar_tac))
    rw [hdm, bind_ok] at hlay
    have h8u : (8#usize : Usize).val = 8 := rfl
    have hdm_le : dm.val ≤ 65472 := by rw [hdmv, hq8v, h8u]; omega
    have hdm_mod : dm.val % 8 = 0 := by rw [hdmv, h8u]; omega
    obtain ⟨sb, hsb, hsbv⟩ := slot_bytes_spec dm hdm_le
    rw [hsb, bind_ok] at hlay
    obtain ⟨rb, hmul1, hlay⟩ := bind_eq_ok_elim hlay
    have hrbv : rb.val = limits.slots.val * slotBytesNat dm.val := by
      rw [usize_mul_ok_val hmul1, hsbv]
    obtain ⟨mb, hmul2, hlay⟩ := bind_eq_ok_elim hlay
    rw [Result.ok.injEq] at hlay
    subst hlay
    have hmbv : mb.val = limits.messages.val * limits.message_bytes.val := usize_mul_ok_val hmul2
    exact { slots_eq := rfl, data_max_le := hdm_le, data_max_aligned := hdm_mod, reassembly_bytes_eq := hrbv,
            messages_eq := rfl, message_bytes_eq := rfl, messages_bytes_eq := hmbv }
  have hneed_sl := hlay_facts.slots_eq
  have hneed_dm_le := hlay_facts.data_max_le
  have hneed_dm_mod := hlay_facts.data_max_aligned
  have hneed_rb := hlay_facts.reassembly_bytes_eq
  have hneed_msg := hlay_facts.messages_eq
  have hneed_mbytes := hlay_facts.message_bytes_eq
  have hneed_mb := hlay_facts.messages_bytes_eq
  -- Unpack `memory.Arenas.fit = ok true`
  obtain ⟨sa4, hsa4⟩ := hlaws.ref4 arenas.addresses4
  obtain ⟨sa6, hsa6⟩ := hlaws.ref6 arenas.addresses6
  obtain ⟨sr4, backR4, hatR4⟩ := Machines.Storage.SliceLawful.fields_at hlaws.lawR4 arenas.routes4
  have hsr4 := hatR4.ref_eq
  have hmutR4 := hatR4.mut_eq
  obtain ⟨sr6, backR6, hatR6⟩ := Machines.Storage.SliceLawful.fields_at hlaws.lawR6 arenas.routes6
  have hsr6 := hatR6.ref_eq
  have hmutR6 := hatR6.mut_eq
  obtain ⟨ssl, hssl⟩ := hlaws.refSl arenas.slots
  obtain ⟨sre, hsre⟩ := hlaws.refRe arenas.reassembly
  obtain ⟨sms, hsms⟩ := hlaws.refM arenas.messages
  obtain ⟨smb, hsmb⟩ := hlaws.refB arenas.message_bytes
  have hfit_facts : need.slots.val ≤ ssl.length ∧ need.reassembly_bytes.val ≤ sre.length ∧
      need.messages.val ≤ sms.length ∧ need.messages_bytes.val ≤ smb.length := by
    unfold memory.Arenas.fit at hfit
    rw [hsa4, bind_ok] at hfit
    by_cases c1 : Slice.len sa4 < need.addresses4; · simp [c1] at hfit
    simp only [c1, ↓reduceIte, hsa6, bind_ok] at hfit
    by_cases c2 : Slice.len sa6 < need.addresses6; · simp [c2] at hfit
    simp only [c2, ↓reduceIte, hsr4, bind_ok] at hfit
    by_cases c3 : Slice.len sr4 < need.routes4; · simp [c3] at hfit
    simp only [c3, ↓reduceIte, hsr6, bind_ok] at hfit
    by_cases c4 : Slice.len sr6 < need.routes6; · simp [c4] at hfit
    simp only [c4, ↓reduceIte, hssl, bind_ok] at hfit
    by_cases c5 : Slice.len ssl < need.slots; · simp [c5] at hfit
    simp only [c5, ↓reduceIte, hsre, bind_ok] at hfit
    by_cases c6 : Slice.len sre < need.reassembly_bytes; · simp [c6] at hfit
    simp only [c6, ↓reduceIte, hsms, bind_ok] at hfit
    by_cases c7 : Slice.len sms < need.messages; · simp [c7] at hfit
    simp only [c7, ↓reduceIte, hsmb, bind_ok, Result.ok.injEq, decide_eq_true_eq] at hfit
    exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩
  obtain ⟨hssl_len, hsre_len, hsms_len, hsmb_len⟩ := hfit_facts
  -- Evaluate `icmp.Icmp.new`
  obtain ⟨backMs, hmutMs, hbackMs⟩ := hlaws.mutM arenas.messages sms hsms
  obtain ⟨sms1, hfillMs, hsms1_len⟩ := slice_fill_len icmp.Message.Insts.CoreCloneClone
    (fun _ => rfl) sms icmp.NO_MESSAGE
  let owed0 : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb :=
    { queue := backMs sms1, bytes := arenas.message_bytes,
      count := need.messages, size := need.message_bytes, start := 0#usize, len := 0#usize }
  have howed_ok : icmp.Icmp.new mem arenas.messages arenas.message_bytes need = ok owed0 := by
    unfold icmp.Icmp.new; rw [bind_pair_ok hmutMs, hfillMs, bind_ok]
  have howes0 : Owes mem owed0 [] := by
    dsimp only [owed0]
    refine ⟨by rw [hneed_msg]; exact hmsg_pos, by rw [hneed_msg]; exact hmsg_pos,
      by simp, by rw [hneed_msg, hneed_mbytes, ← hneed_mb]; scalar_tac,
      by rw [hneed_mbytes]
         have h32 : 65535 ≤ U32.max := by simp [U32.max, U32.numBits]
         exact Nat.le_trans hmb_hi h32, rfl,
      sms1, smb, hbackMs sms1 hsms1_len, hsmb, by rw [hsms1_len]; exact hsms_len,
      by rw [hneed_msg, hneed_mbytes, ← hneed_mb]; exact hsmb_len, fun _ hi => by simp at hi⟩
  -- Evaluate `Host.new`
  obtain ⟨hlim_new, hlimInv0⟩ := limitInv_new
  obtain ⟨p0, hp0_ok, hp0_v⟩ := ok_of_spec (payload_limits_spec config.mtu hmtu_576 hmtu_hi)
  obtain ⟨back4, hmut4, hback4⟩ := hlaws.mut4 arenas.addresses4 sa4 hsa4
  obtain ⟨sa4', hfill4, hsa4'_len⟩ := slice_fill_len Cidr4.Insts.CoreCloneClone (fun _ => rfl) sa4 NO_CIDR4
  obtain ⟨back6, hmut6, hback6⟩ := hlaws.mut6 arenas.addresses6 sa6 hsa6
  obtain ⟨sa6', hfill6, hsa6'_len⟩ := slice_fill_len Cidr6.Insts.CoreCloneClone (fun _ => rfl) sa6 NO_CIDR6
  obtain ⟨sr4', hfillR4, _⟩ := slice_fill_len routes.Route4.Insts.CoreCloneClone (fun _ => rfl) sr4 routes.NO_ROUTE4
  obtain ⟨sr6', hfillR6, _⟩ := slice_fill_len routes.Route6.Insts.CoreCloneClone (fun _ => rfl) sr6 routes.NO_ROUTE6
  let h0 : Host M A4 A6 R4 R6 Sl Re Ms Mb :=
    { config := config, v4 := back4 sa4', v4_len := 0#usize, v6 := back6 sa6', v6_len := 0#usize,
      last4 := (0#u32, none), last6 := (0#u128, 0#u128, none),
      limit := { tokens := 10#u64, last := 0#u64 }, limit4 := { tokens := 10#u64, last := 0#u64 },
      icmp := owed0, payload_max := p0, routes4_len := 0#usize, routes6_len := 0#usize,
      now := 0#u64, last4_until := core.num.U64.MAX, last6_until := core.num.U64.MAX,
      routes4 := backR4 sr4', routes6 := backR6 sr6', want_wake := core.num.U64.MAX,
      redirect4_src := 0#u32, redirect4_dst := 0#u32, redirect4_tos := 0#u8,
      redirect4_set := false, redirect4_gw := 0#u32,
      groups4_len := 0#usize, groups6_len := 0#usize,
      groups4 := Array.repeat 8#usize multicast.NO_GROUP4,
      groups6 := Array.repeat 8#usize multicast.NO_GROUP6,
      pmtu6 := Array.repeat 61#usize NO_PMTU6,
      link_mtu6 := 0#u32, acquiring4 := .No, pmtu4 := Array.repeat 61#usize NO_PMTU4 }
  have hh0_ok : Host.new mem config arenas.addresses4 arenas.addresses6 arenas.routes4 arenas.routes6 owed0 = ok h0 := by
    unfold Host.new
    rw [hlim_new, bind_ok, hp0_ok, bind_ok, bind_pair_ok hmut4, hfill4, bind_ok,
      bind_pair_ok hmut6, hfill6, bind_ok, bind_pair_ok hmutR4, hfillR4, bind_ok,
      bind_pair_ok hmutR6, hfillR6, bind_ok]
  -- Evaluate `reasm.Reassembly.new` (keep polymorphic in `cfg`!)
  have hreasm_all := reasm_new_spec mem ⟨hlaws.lawSl, hlaws.lawRe⟩ arenas.reassembly arenas.slots need
    hneed_dm_le hneed_dm_mod ⟨ssl, hssl, hssl_len⟩
    ⟨sre, hsre, by rw [hneed_sl, ← hneed_rb]; exact hsre_len⟩
  obtain ⟨r0, hnew0⟩ := hreasm_all (hostOf config addrs4.val addrs6.val [] [])
  have hr0_ok := hnew0.ok_eq
  have hr0_cnt := hnew0.count_eq
  have hr0_dm := hnew0.data_max_eq
  have hr0_hold := hnew0.holding_eq
  rw [howed_ok, bind_ok, hh0_ok, bind_ok, hr0_ok, bind_ok, Result.ok.injEq, Option.some.injEq] at hnew
  subst hnew
  dsimp only at start
  -- Run the 4 build loops!
  obtain ⟨ip1, ok1, hloop0Post⟩ :=
    build_loop0_spec mem hlaws addrs4 addrs4.length { host := h0, reasm := r0 } true 0#usize []
      (by simp) (by simp) ⟨sa4', hback4 sa4' hsa4'_len, by simp [h0], by simp [h0]⟩
  have hl0 := hloop0Post.run; have hr1 := hloop0Post.reasm_eq; have hc1 := hloop0Post.config_mtu
  have hv6_1 := hloop0Post.v6_eq; have hv6l_1 := hloop0Post.v6_len_eq
  have hlim1 := hloop0Post.limit_eq; have hlim4_1 := hloop0Post.limit4_eq
  have hicmp1 := hloop0Post.icmp_eq; have hr4l1 := hloop0Post.routes4_len_eq
  have hr6l1 := hloop0Post.routes6_len_eq; have hnow1 := hloop0Post.now_eq
  have hww1 := hloop0Post.want_wake_eq; have hpm1 := hloop0Post.pmtu6_eq
  have hg4l1 := hloop0Post.groups4_len_eq; have hg6l1 := hloop0Post.groups6_len_eq
  have hg4_1 := hloop0Post.groups4_eq; have hg6_1 := hloop0Post.groups6_eq
  have hacquiring1 := hloop0Post.acquiring4_eq; have hpost0 := hloop0Post.added
  rw [bind_pair_ok hl0] at start
  obtain ⟨ip2, ok2, hloop1Post⟩ :=
    build_loop1_spec mem hlaws addrs6 addrs6.length ip1 ok1 0#usize []
      (by simp) (by simp) ⟨sa6', by rw [hv6_1]; exact hback6 sa6' hsa6'_len,
        by rw [hv6l_1]; simp [h0], by rw [hv6l_1]; simp [h0]⟩
  have hl1 := hloop1Post.run; have hr2 := hloop1Post.reasm_eq; have hc2 := hloop1Post.config_mtu
  have hv4_2 := hloop1Post.v4_eq; have hv4l_2 := hloop1Post.v4_len_eq
  have hlim2 := hloop1Post.limit_eq; have hlim4_2 := hloop1Post.limit4_eq
  have hicmp2 := hloop1Post.icmp_eq; have hr4l2 := hloop1Post.routes4_len_eq
  have hr6l2 := hloop1Post.routes6_len_eq; have hnow2 := hloop1Post.now_eq
  have hww2 := hloop1Post.want_wake_eq; have hpm2 := hloop1Post.pmtu6_eq
  have hg4l2 := hloop1Post.groups4_len_eq; have hg6l2 := hloop1Post.groups6_len_eq
  have hg4_2 := hloop1Post.groups4_eq; have hg6_2 := hloop1Post.groups6_eq
  have hacquiring2 := hloop1Post.acquiring4_eq; have hpost1 := hloop1Post.added
  rw [bind_pair_ok hl1] at start
  obtain ⟨ip3, ok3, hloop2Post⟩ :=
    build_loop2_spec mem groups4 groups4.length ip2 ok2 0#usize []
      (by simp) (by simp) (by rw [hg4l2, hg4l1]; simp [h0]) (by rw [hg4l2, hg4l1]; simp [h0])
  have hl2 := hloop2Post.run; have hr3 := hloop2Post.reasm_eq; have hc3 := hloop2Post.config_mtu
  have hv4_3 := hloop2Post.v4_eq; have hv4l_3 := hloop2Post.v4_len_eq
  have hv6_3 := hloop2Post.v6_eq; have hv6l_3 := hloop2Post.v6_len_eq
  have hlim3 := hloop2Post.limit_eq; have hlim4_3 := hloop2Post.limit4_eq
  have hicmp3 := hloop2Post.icmp_eq; have hr4l3 := hloop2Post.routes4_len_eq
  have hr6l3 := hloop2Post.routes6_len_eq; have hnow3 := hloop2Post.now_eq
  have hww3 := hloop2Post.want_wake_eq; have hpm3 := hloop2Post.pmtu6_eq
  have hg6l3 := hloop2Post.groups6_len_eq; have hg6_3 := hloop2Post.groups6_eq
  have hg4le3 := hloop2Post.groups4_len_le; have hacquiring3 := hloop2Post.acquiring4_eq
  have hpost2 := hloop2Post.joined
  rw [bind_pair_ok hl2] at start
  obtain ⟨ip4, ok4, hloop3Post⟩ :=
    build_loop3_spec mem groups6 groups6.length ip3 ok3 0#usize []
      (by simp) (by simp) (by rw [hg6l3, hg6l2, hg6l1]; simp [h0]) (by rw [hg6l3, hg6l2, hg6l1]; simp [h0])
  have hl3 := hloop3Post.run; have hr4 := hloop3Post.reasm_eq; have hc4 := hloop3Post.config_mtu
  have hv4_4 := hloop3Post.v4_eq; have hv4l_4 := hloop3Post.v4_len_eq
  have hv6_4 := hloop3Post.v6_eq; have hv6l_4 := hloop3Post.v6_len_eq
  have hlim4_f := hloop3Post.limit_eq; have hlim44_f := hloop3Post.limit4_eq
  have hicmp4 := hloop3Post.icmp_eq; have hr4l4 := hloop3Post.routes4_len_eq
  have hr6l4 := hloop3Post.routes6_len_eq; have hnow4 := hloop3Post.now_eq
  have hww4 := hloop3Post.want_wake_eq; have hpm4 := hloop3Post.pmtu6_eq
  have hg4l4 := hloop3Post.groups4_len_eq; have hg4_4 := hloop3Post.groups4_eq
  have hg6le4 := hloop3Post.groups6_len_le; have hacquiring4 := hloop3Post.acquiring4_eq
  have hpost3 := hloop3Post.joined
  rw [bind_pair_ok hl3] at start
  cases ok4 with
  | false => simp at start
  | true =>
  simp only [↓reduceIte] at start
  obtain ⟨hok3, hgrp6_ok, hgrp6_any⟩ := hpost3 rfl
  obtain ⟨hok2, hgrp4_ok, hgrp4_any⟩ := hpost2 hok3
  obtain ⟨hok1, haddr6_fin⟩ := hpost1 hok2
  obtain ⟨_, haddr4_fin⟩ := hpost0 hok1
  have hz0 : (0#usize : Usize).val = 0 := rfl
  simp only [hz0, List.drop_zero, List.nil_append] at hgrp6_ok hgrp6_any hgrp4_ok hgrp4_any haddr6_fin haddr4_fin
  -- Unpack `Ip.configured`
  unfold Ip.configured at start
  have hcfg4 : ip4.host.config = config := hc4.1.trans (hc3.1.trans (hc2.1.trans hc1.1))
  have hlink4 : ip4.host.link_mtu6 = 0#u32 := hc4.2.trans (hc3.2.trans (hc2.2.trans hc1.2))
  have mtu : Host.mtu6 mem { ip4.host with
      config := config, last4 := (0#u32, none), last6 := (0#u128, 0#u128, none),
      last4_until := core.num.U64.MAX, last6_until := core.num.U64.MAX,
      redirect4_set := false, redirect4_gw := 0#u32,
      pmtu4 := Array.repeat 61#usize NO_PMTU4 } = ok config.mtu := by
    unfold Host.mtu6
    simp only [hlink4, ↓reduceIte]
  rcases p0 with ⟨p4, p6⟩
  simp only [hcfg4, hp0_ok, bind_ok, uncurry_apply_pair, mtu, Result.ok.injEq,
    Option.some.injEq] at start
  subst start
  let g4' : List U32 := ip4.host.groups4.val.take ip4.host.groups4_len.val
  let g6' : List U128 := ip4.host.groups6.val.take ip4.host.groups6_len.val
  have hg4'_any : ∀ x, g4'.any (fun g => decide (g = x)) = groups4.val.any (fun g => decide (g = x)) := by
    intro x; dsimp only [g4']; rw [hg4_4, hg4l4]; exact hgrp4_any x
  have hg6'_any : ∀ x, g6'.any (fun g => decide (g = x)) = groups6.val.any (fun g => decide (g = x)) := hgrp6_any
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
  obtain ⟨r0', hnew0'⟩ := hreasm_all (hostOf config addrs4.val addrs6.val g4' g6')
  have hr0'_ok := hnew0'.ok_eq
  have hrinv0' := hnew0'.inv
  rw [hr0_ok, Result.ok.injEq] at hr0'_ok; subst hr0'_ok
  have hr4_eq : ip4.reasm = r0 := hr4.trans (hr3.trans (hr2.trans hr1))
  have hicmp_eq : ip4.host.icmp = owed0 := hicmp4.trans (hicmp3.trans (hicmp2.trans hicmp1))
  have hlim_eq : ip4.host.limit = { tokens := 10#u64, last := 0#u64 } := hlim4_f.trans (hlim3.trans (hlim2.trans hlim1))
  have hlim4_eq : ip4.host.limit4 = { tokens := 10#u64, last := 0#u64 } := hlim44_f.trans (hlim4_3.trans (hlim4_2.trans hlim4_1))
  have hnow_eq : ip4.host.now = 0#u64 := hnow4.trans (hnow3.trans (hnow2.trans hnow1))
  have hww_eq : ip4.host.want_wake = core.num.U64.MAX := hww4.trans (hww3.trans (hww2.trans hww1))
  have hr4l_eq : ip4.host.routes4_len = 0#usize := hr4l4.trans (hr4l3.trans (hr4l2.trans hr4l1))
  have hr6l_eq : ip4.host.routes6_len = 0#usize := hr6l4.trans (hr6l3.trans (hr6l2.trans hr6l1))
  refine ⟨g4', g6',
    { host_eq := hcfg_eq_host, inv := ?_, v6_inv := (fun _ _ h => by cases h), now_zero := hnow_eq,
      want_max := hww_eq,
      icmp_pos := by
        show 0 < ip4.host.icmp.count.val; rw [hicmp_eq]; show 0 < need.messages.val; rw [hneed_msg]
        exact hmsg_pos
      slots_pos := by show 0 < ip4.reasm.count.val; rw [hr4_eq, hr0_cnt, hneed_sl]; exact hslots_pos
      hold_none := by show ip4.reasm.holding = ip4.reasm.count; rw [hr4_eq, hr0_hold, hr0_cnt]
      timeout_half := hto_half }⟩
  have hpm_eq : ip4.host.pmtu6 = Array.repeat 61#usize NO_PMTU6 := hpm4.trans (hpm3.trans (hpm2.trans hpm1))
  exact
    { memLaws := hlaws
      cfgEq := rfl
      cfgOk := hcfgOk
      pmax := by
        refine { payload4 := hp0_v.1, payload6 := ?_, mtu6_eq := ?_, mtu6_floor := Nat.min_le_left _ _,
                 mtu6_le := le_rfl }
        · change _ = min (config.mtu.val - 40) 65535
          rw [Nat.min_eq_left (by omega)]
          exact hp0_v.2
        · change config.mtu.val =
            (if ip4.host.link_mtu6 = 0#u32 then config.mtu.val else ip4.host.link_mtu6.val)
          simp only [hlink4, ↓reduceIte]
      addr4 := by show ∃ s4 : Slice Cidr4, _ ∧ ip4.host.v4_len.val ≤ s4.length ∧ _; rw [hv4_4, hv4_3, hv4_2, hv4l_4, hv4l_3, hv4l_2]; exact haddr4_fin
      addr6 := by show ∃ s6 : Slice Cidr6, _ ∧ ip4.host.v6_len.val ≤ s6.length ∧ _; rw [hv6_4, hv6_3, hv6l_4, hv6l_3]; exact haddr6_fin
      groups4Len := by rw [hg4l4]; exact hg4le3
      groups4Take := rfl
      groups6Len := hg6le4
      groups6Take := rfl
      last4 := fun _ _ h => by cases h
      last4Redir := fun h => by cases h
      last6 := fun _ _ _ h => by cases h
      reasm := by show ReasmInv mem _ ip4.reasm []; rw [hr4_eq]; exact hrinv0'
      reasmV4Ok := fun _ _ h => nomatch h
      owed := by show Owes mem ip4.host.icmp []; rw [hicmp_eq]; exact howes0
      icmpCountHalf := by show ip4.host.icmp.count.val + ip4.host.icmp.count.val ≤ Usize.max; rw [hicmp_eq]; show need.messages.val + need.messages.val ≤ Usize.max; rw [hneed_msg]; exact hmsg_half
      icmpSizeMtu := by show config.mtu.val ≤ ip4.host.icmp.size.val; rw [hicmp_eq]; show config.mtu.val ≤ need.message_bytes.val; rw [hneed_mbytes]; exact hmb_lo
      icmpSizeMax := by show ip4.host.icmp.size.val ≤ 65535; rw [hicmp_eq]; show need.message_bytes.val ≤ 65535; rw [hneed_mbytes]; exact hmb_hi
      owedOk := fun _ h => nomatch h
      limit := by show LimitInv ip4.host.limit []; rw [hlim_eq]; exact hlimInv0
      limit4 := by show ip4.host.limit4.tokens.val ≤ 10; rw [hlim4_eq]; decide
      limitLeNow := by show ip4.host.limit.last.val ≤ ip4.host.now.val; rw [hlim_eq, hnow_eq]
      nowBelowMax := by show ip4.host.now.val < U64.max; rw [hnow_eq]; simp [U64.max, U64.numBits]
      paths := pathsInv_initial config (initialWholeState _ _).paths
        (initialWholeState_initial (slots := ip4.reasm.count.val) (ring := ip4.host.icmp.count.val)
          (by rw [hr4_eq, hr0_cnt, hneed_sl]; exact hslots_pos)
          (by rw [hicmp_eq]; show 1 ≤ need.messages.val; rw [hneed_msg]; exact hmsg_pos)).1
      sent4Atomic := fun _ h => nomatch h
      heldNone := rfl
      holdNone := by show ip4.reasm.holding = ip4.reasm.count; rw [hr4_eq, hr0_hold, hr0_cnt]
      anyIpOff := hany
      routes4Empty := hr4l_eq
      routes6Empty := hr6l_eq
      slotsFrozen := rfl
      ringFrozen := rfl
      dataRoom := by
        rw [hr4_eq, hr0_dm]
        unfold FictionetSpec.Ip.Host.limit4 hostOf RfcFormIpReading.ipHostOf
        dsimp only [ipv4MinReassembly]
        omega
      sound := fun _ _ h => nomatch h
      v4Live := fun _ _ _ _ _ h => nomatch h
      pmtu6Paths := by
        show (initialWholeState ip4.reasm.count.val ip4.host.icmp.count.val).paths.paths = IpLayerPmtu.pmtuPaths ip4.host.pmtu6.val
        rw [hpm_eq, Array.repeat_val]
        exact (pmtuPathsFrom_none _ 0).symm
      pmtu6Table := by
        show IpLayerPmtu.TableOk config.mtu.val ip4.host.pmtu6.val
        rw [hpm_eq, Array.repeat_val]
        exact tableOk_none _ _
      pmtu4Cache := by
        change (fun _ => none) = IpLayerPmtu.ipv4CacheOf (Array.repeat 61#usize NO_PMTU4)
        funext j
        simp only [IpLayerPmtu.ipv4CacheOf, Array.repeat_val, List.getElem_replicate, NO_PMTU4, ↓reduceIte]
      pmtu4Floor := by
        change ∀ row ∈ (Array.repeat 61#usize NO_PMTU4).val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val
        intro row hrow
        rw [Array.repeat_val, List.mem_replicate] at hrow
        simp [hrow.2, NO_PMTU4]
      acquiring4 := by
        have initialMode := hacquiring4.trans (hacquiring3.trans (hacquiring2.trans hacquiring1))
        change _ = (match ip4.host.acquiring4 with | .No => false | .OnLink => true)
        simp only [initialMode, h0, initialWholeState] }

end IpLayerBuild
