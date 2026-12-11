import FictionetStack
import IpLayer.Effect.MemoryLayout
import IpLayer.Effect.New
import IpLayer.Effect.HostNew
import IpLayer.Lemmas.Reassembles
import StackProofs.Lemmas.EffectSupport
import StackProofs.Effect.Stack.New

/-! # Configured IP limits

The configured limit computation reads the two storage dimensions. The
concrete arithmetic lemmas below retain the previous configuration as a
special case; they do not characterize an arbitrary configured stack. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

/-- The limit computation performed at the start of the IP constructor. -/
def configuredIpLimits (R MB : Usize) : Result fictionet_layer_ip.memory.Limits := do
  let message ← MB / fictionet_layer_ip.icmp.QUEUE
  let data ← fictionet_layer_ip.memory.data_in R fictionet_layer_ip.reasm.SLOTS
  fictionet_layer_ip.memory.Limits.new message data

theorem configuredIpLimits_of_ip_layer {R MB mtu : Usize} {ip : StackEffect.StackIp R MB}
    (run : ip_layer R MB mtu = ok (some ip)) :
    ∃ limits config,
      configuredIpLimits R MB = ok limits ∧
      fictionet_layer_ip.memory.reassembles limits mtu = ok true ∧
      ¬ limits.message_bytes < mtu ∧
      fictionet_layer_ip.Config.new mtu = ok config ∧
      fictionet_layer_ip.Ip.new (StackEffect.stackMem R MB) config limits
        (StackEffect.stackIpArenas R MB) = ok (some ip) := by
  obtain ⟨message, data, rest⟩ := StackEffect.ip_layer_some_limits run
  obtain ⟨limits, config, hmessage, remaining⟩ := rest
  obtain ⟨hdata, hlimits, post⟩ := remaining
  refine ⟨limits, config, ?_, post⟩
  simp only [configuredIpLimits, hmessage, Std.bind_ok, hdata, hlimits]

/-- A successful IP constructor passed `limits_valid` on its computed limits
and the link's MTU: the check `Ip::build` makes. -/
theorem configuredIpLimits_valid_of_ip_layer {R MB mtu : Usize} {ip : StackEffect.StackIp R MB}
    (run : ip_layer R MB mtu = ok (some ip)) :
    ∃ limits,
      configuredIpLimits R MB = ok limits ∧
      fictionet_layer_ip.memory.limits_valid limits mtu = ok true := by
  obtain ⟨limits, config, computed, _, _, configured, created⟩ := configuredIpLimits_of_ip_layer run
  have hmtu : config.mtu = mtu := by
    unfold fictionet_layer_ip.Config.new at configured
    obtain rfl := Result.ok_injective configured
    rfl
  cases IpEffect.ip_new_to_run _ _ _ _ _ created with
  | created valid =>
    rw [hmtu] at valid
    exact ⟨limits, computed, valid⟩

/-- A successful constructor reads back its computed layout and stores its
configuration and table limits in the host. -/
theorem configuredIpLayout_of_ip_layer {R MB mtu : Usize} {ip : StackEffect.StackIp R MB}
    (run : ip_layer R MB mtu = ok (some ip)) :
    ∃ limits config layout,
      configuredIpLimits R MB = ok limits ∧
      fictionet_layer_ip.Config.new mtu = ok config ∧
      fictionet_layer_ip.memory.layout limits = ok layout ∧
      ip.host.config = config ∧
      ip.host.address_limits = (layout.addresses4, layout.addresses6) ∧
      ip.host.route_limits = (layout.routes4, layout.routes6) ∧
      ip.host.path_mtu_entries = layout.path_mtu_entries := by
  obtain ⟨limits, config, computed, post⟩ := configuredIpLimits_of_ip_layer run
  match post with
  | And.intro _ (And.intro _ (And.intro configured created)) =>
    refine match IpEffect.ip_new_to_run (StackEffect.stackMem R MB) config limits
      (StackEffect.stackIpArenas R MB) (some ip) created with
    | .created (layout := layout) (owed := owed) (hostState := host)
        _ layoutCall _ _ newHost _ hostEq _ _ => ?_
    let arenas := StackEffect.stackIpArenas R MB
    obtain ⟨witness, hostRun⟩ := IpEffect.host_new_to_run (StackEffect.stackMem R MB) config
      arenas.addresses4 arenas.addresses6 arenas.routes4 arenas.routes6 owed
      (arenas.path_mtu4, arenas.path_mtu6) host newHost
    refine ⟨limits, config, layout, ?_⟩
    exact And.intro computed (And.intro configured (And.intro layoutCall
      (And.intro (by rw [hostEq, hostRun.outEq]; rfl)
        (And.intro (by rw [hostEq]) (And.intro (by rw [hostEq]) (by rw [hostEq]))))))

/-- The reassembly data calculation for the previous configuration. -/
theorem REASSEMBLY_DATA_eq : fictionet_layer_ip.memory.reassembly_data 9000#usize = ok 8984#usize := by
  obtain ⟨d, hd, hdv⟩ := IpLayerReassembles.reassembly_data_val 9000#usize (by decide)
  rw [hd]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hdv]
  rfl

/-- Limits of the previous concrete configuration. -/
def ipLimits : fictionet_layer_ip.memory.Limits :=
  { addresses4 := 4#usize, addresses6 := 4#usize, routes4 := 8#usize, routes6 := 8#usize,
    slots := 4#usize, data_max := 8984#usize, messages := 2#usize, message_bytes := 1500#usize,
    path_mtu_entries := (61#usize, 61#usize) }

/-- The layout `memory::layout` computes from `ipLimits`. -/
def ipLayout : fictionet_layer_ip.memory.Layout :=
  { addresses4 := 4#usize, addresses6 := 4#usize, routes4 := 8#usize, routes6 := 8#usize,
    slots := 4#usize, data_max := 8984#usize, reassembly_bytes := 40940#usize,
    messages := 2#usize, message_bytes := 1500#usize, messages_bytes := 3000#usize,
    path_mtu_entries := (61#usize, 61#usize) }

theorem ip_limits_new :
    fictionet_layer_ip.memory.Limits.new 1500#usize 8984#usize = ok ipLimits := by
  unfold fictionet_layer_ip.memory.Limits.new fictionet_layer_ip.ADDRESSES
    fictionet_layer_ip.routes.ROUTES fictionet_layer_ip.reasm.SLOTS fictionet_layer_ip.icmp.QUEUE
    fictionet_layer_ip.PMTU4_SLOTS fictionet_layer_ip.PMTU6_SLOTS ipLimits
  rfl

theorem div_ceil_8984_8 :
    core.num.Usize.div_ceil 8984#usize 8#usize = ok 1123#usize := by
  obtain ⟨dc, hdc, hlo, hhi⟩ := ok_of_spec
    (core.num.Usize.div_ceil.spec_bounds 8984#usize 8#usize (by scalar_tac))
  have h8984 : (8984#usize).val = 8984 := rfl
  have h8 : (8#usize).val = 8 := rfl
  rw [h8984, h8] at hlo hhi
  have hdc_eq : dc = 1123#usize := by scalar_tac
  rw [← hdc_eq]; exact hdc

theorem slot_bytes_8984 :
    fictionet_layer_ip.reasm.slot_bytes 8984#usize = ok 10235#usize := by
  unfold fictionet_layer_ip.reasm.slot_bytes fictionet_layer_ip.reasm.HEAD
  have h1 : (128#usize + 8984#usize : Result Usize) = ok 9112#usize :=
    usize_add_eq 128#usize 8984#usize 9112#usize rfl
  have h2 : (9112#usize + 1123#usize : Result Usize) = ok 10235#usize :=
    usize_add_eq 9112#usize 1123#usize 10235#usize rfl
  rw [h1, Std.bind_ok, div_ceil_8984_8, Std.bind_ok, h2]

theorem ip_layout_eq : fictionet_layer_ip.memory.layout ipLimits = ok ipLayout := by
  have hdiv : (8984#usize / 8#usize : Result Usize) = ok 1123#usize := by
    obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.div_spec (x := 8984#usize) (y := 8#usize) (by scalar_tac))
    rw [hq]; congr 1; scalar_tac
  have hmul8 : (1123#usize * 8#usize : Result Usize) = ok 8984#usize := by
    obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.mul_spec (x := 1123#usize) (y := 8#usize) (by scalar_tac))
    rw [hm]; congr 1; scalar_tac
  have h3 : (4#usize * 10235#usize : Result Usize) = ok 40940#usize := by
    obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.mul_spec (x := 4#usize) (y := 10235#usize) (by scalar_tac))
    rw [hm]; congr 1; scalar_tac
  have h4 : (2#usize * 1500#usize : Result Usize) = ok 3000#usize := by
    obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 1500#usize) (by scalar_tac))
    rw [hm]; congr 1; scalar_tac
  have hcapped : IpEffect.cappedDataMax ipLimits = 8984#usize := by
    unfold IpEffect.cappedDataMax ipLimits
    rw [IpEffect.reasm_DATA_MAX_eq]
    simp only [show ¬ (8984#usize > 65472#usize) by decide, ↓reduceIte]
  rw [IpEffect.layout_effect]
  exact ⟨{ eighths := 1123#usize, slotBytes := 10235#usize },
    { eighthsCall := by rw [hcapped]; exact hdiv
      dataMaxCall := hmul8
      slotBytesCall := slot_bytes_8984
      reassemblyBytesCall := h3
      messagesBytesCall := h4
      addresses4Eq := rfl
      addresses6Eq := rfl
      routes4Eq := rfl
      routes6Eq := rfl
      slotsEq := rfl
      messagesEq := rfl
      messageBytesEq := rfl
      pathMtuEntriesEq := rfl }⟩

/-- With the stack's limits, `memory::reassembles` holds exactly for an MTU of
at most 9004 octets: a slot holds 8984 data octets behind a 20-octet header. -/
theorem ip_reassembles (mtu : Usize) :
    fictionet_layer_ip.memory.reassembles ipLimits mtu = ok (decide (mtu.val ≤ 9004)) := by
  have hhdr : fictionet_layer_ip.v4.HEADER = 20#usize := by
    unfold fictionet_layer_ip.v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hdp : (ipLayout.data_max + fictionet_layer_ip.v4.HEADER : Result Usize) = ok 9004#usize := by
    rw [hhdr]; exact usize_add_eq 8984#usize 20#usize 9004#usize rfl
  obtain ⟨e, he, hev⟩ := IpLayerReassembles.emtu_r_val mtu
  rw [IpLayerReassembles.reassembles_of_layout ip_layout_eq hdp he]
  congr 1
  have h4 : ((4#usize : Usize) != 0#usize) = true := by decide
  simp only [ipLimits, h4, Bool.true_and]
  by_cases h : mtu.val ≤ 9004
  · have hge : (9004#usize : Usize) ≥ e := by scalar_tac
    simp [h, hge]
  · have hge : ¬ ((9004#usize : Usize) ≥ e) := by scalar_tac
    simp [h, hge]

end StackDifftest
