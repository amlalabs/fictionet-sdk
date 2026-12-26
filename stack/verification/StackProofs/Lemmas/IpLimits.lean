import FictionetStack
import IpLayer.Effect.MemoryLayout
import IpLayer.Effect.New
import IpLayer.Effect.HostNew
import StackProofs.Lemmas.EffectSupport
import StackProofs.Effect.Stack.New

/-! # Configured IP limits

The configured limit computation reads the two storage dimensions. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

/-- The limit computation performed at the start of the IP constructor. -/
def configuredIpLimits (R MB : Usize) : Result fictionet_layer_ip.memory.Limits := do
  let message ← MB / fictionet_layer_ip.icmp.QUEUE
  let data ← fictionet_layer_ip.memory.data_in R fictionet_layer_ip.reasm.SLOTS
  fictionet_layer_ip.memory.Limits.new message data

/-- `configuredIpLimits` always fixes the reassembly slot count to `4#usize`. -/
theorem configuredIpLimits_slots {R MB : Usize} {limits : fictionet_layer_ip.memory.Limits}
    (h : configuredIpLimits R MB = ok limits) : limits.slots = 4#usize := by
  unfold configuredIpLimits at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  unfold fictionet_layer_ip.memory.Limits.new at h
  rw [← Result.ok_injective h]
  unfold fictionet_layer_ip.reasm.SLOTS
  rfl

theorem configuredIpLimits_of_ip_layer {R MB mtu : Usize} {ipv4Key : Std.Array U8 32#usize}
    {ip : StackEffect.StackIp R MB}
    (run : ip_layer R MB mtu ipv4Key = ok (some ip)) :
    ∃ limits config,
      configuredIpLimits R MB = ok limits ∧
      fictionet_layer_ip.memory.reassembles limits mtu = ok true ∧
      ¬ limits.message_bytes < mtu ∧
      StackEffect.keyedIpConfig mtu ipv4Key = ok config ∧
      fictionet_layer_ip.Ip.new (StackEffect.stackMem R MB) config limits
        (StackEffect.stackIpArenas R MB) = ok (some ip) := by
  obtain ⟨message, data, rest⟩ := StackEffect.ip_layer_some_limits run
  obtain ⟨limits, config, hmessage, remaining⟩ := rest
  obtain ⟨hdata, hlimits, post⟩ := remaining
  refine ⟨limits, config, ?_, post⟩
  simp only [configuredIpLimits, hmessage, Std.bind_ok, hdata, hlimits]

/-- A successful IP constructor passed `limits_valid` on its computed limits
and the link's MTU: the check `Ip::build` makes. -/
theorem configuredIpLimits_valid_of_ip_layer {R MB mtu : Usize} {ipv4Key : Std.Array U8 32#usize}
    {ip : StackEffect.StackIp R MB}
    (run : ip_layer R MB mtu ipv4Key = ok (some ip)) :
    ∃ limits,
      configuredIpLimits R MB = ok limits ∧
      fictionet_layer_ip.memory.limits_valid limits mtu = ok true := by
  obtain ⟨limits, config, computed, _, _, configured, created⟩ := configuredIpLimits_of_ip_layer run
  have hmtu : config.mtu = mtu := by
    unfold StackEffect.keyedIpConfig fictionet_layer_ip.Config.new at configured
    simp only [Std.bind_ok, Result.ok.injEq] at configured
    rw [← configured]
  cases IpEffect.ip_new_to_run _ _ _ _ _ created with
  | created valid =>
    rw [hmtu] at valid
    exact ⟨limits, computed, valid⟩

/-- A successful constructor reads back its computed layout and stores its
configuration and table limits in the host. -/
theorem configuredIpLayout_of_ip_layer {R MB mtu : Usize} {ipv4Key : Std.Array U8 32#usize}
    {ip : StackEffect.StackIp R MB}
    (run : ip_layer R MB mtu ipv4Key = ok (some ip)) :
    ∃ limits config layout,
      configuredIpLimits R MB = ok limits ∧
      StackEffect.keyedIpConfig mtu ipv4Key = ok config ∧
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
        _ layoutCall _ _ newHost _ hostEq _ _ _ _ _ => ?_
    let arenas := StackEffect.stackIpArenas R MB
    obtain ⟨witness, hostRun⟩ := IpEffect.host_new_to_run (StackEffect.stackMem R MB) config
      arenas.addresses4 arenas.addresses6 arenas.routes4 arenas.routes6 owed
      (arenas.path_mtu4, arenas.path_mtu6) host newHost
    refine ⟨limits, config, layout, ?_⟩
    exact And.intro computed (And.intro configured (And.intro layoutCall
      (And.intro (by rw [hostEq, hostRun.outEq]; rfl)
        (And.intro (by rw [hostEq]) (And.intro (by rw [hostEq]) (by rw [hostEq]))))))

end StackDifftest
