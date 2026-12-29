import IpLayer.Effect.HostNew
import IpLayer.Effect.New
import IpLayer.Top.New
import StackProofs.Effect.Stack.New

/-! # What a layer that `ip_layer` made was asked for -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

variable {im : IpMemory} {ipArenas : im.Arenas} {mtu : Usize} {ipv4Key : Std.Array U8 32#usize} {ip : StackEffect.StackIp im}

/-- The settings are the ones given and the limits suit the MTU; the layer holds the settings and the limits. -/
theorem configuredIpLayout_of_ip_layer (run : ip_layer im.mem ipArenas mtu ipv4Key = ok (some ip)) :
    ∃ limits config layout,
      ArenaLimits ipArenas limits ∧
      fictionet_layer_ip.memory.limits_valid limits mtu = ok true ∧
      StackEffect.keyedIpConfig mtu ipv4Key = ok config ∧
      fictionet_layer_ip.Ip.new im.mem config limits ipArenas = ok (some ip) ∧
      fictionet_layer_ip.memory.layout limits = ok layout ∧
      ip.host.config = config ∧
      ip.host.address_limits = (layout.addresses4, layout.addresses6) ∧
      ip.host.route_limits = (layout.routes4, layout.routes6) ∧
      ip.host.path_mtu_entries = layout.path_mtu_entries := by
  obtain ⟨limits, config, asked, configured, created⟩ := StackEffect.ip_layer_some_limits run
  have given : config.mtu = mtu := by
    obtain ⟨_, fresh, rfl⟩ := IpLayerTop.config_new_mtu mtu
    rw [StackEffect.keyedIpConfig, fresh, Std.bind_ok] at configured
    rw [← Library.ok_inj configured]
  cases IpEffect.ip_new_to_run _ _ _ _ _ created with
  | created valid laid _ _ newHost _ hostEq =>
    obtain ⟨_, hostRun⟩ := IpEffect.host_new_to_run _ _ _ _ _ _ _ _ _ newHost
    exact ⟨limits, config, _, asked, given ▸ valid, configured, created, laid, by rw [hostEq, hostRun.outEq]; rfl,
      by rw [hostEq], by rw [hostEq], by rw [hostEq]⟩

end StackDifftest
