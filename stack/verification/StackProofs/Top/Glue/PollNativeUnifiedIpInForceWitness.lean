import StackProofs.Top.Glue.PollNativeUnifiedIpInForce

/-! A record whose last configuration has other IPv4 addresses than the native IP is not its record. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open IpLayerHost IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

theorem other_addresses_refused {R MB : Usize} {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : FictionetSpec.Ip.Host.Whole.State → Prop} {s : StackDriven.IpState R MB}
    {l : List IpNativeRoutedEv} {h : List IpEv} {change : IpCommit} (other : change.addrs4 ≠ liveAddrs4 s) :
    ¬ IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ [.evolved (.commit change)]) h := by
  intro rel
  obtain ⟨_, _, _, _, _, st, at_⟩ := id rel
  obtain ⟨_, _, step⟩ := ipNativeRoutedRuns_snoc_inv at_.runsInit
  obtain ⟨_, rfl⟩ := step.1
  exact other (rel.in_force at_.runsInit).addresses4

end StackGlue.Poll
