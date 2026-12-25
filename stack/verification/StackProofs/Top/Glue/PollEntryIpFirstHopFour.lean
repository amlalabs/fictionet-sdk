import IpLayer.Top.Form.FirstHop
import StackProofs.Top.Glue.PollEntryIpConfiguredState

/-! # The first hop of an IPv4 path has four octets -/

open fictionet_core fictionet_layer_ip Aeneas.Std
open IpLayerHost IpLayerTop IpLayerWire FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- By IP's rules, with the paths of a reached host, an IPv4 path goes to a router or a destination of four octets. -/
theorem ConfiguredPaths.hop_four {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {redirect : Option (U32 × U32 × U8 × U32)} {paths : HostPaths}
    {now : Nat} {k : PathKey} {hop : List UInt8} (valid : ConfiguredPaths c redirect paths)
    (goes : OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 paths now k hop) (v4 : k.ipv6 = false)
    (four : k.destination.length = 4) : hop.length = 4 := by
  cases goes with
  | onLink => exact four
  | cached e _ found =>
    have key : e.key = k := of_decide_eq_true (List.find?_some (p := fun e : RouteEntry => decide (e.key = k)) found)
    rcases valid.entries4 e (List.mem_of_find?_eq_some found) (key ▸ v4) with ⟨_, _, _, _, _, _, is⟩ | ⟨_, is⟩ <;>
      simp [is, natBytes]
  | static4 => simp [natBytes]
  | static6 _ v6 => rw [v4] at v6; cases v6
  | byDefault _ _ _ _ listed =>
    rw [v4] at listed
    replace listed : hop ∈ if c.gateway4 = 0#u32 then [] else [natBytes 4 c.gateway4.val] := listed
    split at listed
    · cases listed
    · simp [List.mem_singleton.mp listed, natBytes]

#print axioms ConfiguredPaths.hop_four

end StackGlue.Poll
