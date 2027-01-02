import IpLayer.Top.Routed.PathsHop
import StackProofs.Top.Glue.PollEntryIpConfiguredFields
import IpLayer.Top.Form.Commit

/-! The state of the IP host's RFC model after a configuration, and the clauses its
invariants keep there: the learned path MTUs stay, and a Redirect stays while it stands. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- A configuration keeps the clause: only the Redirect's own entry is left. -/
theorem _root_.IpLayerTop.RoutedPaths.configured {c c' : Config} {before after : Option (U32 × U32 × U8 × U32)}
    {was router : U32} {paths : HostPaths} (h : RoutedPaths c before was paths) (mtu : c'.mtu = c.mtu) :
    RoutedPaths c' after router { paths with routes := redirectRoutes router after } where
  failed := h.failed
  learned := by rw [mtu]; exact h.learned
  entries6 := fun e he v6 => by
    cases after with
    | none => simp [redirectRoutes] at he
    | some r => simp only [redirectRoutes, Option.map_some, Option.toList_some, List.mem_singleton] at he
                subst he; cases v6
  entries4 := fun e he _ => by
    cases after with
    | none => simp [redirectRoutes] at he
    | some r =>
      simp only [redirectRoutes, Option.map_some, Option.toList_some, List.mem_singleton] at he
      subst he
      exact .inl ⟨r.1, r.2.1, r.2.2.1, r.2.2.2, rfl, rfl, rfl, rfl⟩
  inForce := fun rs rd rt rg hr => by subst hr; simp [redirectRoutes, HostPaths.route]

end StackGlue.Poll
