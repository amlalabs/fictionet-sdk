import StackProofs.Top.Glue.PollEntryIpEvolvedState
import IpLayer.Inv.Reasm
import IpLayer.Effect.Identification4
import IpLayer.Top.Admission.NextHop4
import StackProofs.Top.Glue.PollAnyIpSend
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Hop

/-! The next hop of a host whose reassembly timeout was set: a first hop does not read the timeout. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- `nextHop4_firstHop` in the settings `c`, where the host stores another reassembly timeout. -/
theorem nextHop4_firstHop_within {view : IpAdmissionView} {c : Config} {stored : U64} {e4 : List Cidr4}
    {e6 : Addresses6} {r4 : List routes.Route4} {g4 : List U32} {g6 : List U128}
    {source destination : U32} {tos : U8} {clock : U64} {paths : HostPaths} {hop : List UInt8}
    (config : view.config = { c with reassembly_timeout_ms := stored }) (addresses : view.addresses4 = e4)
    (rows : view.tried4 = r4)
    (held : FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) (selectRoute4 r4 destination clock) none) paths
        ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩ hop ↔
      ∃ next, hop4Routed c e4 view.router4 view.redirect4 (selectRoute4 r4 destination clock) source destination tos =
        some next ∧ hop = natBytes 4 next.val) :
    FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) (selectRoute4 r4 destination clock) none)
        (view.takenFrom4 source destination)) paths
      ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩ hop ↔
    ∃ next, view.nextHop4 clock source destination tos = some next ∧ hop = natBytes 4 next.val := by
  subst addresses rows
  have wide := nextHop4_firstHop (view := view) (e6 := e6) (g4 := g4) (g6 := g6) (clock := clock) (paths := paths)
    (hop := hop) (source := source) (destination := destination) (tos := tos)
    (by
      rw [config]
      exact (firstHop4_congr (cfg' := hostConfigWithStatic (hostOf { c with reassembly_timeout_ms := stored }
        view.addresses4 e6 g4 g6) (selectRoute4 view.tried4 destination clock) none)
        (cfg := hostConfigWithStatic (hostOf c view.addresses4 e6 g4 g6)
          (selectRoute4 view.tried4 destination clock) none) rfl rfl rfl).trans held)
  rw [config] at wide
  exact (firstHop4_congr (cfg' := hostConfigTaking (hostConfigWithStatic (hostOf c view.addresses4 e6 g4 g6)
    (selectRoute4 view.tried4 destination clock) none) (view.takenFrom4 source destination))
    (cfg := hostConfigTaking (hostConfigWithStatic (hostOf { c with reassembly_timeout_ms := stored }
      view.addresses4 e6 g4 g6) (selectRoute4 view.tried4 destination clock) none)
      (view.takenFrom4 source destination)) rfl rfl rfl).trans wide

#print axioms nextHop4_firstHop_within

end StackGlue.Poll
