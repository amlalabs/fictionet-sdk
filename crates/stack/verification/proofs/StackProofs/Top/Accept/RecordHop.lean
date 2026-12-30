import IpLayer.Top.RecordHop4
import IpLayer.Top.RecordHop6
import StackProofs.Top.Control.PublicRecord

/-! # IP sends a path where its record sends it, after any public calls

One run of the record gives every path from an address the host holds the next hop that IP's reading gives it. So IP
forgets no Redirect that this run still follows. -/

open Aeneas.Std fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackEffect.Tx

/-- IPv6 has the same first hops by the routes as they were set and in the order they are tried. -/
theorem firstHop_set6 {st : IpEvolvedState} {cfg : HostConfig} {r4 : List routes.Route4} {paths : HostPaths} {now : Nat}
    {path : PathKey} {hop : List UInt8} : OrderedFirstHopWithStatic cfg r4 st.routes6 paths now path hop ↔
      OrderedFirstHopWithStatic cfg r4 st.tried6 paths now path hop := orderedFirstHop_tried6.symm

/-- The state of IP's record has the any-IP setting, the IPv4 addresses and the IPv4 routes that IP reads. -/
theorem _root_.StackGlue.Poll.IpNativeUnifiedAt.reads_state {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4}
    {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop} {e6 : IpLayerHost.Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {ip : StackDriven.IpState im} {l : List IpNativeRoutedEv}
    {h : List IpEv} {st : IpEvolvedState} {view : IpHostView}
    (at_ : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 ip l h st) (reads : IpReads (ipMem im) ip view) :
    view.config.any_ip = st.anyIp ∧ view.addresses4 = st.addrs4 ∧ view.tried4 = st.tried4 := by
  obtain ⟨config, addresses, routes⟩ := at_.inv.routed.reads4 reads
  exact ⟨congrArg (·.any_ip) (config.trans at_.cfgBase), addresses.trans at_.addrs4Eq.symm, routes.trans at_.routes4Eq.symm⟩

/-- At a state that public calls reach, one run of IP's rules explains its record. It holds the IPv4 addresses IP reads,
and gives every path from one of them the next hop IP reads, at every clock. -/
theorem _root_.StackGlue.Poll.PublicReached.record_hop4 {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) {view : IpHostView}
    (reads : IpReads (ipMem p.ip) state.ifaceState.stack.ip view) :
    ∃ st, ControlRun m.base.ipCfg (ipEvolvedStart m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart) m.ipLog st ∧
      ∀ source : U32, (st.hostConfig m.base.ipCfg).local4 (natBytes 4 source.val) = view.holds4 source ∧
        (view.holds4 source = true → ∀ (clock : U64) (destination : U32) (tos : U8) (hop : List UInt8),
        OrderedFirstHopWithStatic (st.hostConfig m.base.ipCfg) st.tried4 st.routes6 st.q.paths clock.val
            ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩ hop ↔
          ∃ next, view.nextHop4 clock source destination tos = some next ∧ hop = natBytes 4 next.val) := by
  obtain ⟨_, _, _, _, _, st, at_⟩ := reached.ipRel.1
  refine ⟨st, (at_.control.reasons reached.covered).control, fun source => ?_⟩
  simp only [firstHop_set6, at_.hostConfig_eq, at_.routes4Eq, at_.routes6Eq]
  exact ⟨at_.inv.routed.record_holds4 reads source, fun held _ _ _ _ =>
    at_.inv.routed.record_hop4 at_.noStale4 reads held⟩

/-- So for IPv6. The type of service does not count. -/
theorem _root_.StackGlue.Poll.PublicReached.record_hop6 {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) {view : IpHostView}
    (reads : IpReads (ipMem p.ip) state.ifaceState.stack.ip view) :
    ∃ st, ControlRun m.base.ipCfg (ipEvolvedStart m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart) m.ipLog st ∧
      IpNativeRoutedRuns m.base.ipCfg [] [] [] publicInitialSix m.ipLog st ∧ ∀ source : U128, (st.hostConfig m.base.ipCfg).own6 (natBytes 16 source.val) = view.holds6 source ∧
        ∀ (clock : U64) (destination : U128) (tos : Nat), match view.nextHop6 clock destination with
          | some hop => OrderedFirstHopWithStatic (st.hostConfig m.base.ipCfg) st.tried4 st.routes6 st.q.paths clock.val
              ⟨true, natBytes 16 source.val, natBytes 16 destination.val, tos⟩ (natBytes 16 hop.val)
          | none => ¬ ∃ hop, OrderedFirstHopWithStatic (st.hostConfig m.base.ipCfg) st.tried4 st.routes6 st.q.paths clock.val
              ⟨true, natBytes 16 source.val, natBytes 16 destination.val, tos⟩ hop := by
  obtain ⟨_, _, _, _, _, st, at_⟩ := reached.ipRel.1
  refine ⟨st, (at_.control.reasons reached.covered).control, at_.runsInit, fun source => ?_⟩
  simp only [firstHop_set6, at_.hostConfig_eq, at_.routes4Eq, at_.routes6Eq]
  exact ⟨at_.inv.routed.record_holds6 reads source, fun clock destination =>
    at_.inv.routed.record_hop6 at_.clean6 reads clock _ destination⟩

#print axioms StackGlue.Poll.PublicReached.record_hop4
#print axioms StackGlue.Poll.PublicReached.record_hop6

end StackAccept
