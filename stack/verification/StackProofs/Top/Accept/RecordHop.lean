import IpLayer.Top.RecordHop4
import StackProofs.Top.Control.PublicRecord

/-! # IP sends an IPv4 path where its record sends it, after any public calls

One run of the record gives every path from an address the host holds the next hop that IP's reading gives it. So IP
forgets no Redirect that this run still follows. -/

open Aeneas.Std fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackEffect.Tx

/-- At a state that public calls reach, one run of IP's rules explains its record and gives every IPv4 path from an
address the host holds the next hop IP reads, at every clock. -/
theorem _root_.StackGlue.Poll.PublicReached.record_hop4 {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) {view : IpHostView}
    (reads : IpReads (ipMem p.R p.MB) state.ifaceState.stack.ip view) :
    ∃ st, ControlRun m.base.ipCfg (ipEvolvedStart m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart) m.ipLog st ∧
      ∀ {source}, view.holds4 source = true → ∀ (clock : U64) (destination : U32) (tos : U8) (hop : List UInt8),
        OrderedFirstHopWithStatic (st.hostConfig m.base.ipCfg) st.routes4 st.routes6 st.q.paths clock.val
            ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩ hop ↔
          ∃ next, view.nextHop4 clock source destination tos = some next ∧ hop = natBytes 4 next.val := by
  obtain ⟨_, _, e6, _, _, st, at_⟩ := reached.ipRel.1
  refine ⟨st, (at_.control reached.covered).control, fun held _ _ _ _ => ?_⟩
  rw [at_.hostConfig_eq, at_.routes4Eq, at_.routes6Eq]
  exact at_.inv.shadowRouted.routed.record_hop4 at_.noStale4
    (view := { view with configured6 := (withShadowSix state.ifaceState.stack.ip e6).host.six.len.val })
    { reads with configured6 := rfl } held

#print axioms StackGlue.Poll.PublicReached.record_hop4

end StackAccept
