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

/-- At a state that public calls reach, one run of IP's rules explains its record. It holds the IPv4 addresses IP reads,
and gives every path from one of them the next hop IP reads, at every clock. -/
theorem _root_.StackGlue.Poll.PublicReached.record_hop4 {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) {view : IpHostView}
    (reads : IpReads (ipMem p.R p.MB) state.ifaceState.stack.ip view) :
    ∃ st, ControlRun m.base.ipCfg (ipEvolvedStart m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart) m.ipLog st ∧
      ∀ source : U32, (st.hostConfig m.base.ipCfg).local4 (natBytes 4 source.val) = view.holds4 source ∧
        (view.holds4 source = true → ∀ (clock : U64) (destination : U32) (tos : U8) (hop : List UInt8),
        OrderedFirstHopWithStatic (st.hostConfig m.base.ipCfg) st.routes4 st.routes6 st.q.paths clock.val
            ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩ hop ↔
          ∃ next, view.nextHop4 clock source destination tos = some next ∧ hop = natBytes 4 next.val) := by
  obtain ⟨_, _, _, _, _, st, at_⟩ := reached.ipRel.1
  refine ⟨st, (at_.control reached.covered).control, fun source => ?_⟩
  rw [at_.hostConfig_eq, at_.routes4Eq, at_.routes6Eq]
  exact ⟨at_.inv.routed.record_holds4 reads source, fun held _ _ _ _ =>
    at_.inv.routed.record_hop4 at_.noStale4 reads held⟩

#print axioms StackGlue.Poll.PublicReached.record_hop4

end StackAccept
