import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollUdpPublicResolvingWholePollTrace

/-! # The stage of the whole poll is not a reached state

The proofs of `poll`, `pollEgress` and `pollIngressSingle` start from
`history.At`, which asks that every UDP row is in use and that every queued entry
outside the ordinary run is a wildcard, and from `StackUdpSourcesValid`, which asks
that `any_ip` is off. A network with a UDP row and no UDP socket is reached at once,
and has no such history. The carrier of lane 170 does not ask it. Nothing here is
used by the trace. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The stage fixes the count of sockets in use at the count of rows. -/
theorem resolvingHistory_all_rows_in_use {history : ColdWildcardResolvingHistory} {c : UdpLayerSim.Cfg}
    {facts : Udp.Host.Facts} {n : Usize} {sockets : p.Sockets} (stage : history.At p.udp c facts n sockets) :
    (udpRowsOf p.udp).count sockets.udp.udp.rows = ok sockets.udp.count := by
  obtain ⟨count, _, _, _, state⟩ := stage
  rw [count]
  exact state.body.count

/-- A reached state with a UDP row free has no old history, at any settings. -/
theorem reached_free_row_no_stage {state : p.State} {model : PublicModel p} (reached : PublicReached p state model)
    (free : state.sockets.udp.count ≠ model.base.udpRows) {history : ColdWildcardResolvingHistory}
    {c : UdpLayerSim.Cfg} {facts : Udp.Host.Facts} {n : Usize} : ¬ history.At p.udp c facts n state.sockets :=
  fun stage => free (Library.ok_inj ((resolvingHistory_all_rows_in_use stage).symm.trans reached.udp.carrier.table.rowCount))

#print axioms resolvingHistory_all_rows_in_use
#print axioms reached_free_row_no_stage

end StackGlue.Poll
