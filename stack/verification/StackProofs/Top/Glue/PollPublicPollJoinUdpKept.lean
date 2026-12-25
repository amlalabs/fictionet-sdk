import StackProofs.Top.Glue.PollPublicPollJoinSince
import StackProofs.Top.Glue.PollPublicPollJoinState
import StackProofs.Top.Glue.PollPublicPollJoinTurnUnit
import StackProofs.Top.Glue.PollNetTraceBootstrapPermissionStep

/-! # What a step keeps of UDP's history

UDP goes on from a model by some history. Here something more is said of the history chosen: of
the datagrams accepted and of the ends it added. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- UDP on its history since `m`, where `keep` holds of the datagrams accepted and of the ends added. -/
def UdpKept (m : PublicModel p) (u : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr)
    (h : List PublicUdpHistoryItem) (keep : List PublicUdpOrdinalEntry → List (Nat × UdpOutcome) → Prop) : Prop :=
  ∃ next log accepted ends owing q tagged, PublicUdpAt m u h next log accepted ends owing q tagged ∧ keep accepted ends

theorem kept_of_on {m : PublicModel p} {u : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr}
    {h : List PublicUdpHistoryItem} (on : PublicUdpOn m u h) : UdpKept m u h fun _ _ => True := by
  obtain ⟨next, log, accepted, ends, owing, q, tagged, at_⟩ := on
  exact ⟨next, log, accepted, ends, owing, q, tagged, at_, trivial⟩

theorem UdpKept.imp {m : PublicModel p} {u : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr}
    {h : List PublicUdpHistoryItem} {keep more : List PublicUdpOrdinalEntry → List (Nat × UdpOutcome) → Prop}
    (kept : UdpKept m u h keep) (so : ∀ a e, keep a e → more a e) : UdpKept m u h more := by
  obtain ⟨next, log, accepted, ends, owing, q, tagged, at_, holds⟩ := kept
  exact ⟨next, log, accepted, ends, owing, q, tagged, at_, so _ _ holds⟩

/-- UDP after the step that sent `asked`: the history that went on has one new end, the number of that
SEND. If it goes from 0.0.0.0, it is the one that had its permission. -/
theorem permitted_kept {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    {asked : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {ready sent : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr} {tick : U64}
    (run : udpPrepare p.udp.fictionet_layer_udpmemoryMemoryInst state.sockets.udp.udp tick = ok (some asked, ready))
    (payload : asked.len.val = asked.requested.payload.val) {lent wire : Slice U8} (size : lent.length = asked.len.val)
    (wrote : udpEmit p.udp.fictionet_layer_udpmemoryMemoryInst ready tick lent = ok (sent, wire))
    (on : PublicUdpOn m sent [.down (.unit asked.requested wire.val)]) :
    UdpKept m sent [.down (.unit asked.requested wire.val)] fun accepted ends =>
      ∃ id, ends = [(id, .sent wire.val)] ∧ (asked.requested.initializing = true →
        PublicPermittedSend p state.sockets.udp.udp sent m tick accepted asked wire.val id) := by
  by_cases acquires : asked.requested.initializing = true
  · obtain ⟨owing, carried⟩ := at_.udpCarried
    obtain ⟨t, id, entry, here, is_, send, goes⟩ :=
      carried.permission_goes_on p.storage.udpLayer run acquires payload.symm
    obtain ⟨⟨addrs, sameIp, emitted⟩, after, log, accepted, sameRun, sameLog, quiet, crossing, read_, left, gone,
      bootstraps, emptyModel⟩ :=
      goes size wrote
    obtain ⟨q, tagged, state, aligned⟩ := left.state
    exact ⟨after, log, accepted, [(id, .sent wire.val)], none, q, tagged,
      ⟨⟨[], by rw [sameRun, List.append_nil], .none rfl⟩, sameLog, quiet, crossing, left.ledger, left.owes, read_, left.logged, state,
        aligned, bootstraps, by rw [emptyModel]; exact fun _ h => nomatch h⟩,
      id, rfl, fun _ => ⟨ready, lent, wire, t, entry, addrs, run, here, is_, send, size, wrote, rfl, sameIp, emitted,
        gone⟩⟩
  · obtain ⟨next, log, accepted, ends, owing, q, tagged, at_⟩ := on
    refine ⟨next, log, accepted, ends, owing, q, tagged, at_, ?_⟩
    have read := at_.read
    unfold UdpEndsRead at read
    cases read with
    | @cons e _ _ _ one rest =>
      cases rest
      obtain ⟨id, outcome⟩ := e
      obtain ⟨_, _, shown⟩ := one
      cases shown
      exact ⟨id, rfl, fun yes => (acquires yes).elim⟩

#print axioms permitted_kept

end StackGlue.Poll
