import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReleaseReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReverseReady

/-! Original socket entries and reverse FIN planning on the released server. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

/-- The received CloseWait row supplies the reverse FIN plan. The actual
accepted release table still contains the original client and optional listener. -/
structure LoopbackTcpReleasedFinPlan
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {sent : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {client : sockets.TcpHandle} {out : Slice U8} {serverEnd : U64}
    {echo : LoopbackTcpEchoFourthFifth ifc ss packet sent extra client out serverEnd}
    {two : LoopbackTcpEchoFirstTwoClose echo} {server : sockets.TcpHandle}
    (released : LoopbackTcpEchoAcceptedRelease two server) (spareEntry : Option sockets.TcpEntry) where
  clientEntry : sockets.TcpEntry
  entries : released.release.released.tcp.entries.val =
    loopbackEntriesList (loopbackServerLeavingEntry released.entry) clientEntry spareEntry
  clientNamed : clientEntry.state = .Named
  clientTag : client.tag = clientEntry.tag
  spareShape : extra.isSome = spareEntry.isSome
  spareLive : ∀ e, spareEntry = some e → e.state ≠ .Leaving
  ready : LoopbackReverseFinReady (loopbackServerCloseRow (loopbackPureAckSentRow two.receiver))
  retransmit : two.receiver.incarnation.timers.retransmit = seq.FAR
  timeWait : 0#u64 < two.receiver.incarnation.timers.time_wait
  idle : 0#u64 < two.receiver.incarnation.timers.idle
  rto : 0#u64 < rtoMs two.receiver

/-- Transport the native slot-one room update and slot-zero Leaving update
through the same actual echo/FIN/release states. -/
theorem LoopbackTcpEchoAcceptedRelease.reversePlan
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {sent : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {client : sockets.TcpHandle} {out : Slice U8} {serverEnd : U64}
    {echo : LoopbackTcpEchoFourthFifth ifc ss packet sent extra client out serverEnd}
    {two : LoopbackTcpEchoFirstTwoClose echo} {server : sockets.TcpHandle}
    (released : LoopbackTcpEchoAcceptedRelease two server)
    (serverEntry clientEntry : sockets.TcpEntry) (spareEntry : Option sockets.TcpEntry)
    (entries : echo.fifth.socketsAfter.tcp.entries.val = loopbackEntriesList serverEntry clientEntry spareEntry)
    (clientNamed : clientEntry.state = .Named) (clientTag : client.tag = clientEntry.tag)
    (spareShape : extra.isSome = spareEntry.isSome)
    (spareLive : ∀ e, spareEntry = some e → e.state ≠ .Leaving) :
    Nonempty (LoopbackTcpReleasedFinPlan released spareEntry) := by
  have firstEntry : echo.fifth.socketsAfter.tcp.entries.val[0]? = some serverEntry := by
    rw [entries]
    cases spareEntry <;> rfl
  have same : serverEntry = released.entry :=
    Option.some.inj (firstEntry.symm.trans released.entryBefore)
  have afterFirst := two.first.entries_of_list serverEntry clientEntry spareEntry entries
  have afterSecond := congrArg (fun es => es.val) two.second.entries
  rw [same] at afterFirst
  have afterRelease := released.release.entries_of_list spareEntry (afterSecond.trans afterFirst)
  have ready := loopback_reverse_fin_ready_after_peer_ack two.ready two.peer two.received
    two.readback two.pastIss echo.serverReadback.limitedClear
  have timers := two.readback.arrival.timers
  have positive : 0#u64 < seq.FAR := by
    change 0 < seq.FAR.val
    rw [seq.FAR_val]
    decide
  have rto : rtoMs two.receiver = rtoMs echo.serverAcked :=
    (loopback_reverse_fin_timing_after_peer_ack two.readback).2
  exact ⟨{
    clientEntry := { clientEntry with room := 0#usize }
    entries := afterRelease
    clientNamed, clientTag, spareShape, spareLive, ready
    retransmit := (congrArg conn.Timers.retransmit timers).trans echo.serverReadback.retransmit
    timeWait := by rw [timers, echo.serverReadback.timeWait]; exact positive
    idle := by rw [timers, echo.serverReadback.idleTimer]; exact positive
    rto := rto.symm ▸ two.serverRtoPositive }⟩

#print axioms LoopbackTcpEchoAcceptedRelease.reversePlan

end StackGlue.Poll
