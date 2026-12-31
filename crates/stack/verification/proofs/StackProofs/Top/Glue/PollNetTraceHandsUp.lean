import StackProofs.Top.Glue.PollNetTraceSawOne

/-! # What the transports keep where each layer hands up what it owes

In a poll, and when the sockets and IP hear of a list of addresses that was taken (`PublicCall.handsUp`), the program calls
neither transport, each report that is logged is in the entry of its socket, each segment that TCP logs is placed below,
and text that waited counts its wait as before (`PublicTransportsKept`). -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

structure PublicTransportsKept (before after : p.Sockets) (m : PublicModel p) (seen : List (PublicObservation p))
    (told : Prop) : Prop where
  noUserCall : ∀ e ∈ PublicObservation.tcps seen, ¬ TcpUserEvent e
  noSend : (PublicObservation.udps seen).sends = []
  noUdpCall : ∀ item ∈ (PublicObservation.udps seen).model, ¬ UdpUserEvent p.udp item
  heard : SocketsMarked before ∨ ¬ PublicUnheard seen → told
  tcpReports : TcpReportsKept before.tcp after.tcp (PublicObservation.tcps seen)
  udpErrors : ∃ crossed, PublicUdpCrossing m.udp.log.sends (PublicObservation.udps seen) crossed ∧
    UdpErrorsKept m.base.mtu.val before.udp after.udp crossed
  placed : SegmentsPlaced m.base.ipCfg m.base.linkCfg (PublicObservation.tcpSteps seen) (PublicObservation.tcps seen)
    (PublicObservation.ipSteps seen) (PublicObservation.linkSteps seen)
  stood : PublicTcpStood m before.tcp.host after.tcp.host (PublicObservation.tcpSteps seen)

theorem PublicPollKept.transports {before after : p.State} {seen : List (PublicObservation p)} {m : PublicModel p} {told : Prop}
    (kept : PublicPollKept before after seen m told) : PublicTransportsKept before.sockets after.sockets m seen told :=
  { kept, kept.toPublicPollQuiet with }

/-- Taking the list, before the sockets hear of it, shows nothing of a transport. -/
theorem AddressesGiven.transports {before given : p.Iface} {cidrs : Slice fictionet_core.addresses.Cidr} {answer : Bool}
    {m mid : PublicModel p} {taking telling : List (PublicObservation p)}
    (gave : AddressesGiven before cidrs answer given m mid taking) {from_ after : p.Sockets} {told : Prop}
    (kept : PublicTransportsKept from_ after mid telling told) :
    PublicTransportsKept from_ after m (taking ++ telling) told := by
  rcases gave with ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _, rfl, rfl⟩ | ⟨_, link, ip, _, rfl, rfl⟩⟩
  · exact kept
  · exact kept
  obtain ⟨-, -, -, -, tcpSteps, tcps, -, udps, -⟩ := configurationSeen_reads (p := p) link ip
  have steps : PublicObservation.tcpSteps (configurationSeen link ip ++ telling) = PublicObservation.tcpSteps telling := by
    rw [PublicObservation.tcpSteps, List.filterMap_append]; exact congrArg (· ++ _) tcpSteps
  have tcp : PublicObservation.tcps (configurationSeen link ip ++ telling) = PublicObservation.tcps telling := by
    rw [PublicObservation.tcps, List.filterMap_append]; exact congrArg (· ++ _) tcps
  have udp : PublicObservation.udps (configurationSeen link ip ++ telling) = PublicObservation.udps telling := by
    rw [PublicObservation.udps_append, udps]; rfl
  exact {
    noUserCall := tcp ▸ kept.noUserCall
    noSend := udp ▸ kept.noSend
    noUdpCall := udp ▸ kept.noUdpCall
    heard := fun loud => kept.heard (loud.imp_right fun no quiet => no (.append (.of_none tcps udps) quiet))
    tcpReports := tcp ▸ kept.tcpReports
    udpErrors := udp ▸ kept.udpErrors
    placed := by
      rw [steps, tcp, PublicObservation.ipSteps_append, PublicObservation.linkSteps_append]
      exact (SegmentsPlaced.of_none (tcp := [])).append kept.placed
    stood := steps ▸ ⟨kept.stood.texts, kept.stood.listeners⟩ }

/-- **The transports in a call in which the layers hand up what they owe**, and TCP's events are on the clock the stack has
after it. -/
theorem PublicCall.Saw.handed_up {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} (up : call.handsUp = true) (saw : call.Saw m next seen) :
    PublicTransportsKept before.sockets after.sockets m seen call.Tells ∧
      Machines.Calls.Stamped m.tcpRules m.tcpLog after.ifaceState.stack.last_now next.tcpLog := by
  have no (still : call.handsUp = false) : False := nomatch still.symm.trans up
  cases saw with
  | poll _ _ _ _ _ kept timed => exact ⟨kept.transports, timed.tcp⟩
  | taken _ _ _ gave tells =>
    refine ⟨gave.transports tells.kept.transports, ?_⟩
    have clock := tells.timed.atEnd.tcp
    rcases gave with ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩⟩ <;> exact clock
  | nothing _ free => exact (no (PublicCall.layerFree_hands_nothing_up free)).elim
  | receiveLimit => cases up
  | tcp _ _ named => exact (no named.hands_nothing_up).elim
  | udp _ _ _ named => exact (no named.hands_nothing_up).elim
  | made _ _ _ _ named => exact (no named.hands_nothing_up).elim
  | setting _ _ _ _ named => exact (no named.hands_nothing_up).elim

#print axioms PublicCall.Saw.handed_up

end StackGlue.Poll
