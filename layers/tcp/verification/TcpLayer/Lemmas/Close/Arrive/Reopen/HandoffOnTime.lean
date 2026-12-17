import RfcFormTcpCalls.PathAndReceive
import TcpLayer.Lemmas.Close.Arrive.Reopen.HandoffTiming
import TcpLayer.Lemmas.Close.Arrive.Reopen.HandoffRel
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRecoverable TcpLayerTopCloseArriveReopen
open TcpLayerTopTimersTickReads (extendMany)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveHandoff

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M B E R O : Type} {mem : memory.Memory M B E R O} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Array U8 32#usize}
  {host final : Tcp M B E R O} {donor listener : Usize}
  {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
  {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
  {ce : Bool} {clock : U64} {previous next closed prepared accepted : conn.Conn B E}
  {cs after : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}

theorem handoff_onTime
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (beforeClock : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu host l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu host cs l)
    (donorSlot : SlotSome mem host donor previous) (listenerSlot : SlotSome mem host listener next)
    (pair : Lookup.Pair AddressesRoutes.Address) (rx : Rx) (more : RecvMore)
    {donorPre listenerPre : List (Inc Msg)} {priorDonor waiting opened : Inc Msg}
    (donorNamed : slotRecordId donor previous ∈ names (toHostLog l))
    (listenerNamed : slotRecordId listener next ∈ names (toHostLog l))
    (donorBefore : cs (slotRecordId donor previous) = donorPre ++ [priorDonor])
    (listenerBefore : cs (slotRecordId listener next) = listenerPre ++ [waiting])
    (donorLive : ended priorDonor.proto = false)
    (openedProto : opened.proto = [.received rx])
    (boundBefore : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ rx.t)
    (unmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l (tcpCookieTags cookieKey)) :
    let calls := handoffEvents (slotRecordId donor previous) (slotRecordId listener next) pair rx more
    let lf := l ++ calls
    let retired := extendMany priorDonor [closeEv rx.t .handOff, (reportTag rx.t .closedNormally).ev]
    HandoffSlotFrame (slotRecordId donor previous) (slotRecordId listener next) cs after l lf
      (closeTag rx.t .handOff) ⟨some pair, none, .entry (.received rx more)⟩ (reportTag rx.t .closedNormally) →
    after (slotRecordId donor previous) = donorPre ++ [retired] →
    after (slotRecordId listener next) = listenerPre ++ [opened] →
    ActiveRowOwns deviceMtu mem laws final lf (slotRecordId listener next) opened →
    ClockInv mem laws config.receive_bytes key cookieKey deviceMtu final lf →
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest lf ≤ rx.t →
    HostQueueInv mem laws final lf →
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog lf) after (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu final after lf →
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l calls rx.t rx.t := by
  dsimp only
  intro frame donorAfter listenerAfter recipient afterClock boundAfter afterQueue afterReads afterRows recovery
  refine TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recovery beforeClock reads rows
    afterClock afterQueue afterReads afterRows (fun _ member => List.mem_append_left _ member)
    boundBefore boundAfter ?_ ?_ (unmatchedIcmpOk_append unmatched (by simp [handoffEvents]))
    (pathAndReceiveOk_append (TcpLayerTopRecoverable.pathAndReceiveOk_of_recoverable recovery)
      (by simp [handoffEvents, CallsEv.sizeQuiet]) (by simp [handoffEvents, CallsEv.receiveQuiet]))
  · intro i row inc active
    have openedLast : (after (slotRecordId listener next)).getLast? = some opened := by
      rw [listenerAfter, List.getLast?_concat]
    rcases AcceptedHandoff.active_source run frame openedLast i row inc active with
      ⟨rfl, rfl, rfl⟩ | ⟨old, same⟩
    · right
      rw [openedProto]
      constructor
      · intro i j r ordered _ _ ⟨event, atIndex, _⟩
        have bound := (List.getElem?_eq_some_iff.mp atIndex).1
        simp only [List.length_singleton] at bound
        omega
      · intro i r atIndex _ overdue
        have bound := (List.getElem?_eq_some_iff.mp atIndex).1
        simp only [List.length_singleton] at bound
        have first : i = 0 := by omega
        subst i
        have same : rx = r := by simpa using atIndex
        subst r
        have positive : 0 < ackDelayMs := by decide
        omega
    · exact Or.inl ⟨same, old.in_names⟩
  · intro n named inc member unowned
    rcases handoff_closed_source run reads donorSlot listenerSlot frame donorNamed listenerNamed
        donorBefore listenerBefore donorAfter listenerAfter recipient n named inc member unowned with
      unchanged | ⟨rfl, rfl⟩
    · exact Or.inl unchanged
    · right
      have donorMember : priorDonor ∈ cs (slotRecordId donor previous) := by
        rw [donorBefore]
        exact List.mem_append_right _ List.mem_cons_self
      have donorLast : (cs (slotRecordId donor previous)).getLast? = some priorDonor := by
        rw [donorBefore, List.getLast?_concat]
      have beforeTime e present t observed :=
        (beforeClock.host_time_le e present t observed).trans (beforeClock.clock_eq.symm ▸ boundBefore)
      have clean := rows.reopen_no_syn_data _ donorNamed
      have listens := rows.listen_start_clean _ donorNamed
      have ws := rows.all_syns_ws _ donorNamed _ donorMember
      have deadlines := Uniq.ackDeadlinesOkCalls_of_recoverable reads beforeTime recovery donorNamed
        clean listens donorMember ws
      have fresh := Uniq.unacked_needsAck_deadline_of_recoverable reads beforeTime recovery donorNamed
        clean listens donorLast donorLive ws
      obtain ⟨deadline, finished⟩ :=
        ackDeadlinesOkCalls_and_finishedAck_snoc_closed (cause := .handOff) deadlines fresh
      rw [handoff_reported_proto]
      exact ⟨ackDeadlinesOkCalls_append_right deadline, finishedAckOkCalls_append_right finished⟩

#print axioms handoff_onTime

end TcpLayerTopCloseArriveHandoff
