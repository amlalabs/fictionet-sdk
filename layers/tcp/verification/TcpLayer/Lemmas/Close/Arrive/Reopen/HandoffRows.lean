import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Close.Arrive.Reopen.TakeGeneralAcceptedHandoff
import TcpLayer.Lemmas.Close.Arrive.Rfc.HostReadsHandoffDonor

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopRecoverable
open TcpLayerTopHandshakeHostLog (incAt_append_left)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveHandoff

open Aeneas Aeneas.Std fictionet_layer_tcp TcpLayerTopInv TcpLayerTopCloseArriveReopen
open TcpProtoSpec.HostCalls

variable {M B E R O : Type} {mem : memory.Memory M B E R O} {laws : TcpStorageLaws mem}
  {config : memory.Config} {tcpKey : Array U8 32#usize}
  {host final : Tcp M B E R O} {donor listener : Usize}
  {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
  {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
  {ce : Bool} {clock : U64} {previous next closed prepared accepted : conn.Conn B E}
  {cs after : Nat → List (Inc Msg)} {l ld lf : List (CallsEv Msg)}

/-- The paired writes carry the earlier inherited sequence floors and install
the selected donor's floor on the newly accepted listener. -/
theorem handoff_floor_after
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (rows : RowsInv mem laws config tcpKey host cs l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) tcpKey 0 tcpEndpointConfig
      (toHostLog l) cs)
    {donorPre listenerPre : List (Inc Msg)} {prevInc waiting opened : Inc Msg}
    {close receive : Tagged Msg} {bound : conn.Bound}
    (donorNamed : slotRecordId donor previous ∈ names (toHostLog l))
    (listenerNamed : slotRecordId listener next ∈ names (toHostLog l))
    (donorRecord : cs (slotRecordId donor previous) = donorPre ++ [prevInc])
    (listenerRecord : cs (slotRecordId listener next) = listenerPre ++ [waiting])
    (listenerAfter : after (slotRecordId listener next) = listenerPre ++ [opened])
    (listenerEntries : ∀ e ∈ entries waiting.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (donorLog : toHostLog ld = toHostLog l ++ [.conn (slotRecordId donor previous) close])
    (listenerLog : toHostLog lf = toHostLog ld ++ [.conn (slotRecordId listener next) receive])
    (otherAfter : ∀ n, n ≠ slotRecordId listener next →
      after n = csSnoc cs (slotRecordId donor previous) donorPre prevInc close.ev n)
    (receipt : HostHandoffAtOffset (toHostLog lf) after (slotRecordId listener accepted)
      (total listenerPre) opened)
    (boundary : receipt.index = (toHostLog l).length)
    (donorFloor : UInt32.ofNat ((accepted.reopen.prev_max.val - 1) % 4294967296) =
      (sndState receipt.previous.agreed (proj (entries receipt.previousLog))).nxt - 1) :
    HandoffIsnFloor mem laws final after lf := by
  have append : toHostLog lf = toHostLog l ++
      [.conn (slotRecordId donor previous) close, .conn (slotRecordId listener next) receive] := by
    rw [listenerLog, donorLog, List.append_assoc]
    rfl
  have length : (toHostLog lf).length = (toHostLog l).length + 2 := by rw [append]; simp
  refine handoffIsnFloor_append_cases rows.handoff_isn_floor rows.handOffs_complete append
    (fun _ _ _ _ atTag closes => handoff_prior_donor_current reads donorNamed listenerNamed donorRecord
      listenerRecord listenerAfter otherAfter listenerEntries atTag closes)
    ?_ (AcceptedHandoff.floor_at_new_pair mem run receipt boundary length donorFloor)
  intro j row inc active i donorId oldClose time oldReceive atTag closes paired chosen
  rcases AcceptedHandoff.slot_cases mem run active.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨nd, nl, _⟩
  · exact (active.2.1 run.donor_closed).elim
  · rw [AcceptedHandoff.listener_record_id mem run] at paired chosen
    have earlier := handoff_prior_listener_index reads listenerNamed listenerRecord listenerEntries
      atTag closes paired
    rw [listenerAfter, incAt_append_left listenerPre [opened] earlier] at chosen
    have member := incAt_mem _ _ _ chosen
    have oldReads := (reads.1 _ listenerNamed).2.1
    rw [listenerRecord] at oldReads
    have endedBefore := Uniq.ended_of_mem_init_linked listenerPre waiting oldReads inc member
    exact (Bool.false_ne_true (active.2.2.2.not_ended.symm.trans endedBefore)).elim
  · have otherDonor := TcpLayerTopFrameHost.other_id_ne (row := previous) j row nd
    have otherListener := TcpLayerTopFrameHost.other_id_ne (row := next) j row nl
    have others (n : Nat) (ne : n ≠ slotRecordId donor previous) :
        csSnoc cs (slotRecordId donor previous) donorPre prevInc close.ev n = cs n :=
      ite_eq_right ne
    have old := AcceptedHandoff.active_other_before mem run donorLog listenerLog others otherAfter nd nl active
    rw [otherAfter _ otherListener, others _ otherDonor] at chosen
    exact ⟨j, row, inc, old, rfl, rfl, id, chosen⟩

/-- The two-event append gives no name and marks only the accepted listener
incarnation as the recipient. Earlier recipients keep their evidence. -/
theorem handoff_rows_inv
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (rows : RowsInv mem laws config tcpKey host cs l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) tcpKey 0 tcpEndpointConfig
      (toHostLog l) cs)
    (body : RowsBody mem laws config tcpKey final after lf)
    {donorPre listenerPre : List (Inc Msg)} {prevInc waiting opened : Inc Msg}
    {close receive : Tagged Msg} {bound : conn.Bound} {agreed : Agreed} {rx : Rx} {more : RecvMore}
    (donorNamed : slotRecordId donor previous ∈ names (toHostLog l))
    (listenerNamed : slotRecordId listener next ∈ names (toHostLog l))
    (donorRecord : cs (slotRecordId donor previous) = donorPre ++ [prevInc])
    (listenerRecord : cs (slotRecordId listener next) = listenerPre ++ [waiting])
    (openedEq : opened = { waiting with
      pair := prevInc.pair, agreed := agreed, own := waiting.own ++ [receive.ev] })
    (listenerAfter : after (slotRecordId listener next) = listenerPre ++ [opened])
    (quiet : waiting.proto = [])
    (listenerEntries : ∀ e ∈ entries waiting.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (received : receive.ev = .entry (.received rx more))
    (donorLog : toHostLog ld = toHostLog l ++ [.conn (slotRecordId donor previous) close])
    (listenerLog : toHostLog lf = toHostLog ld ++ [.conn (slotRecordId listener next) receive])
    (otherAfter : ∀ n, n ≠ slotRecordId listener next →
      after n = csSnoc cs (slotRecordId donor previous) donorPre prevInc close.ev n)
    (receipt : HostHandoffAtOffset (toHostLog lf) after (slotRecordId listener accepted)
      (total listenerPre) opened)
    (boundary : receipt.index = (toHostLog l).length)
    (donorFloor : UInt32.ofNat ((accepted.reopen.prev_max.val - 1) % 4294967296) =
      (sndState receipt.previous.agreed (proj (entries receipt.previousLog))).nxt - 1) :
    RowsInv mem laws config tcpKey final after lf := by
  let log := toHostLog l
  let donorId := slotRecordId donor previous
  let listenerId := slotRecordId listener next
  have append : toHostLog lf = log ++ [.conn donorId close, .conn listenerId receive] := by
    rw [listenerLog, donorLog, List.append_assoc]
    rfl
  have different : donorId ≠ listenerId := TcpLayerTopFrameHost.other_id_ne
    (row := next) donor previous run.distinct.symm
  have oldName {n : Nat} (named : n ∈ names (toHostLog lf)) : n ∈ names log := by
    rw [append, TcpLayerTopFrameToListen.mem_names_append] at named
    rcases named with named | appended
    · exact named
    · simp only [names, List.mem_cons, List.not_mem_nil, or_false] at appended
      rcases appended with rfl | rfl
      · exact donorNamed
      · exact listenerNamed
  refine rows.keep (fun _ _ => oldName) body (gen := by rw [run.host_frame])
    (complete := append.symm ▸ TcpLayerTopFrameToListen.handOffsComplete_append_pair
      rows.handOffs_complete donorId listenerId close receive rx more received)
    (recipient := ?_)
    (floor := handoff_floor_after run rows reads donorNamed listenerNamed donorRecord listenerRecord
      listenerAfter listenerEntries donorLog listenerLog otherAfter receipt boundary donorFloor)
  intro i row inc active reopened
  rcases AcceptedHandoff.slot_cases mem run active.1 with ⟨_, isClosed⟩ | ⟨isListener, isAccepted⟩ | ⟨nd, nl, _⟩
  · subst row
    exact (active.2.1 run.donor_closed).elim
  · subst i
    subst row
    have listenerIdEq : slotRecordId listener accepted = listenerId := AcceptedHandoff.listener_record_id mem run
    have finalRecord : after (slotRecordId listener accepted) = listenerPre ++ [opened] := by
      rw [listenerIdEq]
      exact listenerAfter
    have latest := active.2.2.1
    rw [finalRecord, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton] at latest
    have sameInc := Option.some.inj latest
    subst inc
    have oldReads := (reads.1 _ listenerNamed).2.1
    rw [listenerRecord] at oldReads
    refine TcpLayerTopHandshakeSynRecvToListen.handoff_listener_observation finalRecord (fun member => ?_)
      (by simpa only [foldl_own_length_eq, Nat.zero_add, total] using receipt)
    have endedBefore := Uniq.ended_of_mem_init_linked listenerPre waiting oldReads opened member
    exact Bool.false_ne_true (active.2.2.2.not_ended.symm.trans endedBefore)
  · have otherDonor := TcpLayerTopFrameHost.other_id_ne (row := previous) i row nd
    have otherListener := TcpLayerTopFrameHost.other_id_ne (row := next) i row nl
    have others (n : Nat) (ne : n ≠ donorId) :
        csSnoc cs donorId donorPre prevInc close.ev n = cs n :=
      ite_eq_right ne
    have old := AcceptedHandoff.active_other_before mem run donorLog listenerLog others otherAfter nd nl active
    have same := (otherAfter _ otherListener).trans (others _ otherDonor)
    rw [append, hostHandedOff_append_same same ?_ ?_ ?_ inc (List.mem_of_getLast? active.2.2.1)]
    · exact rows.handoff_recipient i row inc old reopened
    · intro j n tag time recipient seen closes paired
      by_cases earlier : j < log.length
      · rw [List.getElem?_append_left earlier] at seen
        exact rows.handOffs_complete j n tag time seen closes
      · have bound := (List.getElem?_eq_some_iff.mp paired).1
        simp only [List.length_append, List.length_cons, List.length_nil] at bound
        have position : j + 1 = log.length + 1 := by omega
        rw [position, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at paired
        exact (otherListener (HostEv.conn.inj (Option.some.inj paired)).1.symm).elim
    · intro j n tag time _ seen closes
      exact handoffRead_eq_of_current_key (handoff_prior_donor_current reads donorNamed listenerNamed
        donorRecord listenerRecord listenerAfter otherAfter listenerEntries seen closes)
    · intro j _ n _
      have reading := handoff_prefix_record reads donorNamed listenerNamed donorRecord listenerRecord different
        (listenerAfter.trans (congrArg (fun opened => listenerPre ++ [opened]) openedEq))
        otherAfter quiet listenerEntries j n
      exact congrArg (·.listening) reading

end TcpLayerTopCloseArriveHandoff
