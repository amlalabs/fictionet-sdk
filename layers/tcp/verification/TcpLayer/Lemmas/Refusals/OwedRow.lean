import RfcFormTcpCalls.RefusedAction
import RfcFormTcpCalls.RefusalsDue
import TcpLayer.Lemmas.Frame.SendsCovered
import TcpLayer.Lemmas.PawsEveryReading
import TcpLayer.Lemmas.Timers.Wake.AcksQuiet

/-! # A segment PAWS refused and TCP did not answer yet is owed its ACK by a row

`RefusalKept` says the ACK is owed in the log; the row of that connection then owes it too, and is ready
to send it or deferred. With no ACK due before `t` (`AcksQuiet`), an answer at `t` is still in time. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersWakeStep

set_option autoImplicit false

namespace TcpLayerTopRefusals

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {t : Nat}

/-- The connection logs of the host's own reading start as the host starts them. -/
theorem cleanStarts (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) : CleanStarts l cs :=
  fun nm named => ⟨rows.reopen_no_syn_data nm named, rows.listen_start_clean nm named⟩

/-- The row that owes the ACK of a connection log. -/
theorem owing_row
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (due : DueInv deviceMtu mem laws s cs l)
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (seen : (peerSyn inc.proto).isSome = true) {n : UInt32}
    (owed : Reply.ack n ∈ owedReplies inc.agreed inc.proto) :
    ∃ i row, slotRecordId i row = nm ∧ ActiveRowInc deviceMtu mem laws s cs l i row inc ∧
      row.incarnation.state ≠ .Listen ∧ row.incarnation.state ≠ .SynSent ∧
      row.incarnation.ack_owed = true ∧ RowReadyOrDeferred row := by
  have some_ : owedReplies inc.agreed inc.proto ≠ [] := List.ne_nil_of_mem owed
  by_cases owns : ActiveRowOwns deviceMtu mem laws s l nm inc
  · obtain ⟨i, row, slot, live, rfl, matched⟩ := owns
    obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp member
    have last := Uniq.getLast_of_open (reads.1 _ named) at_ matched.not_ended
    have active : ActiveRowInc deviceMtu mem laws s cs l i row inc := ⟨slot, live, last, matched⟩
    have notListen : row.incarnation.state ≠ .Listen := fun listen => by
      rw [(matched.listen_sync listen).2.2.1] at seen; cases seen
    have notSent : row.incarnation.state ≠ .SynSent := fun sent => by
      have same := matched.phase_eq
      unfold phase rowPhase at same
      simp only [seen, Bool.true_and] at same
      rw [show row.state = .SynSent from sent] at same
      simp only [ite_true] at same
      split at same <;> split at same <;> cases same
    have connected : HasFourTuple row.state := by
      show HasFourTuple row.incarnation.state
      cases state : row.incarnation.state with
      | Closed => exact live state
      | Listen => exact notListen state
      | _ => trivial
    have marked : row.incarnation.ack_owed = true := by
      rcases matched.owed_sync connected _ owed with ⟨_, _, marked, _⟩ | ⟨other, _⟩ | ⟨other, _⟩
      · exact marked
      · cases other
      · cases other
    refine ⟨i, row, rfl, active, notListen, notSent, marked, ?_⟩
    refine (due.owed_conn_replies i row inc active some_).resolve_right fun held => ?_
    rw [held.1] at owed
    cases List.mem_singleton.mp owed
  · obtain ⟨_, ⟨_, _, none_, _⟩, _⟩ := rows.closed_inc_ended nm named inc member owns
    exact absurd none_ some_

/-- What was due now is answered, or its ACK is one that `owing_row` finds a row for. -/
theorem answered_or_owed (clock : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (now_ : RefusalsDue (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l
      (tcpCookieTags cookieKey) s.clock.val)
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm) {i : Nat} {x : Rx}
    (found : inc.proto[i]? = some (.received x)) (refused : x.d.verdict = .rejectSendAck)
    (kept : x.d.action ≠ .dropSilent) :
    AnsweredInTime l nm inc.proto i x ∨
      (InTime l nm x s.clock.val ∧ Reply.ack x.d.rcvNxt ∈ owedReplies inc.agreed inc.proto) := by
  have due := now_ cs reads nm named inc member
  have times : ∀ e ∈ inc.proto, e.time ≤ s.clock.val := fun _ inside =>
    Uniq.proto_event_time_le reads clock.host_time_le named member inside
  rcases due i x found refused kept with answered | soon
  · exact .inl answered
  · rcases refused_action reads named member found refused with replies | reopens | ⟨dropped, _⟩
    · by_cases owed : Reply.ack x.d.rcvNxt ∈ owedReplies inc.agreed inc.proto
      · exact .inr ⟨soon, owed⟩
      · obtain ⟨_, _, _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 inc member
        have events := trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
        exact .inl (due.answered_of_kept times
          (TcpLayerTopFrameSends.refusals_kept rows rows.sends_covered named member events)
          found refused replies owed)
    · -- The <SYN> opens the connection again: this log ends with it.
      refine .inl (AckedOrEnded.in_time (.inr ⟨i, Nat.le_refl i, (List.getElem?_eq_some_iff.mp found).1, ?_⟩)
        times soon)
      have at_ : (inc.proto.take (i + 1))[i]? = some (.received x) := by
        rw [List.getElem?_take_of_lt (Nat.lt_succ_self i)]; exact found
      unfold ended
      exact List.any_eq_true.mpr ⟨_, Uniq.mem_withPrefix_of_getElem? _ at_, by simp [reopens]⟩
    · exact absurd dropped kept

private theorem seen_before (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0
      tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm) {i : Nat} {x : Rx}
    (found : inc.proto[i]? = some (.received x)) (refused : x.d.verdict = .rejectSendAck) :
    (peerSyn inc.proto).isSome = true := by
  obtain ⟨_, _, seen, _⟩ := refused_old_tsval reads named member found refused
  obtain ⟨syn, first⟩ := Option.isSome_iff_exists.mp seen
  rw [← List.take_append_drop i inc.proto, Handshake.peerSyn_append first]
  rfl

/-- With no ACK due before `t`, the answers are still in time at `t`. -/
theorem refusalsDue_of_quiet (clock : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (quiet : AcksQuiet deviceMtu laws s cs l t)
    (now_ : RefusalsDue (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l
      (tcpCookieTags cookieKey) s.clock.val) :
    RefusalsDue (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l
      (tcpCookieTags cookieKey) t := by
  refine refusalsDue_of_reading reads (cleanStarts rows) fun nm named inc member i x found refused kept => ?_
  refine (answered_or_owed clock reads rows now_ named member found refused kept).imp_right ?_
  rintro ⟨soon, owed⟩
  obtain ⟨j, row, rfl, active, notListen, notSent, marked, ready⟩ :=
    owing_row reads rows due named member (seen_before reads named member found refused) owed
  rcases quiet j row inc active with deferred | ⟨idle, _⟩
  · -- Deferred at the clock: `x` came before it, less than 500 ms ago.
    rcases soon with soon | before
    · exact .inr ⟨_, deferred, Uniq.proto_event_time_le reads clock.host_time_le named member
        (List.mem_of_getElem? found), soon⟩
    · exact .inr before
  · exact absurd ⟨marked, ready⟩ (idle active.2.1 notListen notSent)

/-- Where no row has an ACK to send or a deferred one, every answer went. -/
theorem refusalsAnswered_of_idle (clock : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (idle : ∀ i row, SlotSome mem s i row → row.incarnation.state ≠ .Closed → ¬ RowReadyOrDeferred row)
    (now_ : RefusalsDue (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l
      (tcpCookieTags cookieKey) s.clock.val) :
    RefusalsAnswered (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l
      (tcpCookieTags cookieKey) := by
  refine refusalsAnswered_of_reading reads (cleanStarts rows) fun nm named inc member i x found refused kept => ?_
  refine (answered_or_owed clock reads rows now_ named member found refused kept).resolve_right ?_
  rintro ⟨-, owed⟩
  obtain ⟨j, row, -, active, -, -, -, ready⟩ :=
    owing_row reads rows due named member (seen_before reads named member found refused) owed
  exact idle j row active.1 active.2.1 ready

end TcpLayerTopRefusals
