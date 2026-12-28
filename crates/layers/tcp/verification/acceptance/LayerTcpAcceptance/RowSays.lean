import LayerTcpAcceptance.ConnState
import LayerTcpAcceptance.EndedSays
import LayerTcpAcceptance.NamedReadings
import TcpLayer.Lemmas.Data.General.Env.Acked
import TcpLayer.Lemmas.Timers.OfferRow.Inputs
import TcpLayer.Top.Calls.SynAckedRow
import TcpLayer.Top.Join.RecordEveryReading

/-! # What a row says of its connection, in every reading of the log

The reads by name and by place answer from the row. `RowSays` says what the log makes of it: the state (RFC
9293 3.3.2), the octets ready and those not acknowledged (3.10.3, 3.10.2), the two FINs, and the end of the handshake.

* `row_says`: a row that is not CLOSED, in every reading.
* `closed_row_says`: a CLOSED row whose name the application holds. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerAnswers
open TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- The row against the log `tr` of its connection, for which `stands` stands. -/
structure RowSays {B E : Type} (row : conn.Conn B E) (a : Agreed) (tr : List (Entry Msg)) (stands : Stands) :
    Prop where
  state : TcpTop.stateTold row.state = stateNow a tr stands
  unread : row.recv_buffer.len.val = ready a tr
  /-- Not here: a LISTEN row has nothing queued. -/
  queued : row.state ≠ .Listen → row.send_buffer.len.val = unacked a tr
  closed : tr.any Entry.closeCall = true ↔ row.send.fin ≠ .None
  peerFin : (peerFinSeq a (proj tr)).isSome = row.recv.fin
  acknowledged : HasFourTuple row.state → established a (proj tr) = decide (row.send.iss.val < row.send.una.val)

/-- Another reading of the same connection says the same. -/
theorem RowSays.other {B E : Type} {row : conn.Conn B E} {a₁ a₂ : Agreed} {tr₁ tr₂ : List (Entry Msg)}
    {stands : Stands} (said : RowSays row a₁ tr₁ stands) (same : Uniq.SaysSame a₁ a₂ (proj tr₁) (proj tr₂))
    (sends : sendStream tr₁ = sendStream tr₂) (given : receivedStream tr₁ = receivedStream tr₂)
    (closes : tr₁.any Entry.closeCall = tr₂.any Entry.closeCall)
    (proto : Uniq.ProtoRel (proj tr₁) (proj tr₂)) : RowSays row a₂ tr₂ stands where
  state := by
    rw [said.state]
    cases stands <;> simp only [stateNow, connState_same proto same]
  unread := by rw [said.unread]; unfold ready; rw [same.received, given]
  queued live := by rw [said.queued live]; unfold unacked written; rw [sends, same.acked]
  closed := closes ▸ said.closed
  peerFin := same.peerFin ▸ said.peerFin
  acknowledged four := (Uniq.established_eq a₁ a₂ proto).symm.trans (said.acknowledged four)

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {cs ds : Nat → List (Inc Msg)}
  {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- The octets given to SEND and not acknowledged are those the row has queued, before and after our FIN. -/
theorem queued_of_active
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (four : HasFourTuple row.state) :
    row.send_buffer.len.val = unacked inc.agreed (entries inc.log) := by
  have matched := active.2.2.2
  obtain ⟨_, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc
    (List.mem_of_getLast? active.2.2.1)
  have wf := (rows.slot_wf i row active.1).connected four
  have wrote : written (entries inc.log) = _ := (matched.send_buf_bytes four).1
  have first := wf.iss_le_una
  have below := Nat.le_trans wf.una_le_next wf.next_le_max
  unfold unacked
  change _ = _ - ackedStreamOffset inc.agreed inc.proto
  rw [wrote]
  by_cases past : row.send.iss.val < row.send.una.val
  · rw [TcpLayerTopDataGeneralEnvTrace.acked_of_match (bufLaw laws) (runsLaw laws) trace matched four
      (by omega) first below wf.send_room.1 (rows.send_max_le_buf i row active.1 four) wf.fin_sent]
    have start : textStart row = row.send.una.val := by unfold textStart; omega
    rw [start]
    cases fin : row.send.fin with
    | None | Queued => dsimp only; omega
    | Sent at_ =>
      dsimp only
      split
      · next acked => have := (wf.fin_sent at_ fin).2 acked; omega
      · omega
  · have acked : ackedStreamOffset inc.agreed inc.proto = 0 := by
      by_cases sent : row.send.iss.val < row.send.max.val
      · refine TcpLayerTopDataSend.ackedStreamOffset_zero_of_synAcked_false _ trace.1 trace.events_ok ?_
        exact (matched.snd_sync four sent).2.2.2.1.trans (decide_eq_false past)
      · exact TcpLayerTopTimersOfferRowInputs.ackedStreamOffset_eq_zero_of_ourSyns_nil _ _
          (matched.unsent_syn_no_syns four (by omega)).1
    have start : textStart row = row.send.iss.val + 1 := by unfold textStart; omega
    rw [acked, start]
    cases fin : row.send.fin with
    | None | Queued => dsimp only; omega
    | Sent at_ =>
      dsimp only
      split
      · next acked => have := (wf.fin_sent at_ fin).2 acked; omega
      · omega

/-- In the reading of the host's invariant. -/
theorem row_says_own (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) :
    RowSays row inc.agreed (entries inc.log) (standsOf (recordAt cs (toHostLog l) (slotRecordId i row))) := by
  have stand := stands_of_active reads rows.rows active.1 active.2.1
  obtain ⟨-, -, fin⟩ := TcpLayerTopCloseRowEnd.unread_of_slot reads rows.rows active.1 active.2.1
    (List.mem_of_getLast? active.2.2.1) active.2.2.2
  have four (past : row.state ≠ .Listen) : HasFourTuple row.state := by
    have open_ := active.2.1
    cases state : row.state <;> trivial
  refine ⟨?_, (receive_open reads rows.rows active).1.symm,
    fun past => queued_of_active reads rows.rows active (four past), closeCall_iff rows.rows active, fin,
    TcpTop.established_of_active reads rows.rows active⟩
  rw [stand]
  by_cases listens : row.state = .Listen
  · rw [listens]
    rfl
  · rw [connState_of_slot related reads rows active (four listens)]
    cases state : row.state <;> first | rfl | exact absurd state listens

/-- A row that is not CLOSED says what the last log of its name says, in every reading. -/
theorem row_says (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (own : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      ds (tcpCookieTags cookieKey))
    (present : SlotSome mem s i row) (open_ : row.state ≠ .Closed) :
    ∃ last, lastLog (ds (slotRecordId i row)) = some last ∧
      RowSays row last.agreed (entries last.log)
        (standsOf (recordAt ds (toHostLog l) (slotRecordId i row))) := by
  obtain ⟨inc, active, -⟩ := active_of_open rows.rows present open_
  obtain ⟨d, last, same, sends, given, closes, proto⟩ :=
    active_every_reading related.toRel own rows.rows reads active
  refine ⟨d, last, ?_⟩
  rw [recordAt_same_reading related.toRel own rows.rows reads active.in_names]
  exact (row_says_own related own rows active).other same sends given closes proto

/-- A CLOSED row whose name the application holds has the octets ready unread, in every reading. -/
theorem closed_row_says (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (own : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      ds (tcpCookieTags cookieKey))
    (present : SlotSome mem s i row) (closed : row.state = .Closed) (numbered : row.generation ≠ 0#u64)
    (owned : row.orphaned = false) (named : slotRecordId i row ∈ names (toHostLog l))
    (kept : ¬ RecordGivenUp (subLog (slotRecordId i row) (toHostLog l))) :
    ∃ last, lastLog (ds (slotRecordId i row)) = some last ∧
      row.recv_buffer.len.val = ready last.agreed (entries last.log) := by
  obtain ⟨inc, -, -, held, d, -, last, readings⟩ :=
    ended_every_reading own rows related.toRel.opened reads present closed numbered owned named kept
  refine ⟨d, last, ?_⟩
  have octets := held.octets
  change _ = rcvdData d.agreed d.proto - (receivedStream (entries d.log)).length
  rcases readings with ⟨-, same, given⟩ | ⟨quiet, -, all, -⟩
  · rw [← same.received, ← given]
    omega
  · change _ = rcvdData inc.agreed inc.proto at all
    rw [quiet]
    change _ = 0 - _
    omega

end

end TcpLayerAcceptance
