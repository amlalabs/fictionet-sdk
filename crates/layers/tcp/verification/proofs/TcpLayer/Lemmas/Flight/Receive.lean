import TcpLayer.Effect.Alive.Heard
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.Arrive.NoteTimestamp
import TcpLayer.Effect.Arrive.ArriveReset
import TcpLayer.Effect.Arrive.Reset
import TcpLayer.Effect.Arrive.ArriveOpenSyn
import TcpLayer.Effect.Arrive.CrossingSynAckArrived
import TcpLayer.Effect.Arrive.RetryPassiveSyn
import TcpLayer.Effect.Arrive.TimeWaitAgain
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Effect.Conn.OweChallengeAck
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Close.Arrive.Spec.Frames
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Open.Frame

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false

namespace TcpLayerFlight

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The stages before text handling retain the flight store and the bounds
that the receive buffers and the send side depend on. -/
private structure OpenReceiveFrame (before after : conn.Conn B E) : Prop where
  receive : after.recv = before.recv
  state : after.state = before.state
  receiveBuffer : after.recv_buffer = before.recv_buffer
  early : after.early = before.early
  send : after.send = before.send
  sendBuffer : after.send_buffer = before.send_buffer
  flight : after.flight = before.flight
  cold : ColdMaskSound before → ColdMaskSound after

private theorem OpenReceiveFrame.trans {first middle last : conn.Conn B E}
    (before : OpenReceiveFrame first middle) (after : OpenReceiveFrame middle last) :
    OpenReceiveFrame first last :=
  ⟨after.receive.trans before.receive, after.state.trans before.state,
    after.receiveBuffer.trans before.receiveBuffer, after.early.trans before.early,
    after.send.trans before.send, after.sendBuffer.trans before.sendBuffer,
    after.flight.trans before.flight, after.cold ∘ before.cold⟩

/-- The native receive tail preserves the sender's flight bounds when the
ACK has left an established or open closing row. -/
theorem go_tail_open_preserves_planning_flight
    (bufferLaw : PoolProofs.Lawful iR iM) (flightLaw : PoolProofs.Lawful eR eM)
    {row out : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8} {ce acc : Bool}
    {length : U64} (flight : PlanningFlightWf flightLaw row)
    (state : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2)
    (cold : ColdMaskSound row) (ring : RingWf bufferLaw row.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv flightLaw row.early row.recv.next.val
      (min row.recv.edge.val (row.recv.next.val +
        ((bufferLaw.view row.recv_buffer.storage).length - row.recv_buffer.len.val))))
    (window : row.recv.next.val ≤ row.recv.edge.val) (edge : row.recv.edge.val < seq.LIMIT.val)
    (fits : seg.at.val + seg.text.val ≤ bytes.length)
    (tail : TcpEffect.GoTail iR iM eR eM row seg bytes ce acc length out) :
    PlanningFlightWf flightLaw out := by
  match tail with
  | .run (row2 := heardRow) (row3 := stampedRow) (row4 := markedRow) (entered := textRow)
      (row5 := received) (syn := syn) (heard := heard) (stamp := stamp) (mark := mark) (synAck := synAck)
      (text := text) (owes := owes) .. =>
    have heardFrame : OpenReceiveFrame row heardRow := by
      cases (TcpLayerHeard.heard_effect iR iM eR eM row row.now heardRow).mp heard with
      | on _ armed =>
        rw [TcpEffect.arm_idle_eq] at armed
        rw [← TcpLayerArrive.ok_inj armed]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
      | off => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
    have stampFrame : OpenReceiveFrame heardRow stampedRow := by
      match stamp with
      | .noted (note := native) .. =>
        cases TcpEffect.note_timestamp_to_run iR iM eR eM native <;>
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
      | .kept .. => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
    have markFrame : OpenReceiveFrame stampedRow markedRow := by
      match mark with
      | .marked (refresh := native) .. =>
        obtain ⟨_, observed, _, mask⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
          { stampedRow with incarnation.ecn := { stampedRow.incarnation.ecn with ece_owed := true } }
        obtain rfl := TcpLayerArrive.ok_inj (native.symm.trans observed)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => mask⟩
      | .unmarked .. =>
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        intro sound
        unfold TcpEffect.ecnCleared
        split
        · split
          · exact TcpLayerTopCloseArriveSyncSpec.cold_mask_clear_ece sound
          · exact sound
        · exact sound
    have synAckFrame : OpenReceiveFrame markedRow textRow := by
      match syn, synAck with
      | true, ⟨_, settle, refresh⟩ =>
        obtain ⟨_, _, _, _, rfl⟩ :=
          (TcpEffect.syn_ack_ecn_effect iR iM eR eM markedRow seg _).mp settle
        obtain ⟨_, observed, _, mask⟩ :=
          TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM _
        obtain rfl := TcpLayerArrive.ok_inj (refresh.symm.trans observed)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => mask⟩
      | false, same =>
        obtain rfl : textRow = markedRow := same
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
    have prepared := ((heardFrame.trans stampFrame).trans markFrame).trans synAckFrame
    have receivedFlight := TcpLayerTopCloseArriveTextSpec.arrive_text_open_preserves_planning_flight
      iR iM eR eM bufferLaw flightLaw
      (flight.kept prepared.flight prepared.send prepared.sendBuffer)
      (by rw [prepared.state]; exact state) (prepared.cold cold)
      (by rw [prepared.receiveBuffer]; exact ring)
      (by rw [prepared.early, prepared.receive, prepared.receiveBuffer]; exact runs)
      (by rw [prepared.receive]; exact window)
      (by rw [prepared.receive]; exact edge) fits text
    have answeredFlight : PlanningFlightWf flightLaw (TcpEffect.answerOutside acc length received) := by
      obtain ⟨_, _, answered⟩ := TcpEffect.answerOutside_frame acc length received
      rw [answered]
      exact receivedFlight.kept rfl rfl rfl
    cases owes with
    | closed => exact answeredFlight
    | live _ _ => split <;> exact answeredFlight.kept rfl rfl rfl

/-- A native reset clears the old packet history on both close and return to LISTEN. -/
theorem reset_flight_eq {row out : conn.Conn B E}
    (native : arrive.Conn.reset iR iM eR eM row = ok out) :
    out.flight = TcpEffect.flightCleared row.flight := by
  match TcpLayerReset.reset_to_run iR iM eR eM native with
  | .listen (listen := listenRun) (refresh := refresh) .. =>
    obtain ⟨_, _, _, observed, listenerShape, _⟩ :=
      TcpLayerTopTimersTickRto.passive_back_to_listen_spec iR iM eR eM row
    have actual := TcpLayerArrive.ok_inj (listenRun.symm.trans observed)
    obtain ⟨_, refreshedShape⟩ :=
      TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refresh
    rw [refreshedShape]
    exact congrArg conn.Conn.flight (actual.trans listenerShape)
  | .close (closeRow := close) (refresh := refresh) .. =>
    have observed := TcpLayerTopCloseSpec.close_row_spec iR iM eR eM (TcpLayerReset.reported row)
    have actual := TcpLayerArrive.ok_inj (close.symm.trans observed)
    obtain ⟨_, refreshedShape⟩ :=
      TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refresh
    rw [refreshedShape]
    exact congrArg conn.Conn.flight actual

private theorem challenge_ack_flight_and_state
    {law : PoolProofs.Lawful eR eM} {row out : conn.Conn B E}
    (flight : PlanningFlightWf law row)
    (native : conn.Conn.owe_challenge_ack iR iM eR eM row = ok out) :
    PlanningFlightWf law out ∧ out.incarnation.state = row.incarnation.state := by
  rw [TcpEffect.owe_challenge_ack_eq] at native
  obtain rfl := (TcpLayerArrive.ok_inj native).symm
  unfold TcpEffect.oweChallengeAckRow
  split
  · exact ⟨flight, rfl⟩
  · dsimp only
    split <;> exact ⟨flight.kept rfl rfl rfl, rfl⟩

/-- A challenged or ignored reset keeps the existing flight bounds, and an
accepted reset leaves a valid empty history. -/
theorem arrive_reset_preserves_planning_flight
    {law : PoolProofs.Lawful eR eM} {row out : conn.Conn B E} {sequence : U32}
    (flight : PlanningFlightWf law row)
    (native : arrive.Conn.arrive_reset iR iM eR eM row sequence = ok out) :
    PlanningFlightWf law out := by
  match TcpEffect.arrive_reset_to_run iR iM eR eM native with
  | .reset (reset_ok := reset) .. =>
    have cleared := reset_flight_eq iR iM eR eM reset
    refine ⟨?_, fun _ => ?_⟩
    · change FlightWf law out.flight out.send.iss.val out.send.una.val out.send.max.val _
      rw [cleared]
      exact FlightWf.of_clear law row.flight _ _ _ _
    · rw [cleared]
      exact ⟨rfl, rfl⟩
  | .challenge_not_owed (owe_ok := challenge) .. =>
    obtain ⟨challengeFlight, _⟩ := challenge_ack_flight_and_state iR iM eR eM flight challenge
    exact challengeFlight
  | .challenge_owed (owe_ok := challenge) .. =>
    obtain ⟨challengeFlight, _⟩ := challenge_ack_flight_and_state iR iM eR eM flight challenge
    exact challengeFlight.kept rfl rfl rfl
  | .out_of_window .. => exact flight

/-- A synchronized SYN challenge only changes challenge and output debt. -/
theorem arrive_open_syn_preserves_planning_flight
    {law : PoolProofs.Lawful eR eM} {row out : conn.Conn B E} {seg : arrive.Seg}
    (flight : PlanningFlightWf law row) (notSynReceived : row.incarnation.state ≠ .SynReceived)
    (native : arrive.Conn.arrive_open_syn iR iM eR eM row seg = ok out) :
    PlanningFlightWf law out := by
  match TcpLayerArriveOpenSyn.arrive_open_syn_to_run iR iM eR eM native with
  | .listen (synRcvd := state) .. | .synRcvdChallenge (synRcvd := state) .. =>
    exact (notSynReceived state).elim
  | .openChallenge (challenge := challenge) .. =>
    match challenge with
    | .withheld (owe := owed) .. =>
      obtain ⟨afterOwe, _⟩ := challenge_ack_flight_and_state iR iM eR eM flight owed
      exact afterOwe
    | .bare (owe := owed) .. =>
      obtain ⟨afterOwe, _⟩ := challenge_ack_flight_and_state iR iM eR eM flight owed
      exact afterOwe.kept rfl rfl rfl
    | .acked (c := src) (owe := owed) (crossing := crossed) .. =>
      obtain ⟨afterOwe, state⟩ := challenge_ack_flight_and_state iR iM eR eM flight owed
      rw [TcpEffect.crossing_syn_ack_arrived_not_syn_received_eq iR iM eR eM src seg
        (fun misplaced => notSynReceived (state.symm.trans misplaced))] at crossed
      obtain rfl := (TcpLayerArrive.ok_inj crossed).symm
      exact afterOwe.kept rfl rfl rfl

/-- The rejected segment's challenge and timer checks preserve an open row's flight bounds. -/
private theorem unacceptable_open_preserves_flight
    {law : PoolProofs.Lawful eR eM} {row out : conn.Conn B E} {seg : arrive.Seg}
    {paws paced : Bool} (flight : PlanningFlightWf law row)
    (notSynReceived : row.incarnation.state ≠ .SynReceived) (notTimeWait : row.incarnation.state ≠ .TimeWait)
    (run : TcpEffect.Unacceptable iR iM eR eM row seg paws paced out) :
    PlanningFlightWf law out := by
  have timeWaitSkip := TcpEffect.time_wait_again_not_time_wait_eq iR iM eR eM
    row seg.flags seg.seq seg.text notTimeWait
  match run with
  | .paws .. => exact flight
  | .outside (timeWait := timing) .. =>
    obtain rfl := (TcpLayerArrive.ok_inj (timeWaitSkip.symm.trans timing)).symm
    exact flight
  | .crossing (crossed := crossed) (timeWait := timing) .. =>
    rw [TcpEffect.crossing_syn_ack_arrived_not_syn_received_eq iR iM eR eM row seg notSynReceived] at crossed
    obtain rfl := (TcpLayerArrive.ok_inj crossed).symm
    obtain rfl := (TcpLayerArrive.ok_inj (timeWaitSkip.symm.trans timing)).symm
    exact flight

/-- Flight bounds of every native general receive from an established or
open closing row, including its actual ACK and text writes. -/
theorem arrive_open_general_preserves_planning_flight
    (bufferLaw : PoolProofs.Lawful iR iM) (flightLaw : PoolProofs.Lawful eR eM)
    {row out : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {reply : arrive.Reply}
    (flight : PlanningFlightWf flightLaw row)
    (state : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2)
    (cold : ColdMaskSound row) (sendRing : RingWf bufferLaw row.send_buffer)
    (scoreboard : TcpLayerSackInv.RunsInv flightLaw row.sacked
      (row.send.una.val + 1) row.send.max.val)
    (issFloor : seq.CYCLE.val ≤ row.send.iss.val) (issLimit : row.send.iss.val < seq.LIMIT.val)
    (unaFloor : row.send.iss.val ≤ row.send.una.val)
    (unaMax : row.send.una.val ≤ row.send.max.val)
    (maxLimit : row.send.max.val ≤ seq.LIMIT.val) (unaLimit : row.send.una.val < seq.LIMIT.val)
    (shift : row.agreed.send_shift.val ≤ 14) (congestion : CongestionWf row.congestion row.cc.cubic)
    (valid : (RttProofs.config row.rtt_config).Valid) (rtt : (RttProofs.tcp row.rtt).Bounded)
    (sendWidth : row.send.max.val - row.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (receiveRing : RingWf bufferLaw row.recv_buffer)
    (earlyRuns : TcpLayerSackInv.RunsInv flightLaw row.early row.recv.next.val
      (min row.recv.edge.val (row.recv.next.val +
        ((bufferLaw.view row.recv_buffer.storage).length - row.recv_buffer.len.val))))
    (window : row.recv.next.val ≤ row.recv.edge.val) (edge : row.recv.edge.val < seq.LIMIT.val)
    (fits : seg.at.val + seg.text.val ≤ bytes.length)
    (native : arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes sack sackLen ce =
      ok (reply, out)) :
    PlanningFlightWf flightLaw out := by
  have synchronized : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck := by
    rcases state with established | waiting | waiting
    · exact Or.inl established
    · exact Or.inr (Or.inl waiting)
    · exact Or.inr (Or.inr (Or.inl waiting))
  have notSynReceived : row.incarnation.state ≠ .SynReceived := by
    rcases state with h | h | h <;> change row.incarnation.state = _ at h <;> rw [h] <;> nofun
  have notTimeWait : row.incarnation.state ≠ .TimeWait := by
    rcases state with h | h | h <;> change row.incarnation.state = _ at h <;> rw [h] <;> nofun
  have recvLimit := Nat.lt_of_le_of_lt window edge
  match TcpEffect.arrive_open_general_with_to_run iR iM eR eM native with
  | .reset (reset := reset) .. =>
    exact arrive_reset_preserves_planning_flight iR iM eR eM flight reset
  | .passiveRetry (retry := retry) .. =>
    rw [TcpEffect.retry_passive_syn_of_other_state iR iM eR eM _ _ _ _ _ notSynReceived] at retry
    cases TcpLayerArrive.ok_inj retry
  | .unacceptable (r := reads) (pacing := paced) (answer := answer) (after := after) .. =>
    rw [TcpEffect.invalid_ack_paced_eq] at paced
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj paced)
    have challenge := TcpEffect.oowAckRow_frame row (reads.pacedLength row.incarnation.state)
    change _ = TcpEffect.oowAckRow row _ at answer
    rw [answer, challenge] at after
    refine unacceptable_open_preserves_flight iR iM eR eM ?_ ?_ ?_ after
    · exact flight.kept rfl rfl rfl
    · exact notSynReceived
    · exact notTimeWait
  | .syn (openSyn := run) .. =>
    exact arrive_open_syn_preserves_planning_flight iR iM eR eM flight notSynReceived run
  | .noAck .. => exact flight
  | .beforeSynAck (checks := checks) (unsent := unsent) .. =>
    have sent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM row (Or.inl notSynReceived)
    have read := checks.synAckUnsent
    rw [unsent] at read
    exact (Bool.false_ne_true (TcpLayerArrive.ok_inj (sent.symm.trans read))).elim
  | .stopped (ackWith := run) .. =>
    have afterAck := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_preserves_planning_flight
      iR iM eR eM bufferLaw flightLaw row seg sack sackLen synchronized cold sendRing flight
      scoreboard issFloor issLimit unaFloor unaMax maxLimit unaLimit recvLimit shift
      congestion valid rtt sendWidth run
    exact afterAck.kept rfl rfl rfl
  | .go (row1 := afterAck) (ackWith := run) (tail := tail) .. =>
    obtain ⟨ack, observedStep, observedRow, observed, _, outside, inside⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec
        iR iM eR eM bufferLaw flightLaw row seg sack sackLen synchronized cold sendRing flight
        scoreboard issFloor issLimit unaFloor unaMax maxLimit unaLimit recvLimit shift
        congestion valid rtt sendWidth
    obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (run.symm.trans observed))
    rw [← sameStep, ← sameRow] at outside inside
    have accepted : TcpEffect.AckInside row ack := by
      by_contra refused
      obtain ⟨stopped, _⟩ := outside refused
      cases stopped
    have readback := inside accepted
    obtain ⟨_, flightPost, _⟩ := readback.flight_stage
    obtain ⟨bufferKept, earlyKept⟩ := readback.receive_storage
    have openAfter : afterAck.state = .Established ∨ afterAck.state = .FinWait1 ∨ afterAck.state = .FinWait2 := by
      obtain ⟨retained, finished⟩ := readback.fin_transition
      let finAcked : Bool := match row.send.fin with
        | .Sent at_ => decide ((if row.send.una.val < ack.val then ack.val else row.send.una.val) > at_.val)
        | _ => false
      cases fin : finAcked with
      | false =>
        obtain ⟨_, restored, _⟩ := retained fin
        rw [restored]
        exact state
      | true =>
        obtain ⟨moved, _, _, same⟩ := finished fin
        rcases state with established | waiting | waiting
        · obtain ⟨_, restored, _⟩ := same (by rw [established]; nofun)
            (by rw [established]; nofun) (by rw [established]; nofun)
          exact Or.inl (restored.trans established)
        · obtain ⟨_, advanced, _⟩ := moved waiting
          exact Or.inr (Or.inr advanced)
        · obtain ⟨_, restored, _⟩ := same (by rw [waiting]; nofun)
            (by rw [waiting]; nofun) (by rw [waiting]; nofun)
          exact Or.inr (Or.inr (restored.trans waiting))
    exact go_tail_open_preserves_planning_flight iR iM eR eM bufferLaw flightLaw
      flightPost.afterFin openAfter readback.cold_mask_sound
      (by rw [bufferKept]; exact receiveRing)
      (by rw [bufferKept, earlyKept, readback.recv_kept]; exact earlyRuns)
      (by rw [readback.recv_kept]; exact window)
      (by rw [readback.recv_kept]; exact edge) fits tail

end TcpLayerFlight
