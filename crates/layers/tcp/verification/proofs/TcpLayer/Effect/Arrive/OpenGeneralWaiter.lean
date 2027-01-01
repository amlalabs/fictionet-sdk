import TcpLayer.Effect.Arrive.AcceptAckWaiter
import TcpLayer.Effect.Arrive.SynSentWaiter
import TcpLayer.Effect.Arrive.TextWaiter
import TcpLayer.Effect.Arrive.AckBeforeSynAck
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.Arrive.ArriveOpenSyn
import TcpLayer.Effect.Arrive.ArriveReset
import TcpLayer.Effect.Arrive.CrossingSynAckArrived
import TcpLayer.Effect.Arrive.NoteTimestamp
import TcpLayer.Effect.Arrive.TimeWaitAgain

/-! General receive keeps the waiter on the connection through the
sequence checks, challenge ACKs, ACK processing and text. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem owe_challenge_ack_frame {row next : conn.Conn B E}
    (run : conn.Conn.owe_challenge_ack iR iM eR eM row = ok next) : Keeps next row ∧ next.incarnation.wait_v6 = row.incarnation.wait_v6 := by
  rw [owe_challenge_ack_eq] at run
  obtain rfl := Library.ok_inj run
  unfold oweChallengeAckRow
  split
  · exact ⟨by keeps_row, rfl⟩
  · dsimp only
    split <;> exact ⟨by keeps_row, rfl⟩

private theorem owe_challenge_ack_waiter {row next : conn.Conn B E}
    (run : conn.Conn.owe_challenge_ack iR iM eR eM row = ok next) : Keeps next row := (owe_challenge_ack_frame run).1

private theorem arrive_reset_waiter {row next : conn.Conn B E} {seq : U32}
    (run : arrive.Conn.arrive_reset iR iM eR eM row seq = ok next) : Keeps next row := by
  cases (arrive_reset_effect iR iM eR eM row seq next).mp run with
  | reset _ reset => exact reset_waiter reset
  | challenge_not_owed _ _ _ _ owe _ => exact owe_challenge_ack_waiter owe
  | challenge_owed _ _ _ _ owe _ =>
    have kept := owe_challenge_ack_waiter owe
    exact kept
  | out_of_window => keeps_row

private theorem crossing_arrived_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    (run : arrive.Conn.crossing_syn_ack_arrived iR iM eR eM row seg = ok next) :
    Keeps next row := by
  cases (crossing_syn_ack_arrived_effect iR iM eR eM row seg next).mp run <;> keeps_row

private theorem arrive_open_syn_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    (run : arrive.Conn.arrive_open_syn iR iM eR eM row seg = ok next) : Keeps next row := by
  have challenge {out : conn.Conn B E} (step : TcpLayerArriveOpenSyn.Challenge iR iM eR eM row seg out) :
      Keeps out row := by
    cases step with
    | withheld owe _ => exact owe_challenge_ack_waiter owe
    | bare owe _ _ =>
      have kept := owe_challenge_ack_waiter owe
      exact kept
    | acked owe _ _ cross =>
      have crossed := crossing_arrived_waiter cross
      exact crossed.trans (owe_challenge_ack_waiter owe)
  cases (TcpLayerArriveOpenSyn.arrive_open_syn_effect iR iM eR eM row seg next).mp run with
  | listen state back listen => exact passive_back_to_listen_waiter listen back (.inr state)
  | synRcvdChallenge _ _ step => exact challenge step
  | openChallenge _ step => exact challenge step

private theorem time_wait_again_waiter {row next : conn.Conn B E} {flags : U8} {seq : U32} {len : Usize}
    (run : arrive.Conn.time_wait_again iR iM eR eM row flags seq len = ok next) :
    Keeps next row := by
  cases (time_wait_again_effect iR iM eR eM row flags seq len next).mp run with
  | skip | not_at_next => keeps_row
  | restarted state _ _ _ _ _ _ enter => exact enter_time_wait_waiter enter (by rw [state]; exact ⟨nofun, nofun⟩)

private theorem arrive_ack_with_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8} {out : arrive.Step}
    (run : arrive.Conn.arrive_ack_with iR iM eR eM row seg sack len = ok (out, next)) :
    Keeps next row := by
  cases (arrive_ack_with_effect iR iM eR eM row seg sack len _).mp run with
  | drop =>
    rw [dropBadAckRow_frame]
    keeps_row
  | reset => keeps_row
  | accept _ _ _ opening accept =>
    have kept := accept_ack_waiter accept
    cases opening with
    | ackOfSyn _ _ syn => exact kept.trans (ack_of_syn_waiter syn)
    | kept => exact kept

private theorem go_tail_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    {bytes : Slice U8} {ce acc : Bool} {length : U64}
    (run : GoTail iR iM eR eM row seg bytes ce acc length next) : Keeps next row := by
  cases run with
  | @run _ syn heardRow stamped marked entered textRow _ heard stamp _ mark _ synAck text owes =>
    have stampedKept : Keeps stamped heardRow := by
      cases stamp with
      | kept => keeps_row
      | noted _ _ note =>
        cases (note_timestamp_effect iR iM eR eM heardRow seg _).mp note <;> keeps_row
    have markedKept : Keeps marked stamped := by
      cases mark with
      | unmarked => keeps_row
      | marked _ _ _ refresh =>
        have kept := refresh_cold_mask_waiter refresh
        exact kept
    have enteredKept : Keeps entered marked := by
      match syn, synAck with
      | true, ⟨_, settle, refresh⟩ =>
        obtain ⟨_, _, -, -, rfl⟩ := (syn_ack_ecn_effect iR iM eR eM marked seg _).mp settle
        exact (refresh_cold_mask_waiter refresh).trans (Keeps.of_same rfl rfl rfl id (fun _ => id)
          (received_of_recv rfl rfl))
      | false, same =>
        obtain rfl : entered = marked := same
        keeps_row
    have outsideKept : Keeps (answerOutside acc length textRow) textRow := by
      obtain ⟨_, _, answered⟩ := answerOutside_frame acc length textRow
      rw [answered]
      keeps_row
    have heardKept := heard_waiter heard
    have textKept := arrive_text_waiter text
    have kept := outsideKept.trans (textKept.trans (enteredKept.trans
      (markedKept.trans (stampedKept.trans heardKept))))
    cases owes with
    | closed => exact kept
    | live _ _ => split <;> exact kept

private theorem retry_passive_syn_frame {row next : conn.Conn B E} {seg : arrive.Seg}
    {lifted : U64} {paws unsent : Bool} {reply : Option arrive.Reply}
    (run : arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws unsent =
      ok (reply, next)) : Keeps next row ∧ next.incarnation.wait_v6 = row.incarnation.wait_v6 := by
  cases (retry_passive_syn_effect iR iM eR eM row seg lifted paws unsent _).mp run with
  | declined => exact ⟨by keeps_row, rfl⟩
  | unsent _ ecn | paced _ ecn _ | rewound _ ecn _ =>
    obtain ⟨_, rfl⟩ := repeatedSynEcn_row iR iM eR eM ecn
    exact ⟨by keeps_row, rfl⟩

private theorem retry_passive_syn_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    {lifted : U64} {paws unsent : Bool} {reply : Option arrive.Reply}
    (run : arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws unsent =
      ok (reply, next)) : Keeps next row := (retry_passive_syn_frame run).1

theorem arrive_open_general_with_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {len : U8} {ce : Bool} {reply : arrive.Reply}
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes sack len ce =
      ok (reply, next)) : Keeps next row := by
  cases (arrive_open_general_with_effect iR iM eR eM row seg bytes sack len ce reply next).mp run with
  | reset _ reset => exact arrive_reset_waiter reset
  | passiveRetry _ retry => exact retry_passive_syn_waiter retry
  | @unacceptable reads _ pacedOut answeredOut _ _ _ _ paced shape after =>
    have pacedKept := congrArg Prod.snd (Library.ok_inj
      ((invalid_ack_paced_eq iR iM eR eM _ _).symm.trans paced))
    have pacedRow : Keeps (invalidAckPacedRow row (reads.pacedLength row.incarnation.state)).2 row := by
      unfold invalidAckPacedRow
      split
      · keeps_row
      · split <;> keeps_row
    have first : Keeps pacedOut row := by
      rw [show (invalidAckPacedRow row (reads.pacedLength row.incarnation.state)).2 = pacedOut from
        pacedKept] at pacedRow
      exact pacedRow
    have answered : Keeps answeredOut row := by
      rw [shape]
      split <;> exact first
    cases after with
    | paws => exact answered
    | crossing _ _ cross renew =>
      have crossed := crossing_arrived_waiter cross
      exact (time_wait_again_waiter renew).trans (crossed.trans answered)
    | outside _ _ renew => exact (time_wait_again_waiter renew).trans answered
  | syn _ _ _ _ syn => exact arrive_open_syn_waiter syn
  | noAck => keeps_row
  | beforeSynAck _ _ _ _ _ answer =>
    cases (ack_before_syn_ack_effect iR iM eR eM row _ _).mp answer <;> keeps_row
  | stopped _ _ _ _ _ ack _ =>
    have kept := arrive_ack_with_waiter ack
    exact kept
  | go _ _ _ _ _ ack tail => exact (go_tail_waiter tail).trans (arrive_ack_with_waiter ack)

private theorem crossing_arrived_marker {row next : conn.Conn B E} {seg : arrive.Seg}
    (run : arrive.Conn.crossing_syn_ack_arrived iR iM eR eM row seg = ok next) :
    next.incarnation.state = row.incarnation.state ∧ next.incarnation.wait_v6 = row.incarnation.wait_v6 := by
  cases (crossing_syn_ack_arrived_effect iR iM eR eM row seg next).mp run <;> exact ⟨rfl, rfl⟩

private theorem reset_ends_handshake {row next : conn.Conn B E}
    (run : arrive.Conn.reset iR iM eR eM row = ok next) :
    next.incarnation.state = .Listen ∨ next.incarnation.state = .Closed := by
  cases (TcpLayerReset.reset_effect iR iM eR eM row next).mp run with
  | listen _ _ listen refresh =>
    exact .inl ((TcpLayerArrive.refresh_cold_mask_frame iR iM eR eM _ _ refresh).2.1.trans
      (TcpLayerArrive.passive_back_to_listen_state iR iM eR eM _ _ listen))
  | close _ _ close _ _ _ refresh =>
    rw [close_row_eq] at close
    obtain rfl := Library.ok_inj close
    exact .inr (TcpLayerArrive.refresh_cold_mask_frame iR iM eR eM _ _ refresh).2.1

private theorem acknowledge_syn_marker {row next : conn.Conn B E} {seq : U32} {offered ack : U64}
    (run : arrive.Conn.ack_of_syn iR iM eR eM row seq offered ack = ok next) :
    next.incarnation.wait_v6 = row.incarnation.wait_v6 := by
  cases (ack_of_syn_effect iR iM eR eM row seq offered ack next).mp run with
  | established _ _ _ refresh | finWait1 _ _ _ refresh | other _ _ refresh =>
    exact congrArg (·.1.2.1) (refresh_cold_mask_named refresh)

private theorem syn_received_ack_marker {row next : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8} {step : arrive.Step}
    (run : arrive.Conn.arrive_ack_with iR iM eR eM row seg sack len = ok (step, next))
    (opening : row.incarnation.state = .SynReceived) : next.incarnation.state = .Closed ∨
      (next.incarnation.wait_v6 = row.incarnation.wait_v6 ∧ (step = .Go → Synchronized next.incarnation.state)) := by
  cases (arrive_ack_with_effect iR iM eR eM row seg sack len _).mp run with
  | drop => exact .inr ⟨by rw [dropBadAckRow_frame], nofun⟩
  | reset => exact .inr ⟨rfl, nofun⟩
  | accept _ _ fresh opened accept =>
    cases opened with
    | kept noAck => exact (noAck ⟨.inl opening, Nat.lt_of_not_ge (fun le => fresh ⟨opening, le⟩)⟩).elim
    | ackOfSyn _ _ syn =>
      have established := (TcpLayerArrive.ack_of_syn_frame iR iM eR eM _ _ _ _ _ syn).2.1 opening
      have synchronized {state : conn.State} (h : state = .Established ∨ state = .FinWait1) : Synchronized state := by
        rcases h with rfl | rfl <;> exact ⟨nofun, nofun, nofun, nofun⟩
      have synced := synchronized established
      have kept := accept_ack_waiter accept
      rcases kept.forward synced with closed | ⟨active, _⟩
      · exact .inl closed
      · exact .inr ⟨(kept.active_waits synced active.1).trans (acknowledge_syn_marker syn), fun _ => active⟩

private theorem rejected_syn_received_marker {row paced answered next : conn.Conn B E} {seg : arrive.Seg}
    {r : OpenReads} {paws : Bool}
    (opening : row.incarnation.state = .SynReceived)
    (pace : conn.Conn.invalid_ack_paced iR iM eR eM row (r.pacedLength row.incarnation.state) = ok (paws, paced))
    (shape : answered = if paws then paced else ackOwed paced)
    (after : Unacceptable iR iM eR eM answered seg r.pawsHit paws next) :
    next.incarnation.wait_v6 = row.incarnation.wait_v6 := by
  rw [invalid_ack_paced_eq] at pace
  have same := (Library.ok_pair_inj pace).2
  have pacedFields : paced.incarnation.state = row.incarnation.state ∧
      paced.incarnation.wait_v6 = row.incarnation.wait_v6 := by
    have fields : (invalidAckPacedRow row (r.pacedLength row.incarnation.state)).2.incarnation.state = row.incarnation.state ∧
        (invalidAckPacedRow row (r.pacedLength row.incarnation.state)).2.incarnation.wait_v6 = row.incarnation.wait_v6 := by
      unfold invalidAckPacedRow
      split <;> (try split) <;> exact ⟨rfl, rfl⟩
    exact same ▸ fields
  have answeredFields : answered.incarnation.state = .SynReceived ∧
      answered.incarnation.wait_v6 = row.incarnation.wait_v6 := by
    rw [shape]
    split <;> exact ⟨pacedFields.1.trans opening, pacedFields.2⟩
  have renewed {mid out : conn.Conn B E} (state : mid.incarnation.state = .SynReceived)
      (run : arrive.Conn.time_wait_again iR iM eR eM mid seg.flags seg.seq seg.text = ok out) :
      out.incarnation.wait_v6 = mid.incarnation.wait_v6 := by
    cases (time_wait_again_effect iR iM eR eM mid seg.flags seg.seq seg.text out).mp run with
    | skip | not_at_next => rfl
    | restarted timeWait _ _ _ _ _ _ _ => cases state.symm.trans timeWait
  cases after with
  | paws => exact answeredFields.2
  | outside _ _ renew => exact (renewed answeredFields.1 renew).trans answeredFields.2
  | crossing _ _ cross renew =>
    obtain ⟨state, marker⟩ := crossing_arrived_marker cross
    have waited := renewed (state.trans answeredFields.1) renew
    exact waited.trans (marker.trans answeredFields.2)

/-- Open-row receive keeps a SYN-RECEIVED lookup unless the row returns to LISTEN or closes. -/
theorem arrive_open_general_with_syn_received_marker {row next : conn.Conn B E} {seg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {len : U8} {ce : Bool} {reply : arrive.Reply}
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes sack len ce = ok (reply, next))
    (opening : row.incarnation.state = .SynReceived) : next.incarnation.wait_v6 = row.incarnation.wait_v6 ∨
      next.incarnation.state = .Listen ∨ next.incarnation.state = .Closed := by
  cases (arrive_open_general_with_effect iR iM eR eM row seg bytes sack len ce reply next).mp run with
  | reset _ reset =>
    cases (arrive_reset_effect iR iM eR eM row seg.seq _).mp reset with
    | reset _ endRow => exact .inr (reset_ends_handshake endRow)
    | challenge_not_owed _ _ _ _ owe _ | challenge_owed _ _ _ _ owe _ =>
      have kept := (owe_challenge_ack_frame owe).2
      exact .inl kept
    | out_of_window => exact .inl rfl
  | passiveRetry _ retry => exact .inl (retry_passive_syn_frame retry).2
  | unacceptable _ _ _ pace shape after => exact .inl (rejected_syn_received_marker opening pace shape after)
  | syn _ _ _ _ syn =>
    have challenge {out : conn.Conn B E} (step : TcpLayerArriveOpenSyn.Challenge iR iM eR eM row seg out) :
        out.incarnation.wait_v6 = row.incarnation.wait_v6 := by
      cases step with
      | withheld owe _ | bare owe _ _ =>
        have kept := (owe_challenge_ack_frame owe).2
        exact kept
      | acked owe _ _ cross =>
        have owed := (owe_challenge_ack_frame owe).2
        have marked := (crossing_arrived_marker cross).2
        exact marked.trans owed
    cases (TcpLayerArriveOpenSyn.arrive_open_syn_effect iR iM eR eM row seg _).mp syn with
    | listen _ _ listen => exact .inr (.inl (TcpLayerArrive.passive_back_to_listen_state iR iM eR eM _ _ listen))
    | synRcvdChallenge _ _ step | openChallenge _ step => exact .inl (challenge step)
  | noAck => exact .inl rfl
  | beforeSynAck _ _ _ _ _ answer =>
    cases (ack_before_syn_ack_effect iR iM eR eM row _ _).mp answer <;> exact .inl rfl
  | stopped _ _ _ _ _ ack _ =>
    exact (syn_received_ack_marker ack opening).elim (fun closed => .inr (.inr closed)) (fun kept => .inl kept.1)
  | go _ _ _ _ _ ack tail =>
    have finished := go_tail_waiter tail
    rcases syn_received_ack_marker ack opening with closed | ⟨marker, active⟩
    · exact .inr (.inr (finished.closed closed))
    · by_cases closed : next.incarnation.state = .Closed
      · exact .inr (.inr closed)
      · exact .inl ((finished.active_waits (active rfl) closed).trans marker)

#print axioms arrive_open_general_with_syn_received_marker
#print axioms arrive_open_general_with_waiter

end TcpEffect
