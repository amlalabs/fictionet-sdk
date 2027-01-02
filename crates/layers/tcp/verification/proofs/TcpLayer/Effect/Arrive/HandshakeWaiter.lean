import TcpLayer.Effect.Output.TickSynReceived
import TcpLayer.Effect.Ring.Reset
import TcpLayer.Effect.User.SeatIss
import TcpLayer.Effect.User.AcceptSyn
import TcpLayer.Effect.User.StartSending
import TcpLayer.Effect.Arrive.Agree
import TcpLayer.Effect.Arrive.OfferSynWindow
import TcpLayer.Effect.Arrive.Reset
import TcpLayer.Effect.Tcp.Listen

/-! SYN processing keeps the resolution token on the same row generation; a reset that closes
the row ends the wait. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem seat_iss_waiter {row next : conn.Conn B E} {iss : U32}
    (run : user.Conn.seat_iss iR iM eR eM row iss = ok next) (due : row.incarnation.isn = .Due)
    (opening : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived) : Keeps next row := by
  cases (seat_iss_effect iR iM eR eM row iss next).mp run <;>
    exact .of_opening rfl rfl rfl opening (dial := .of_due rfl rfl due)

theorem seat_iss_named {row next : conn.Conn B E} {iss : U32}
    (run : user.Conn.seat_iss iR iM eR eM row iss = ok next) : named next = named row := by
  cases (seat_iss_effect iR iM eR eM row iss next).mp run <;> rfl

theorem start_sending_named {row next : conn.Conn B E}
    (run : user.Conn.start_sending iR iM eR eM row = ok next) : named next = named row := by
  match start_sending_to_run iR iM eR eM run with
  | .started (seatIss := seat) (settleIdle := settle) (startIdle := idle) (refreshColdMask := refresh) .. =>
    rw [start_idle_eq] at idle
    obtain rfl := Result.ok_injective idle
    rw [TcpLayerSettleIdle.settle_idle_eq] at settle
    obtain rfl := Result.ok_injective settle
    have kept := seat_iss_named seat
    exact (refresh_cold_mask_named refresh).trans kept

/-- A connection that begins to send starts with the receive ring clear, its number is still to be chosen, and it sent
nothing yet. -/
theorem start_sending_fresh {row next : conn.Conn B E}
    (run : user.Conn.start_sending iR iM eR eM row = ok next) : next.recv_buffer.start = 0#usize ∧
      next.incarnation.opened = row.incarnation.opened ∧ next.incarnation.isn = .Due ∧
      next.incarnation.send.max = next.incarnation.send.iss := by
  match start_sending_to_run iR iM eR eM run with
  | .started (seatIss := seat) (clearRecv := clear) (settleIdle := settle) (startIdle := idle)
      (refreshColdMask := refresh) .. =>
    obtain ⟨_, -, rfl⟩ := ring_reset_run clear
    rw [start_idle_eq] at idle
    obtain rfl := Result.ok_injective idle
    rw [TcpLayerSettleIdle.settle_idle_eq] at settle
    obtain rfl := Result.ok_injective settle
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
    cases (seat_iss_effect ..).mp seat <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem agree_named {row next : conn.Conn B E} {mss : Option U16}
    {scaling : Option U8} {stamps : Option (U32 × U32)}
    {sack : fictionet_proto_tcp.segment.Permitted} {shift : U8}
    (run : arrive.Conn.agree iR iM eR eM row mss scaling stamps sack shift = ok next) :
    named next = named row := by
  match agree_to_run iR iM eR eM run with
  | .agreed (refresh_ok := refresh) .. =>
    have kept := refresh_cold_mask_named refresh
    exact kept

theorem agree_front {row next : conn.Conn B E} {mss : Option U16} {scaling : Option U8} {stamps : Option (U32 × U32)}
    {sack : fictionet_proto_tcp.segment.Permitted} {shift : U8}
    (run : arrive.Conn.agree iR iM eR eM row mss scaling stamps sack shift = ok next) :
    next.recv_buffer.start = row.recv_buffer.start ∧ numbering next = numbering row := by
  match agree_to_run iR iM eR eM run with
  | .agreed (refresh_ok := refresh) .. =>
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
    exact ⟨rfl, rfl⟩

theorem agree_waiter {row next : conn.Conn B E} {mss : Option U16}
    {scaling : Option U8} {stamps : Option (U32 × U32)}
    {sack : fictionet_proto_tcp.segment.Permitted} {shift : U8}
    (run : arrive.Conn.agree iR iM eR eM row mss scaling stamps sack shift = ok next)
    (opening : row.incarnation.state = .SynSent) : Keeps next row := by
  match agree_to_run iR iM eR eM run with
  | .agreed (refresh_ok := refresh) .. =>
    exact (refresh_cold_mask_waiter refresh).trans (Keeps.of_opening rfl rfl rfl (.inl opening))

theorem offer_syn_window_named {row next : conn.Conn B E}
    (run : arrive.Conn.offer_syn_window iR iM eR eM row = ok next) : named next = named row := by
  cases (offer_syn_window_effect iR iM eR eM row next).mp run
  rfl

/-- A SYN taken by any row leaves its generation, its token and the reset it owes, the row in SYN-RECEIVED between `ends`
and the receive ring clear, and the number is still to be chosen. -/
theorem accept_syn_with_mtu_named {row next : conn.Conn B E} {mss : Option U16}
    {scaling : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64} {mtu : U32}
    (run : user.Conn.accept_syn_with_mtu iR iM eR eM row mss scaling sack seg ends now mtu = ok next) :
    named next = (waiter row, ends, row.reset) ∧ next.incarnation.state = .SynReceived ∧ next.recv_buffer.start.val ≤ 0 ∧
      next.incarnation.opened = row.incarnation.opened ∧ next.incarnation.isn = .Due := by
  match (accept_syn_with_mtu_effect iR iM eR eM row mss scaling sack seg ends now mtu next).mp run with
  | .accepted (startSending := start) (agree := agree) (refreshColdMask := refresh) (offerSynWindow := offer) .. =>
    have started := start_sending_named start
    have agreed := agree_named agree
    have refreshed := refresh_cold_mask_named refresh
    have offered := offer_syn_window_named offer
    obtain ⟨begun, opened, due, -⟩ := start_sending_fresh start
    obtain ⟨front, same⟩ := agree_front agree
    cases (offer_syn_window_effect iR iM eR eM _ _).mp offer
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
    exact ⟨offered.trans (refreshed.trans (agreed.trans started)), rfl, (congrArg UScalar.val (front.trans begun)).le,
      (congrArg (·.1) same).trans opened, (congrArg (·.2.1) same).trans due⟩

theorem accept_syn_with_mtu_waiter {row next : conn.Conn B E} {mss : Option U16}
    {scaling : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64} {mtu : U32}
    (run : user.Conn.accept_syn_with_mtu iR iM eR eM row mss scaling sack seg ends now mtu = ok next)
    (listening : row.incarnation.state = .Listen) : Keeps next row (· = ends) := by
  obtain ⟨same, state, front, opened, -⟩ := accept_syn_with_mtu_named run
  simp only [named, Prod.mk.injEq] at same
  refine .of_unshut same.1 (fun over => ?_) (fun past => past.2.1 listening)
    (fun now => nomatch state.symm.trans now)
    ⟨fun _ => .inr same.2.1, fun _ owed => .inl ((congrArg resetEnds same.2.2).symm.trans owed)⟩ (front.trans (Nat.zero_le _))
    (.of_listen opened listening)
  rcases over with closed | past
  · rw [listening] at closed; cases closed
  · exact past.1 listening

theorem reset_waiter {row next : conn.Conn B E}
    (run : arrive.Conn.reset iR iM eR eM row = ok next) : Keeps next row := by
  cases (TcpLayerReset.reset_effect iR iM eR eM row next).mp run with
  | listen state returns back refresh =>
    have old := passive_back_to_listen_waiter back returns (.inr state)
    exact (refresh_cold_mask_waiter refresh).trans old
  | close _ _ closed _ _ _ refresh =>
    rw [close_row_eq] at closed
    obtain rfl := Library.ok_inj closed
    exact (refresh_cold_mask_waiter refresh).trans (Keeps.of_closed rfl rfl rfl rfl id)

/-- After a reset the row has no connection, and owes the reset that it owed. -/
theorem reset_ended {row next : conn.Conn B E} (run : arrive.Conn.reset iR iM eR eM row = ok next) :
    (next.incarnation.state = .Listen ∨ next.incarnation.state = .Closed) ∧ next.reset = row.reset := by
  cases (TcpLayerReset.reset_effect iR iM eR eM row next).mp run with
  | listen _ _ back refresh =>
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
    have listens := state_of_back_to_listen back
    refine ⟨.inl listens, ?_⟩
    cases (TcpLayerPassiveBackToListen.passive_back_to_listen_effect iR iM eR eM _ _).mp back with
    | mk listen =>
      rw [listen_again_eq] at listen
      obtain rfl := Library.ok_inj listen
      unfold TcpLayerPassiveBackToListen.abandon
      split <;> rfl
  | close _ _ close _ _ _ refresh =>
    rw [close_row_eq] at close
    obtain rfl := Library.ok_inj close
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
    exact ⟨.inr rfl, rfl⟩

/-- A step that leaves the row without a connection opened none. -/
theorem Keeps.unopened {row next : conn.Conn B E} {opens : conn.Ends → Prop} (kept : Keeps next row opens)
    (ended : next.incarnation.state = .Listen ∨ next.incarnation.state = .Closed) (same : next.reset = row.reset) : Keeps
        next row :=
  { kept with pair := ⟨fun live => (ended.elim live.2 live.1).elim, fun _ owed => .inl
      ((congrArg resetEnds same).symm.trans owed)⟩ }

/-- The flags of a segment that asks a listener for a connection: SYN, without RST and without ACK. -/
def AsksToOpen (flags : U8) : Prop :=
  arrive.has flags arrive.SYN = ok true ∧ arrive.has flags arrive.RST = ok false ∧ arrive.has flags arrive.ACK = ok false

/-- A listener opens the pair of a segment that asks for a connection, and gives that segment no reply. -/
theorem listen_with_mtu_waiter {row next : conn.Conn B E} {key : Array U8 32#usize} {mss : Option U16}
    {scaling : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64} {mtu : U32} {reply : arrive.Reply}
    (run : listen_with_mtu iR iM eR eM row key mss scaling sack seg ends now mtu = ok (reply, next))
    (listening : row.incarnation.state = .Listen) :
    Keeps next row (fun at_ => at_ = ends ∧ AsksToOpen seg.flags ∧ reply = .None) := by
  rw [listen_with_mtu_eq] at run
  obtain ⟨rst, noRst, run⟩ := Library.bind_ok_inv run
  cases rst with
  | true =>
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    keeps_row
  | false =>
  obtain ⟨ack, noAck, run⟩ := Library.bind_ok_inv run
  cases ack with
  | true =>
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    keeps_row
  | false =>
  obtain ⟨syn, hasSyn, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases syn with
  | false =>
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    keeps_row
  | true =>
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      keeps_row
    obtain ⟨accepted, accept, run⟩ := Library.bind_ok_inv run
    obtain ⟨stamped, timestamp, run⟩ := Library.bind_ok_inv run
    have acceptedWaiter := accept_syn_with_mtu_waiter accept listening
    have timestampWaiter : Keeps {accepted with incarnation := stamped} accepted
        (fun at_ => at_ = ends) := by
      split at timestamp
      · obtain ⟨_, _, result⟩ := Library.bind_ok_inv timestamp
        obtain rfl := Library.ok_inj result
        keeps_row
      · obtain rfl := Library.ok_inj timestamp
        keeps_row
    have kept := timestampWaiter.trans acceptedWaiter
    split at run
    · obtain ⟨_, reset, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      obtain ⟨ended, same⟩ := reset_ended reset
      have clean := same.trans (congrArg (·.2.2) (accept_syn_with_mtu_named accept).1)
      exact (Keeps.unopened (((reset_waiter reset).mono fun _ => False.elim).trans kept) ended clean).mono fun _ => False.elim
    · obtain ⟨noReply, rfl⟩ := Library.ok_pair_inj run
      exact kept.mono fun _ is => ⟨is, ⟨hasSyn, noRst, noAck⟩, noReply.symm⟩
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    keeps_row

#print axioms accept_syn_with_mtu_waiter
#print axioms listen_with_mtu_waiter

end TcpEffect
