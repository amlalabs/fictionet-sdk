import TcpLayer.Effect.Output.TickWaiter
import TcpLayer.Effect.User.SeatIss
import TcpLayer.Effect.User.AcceptSyn
import TcpLayer.Effect.User.StartSending
import TcpLayer.Effect.Arrive.Agree
import TcpLayer.Effect.Arrive.OfferSynWindow
import TcpLayer.Effect.Arrive.Reset
import TcpLayer.Effect.Tcp.Listen

/-! SYN processing and reset keep the resolution token on the same row
generation. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem seat_iss_waiter {row next : conn.Conn B E} {iss : U32}
    (run : user.Conn.seat_iss iR iM eR eM row iss = ok next) : waiter next = waiter row := by
  cases (seat_iss_effect iR iM eR eM row iss next).mp run <;> rfl

theorem start_sending_waiter {row next : conn.Conn B E}
    (run : user.Conn.start_sending iR iM eR eM row = ok next) : waiter next = waiter row := by
  match start_sending_to_run iR iM eR eM run with
  | .started (seatIss := seat) (settleIdle := settle) (startIdle := idle) (refreshColdMask := refresh) .. =>
    rw [start_idle_eq] at idle
    obtain rfl := Result.ok_injective idle
    rw [TcpLayerSettleIdle.settle_idle_eq] at settle
    obtain rfl := Result.ok_injective settle
    have kept := seat_iss_waiter seat
    exact (refresh_cold_mask_waiter refresh).trans kept

theorem agree_waiter {row next : conn.Conn B E} {mss : Option U16}
    {scaling : Option U8} {stamps : Option (U32 × U32)}
    {sack : fictionet_proto_tcp.segment.Permitted} {shift : U8}
    (run : arrive.Conn.agree iR iM eR eM row mss scaling stamps sack shift = ok next) :
    waiter next = waiter row := by
  match agree_to_run iR iM eR eM run with
  | .agreed (refresh_ok := refresh) .. =>
    have kept := refresh_cold_mask_waiter refresh
    exact kept

theorem offer_syn_window_waiter {row next : conn.Conn B E}
    (run : arrive.Conn.offer_syn_window iR iM eR eM row = ok next) : waiter next = waiter row := by
  cases (offer_syn_window_effect iR iM eR eM row next).mp run
  rfl

theorem accept_syn_with_mtu_waiter {row next : conn.Conn B E} {mss : Option U16}
    {scaling : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64} {mtu : U32}
    (run : user.Conn.accept_syn_with_mtu iR iM eR eM row mss scaling sack seg ends now mtu = ok next) :
    waiter next = waiter row := by
  match (accept_syn_with_mtu_effect iR iM eR eM row mss scaling sack seg ends now mtu next).mp run with
  | .accepted (startSending := start) (agree := agree) (refreshColdMask := refresh) (offerSynWindow := offer) .. =>
    have started := start_sending_waiter start
    have agreed := agree_waiter agree
    have refreshed := refresh_cold_mask_waiter refresh
    have offered := offer_syn_window_waiter offer
    exact offered.trans (refreshed.trans (agreed.trans started))

theorem reset_waiter {row next : conn.Conn B E}
    (run : arrive.Conn.reset iR iM eR eM row = ok next) : waiter next = waiter row := by
  cases (TcpLayerReset.reset_effect iR iM eR eM row next).mp run with
  | listen _ _ back refresh =>
    have old := passive_back_to_listen_waiter back
    exact (refresh_cold_mask_waiter refresh).trans old
  | close _ _ closed _ _ _ _ refresh =>
    have old := close_row_waiter closed
    exact (refresh_cold_mask_waiter refresh).trans old

theorem listen_with_mtu_waiter {row next : conn.Conn B E} {key : Array U8 32#usize} {mss : Option U16}
    {scaling : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64} {mtu : U32} {reply : arrive.Reply}
    (run : listen_with_mtu iR iM eR eM row key mss scaling sack seg ends now mtu = ok (reply, next)) :
    waiter next = waiter row := by
  rw [listen_with_mtu_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    rfl
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    rfl
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨accepted, accept, run⟩ := Library.bind_ok_inv run
    obtain ⟨stamped, timestamp, run⟩ := Library.bind_ok_inv run
    have acceptedWaiter := accept_syn_with_mtu_waiter accept
    have timestampWaiter : waiter {accepted with incarnation := stamped} = waiter accepted := by
      split at timestamp
      · obtain ⟨_, _, result⟩ := Library.bind_ok_inv timestamp
        obtain rfl := Library.ok_inj result
        rfl
      · obtain rfl := Library.ok_inj timestamp
        rfl
    have kept := timestampWaiter.trans acceptedWaiter
    split at run
    · obtain ⟨_, reset, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact (reset_waiter reset).trans kept
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact kept
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    rfl

#print axioms accept_syn_with_mtu_waiter
#print axioms listen_with_mtu_waiter

end TcpEffect
