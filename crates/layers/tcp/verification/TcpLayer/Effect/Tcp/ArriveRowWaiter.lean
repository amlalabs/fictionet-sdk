import TcpLayer.Effect.Tcp.ArriveRowWithMtu
import TcpLayer.Effect.Tcp.PlanRowWaiter
import TcpLayer.Effect.Arrive.HandshakeWaiter
import TcpLayer.Effect.Arrive.AckWaiter

/-! Timer entry and dispatch of a received segment to the row's TCP state. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem arrive_row_with_mtu_waiter_of_states
    (synSent : ∀ {before after : conn.Conn B E} {mss scaling sack seg bytes shift reply},
      arrive.Conn.arrive_syn_sent iR iM eR eM before mss scaling sack seg bytes shift = ok (reply, after) →
      before.incarnation.state = .SynSent → Keeps after before)
    (opened : ∀ {before after : conn.Conn B E} {decoded seg bytes ce tw reply},
      arrive.Conn.arrive_open_with iR iM eR eM before decoded seg bytes ce tw = ok (reply, after) →
      Keeps after before)
    {row next : conn.Conn B E} {key micros decoded seg bytes network src dst ce tw now mtu reply}
    (run : arrive_row_with_mtu iR iM eR eM row key micros decoded seg bytes network src dst ce tw now mtu =
      ok (reply, next)) : Keeps next row := by
  rw [arrive_row_with_mtu_eq] at run
  obtain ⟨handled, run, wait⟩ := thenWaits_inv run
  refine (start_wait_waiter wait).trans ?_
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨ticked, tick, run⟩ := Library.bind_ok_inv run
  have tickedWaiter : Keeps ticked row := by
    split at tick
    · have kept := tick_waiter tick
      exact kept
    · obtain rfl := Library.ok_inj tick
      keeps_row
  cases state : ticked.incarnation.state with
  | Closed =>
    simp only [state] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact tickedWaiter
  | Listen =>
    simp only [state] at run
    obtain ⟨ends, _, run⟩ := Library.bind_ok_inv run
    split at run
    · have keep := listen_with_mtu_waiter (mtu := 0#u32) (row := ticked)
        (iR := iR) (iM := iM) (eR := eR) (eM := eM)
        (seg := seg) (ends := ends) (now := now) (next := handled) (reply := reply)
        (key := key) (mss := decoded.options.mss) (scaling := decoded.options.window_scale)
        (sack := decoded.options.sack_permitted) (by exact run)
      exact (keep state).trans tickedWaiter
    · exact (listen_with_mtu_waiter run state).trans tickedWaiter
  | SynSent =>
    simp only [state] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨seated, seat, run⟩ := Library.bind_ok_inv run
    have seatedWaiter : Keeps seated ticked ∧ seated.incarnation.state = ticked.incarnation.state := by
      split at seat
      · exact ⟨seat_syn_iss_waiter seat, seat_syn_iss_state seat⟩
      · obtain rfl := Library.ok_inj seat
        exact ⟨.refl _, rfl⟩
    exact (synSent run (seatedWaiter.2.trans state)).trans (seatedWaiter.1.trans tickedWaiter)
  | TimeWait =>
    simp only [state] at run
    change (if (now = seq.FAR) && ticked.incarnation.tw_at_far then
        (do let row ← output.Conn.tick iR iM eR eM ticked now
            let answer ← arrive.reset_for seg
            ok (answer, row))
      else arrive.Conn.arrive_open_with iR iM eR eM ticked decoded seg bytes ce tw) =
        ok (reply, handled) at run
    split at run
    · obtain ⟨_, step, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact (tick_waiter step).trans tickedWaiter
    · exact (opened run).trans tickedWaiter
  | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    simp only [state] at run
    exact (opened run).trans tickedWaiter

#print axioms arrive_row_with_mtu_waiter_of_states

end TcpEffect
