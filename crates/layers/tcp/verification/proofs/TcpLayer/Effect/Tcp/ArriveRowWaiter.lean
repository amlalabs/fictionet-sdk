import TcpLayer.Effect.Tcp.ArriveRowWithMtu
import TcpLayer.Effect.Tcp.PlanRowWaiter
import TcpLayer.Effect.Arrive.HandshakeWaiter
import TcpLayer.Effect.Arrive.SynSentWaiter
import TcpLayer.Effect.Arrive.AckWaiter
import TcpLayer.Effect.Tcp.TickRowForTake

/-! Timer entry and dispatch of a received segment to the row's TCP state. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The row opens a connection only if it listens once its timers ran, and then it gives no reply. -/
theorem arrive_row_with_mtu_waiter_of_states
    (synSent : ∀ {before after : conn.Conn B E} {mss scaling sack seg bytes shift reply},
      arrive.Conn.arrive_syn_sent iR iM eR eM before mss scaling sack seg bytes shift = ok (reply, after) →
      before.incarnation.state = .SynSent → Keeps after before)
    (opened : ∀ {before after : conn.Conn B E} {decoded seg bytes ce tw reply},
      arrive.Conn.arrive_open_with iR iM eR eM before decoded seg bytes ce tw = ok (reply, after) →
      Keeps after before)
    {row next : conn.Conn B E} {key micros decoded seg bytes network src dst ce tw now mtu reply}
    {opens : conn.Ends → Prop} (listens : ∀ {ticked ends},
        (now ≠ seq.FAR → TcpLayerTickRowForTake.TickRun iR iM eR eM row now ticked) →
      ticked.incarnation.state = .Listen → ends_of network src dst = ok ends → AsksToOpen seg.flags → reply = .None → opens ends)
    (run : arrive_row_with_mtu iR iM eR eM row key micros decoded seg bytes network src dst ce tw now mtu =
      ok (reply, next)) : Keeps next row opens := by
  rw [arrive_row_with_mtu_eq] at run
  obtain ⟨handled, run, wait⟩ := thenWaits_inv run
  have widen {after before : conn.Conn B E} (kept : Keeps after before) : Keeps after before opens :=
    kept.mono fun _ => False.elim
  refine (widen (start_wait_waiter wait)).trans ?_
  obtain ⟨_, clock, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, due, run⟩ := Library.bind_ok_inv run
  obtain ⟨ticked, tick, run⟩ := Library.bind_ok_inv run
  have ran (below : now ≠ seq.FAR) : TcpLayerTickRowForTake.TickRun iR iM eR eM row now ticked := by
    rw [← apply_ite ok] at clock
    cases Library.ok_inj clock
    rw [TcpLayerTier1.seq_reached_eq] at due
    cases Library.ok_inj due
    simp only [TcpLayerTickRowForTake.TickRun, below, false_and, or_false]
    split at tick
    · rw [ite_eq_left (of_decide_eq_true ‹_›)]; exact tick
    · rw [ite_eq_right (of_decide_eq_false (Bool.eq_false_iff.mpr ‹_›))]; exact (Library.ok_inj tick).symm
  have tickedWaiter : Keeps ticked row opens := widen <| by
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
    obtain ⟨ends, route, run⟩ := Library.bind_ok_inv run
    have routed : ∀ at_, at_ = ends ∧ AsksToOpen seg.flags ∧ reply = .None → opens at_ :=
      fun _ is => is.1 ▸ listens ran state route is.2.1 is.2.2
    split at run
    · have keep := listen_with_mtu_waiter (mtu := 0#u32) (row := ticked)
        (iR := iR) (iM := iM) (eR := eR) (eM := eM)
        (seg := seg) (ends := ends) (now := now) (next := handled) (reply := reply)
        (key := key) (mss := decoded.options.mss) (scaling := decoded.options.window_scale)
        (sack := decoded.options.sack_permitted) (by exact run)
      exact ((keep state).mono routed).trans tickedWaiter
    · exact ((listen_with_mtu_waiter run state).mono routed).trans tickedWaiter
  | SynSent =>
    simp only [state, syn_unsent_eq, bind_ok] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨seated, seat, run⟩ := Library.bind_ok_inv run
    have seatedWaiter : Keeps seated ticked ∧ seated.incarnation.state = ticked.incarnation.state := by
      split at seat
      · rename_i asked
        simp only [Bool.and_eq_true] at asked
        obtain ⟨due, opening, -⟩ := (synUnsent_true _).mp asked.1.1.1
        exact ⟨seat_syn_iss_waiter seat due opening, seat_syn_iss_state seat⟩
      · obtain rfl := Library.ok_inj seat
        exact ⟨.refl _, rfl⟩
    exact (widen ((synSent run (seatedWaiter.2.trans state)).trans seatedWaiter.1)).trans tickedWaiter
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
      exact (widen (tick_waiter step)).trans tickedWaiter
    · exact (widen (opened run)).trans tickedWaiter
  | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    simp only [state] at run
    exact (widen (opened run)).trans tickedWaiter

/-- An ingress on a SYN-SENT row retains its address lookup while the row is live. -/
theorem arrive_row_with_mtu_syn_sent_marker
    (textKeeps : ∀ {row next : conn.Conn B E} {seg bytes},
      arrive.Conn.arrive_text iR iM eR eM row seg bytes = ok next → Keeps next row)
    {row next : conn.Conn B E} {key micros decoded seg bytes network src dst ce tw now mtu reply}
    (run : arrive_row_with_mtu iR iM eR eM row key micros decoded seg bytes network src dst ce tw now mtu =
      ok (reply, next)) (opening : row.incarnation.state = .SynSent)
    (live : next.incarnation.state ≠ .Closed) : next.incarnation.wait_v6 = row.incarnation.wait_v6 := by
  rw [arrive_row_with_mtu_eq] at run
  obtain ⟨handled, run, wait⟩ := thenWaits_inv run
  have alive : handled.incarnation.state ≠ .Closed := by simpa only [wait] using live
  rw [wait]
  change handled.incarnation.wait_v6 = row.incarnation.wait_v6
  obtain ⟨clock, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨ticked, tick, run⟩ := Library.bind_ok_inv run
  have tickedMarker : ticked.incarnation.state = .Closed ∨
      (ticked.incarnation.state = .SynSent ∧ ticked.incarnation.wait_v6 = row.incarnation.wait_v6) := by
    split at tick
    · exact tick_syn_sent_marker (row := { row with now := clock }) tick opening
    · obtain rfl := Library.ok_inj tick
      exact .inr ⟨opening, rfl⟩
  rcases tickedMarker with closed | ⟨state, mark⟩
  · simp only [closed] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact (alive closed).elim
  · simp only [state] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨seated, seat, run⟩ := Library.bind_ok_inv run
    have seatedMarker : seated.incarnation.state = .SynSent ∧
        seated.incarnation.wait_v6 = ticked.incarnation.wait_v6 := by
      split at seat
      · exact ⟨(seat_syn_iss_state seat).trans state, seat_syn_iss_marker seat⟩
      · obtain rfl := Library.ok_inj seat
        exact ⟨state, rfl⟩
    have kept := (arrive_syn_sent_keeps_marker textKeeps run seatedMarker.1).2 alive
    exact kept.trans (seatedMarker.2.trans mark)

#print axioms arrive_row_with_mtu_waiter_of_states

end TcpEffect
