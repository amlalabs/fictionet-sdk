import TcpLayer.Effect.Arrive.ArriveOpen
import TcpLayer.Effect.Arrive.ArriveOpenGeneral
import TcpLayer.Effect.Arrive.ArriveOpenWith
import TcpLayer.Effect.Arrive.OpenTimerStep
import TcpLayer.Effect.Tcp.ArriveRowWithMtu
import TcpLayer.Lemmas.Late.Rest.Arrive
import TcpLayer.Lemmas.WalkStep

/-! # A segment for a row keeps the time of text that rests

`arrive_open` answers an expected segment by itself: new text (`Received.of_text`), or an acknowledgment of something in flight
(`Received.of_ack`). Every other segment goes the general way (`Received.of_general`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpEffect

set_option autoImplicit false

namespace TcpLayerLate

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row next : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8} {reply : arrive.Reply}

private theorem Received.of_general {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8} {ce : Bool}
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes sack len ce = ok (reply, next)) :
    Received row next :=
  .of_timer fun stands => arrive_open_general_with_timer run fun syn => (stands.not_opening.2.2.2 syn).elim

/-- `reset` leaves no open row. -/
private theorem Received.of_reset {old : conn.Conn B E} (run : arrive.Conn.reset iR iM eR eM row = ok next) :
    Received old next := fun _ rests => by
  have opened := rests.opened
  have masked {shown out : conn.Conn B E} (refresh : conn.Conn.refresh_cold_mask iR iM eR eM shown = ok out) :
      out.incarnation.state = shown.incarnation.state := by
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM shown
    exact congrArg (·.incarnation.state) (Library.ok_inj (refresh.symm.trans shaped))
  cases (TcpLayerReset.reset_effect iR iM eR eM row next).mp run with
  | listen _ _ back refresh =>
    cases (TcpLayerPassiveBackToListen.passive_back_to_listen_effect iR iM eR eM row _).mp back with
    | mk listen =>
      rw [listen_again_eq] at listen
      obtain rfl := Library.ok_inj listen
      have state := masked refresh
      unfold TcpLayerPassiveBackToListen.abandon at state
      split at state <;> simp [Opened, state] at opened
  | close _ _ closed _ _ _ refresh =>
    have state := masked refresh
    have shut := closed_row closed
    simp [Opened, state, shut] at opened

theorem Received.of_open (run : arrive.Conn.arrive_open iR iM eR eM row seg bytes = ok (reply, next)) :
    Received row next := by
  rw [arrive_open_eq] at run
  obtain ⟨⟨state, _⟩, chosen, run⟩ := Library.bind_ok_inv run
  obtain rfl : row.incarnation.state = state := by
    cases found : row.incarnation.state <;> rw [found] at chosen <;> exact (Library.ok_pair_inj chosen).1
  simp only [uncurry_apply_pair] at run
  iterate 8 (obtain ⟨_, _, run⟩ := Library.bind_ok_inv run)
  obtain ⟨⟨fin, _⟩, finChosen, run⟩ := Library.bind_ok_inv run
  obtain rfl : row.incarnation.send.fin = fin := by
    cases found : row.incarnation.send.fin <;> simp only [found] at finChosen <;> exact (Library.ok_pair_inj finChosen).1
  simp only [uncurry_apply_pair] at run
  repeat' first
    -- A new acknowledgment.
    | exact .of_ack (by simpa using ‹(decide (_ < _) && decide (_ ≤ _)) = true›)
    | (rw [arrive_open_general_eq] at run
       have received := Received.of_general run
       refine SameSend.received { kept := ?_ } received
       exact fun _ from_ => from_.of_frame id)
    | (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
       first
       | exact .of_reset ‹arrive.Conn.reset _ _ _ _ _ = ok _›
       | (obtain ⟨_, update⟩ := (update_window_effect ..).mp ‹arrive.Conn.update_window _ _ _ _ _ _ _ _ = ok _›
          have take := ‹arrive.Conn.text_taken _ _ _ _ _ = ok _›
          refine .of_text update take ⟨rfl, ?_⟩ ⟨rfl, ?_⟩ ⟨rfl, ?_⟩ <;>
            exact fun _ from_ => from_.of_frame fun ready => by first | exact ready | exact .inl rfl))
    | walk_step run

theorem Received.of_open_with {decoded : fictionet_proto_tcp.segment.Decoded} {ce twOffers : Bool}
    (run : arrive.Conn.arrive_open_with iR iM eR eM row decoded seg bytes ce twOffers = ok (reply, next)) :
    Received row next := by
  have path {mid : conn.Conn B E} (path : ArriveOpenWithPath iR iM eR eM row decoded seg bytes ce reply mid) :
      Received row mid := by
    cases path with
    | options _ general => exact .of_general general
    | plain _ arrive => exact .of_open arrive
  cases (arrive_open_with_effect iR iM eR eM row decoded seg bytes ce twOffers reply next).mp run with
  | discarded => exact .of_held ⟨rfl, .refl row⟩
  | opened _ _ _ taken => exact path taken
  | crossed _ _ awaited =>
    -- Only a row in SYN-RECEIVED awaits a crossing SYN,ACK.
    refine .of_not fun stands => ?_
    have opening := stands.not_opening.2.2.2
    rw [crossing_awaited_read] at awaited
    have awaited := Library.ok_inj awaited
    split at awaited
    · exact opening ‹_›
    · cases awaited

/-- **A segment for a row**: the clock and the timers first, then the segment, then the row starts to wait. -/
theorem Received.of_row {key decoded network src dst ce tw} {now : U64} {mtu}
    (run : arrive_row_with_mtu iR iM eR eM row key decoded seg bytes network src dst ce tw now mtu = ok (reply, next)) :
    Received row next := by
  rw [arrive_row_with_mtu_eq] at run
  obtain ⟨handled, run, waits⟩ := thenWaits_inv run
  rw [waits]
  refine .waited ?_
  obtain ⟨clock, stepped, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨ticked, tick, run⟩ := Library.bind_ok_inv run
  have clocked : Readied row { row with now := clock } := .of_same rfl rfl rfl fun _ => .of_clock (clock_later stepped)
  have ready : Readied row ticked := by
    split at tick
    · have ticks := Readied.of_tick tick
      exact clocked.trans ticks
    · obtain rfl := Library.ok_inj tick
      exact clocked
  cases state : ticked.incarnation.state with
  | Closed =>
    simp only [state] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact ready.toReceived
  | Listen | SynSent | SynReceived =>
    exact ready.received (fun closed => nomatch state.symm.trans closed)
      (.of_not fun stands => by simpa [state] using stands.not_opening)
  | TimeWait =>
    simp only [state] at run
    rcases TcpLayerWalk.ite_cases run with ⟨_, run⟩ | ⟨_, run⟩
    · obtain ⟨_, tick, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact (ready.trans (.of_tick tick)).toReceived
    · exact ready.received (fun closed => nomatch state.symm.trans closed) (.of_open_with run)
  | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    simp only [state] at run
    exact ready.received (fun closed => nomatch state.symm.trans closed) (.of_open_with run)

end TcpLayerLate
