import TcpLayer.Effect.Arrive.ArriveFin
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Effect.Arrive.NoteUrgent
import TcpLayer.Effect.Arrive.TakeText
import TcpLayer.Effect.Arrive.TimerStep
import TcpLayer.Effect.Arrive.WriteUncovered
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded

/-! # `TimerKept` through the receipt of text, urgent data and a FIN -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem arrive_fin_timer {row next : conn.Conn B E}
    (run : arrive.Conn.arrive_fin iR iM eR eM row = ok next) : TimerKept next row := by
  rw [arrive_fin_eq] at run
  split at run
  · obtain ⟨⟨state, again⟩, same, run⟩ := Library.bind_ok_inv run
    obtain rfl : row.incarnation.state = state := by
      cases old : row.incarnation.state <;> rw [old] at same <;> exact congrArg Prod.fst (Library.ok_inj same)
    cases again
    · obtain rfl := Library.ok_inj run
      timer_row
    · obtain ⟨_, enter, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      have kept := enter_time_wait_timer enter
      exact kept
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨refreshed, refresh, run⟩ := Library.bind_ok_inv run
    have kept := refresh_cold_mask_timer refresh
    refine .trans (next := refreshed) ?_ kept
    have open_ {before after : conn.State} (state : refreshed.state = before)
        (live : Live before := by exact ⟨nofun, nofun, nofun⟩) : Live after → Live refreshed.state := fun _ => state ▸ live
    cases state : refreshed.incarnation.state <;> rw [state] at run
    case SynReceived | Established =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · have armed := arm_idle_timer run
        exact .of_state (state := .CloseWait) (open_ state) armed
      · obtain rfl := Library.ok_inj run
        exact .of_state (state := .CloseWait) (open_ state) (by timer_row)
    case FinWait1 =>
      obtain ⟨⟨fin, acked⟩, same, run⟩ := Library.bind_ok_inv run
      obtain rfl : refreshed.incarnation.send.fin = fin := by
        cases old : refreshed.incarnation.send.fin <;> rw [old] at same <;> exact congrArg Prod.fst (Library.ok_inj same)
      cases acked
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run
        · have armed := arm_idle_timer run
          exact .of_state (state := .Closing) (open_ state) armed
        · obtain rfl := Library.ok_inj run
          exact .of_state (state := .Closing) (open_ state) (by timer_row)
      · have entered := enter_time_wait_timer (iR := iR) (iM := iM) (eR := eR) (eM := eM) run
        exact entered
    case FinWait2 =>
      have entered := enter_time_wait_timer (iR := iR) (iM := iM) (eR := eR) (eM := eM) run
      exact entered
    all_goals
      obtain rfl := Library.ok_inj run
      timer_row

private theorem write_uncovered_timer {row next : conn.Conn B E} {start : U64} {data : Slice U8}
    (run : arrive.Conn.write_uncovered iR iM eR eM row start data = ok next) : TimerKept next row := by
  cases (write_uncovered_effect iR iM eR eM row start data next).mp run <;> timer_row

private theorem record_sack_recent_timer {row next : conn.Conn B E} {start finish : U64}
    (run : arrive.Conn.record_sack_recent iR iM eR eM row start finish = ok next) : TimerKept next row := by
  rw [record_sack_recent_eq] at run
  obtain rfl := Library.ok_inj run
  rw [recordedSackRecent_frame]
  timer_row

private theorem hold_early_timer {row next : conn.Conn B E} {at_ count : Usize} {data : Slice U8} {pos : U64}
    (run : arrive.Conn.hold_early iR iM eR eM row at_ count data pos = ok next) : TimerKept next row := by
  match (hold_early_effect iR iM eR eM row at_ count data pos next).mp run with
  | .past .. | .firstUnplaced .. | .refused .. => timer_row
  | .first (record := record) (refresh := refresh) .. =>
    have kept := record_sack_recent_timer record
    exact (refresh_cold_mask_timer refresh).trans kept
  | .joinUnplaced (write := write) .. =>
    have kept := write_uncovered_timer write
    exact kept
  | .join (write := write) (record := record) (refresh := refresh) .. =>
    have written := write_uncovered_timer write
    have recorded := record_sack_recent_timer record
    exact (refresh_cold_mask_timer refresh).trans (recorded.trans written)

private theorem join_early_held_timer {row next : conn.Conn B E}
    (run : arrive.Conn.join_early_held iR iM eR eM row = ok next) : TimerKept next row := by
  have finish {pos : U64} {mid out : conn.Conn B E} (fin : JoinEarlyHeldFin iR iM eR eM pos mid out) :
      TimerKept out mid := by
    cases fin with
    | arrived _ _ take => exact arrive_fin_timer take
    | kept => timer_row
  cases (join_early_held_effect iR iM eR eM row next).mp run with
  | advanced _ _ _ _ refresh fin =>
    have kept := refresh_cold_mask_timer refresh
    exact (finish fin).trans kept
  | unchanged _ _ fin =>
    have kept := finish fin
    exact kept

private theorem take_text_timer {row next : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8} {position : U64}
    {whole : Bool} (run : arrive.Conn.take_text iR iM eR eM row seg bytes position = ok (whole, next)) :
    TimerKept next row := by
  cases (take_text_effect iR iM eR eM row seg bytes position whole next).mp run with
  | early _ held => exact hold_early_timer held
  | old => timer_row
  | @new _ _ _ _ _ received _ _ receive acked =>
    have reached : TimerKept received row := by
      cases receive with
      | plain => timer_row
      | around _ _ _ _ wrote _ _ joins =>
        have placed := write_uncovered_timer wrote
        split at joins
        · obtain rfl := Library.ok_inj joins
          exact placed
        · have joined := join_early_held_timer joins
          exact joined.trans placed
    rw [text_taken_eq] at acked
    obtain rfl := Library.ok_inj acked
    unfold textTaken
    dsimp only
    split
    · exact reached
    · split <;> exact reached

theorem arrive_text_timer {row next : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (run : arrive.Conn.arrive_text iR iM eR eM row seg bytes = ok next) : TimerKept next row := by
  cases (arrive_text_effect iR iM eR eM row seg bytes next).mp run with
  | @run _ _ _ _ row1 row2 row3 _ _ _ _ urgent text fin limit =>
    have first : TimerKept row1 row := by
      cases urgent with
      | kept => timer_row
      | noted _ _ _ note =>
        cases (note_urgent_effect iR iM eR eM row seg row.incarnation.recv.next row1).mp note with
        | _ => first | timer_row |
          (rename_i refresh
           have kept := refresh_cold_mask_timer refresh
           exact kept)
    have second : TimerKept row2 row1 := by
      cases text with
      | taken _ _ _ _ take => exact take_text_timer take
      | _ => timer_row
    have third : TimerKept row3 row2 := by
      cases fin with
      | arrived _ _ _ close => exact arrive_fin_timer close
      | held _ _ _ _ hold =>
        rcases TcpLayerTier1.hold_fin_cases iR iM eR eM _ _ _ hold with rfl | ⟨_, _, rfl, -⟩ | ⟨_, _, refresh, -⟩
        · timer_row
        · timer_row
        · have kept := refresh_cold_mask_timer refresh
          exact kept
      | _ => timer_row
    cases limit with
    | reset _ reset => exact (reset_timer reset).trans (third.trans (second.trans first))
    | below _ => exact third.trans (second.trans first)

end TcpEffect
