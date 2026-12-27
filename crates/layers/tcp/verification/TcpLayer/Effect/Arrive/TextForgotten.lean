import TcpLayer.Effect.Arrive.TextWaiter

/-! Receiving text, urgent data and FIN leaves a forgotten keep-alive forgotten
(`last_keep_alive`, `FAR` with none outstanding). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- No keep-alive is outstanding on `next` when none was on `row`. -/
def StaysForgotten (row next : conn.Conn B E) : Prop :=
  row.incarnation.last_keep_alive = seq.FAR → next.incarnation.last_keep_alive = seq.FAR

theorem StaysForgotten.of_eq {row next : conn.Conn B E}
    (same : next.incarnation.last_keep_alive = row.incarnation.last_keep_alive) :
    StaysForgotten row next := same.trans

theorem StaysForgotten.trans {row mid next : conn.Conn B E} (first : StaysForgotten row mid)
    (second : StaysForgotten mid next) : StaysForgotten row next := second ∘ first

theorem refresh_cold_mask_forgotten {row next : conn.Conn B E}
    (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok next) : StaysForgotten row next := by
  obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  obtain rfl := Library.ok_inj (run.symm.trans shaped)
  exact id

private theorem arm_idle_forgotten {row next : conn.Conn B E}
    (run : alive.Conn.arm_idle iR iM eR eM row = ok next) : StaysForgotten row next := by
  rw [arm_idle_eq] at run
  obtain rfl := Library.ok_inj run
  exact id

private theorem enter_time_wait_forgotten {row next : conn.Conn B E} {now : U64}
    (run : conn.Conn.enter_time_wait iR iM eR eM row now = ok next) : StaysForgotten row next := by
  rw [conn.Conn.enter_time_wait_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  exact id

private theorem arrive_fin_forgotten {row next : conn.Conn B E}
    (run : arrive.Conn.arrive_fin iR iM eR eM row = ok next) : StaysForgotten row next := by
  rw [arrive_fin_eq] at run
  split at run
  · obtain ⟨⟨_, again⟩, _, run⟩ := Library.bind_ok_inv run
    cases again
    · obtain rfl := Library.ok_inj run
      exact id
    · obtain ⟨_, enter, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      have kept := enter_time_wait_forgotten enter
      exact kept
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨refreshed, refresh, run⟩ := Library.bind_ok_inv run
    have forgot := refresh_cold_mask_forgotten refresh
    suffices rest : StaysForgotten refreshed next from fun far => rest (forgot far)
    cases state : refreshed.incarnation.state <;> rw [state] at run
    case SynReceived | Established =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · have kept := arm_idle_forgotten run
        exact kept
      · obtain rfl := Library.ok_inj run
        exact id
    case FinWait1 =>
      obtain ⟨⟨_, acked⟩, _, run⟩ := Library.bind_ok_inv run
      cases acked
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run
        · have kept := arm_idle_forgotten run
          exact kept
        · obtain rfl := Library.ok_inj run
          exact id
      · have kept := enter_time_wait_forgotten (iR := iR) (iM := iM) (eR := eR) (eM := eM) run
        exact kept
    case FinWait2 =>
      have kept := enter_time_wait_forgotten (iR := iR) (iM := iM) (eR := eR) (eM := eM) run
      exact kept
    all_goals
      obtain rfl := Library.ok_inj run
      exact id

private theorem write_uncovered_forgotten {row next : conn.Conn B E} {start : U64} {data : Slice U8}
    (run : arrive.Conn.write_uncovered iR iM eR eM row start data = ok next) :
    StaysForgotten row next := by
  cases (write_uncovered_effect iR iM eR eM row start data next).mp run <;> exact id

private theorem record_sack_recent_forgotten {row next : conn.Conn B E} {start finish : U64}
    (run : arrive.Conn.record_sack_recent iR iM eR eM row start finish = ok next) :
    StaysForgotten row next := by
  rw [record_sack_recent_eq] at run
  obtain rfl := Library.ok_inj run
  rw [recordedSackRecent_frame]
  exact id

private theorem hold_early_forgotten {row next : conn.Conn B E} {at_ count : Usize}
    {data : Slice U8} {pos : U64}
    (run : arrive.Conn.hold_early iR iM eR eM row at_ count data pos = ok next) :
    StaysForgotten row next := by
  match (hold_early_effect iR iM eR eM row at_ count data pos next).mp run with
  | .past .. | .firstUnplaced .. | .refused .. => exact id
  | .first (record := record) (refresh := refresh) .. =>
    have recorded := record_sack_recent_forgotten record
    have kept := refresh_cold_mask_forgotten refresh
    exact fun far => kept (recorded far)
  | .joinUnplaced (write := write) .. =>
    have written := write_uncovered_forgotten write
    exact written
  | .join (write := write) (record := record) (refresh := refresh) .. =>
    have written := write_uncovered_forgotten write
    have recorded := record_sack_recent_forgotten record
    have kept := refresh_cold_mask_forgotten refresh
    exact fun far => kept (recorded (written far))

private theorem join_early_held_forgotten {row next : conn.Conn B E}
    (run : arrive.Conn.join_early_held iR iM eR eM row = ok next) : StaysForgotten row next := by
  have finish {pos : U64} {mid out : conn.Conn B E} (fin : JoinEarlyHeldFin iR iM eR eM pos mid out) :
      StaysForgotten mid out := by
    cases fin with
    | arrived _ _ take => exact arrive_fin_forgotten take
    | kept => exact id
  cases (join_early_held_effect iR iM eR eM row next).mp run with
  | advanced _ _ _ _ refresh fin =>
    have kept := refresh_cold_mask_forgotten refresh
    have closed := finish fin
    exact fun far => closed (kept far)
  | unchanged _ _ fin =>
    have kept := finish fin
    exact kept

private theorem text_taken_forgotten {row next : conn.Conn B E}
    (run : arrive.Conn.text_taken iR iM eR eM row = ok next) : StaysForgotten row next := by
  rw [text_taken_eq] at run
  obtain rfl := Library.ok_inj run
  rw [textTaken_frame]
  exact id

private theorem reset_forgotten {row next : conn.Conn B E}
    (run : arrive.Conn.reset iR iM eR eM row = ok next) : StaysForgotten row next := by
  cases (TcpLayerReset.reset_effect iR iM eR eM row next).mp run with
  | listen _ _ back refresh =>
    have kept := refresh_cold_mask_forgotten refresh
    suffices empty : StaysForgotten row _ from fun far => kept (empty far)
    cases (TcpLayerPassiveBackToListen.passive_back_to_listen_effect iR iM eR eM row _).mp back with
    | mk listen =>
      rw [listen_again_eq] at listen
      obtain rfl := Library.ok_inj listen
      unfold TcpLayerPassiveBackToListen.abandon
      split <;> exact id
  | close _ _ closeRow _ _ _ refresh =>
    rw [close_row_eq] at closeRow
    obtain rfl := Library.ok_inj closeRow
    have kept := refresh_cold_mask_forgotten refresh
    exact kept

/-- `arrive.Conn.arrive_text` leaves a forgotten keep-alive forgotten. -/
theorem arrive_text_forgotten {row next : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (run : arrive.Conn.arrive_text iR iM eR eM row seg bytes = ok next) :
    StaysForgotten row next := by
  cases (arrive_text_effect iR iM eR eM row seg bytes next).mp run with
  | @run _ _ _ _ row1 row2 row3 _ _ _ _ urgent text fin limit =>
    have first : StaysForgotten row row1 := by
      cases urgent with
      | kept => exact id
      | noted _ _ _ note =>
        obtain ⟨_, _, _, _, _, _, _, rfl⟩ := note_urgent_writes _ _ _ _ note
        exact id
    have second : StaysForgotten row1 row2 := by
      cases text with
      | taken _ _ _ _ take =>
        exact take_text_keeps (K := StaysForgotten) (fun first second => first.trans second)
          (fun _ _ _ _ _ => id) hold_early_forgotten write_uncovered_forgotten
          join_early_held_forgotten text_taken_forgotten take
      | _ => exact id
    have third : StaysForgotten row2 row3 := by
      cases fin with
      | arrived _ _ _ close => exact arrive_fin_forgotten close
      | held _ _ _ _ hold =>
        obtain ⟨_, _, _, _, rfl⟩ := TcpLayerTier1.hold_fin_frame iR iM eR eM _ _ _ hold
        exact id
      | _ => exact id
    cases limit with
    | reset _ reset => exact ((first.trans second).trans third).trans (reset_forgotten reset)
    | below _ => exact (first.trans second).trans third

#print axioms arrive_text_forgotten

end TcpEffect
