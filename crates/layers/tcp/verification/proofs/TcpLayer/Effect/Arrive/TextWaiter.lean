import TcpLayer.Effect.Arrive.AckWaiter
import TcpLayer.Effect.Arrive.HandshakeWaiter
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Effect.Arrive.ArriveFin
import TcpLayer.Effect.Arrive.TakeText
import TcpLayer.Effect.Arrive.NoteUrgent
import TcpLayer.Effect.Arrive.WriteUncovered
import TcpLayer.Effect.Ring.StartKept
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded

/-! Receiving text, urgent data and FIN preserves the row's resolution waiter. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem arrive_fin_waiter {row next : conn.Conn B E}
    (run : arrive.Conn.arrive_fin iR iM eR eM row = ok next) : Keeps next row := by
  rw [arrive_fin_eq] at run
  split at run
  · obtain ⟨⟨next, again⟩, chosen, run⟩ := Library.bind_ok_inv run
    have same : row.incarnation.state = next := by
      cases state : row.incarnation.state <;> rw [state] at chosen <;>
        exact (Library.ok_pair_inj chosen).1
    have live (entered : again = true) : Paired row.incarnation.state := by
      constructor <;>
        (intro early
         rw [early, entered] at chosen
         cases (Library.ok_pair_inj chosen).2)
    subst next
    cases again
    · obtain rfl := Library.ok_inj run
      keeps_row
    · obtain ⟨_, enter, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      have kept := enter_time_wait_waiter enter (live rfl)
      exact kept
  · obtain ⟨_, after, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨refreshed, refresh, run⟩ := Library.bind_ok_inv run
    have kept : Keeps refreshed row := (refresh_cold_mask_waiter refresh).trans
      (Keeps.of_same rfl rfl rfl id (fun _ => id) ⟨rfl, le_of_add after, le_refl _, id⟩)
    have moved (live : Paired refreshed.incarnation.state) {next : conn.Conn B E}
        (waiter : waiter next = waiter refreshed) (past : Synchronized next.incarnation.state)
        (fin : next.incarnation.send.fin = refreshed.incarnation.send.fin)
        (forward : received refreshed ≤ received next)
        (front : next.recv_buffer.start = refreshed.recv_buffer.start)
        (numbered : numbering next = numbering refreshed := by rfl)
        (reset : next.reset = refreshed.reset := by rfl) : Keeps next row :=
      (Keeps.of_synced waiter live past fin forward (congrArg UScalar.val front).le (congrArg (·.2.2.2.2) numbered)
        (fun _ => (congrArg resetEnds reset).symm.trans) (.of_quiet (congrArg (·.1) numbered) past.2.1 fun _ => numbered)).trans
            kept
    cases state : refreshed.incarnation.state <;> rw [state] at run
    case SynReceived | Established =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · exact (arm_idle_waiter run).trans (moved (by rw [state]; exact ⟨nofun, nofun⟩) rfl ⟨nofun, nofun, nofun, nofun⟩
            rfl (le_refl _) rfl)
      · obtain rfl := Library.ok_inj run
        exact moved (by rw [state]; exact ⟨nofun, nofun⟩) rfl ⟨nofun, nofun, nofun, nofun⟩ rfl (le_refl _) rfl
    case FinWait1 =>
      obtain ⟨⟨fin, acked⟩, chosen, run⟩ := Library.bind_ok_inv run
      have sameFin : refreshed.incarnation.send.fin = fin := by
        cases found : refreshed.incarnation.send.fin <;> simp only [found] at chosen <;>
          exact (Library.ok_pair_inj chosen).1
      subst fin
      cases acked
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run
        · exact (arm_idle_waiter run).trans (moved (by rw [state]; exact ⟨nofun, nofun⟩) rfl ⟨nofun, nofun, nofun,
              nofun⟩ rfl (le_refl _) rfl)
        · obtain rfl := Library.ok_inj run
          exact moved (by rw [state]; exact ⟨nofun, nofun⟩) rfl ⟨nofun, nofun, nofun, nofun⟩ rfl (le_refl _) rfl
      · exact (enter_time_wait_waiter (iR := iR) (iM := iM) (eR := eR) (eM := eM) run
        (by change Paired refreshed.incarnation.state; rw [state]; exact ⟨nofun, nofun⟩)).trans kept
    case FinWait2 => exact (enter_time_wait_waiter (iR := iR) (iM := iM) (eR := eR) (eM := eM) run
        (by change Paired refreshed.incarnation.state; rw [state]; exact ⟨nofun, nofun⟩)).trans kept
    all_goals
      obtain rfl := Library.ok_inj run
      exact kept

private theorem write_uncovered_start {row next : conn.Conn B E} {start : U64} {data : Slice U8}
    (run : arrive.Conn.write_uncovered iR iM eR eM row start data = ok next) :
    next.recv_buffer.start.val = row.recv_buffer.start.val := by
  have loop {rows : E} {base stop : U64} {count : Usize} {st : WriteUncoveredState B} {out : ring.Ring B × U64}
      (walk : WriteUncoveredLoopRun iR iM eR rows start data base stop count st out) :
      out.1.start.val = st.r.start.val := by
    induction walk with
    | done stopped => cases stopped <;> rfl
    | step one _ ih =>
      refine ih.trans ?_
      cases one with
      | write _ _ _ _ _ _ _ _ _ _ _ wrote => exact write_at_start wrote
      | _ => rfl
  cases (write_uncovered_effect iR iM eR eM row start data next).mp run with
  | tail _ walk _ _ _ _ wrote => exact (write_at_start wrote).trans (loop walk)
  | covered _ walk => exact loop walk

private theorem write_uncovered_waiter {row next : conn.Conn B E} {start : U64} {data : Slice U8}
    (run : arrive.Conn.write_uncovered iR iM eR eM row start data = ok next)
    (live : row.incarnation.state ≠ .Closed) :
    Keeps next row ∧ next.incarnation.state = row.incarnation.state := by
  have front := (write_uncovered_start run).le
  cases (write_uncovered_effect iR iM eR eM row start data next).mp run <;>
    exact ⟨.of_text live (.refl _) rfl rfl rfl rfl (le_refl _) front, rfl⟩

private theorem record_sack_recent_waiter {row next : conn.Conn B E} {start finish : U64}
    (run : arrive.Conn.record_sack_recent iR iM eR eM row start finish = ok next) : Keeps next row := by
  rw [record_sack_recent_eq] at run
  obtain rfl := Library.ok_inj run
  rw [recordedSackRecent_frame]
  keeps_row

theorem hold_early_waiter {row next : conn.Conn B E} {at_ count : Usize} {data : Slice U8} {pos : U64}
    (run : arrive.Conn.hold_early iR iM eR eM row at_ count data pos = ok next)
    (live : row.incarnation.state ≠ .Closed) : Keeps next row := by
  match (hold_early_effect iR iM eR eM row at_ count data pos next).mp run with
  | .past .. | .firstUnplaced .. | .refused .. => keeps_row
  | .first (record := record) (write := write) (refresh := refresh) .. =>
    have kept := record_sack_recent_waiter record
    exact (refresh_cold_mask_waiter refresh).trans
      (Keeps.of_text live kept rfl rfl rfl rfl (le_refl _) (write_at_start write).le)
  | .joinUnplaced (write := write) .. =>
    have kept := (write_uncovered_waiter write live).1
    exact kept
  | .join (write := write) (record := record) (refresh := refresh) .. =>
    have written := (write_uncovered_waiter write live).1
    have recorded := record_sack_recent_waiter record
    exact (refresh_cold_mask_waiter refresh).trans (recorded.trans written)

theorem join_early_held_waiter {row next : conn.Conn B E}
    (run : arrive.Conn.join_early_held iR iM eR eM row = ok next)
    (live : row.incarnation.state ≠ .Closed) : Keeps next row := by
  have finish {pos : U64} {mid out : conn.Conn B E} (fin : JoinEarlyHeldFin iR iM eR eM pos mid out) :
      Keeps out mid := by
    cases fin with
    | arrived _ _ take => exact arrive_fin_waiter take
    | kept => keeps_row
  cases (join_early_held_effect iR iM eR eM row next).mp run with
  | advanced _ more _ extend refresh fin =>
    exact (finish fin).trans ((refresh_cold_mask_waiter refresh).trans
      (Keeps.of_text (mid := row) live (.refl _) rfl rfl rfl rfl ⟨rfl, Nat.le_of_lt more, le_refl _, id⟩
        (extend_start extend).le))
  | unchanged _ _ fin =>
    have kept := finish fin
    exact kept

theorem take_text_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    {bytes : Slice U8} {position : U64} {whole : Bool}
    (run : arrive.Conn.take_text iR iM eR eM row seg bytes position = ok (whole, next))
    (live : row.incarnation.state ≠ .Closed) : Keeps next row := by
  cases (take_text_effect iR iM eR eM row seg bytes position whole next).mp run with
  | early _ held => exact hold_early_waiter held live
  | old => keeps_row
  | @new _ _ _ _ _ received _ _ receive acked =>
    have reached : Keeps received row := by
      cases receive with
      | plain _ _ wrote moved =>
        exact .of_text live (.refl _) rfl rfl rfl rfl ⟨rfl, Nat.le.intro moved.symm, le_refl _, id⟩ (write_start wrote).le
      | around _ _ _ _ wrote extend moved joins =>
        obtain ⟨placed, same⟩ := write_uncovered_waiter wrote live
        have forward := Nat.le.intro moved.symm
        split at joins
        · obtain rfl := Library.ok_inj joins
          exact .of_text live placed rfl rfl rfl rfl ⟨rfl, forward, le_refl _, id⟩ (extend_start extend).le
        · exact (join_early_held_waiter joins fun closed => live (same.symm.trans closed)).trans
            (Keeps.of_text live placed rfl rfl rfl rfl ⟨rfl, forward, le_refl _, id⟩ (extend_start extend).le)
    exact (text_taken_waiter acked).trans reached

theorem arrive_text_waiter {row next : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (run : arrive.Conn.arrive_text iR iM eR eM row seg bytes = ok next) : Keeps next row := by
  cases (arrive_text_effect iR iM eR eM row seg bytes next).mp run with
  | @run _ _ _ _ row1 row2 row3 _ _ _ _ urgent text fin limit =>
    have first : Keeps row1 row := by
      cases urgent with
      | kept => keeps_row
      | noted _ _ _ note =>
        cases (note_urgent_effect iR iM eR eM row seg row.incarnation.recv.next row1).mp note with
        | _ => first | keeps_row |
          (rename_i refresh
           have kept := refresh_cold_mask_waiter refresh
           exact kept)
    have same : row1.incarnation.state = row.incarnation.state := by
      cases urgent with
      | kept => rfl
      | noted _ _ _ note =>
        cases (note_urgent_effect iR iM eR eM row seg row.incarnation.recv.next row1).mp note with
        | signal _ _ _ _ _ _ refresh =>
          obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
          obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
          rfl
        | _ => rfl
    have second : Keeps row2 row1 := by
      cases text with
      | taken takes _ _ _ take =>
        exact take_text_waiter take fun closed => by
          rw [same.symm.trans closed] at takes
          cases takes
      | _ => keeps_row
    have third : Keeps row3 row2 := by
      cases fin with
      | arrived _ _ _ close => exact arrive_fin_waiter close
      | held _ _ _ _ hold =>
        obtain ⟨_, _, _, _, rfl⟩ := TcpLayerTier1.hold_fin_frame iR iM eR eM _ _ _ hold
        keeps_row
      | _ => keeps_row
    cases limit with
    | reset _ reset => exact (reset_waiter reset).trans (third.trans (second.trans first))
    | below _ => exact third.trans (second.trans first)

#print axioms arrive_text_waiter

end TcpEffect
