import TcpLayer.Effect.Arrive.AckWaiter
import TcpLayer.Effect.Arrive.HandshakeWaiter
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Effect.Arrive.ArriveFin
import TcpLayer.Effect.Arrive.TakeText
import TcpLayer.Effect.Arrive.NoteUrgent
import TcpLayer.Effect.Arrive.WriteUncovered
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
    have live (entered : again = true) : row.incarnation.state ≠ .Closed := by
      intro closed
      rw [closed, entered] at chosen
      cases (Library.ok_pair_inj chosen).2
    subst next
    cases again
    · obtain rfl := Library.ok_inj run
      keeps_row
    · obtain ⟨_, enter, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      have kept := enter_time_wait_waiter enter (live rfl)
      exact kept
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨refreshed, refresh, run⟩ := Library.bind_ok_inv run
    have kept := refresh_cold_mask_waiter refresh
    have moved (live : refreshed.incarnation.state ≠ .Closed) {next : conn.Conn B E}
        (waiter : waiter next = waiter refreshed) (opened : next.incarnation.state ≠ .Closed)
        (past : next.incarnation.state ≠ .Listen)
        (fin : next.incarnation.send.fin = refreshed.incarnation.send.fin) : Keeps next row :=
      (Keeps.of_live waiter live opened past fin).trans kept
    cases state : refreshed.incarnation.state <;> rw [state] at run
    case SynReceived | Established =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · exact (arm_idle_waiter run).trans (moved (by rw [state]; nofun) rfl nofun nofun rfl)
      · obtain rfl := Library.ok_inj run
        exact moved (by rw [state]; nofun) rfl nofun nofun rfl
    case FinWait1 =>
      obtain ⟨⟨fin, acked⟩, chosen, run⟩ := Library.bind_ok_inv run
      have sameFin : refreshed.incarnation.send.fin = fin := by
        cases found : refreshed.incarnation.send.fin <;> simp only [found] at chosen <;>
          exact (Library.ok_pair_inj chosen).1
      subst fin
      cases acked
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run
        · exact (arm_idle_waiter run).trans (moved (by rw [state]; nofun) rfl nofun nofun rfl)
        · obtain rfl := Library.ok_inj run
          exact moved (by rw [state]; nofun) rfl nofun nofun rfl
      · exact (enter_time_wait_waiter (iR := iR) (iM := iM) (eR := eR) (eM := eM) run
        (by change refreshed.incarnation.state ≠ _; rw [state]; nofun)).trans kept
    case FinWait2 => exact (enter_time_wait_waiter (iR := iR) (iM := iM) (eR := eR) (eM := eM) run
        (by change refreshed.incarnation.state ≠ _; rw [state]; nofun)).trans kept
    all_goals
      obtain rfl := Library.ok_inj run
      exact kept

private theorem write_uncovered_waiter {row next : conn.Conn B E} {start : U64} {data : Slice U8}
    (run : arrive.Conn.write_uncovered iR iM eR eM row start data = ok next) : Keeps next row := by
  cases (write_uncovered_effect iR iM eR eM row start data next).mp run <;> keeps_row

private theorem record_sack_recent_waiter {row next : conn.Conn B E} {start finish : U64}
    (run : arrive.Conn.record_sack_recent iR iM eR eM row start finish = ok next) : Keeps next row := by
  rw [record_sack_recent_eq] at run
  obtain rfl := Library.ok_inj run
  rw [recordedSackRecent_frame]
  keeps_row

theorem hold_early_waiter {row next : conn.Conn B E} {at_ count : Usize} {data : Slice U8} {pos : U64}
    (run : arrive.Conn.hold_early iR iM eR eM row at_ count data pos = ok next) : Keeps next row := by
  match (hold_early_effect iR iM eR eM row at_ count data pos next).mp run with
  | .past .. | .firstUnplaced .. | .refused .. => keeps_row
  | .first (record := record) (refresh := refresh) .. =>
    have kept := record_sack_recent_waiter record
    exact (refresh_cold_mask_waiter refresh).trans kept
  | .joinUnplaced (write := write) .. =>
    have kept := write_uncovered_waiter write
    exact kept
  | .join (write := write) (record := record) (refresh := refresh) .. =>
    have written := write_uncovered_waiter write
    have recorded := record_sack_recent_waiter record
    exact (refresh_cold_mask_waiter refresh).trans (recorded.trans written)

theorem join_early_held_waiter {row next : conn.Conn B E}
    (run : arrive.Conn.join_early_held iR iM eR eM row = ok next) : Keeps next row := by
  have finish {pos : U64} {mid out : conn.Conn B E} (fin : JoinEarlyHeldFin iR iM eR eM pos mid out) :
      Keeps out mid := by
    cases fin with
    | arrived _ _ take => exact arrive_fin_waiter take
    | kept => keeps_row
  cases (join_early_held_effect iR iM eR eM row next).mp run with
  | advanced _ _ _ _ refresh fin =>
    have kept := refresh_cold_mask_waiter refresh
    exact (finish fin).trans kept
  | unchanged _ _ fin =>
    have kept := finish fin
    exact kept

theorem take_text_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    {bytes : Slice U8} {position : U64} {whole : Bool}
    (run : arrive.Conn.take_text iR iM eR eM row seg bytes position = ok (whole, next)) :
    Keeps next row := by
  rw [take_text_eq] at run
  split at run
  · obtain ⟨_, held, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact hold_early_waiter held
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      keeps_row
    · iterate 8 (obtain ⟨_, _, run⟩ := Library.bind_ok_inv run)
      obtain ⟨⟨first, _⟩, receive, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, ack, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      have firstMark : Keeps first row := by
        split at receive
        · obtain ⟨_, _, receive⟩ := Library.bind_ok_inv receive
          obtain ⟨_, _, receive⟩ := Library.bind_ok_inv receive
          obtain ⟨⟨_, _⟩, _, receive⟩ := Library.bind_ok_inv receive
          obtain ⟨_, _, receive⟩ := Library.bind_ok_inv receive
          obtain ⟨_, _, receive⟩ := Library.bind_ok_inv receive
          obtain ⟨rfl, _⟩ := Library.ok_pair_inj receive
          keeps_row
        · iterate 6 (obtain ⟨_, _, receive⟩ := Library.bind_ok_inv receive)
          obtain ⟨_, written, receive⟩ := Library.bind_ok_inv receive
          iterate 4 (obtain ⟨_, _, receive⟩ := Library.bind_ok_inv receive)
          obtain ⟨_, joined, receive⟩ := Library.bind_ok_inv receive
          obtain ⟨rfl, _⟩ := Library.ok_pair_inj receive
          have writtenMark := write_uncovered_waiter written
          split at joined
          · obtain rfl := Library.ok_inj joined
            exact writtenMark
          · exact (join_early_held_waiter joined).trans writtenMark
      exact (text_taken_waiter ack).trans firstMark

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
    have second : Keeps row2 row1 := by
      cases text with
      | taken _ _ _ _ take => exact take_text_waiter take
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
