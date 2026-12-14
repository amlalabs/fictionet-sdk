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
    (run : arrive.Conn.arrive_fin iR iM eR eM row = ok next) : waiter next = waiter row := by
  rw [arrive_fin_eq] at run
  split at run
  · obtain ⟨⟨_, again⟩, _, run⟩ := Library.bind_ok_inv run
    cases again
    · obtain rfl := Library.ok_inj run
      rfl
    · obtain ⟨_, enter, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      have kept := enter_time_wait_waiter enter
      exact kept
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨refreshed, refresh, run⟩ := Library.bind_ok_inv run
    have kept := refresh_cold_mask_waiter refresh
    cases state : refreshed.incarnation.state <;> rw [state] at run
    case SynReceived | Established =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · exact (arm_idle_waiter run).trans kept
      · obtain rfl := Library.ok_inj run
        exact kept
    case FinWait1 =>
      obtain ⟨⟨_, acked⟩, _, run⟩ := Library.bind_ok_inv run
      cases acked
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run
        · exact (arm_idle_waiter run).trans kept
        · obtain rfl := Library.ok_inj run
          exact kept
      · exact (enter_time_wait_waiter (iR := iR) (iM := iM) (eR := eR) (eM := eM) run).trans kept
    case FinWait2 => exact (enter_time_wait_waiter (iR := iR) (iM := iM) (eR := eR) (eM := eM) run).trans kept
    all_goals
      obtain rfl := Library.ok_inj run
      exact kept

private theorem write_uncovered_waiter {row next : conn.Conn B E} {start : U64} {data : Slice U8}
    (run : arrive.Conn.write_uncovered iR iM eR eM row start data = ok next) : waiter next = waiter row := by
  cases (write_uncovered_effect iR iM eR eM row start data next).mp run <;> rfl

private theorem record_sack_recent_waiter {row next : conn.Conn B E} {start finish : U64}
    (run : arrive.Conn.record_sack_recent iR iM eR eM row start finish = ok next) : waiter next = waiter row := by
  rw [record_sack_recent_eq] at run
  obtain rfl := Library.ok_inj run
  rw [recordedSackRecent_frame]
  rfl

theorem hold_early_waiter {row next : conn.Conn B E} {at_ count : Usize} {data : Slice U8} {pos : U64}
    (run : arrive.Conn.hold_early iR iM eR eM row at_ count data pos = ok next) : waiter next = waiter row := by
  match (hold_early_effect iR iM eR eM row at_ count data pos next).mp run with
  | .past .. | .firstUnplaced .. | .refused .. => rfl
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
    (run : arrive.Conn.join_early_held iR iM eR eM row = ok next) : waiter next = waiter row := by
  have finish {pos : U64} {mid out : conn.Conn B E} (fin : JoinEarlyHeldFin iR iM eR eM pos mid out) :
      waiter out = waiter mid := by
    cases fin with
    | arrived _ _ take => exact arrive_fin_waiter take
    | kept => rfl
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
    waiter next = waiter row := by
  rw [take_text_eq] at run
  split at run
  · obtain ⟨_, held, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact hold_early_waiter held
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      rfl
    · iterate 8 (obtain ⟨_, _, run⟩ := Library.bind_ok_inv run)
      obtain ⟨⟨first, _⟩, receive, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, ack, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      have firstMark : waiter first = waiter row := by
        split at receive
        · obtain ⟨_, _, receive⟩ := Library.bind_ok_inv receive
          obtain ⟨_, _, receive⟩ := Library.bind_ok_inv receive
          obtain ⟨⟨_, _⟩, _, receive⟩ := Library.bind_ok_inv receive
          obtain ⟨_, _, receive⟩ := Library.bind_ok_inv receive
          obtain ⟨_, _, receive⟩ := Library.bind_ok_inv receive
          obtain ⟨rfl, _⟩ := Library.ok_pair_inj receive
          rfl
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
    (run : arrive.Conn.arrive_text iR iM eR eM row seg bytes = ok next) : waiter next = waiter row := by
  cases (arrive_text_effect iR iM eR eM row seg bytes next).mp run with
  | @run _ _ _ _ row1 row2 row3 _ _ _ _ urgent text fin limit =>
    have first : waiter row1 = waiter row := by
      cases urgent with
      | kept => rfl
      | noted _ _ _ note =>
        cases (note_urgent_effect iR iM eR eM row seg row.incarnation.recv.next row1).mp note with
        | _ => first | rfl |
          (rename_i refresh
           have kept := refresh_cold_mask_waiter refresh
           exact kept)
    have second : waiter row2 = waiter row1 := by
      cases text with
      | taken _ _ _ _ take => exact take_text_waiter take
      | _ => rfl
    have third : waiter row3 = waiter row2 := by
      cases fin with
      | arrived _ _ _ close => exact arrive_fin_waiter close
      | held _ _ _ _ hold =>
        obtain ⟨_, _, _, _, rfl⟩ := TcpLayerTier1.hold_fin_frame iR iM eR eM _ _ _ hold
        rfl
      | _ => rfl
    cases limit with
    | reset _ reset => exact (reset_waiter reset).trans (third.trans (second.trans first))
    | below _ => exact third.trans (second.trans first)

#print axioms arrive_text_waiter

end TcpEffect
