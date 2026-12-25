import TcpLayer.Effect.Tcp.TakePredicted
import TcpLayer.Effect.Tcp.TakePredictedStateAck
import TcpLayer.Lemmas.Late.Rest.Arrive
import TcpLayer.Lemmas.WalkStep
import TcpLayer.Top.Join.RowsKept

/-! # Header prediction keeps the time of text that rests

A predicted segment is dropped for its checksum, or brings new text (`Received.of_text`), or acknowledges something in
flight (`Received.of_ack`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpEffect TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow}
  {i : Usize} {bytes : Slice U8} {now : U64} {answer : Arrived}

private theorem received_refl (_ : Usize) (row : conn.Conn Bf Rn) : Received row row := .of_held ⟨rfl, .refl row⟩

private theorem state_ack_received (laws : TcpStorageLaws mem)
    (run : Tcp.take_predicted_state_ack mem before i bytes now = ok (some answer, after)) :
    RowsRel mem (fun _ => Received) before after := by
  have written {row next : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows i = ok (some row, back))
      (received : Received row next) :
      RowsRel mem (fun _ => Received) before (predictedHost before back next) := by
    unfold predictedHost
    split <;> exact .of_write laws read rfl received_refl received
  cases (Tcp.take_predicted_state_ack_effect mem before i bytes now _).mp run with
  | bad_sum _ _ read => exact .of_write laws read rfl received_refl (.of_held ⟨rfl, fun _ from_ => from_.of_frame id⟩)
  | taken_go _ _ read _ _ _ _ _ inside | taken_other _ _ read _ _ _ _ _ inside => exact written read (.of_ack inside)

theorem predicted_received (laws : TcpStorageLaws mem) {seq ack w3 w4 offset header flags window}
    (run : Tcp.take_predicted mem before i bytes seq ack w3 w4 offset header flags window now = ok (some answer, after)) :
    RowsRel mem (fun _ => Received) before after := by
  rw [Tcp.take_predicted_eq] at run
  obtain ⟨⟨entry, back⟩, read, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases entry with
  | none => cases (Library.ok_pair_inj run).1
  | some row =>
    dsimp only at run
    obtain ⟨⟨state, _⟩, chosen, run⟩ := Library.bind_ok_inv run
    obtain rfl : row.incarnation.state = state := by
      cases found : row.incarnation.state <;> rw [found] at chosen <;> exact (Library.ok_pair_inj chosen).1
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨fin, _⟩, finChosen, run⟩ := Library.bind_ok_inv run
    obtain rfl : row.incarnation.send.fin = fin := by
      cases found : row.incarnation.send.fin <;> simp only [found] at finChosen <;>
        exact (Library.ok_pair_inj finChosen).1
    simp only [uncurry_apply_pair] at run
    repeat' first
      | (obtain ⟨answered, rfl⟩ := Library.ok_pair_inj run
         first
         | cases answered; done
         | refine .of_write laws read rfl received_refl ?_
           first
           | exact .of_ack (by simpa using ‹(decide (_ < _) && decide (_ ≤ _)) = true›)
           | (have update := ‹arrive.Conn.update_window_scaled _ _ _ _ _ _ _ _ = ok _›
              have take := ‹arrive.Conn.text_taken _ _ _ _ _ = ok _›
              refine .of_text update take ⟨rfl, ?_⟩ ⟨rfl, ?_⟩ ⟨rfl, ?_⟩
              · exact fun _ from_ => from_.of_frame id (clock_later ‹(if now > row.now then ok now else ok row.now) = ok _›)
              · exact fun _ from_ => from_.of_frame id
              · exact fun _ from_ => from_.of_frame fun ready => by first | exact ready | exact .inl rfl)
           | exact .of_held ⟨rfl, fun _ from_ => from_.of_frame id⟩)
      | (have received := state_ack_received laws run
         refine RowsRel.comp (R := fun _ => SameSend) ?_ received fun _ _ _ _ => SameSend.received
         exact .of_write laws read rfl (fun _ row => { kept := .refl row }) { kept := fun _ from_ => from_.of_frame id })
      | walk_step run

end TcpTop
