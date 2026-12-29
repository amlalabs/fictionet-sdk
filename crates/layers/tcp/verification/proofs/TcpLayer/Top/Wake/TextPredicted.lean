import TcpLayer.Effect.Tcp.TakePredicted
import TcpLayer.Effect.Tcp.TakePredictedStateAck
import TcpLayer.Lemmas.Late.Rest.Arrive
import TcpLayer.Lemmas.Late.Rest.Resting
import TcpLayer.Lemmas.Timers.WaitedStill
import TcpLayer.Lemmas.WalkStep
import TcpLayer.Lemmas.Data.Take.Predicted.AckStateWaited
import TcpLayer.Lemmas.Late.ClosedRow
import TcpLayer.Top.Join.RowsKept

/-! # Header prediction keeps the time of text that rests

A predicted segment is dropped for its checksum, or brings new text (`Received.of_text`), or acknowledges something in
flight (`Received.of_ack`). A segment that is taken starts the wait of its row (`Carried`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpEffect TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {before after : Tcp M Bf Rn Rw Ow}
  {i : Usize} {bytes : Slice U8} {now : U64} {answer : Arrived}

/-- What a predicted segment does to a row, for text that rested before it and for text that rests after it. -/
def Predicted (laws : TcpStorageLaws mem) (old row : conn.Conn Bf Rn) : Prop :=
  Received (runsLaw laws) old row ∧ Carried old row

private theorem Predicted.of_same {old row : conn.Conn Bf Rn} (same : SameSend old row) : Predicted laws old row :=
  ⟨.of_held ⟨same.buffer, same.kept⟩, same.resting.carried⟩

private theorem predicted_refl (_ : Usize) (row : conn.Conn Bf Rn) : Predicted laws row row := .of_same (.refl row)

/-- `after_ack` keeps what `start_wait` reads, or it leaves no open row. -/
private theorem after_ack_still {iR iM eR eM} {row next : conn.Conn Bf Rn} {step : arrive.Step}
    (still : waitedRow row = row) (run : arrive.Conn.after_ack iR iM eR eM row = ok (step, next)) :
    waitedRow next = next ∨ ¬ Opened next.incarnation.state := by
  cases after_ack_to_run iR iM eR eM run with
  | unchanged _ => exact .inl still
  | fin_wait_1_idle_on _ _ arm _ idle =>
    rw [arm_fin_wait_2_eq] at arm
    obtain rfl := Library.ok_inj arm
    rw [arm_idle_eq] at idle
    obtain rfl := Library.ok_inj idle
    unfold armedFinWait2
    split <;> exact .inl (waitedRow_still still rfl rfl rfl rfl rfl rfl rfl rfl)
  | fin_wait_1_idle_off _ _ arm _ =>
    rw [arm_fin_wait_2_eq] at arm
    obtain rfl := Library.ok_inj arm
    unfold armedFinWait2
    split <;> exact .inl (waitedRow_still still rfl rfl rfl rfl rfl rfl rfl rfl)
  | closing _ _ enter =>
    obtain ⟨_, entered, -⟩ := TcpLayerTopDataArriveAck.conn_enter_time_wait_spec iR iM eR eM row row.now
    obtain rfl := Library.ok_inj (entered.symm.trans enter)
    exact .inr (by simp [Opened])
  | last_ack _ _ close => exact .inr (by simp [Opened, closed_row close])

private theorem state_ack_predicted (laws : TcpStorageLaws mem)
    (run : Tcp.take_predicted_state_ack mem before i bytes now = ok (some answer, after)) :
    RowsRel mem (fun _ => Predicted laws) before after := by
  have written {row next : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows i = ok (some row, back))
      (predicted : Predicted laws row next) :
      RowsRel mem (fun _ => Predicted laws) before (predictedHost before back next) := by
    unfold predictedHost
    split <;> exact .of_write laws read rfl predicted_refl predicted
  cases (Tcp.take_predicted_state_ack_effect mem before i bytes now _).mp run with
  | bad_sum _ _ read =>
    exact .of_write laws read rfl predicted_refl (.of_same { kept := fun _ from_ => from_.of_frame id })
  | taken_go _ _ read _ _ _ _ _ inside _ _ _ _ _ _ _ window after_ =>
    refine written read ⟨.of_ack inside, ?_⟩
    rcases after_ack_still (take_window_waited _ _ _ _ window) after_ with still | gone
    · exact .of_waited (TcpLayerTopDataTakePredictedStateAck.owedAfter_waited
        (TcpLayerTopDataTakePredictedRow.tsAfter_waited still _) _)
    · refine (Resting.of_not ?_).carried
      unfold TcpLayerTopDataGeneralPredictedAckState.owedAfter
      rw [TcpLayerTopDataGeneralPredictedSpec.tsAfter_frame]
      split <;> exact gone
  | taken_other _ _ read _ _ _ _ _ inside _ _ _ _ _ _ _ window after_ =>
    refine written read ⟨.of_ack inside, ?_⟩
    rcases after_ack_still (take_window_waited _ _ _ _ window) after_ with still | gone
    · exact .of_waited (waitedRow_still still rfl rfl rfl rfl rfl rfl rfl rfl)
    · exact (Resting.of_not (by exact gone)).carried

/-- `text_taken` keeps what `start_wait` reads. -/
private theorem text_taken_still {iR iM eR eM} {row next : conn.Conn Bf Rn} (still : waitedRow row = row)
    (run : arrive.Conn.text_taken iR iM eR eM row = ok next) : waitedRow next = next := by
  rw [text_taken_eq] at run
  obtain rfl := Library.ok_inj run
  unfold textTaken
  dsimp only
  split <;> (try split) <;> exact waitedRow_still still rfl rfl rfl rfl rfl rfl rfl rfl

theorem predicted_rows (laws : TcpStorageLaws mem) {seq ack w3 w4 offset header flags window}
    (run : Tcp.take_predicted mem before i bytes seq ack w3 w4 offset header flags window now = ok (some answer, after)) :
    RowsRel mem (fun _ => Predicted laws) before after := by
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
         | refine .of_write laws read rfl predicted_refl ?_
           first
           | (have window := ‹arrive.Conn.take_window _ _ _ _ _ _ _ _ _ = ok _›
              refine ⟨.of_ack (by simpa using ‹(decide (_ < _) && decide (_ ≤ _)) = true›), .of_waited ?_⟩
              exact waitedRow_still (take_window_waited _ _ _ _ window) rfl rfl rfl rfl rfl rfl rfl rfl)
           | (have update := ‹arrive.Conn.update_window_scaled _ _ _ _ _ _ _ _ = ok _›
              have take := ‹arrive.Conn.text_taken _ _ _ _ _ = ok _›
              refine ⟨.of_text update take ⟨rfl, ?_⟩ ⟨rfl, ?_⟩ ⟨rfl, ?_⟩, .of_waited ?_⟩
              · exact fun _ from_ => from_.of_frame id (clock_later ‹(if now > row.now then ok now else ok row.now) = ok _›)
              · exact fun _ from_ => from_.of_frame id
              · exact fun _ from_ => from_.of_frame fun ready => by first | exact ready | exact .inl rfl
              · rw [update_window_scaled_eq] at update
                have still := Library.ok_inj update ▸ waitedRow_twice _
                refine waitedRow_still (text_taken_still (waitedRow_still still ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) take)
                  ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl)
           | exact .of_same { kept := fun _ from_ => from_.of_frame id })
      | (have predicted := state_ack_predicted laws run
         refine RowsRel.comp (R := fun _ => SameSend) ?_ predicted fun _ _ _ _ same predicted =>
           ⟨same.received predicted.1, same.resting.then predicted.2⟩
         exact .of_write laws read rfl (fun _ => .refl) { kept := fun _ from_ => from_.of_frame id })
      | walk_step run

end TcpTop
