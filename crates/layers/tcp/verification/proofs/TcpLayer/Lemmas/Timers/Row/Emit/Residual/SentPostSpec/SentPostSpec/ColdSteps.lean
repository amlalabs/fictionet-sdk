import TcpLayer.Effect.Output.Sent.ArmFields
import TcpLayer.Lemmas.Timers.Burst.Sent.ColdTail
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Retrans.Mid
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec.Statement
import TcpLayer.Lemmas.Timers.RowUnsent.Sent.SentStep3Total

/-! # The cold state after the text step and the control step of `Conn::sent`

Text runs `sent_cold` in the first step, a SYN or a FIN alone in the second, and no segment runs it twice.
`sent_cold_steps` states what the two steps leave together. The frames `sent_retrans_frame` and
`sent_control_frame` give every field that is not named here. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopTimersBurstSent (sent_mid textColdTail_of_tx)

set_option autoImplicit false

namespace TcpLayerTopTimersRowEmitResidual

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {self row mid sent : conn.Conn B E} {plan : output.Plan} {prevMax endSeq now : U64} {changed changed' : Bool}

/-- What the cold steps leave of `row`. -/
structure SentCold (row sent : conn.Conn B E) (plan : output.Plan) (prevMax now : U64) : Prop where
  sound : ColdMaskSound sent
  cwr : sent.incarnation.ecn.cwr_owed = sentCwrAfter row plan prevMax
  ece : sent.incarnation.ecn.ece_owed = row.incarnation.ecn.ece_owed
  reduced : sent.incarnation.ecn.reduced_until = row.incarnation.ecn.reduced_until
  hold : (sent.incarnation.ecn.timer_hold, sent.incarnation.ecn.hold_end) =
    (row.incarnation.ecn.timer_hold, row.incarnation.ecn.hold_end)
  stamps : TsSent plan now row sent
  ts_offset : sent.incarnation.send_cold.ts_offset = row.incarnation.send_cold.ts_offset
  path : (sent.incarnation.send_cold.path_mss, sent.incarnation.send_cold.first_syn_ack) =
    (row.incarnation.send_cold.path_mss, row.incarnation.send_cold.first_syn_ack)
  probe : ProbeSent plan row sent
  r2 : sent.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms

/-- A row that sees a closed window outside SYN-SENT has its transmit cold bit set. -/
private theorem cold_tx_of_shut (sound : ColdMaskSound row) (shut : row.incarnation.send.window = 0#u64)
    (synced : (match row.incarnation.state with | .Closed | .Listen | .SynSent => false | _ => true) = true) :
    (row.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8 := by
  have cold : coldTx row = true := by
    unfold coldTx
    simp [conn.Conn.send, conn.Conn.state, shut]
    exact Or.inl (Or.inl (Or.inr synced))
  exact fun clear => sound.1 cold (congrArg UScalar.val clear)

/-- `sent_cold` itself. -/
theorem sent_cold_all (sound : ColdMaskSound row)
    (run : output.Conn.sent_cold iR iM eR eM row plan prevMax endSeq now = ok sent) :
    SentCold row sent plan prevMax now := by
  obtain ⟨_, counted⟩ := TcpLayerTopTimersEmitSent.sent_cold_counted iR iM eR eM run
  obtain ⟨out, ran, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, other, asked⟩ :=
    TcpLayerTopTimersEmitSent.sent_cold_spec iR iM eR eM row plan prevMax endSeq now counted sound
  obtain rfl := Library.ok_inj (run.symm.trans ran)
  obtain ⟨sound', _, _, _, _, _, _, _, _, ece, reduced, hold, _, r2, _, _, _, _, _, _, _, _, _, _, offset, path, _⟩ :=
    sent_cold_preserves iR iM eR eM row sent plan prevMax endSeq now sound run
  exact {
    sound := sound', ece, reduced, hold, path, r2
    cwr := sent_cold_cwr iR iM eR eM sound run
    stamps := sent_cold_ts iR iM eR eM row sent plan prevMax endSeq now sound run
    ts_offset := offset
    probe := ⟨other, fun shut synced noSyn asks =>
      asked shut noSyn asks fun clear => cold_tx_of_shut sound shut synced (UScalar.eq_of_val_eq clear)⟩ }

/-- Arming the retransmission timer writes only the deadline and the retry limits. -/
private theorem SentCold.arm (cold : SentCold row mid plan prevMax now) (rto : U64) (changed : Bool) :
    SentCold row (TcpEffect.sentArmRow self row mid plan endSeq now rto changed) plan prevMax now :=
  { cold with
    sound := TcpLayerTopTimersRowUnsent.sent_arm_preserves_cold_mask _ _ _ _ _ _ _ _ cold.sound
    r2 := (TcpEffect.sentArmFields_r2 self row mid plan endSeq now rto changed).trans cold.r2 }

/-- The text step, when there is text. -/
private theorem sent_cold_text (sound : ColdMaskSound row) (text : plan.text > 0#u64)
    (run : TcpEffect.SentRetransRun iR iM eR eM self row plan endSeq now changed sent changed') :
    SentCold row sent plan self.incarnation.send.max now := by
  cases run with
  | skip none =>
    exact Bool.noConfusion (none.symm.trans ((TcpEffect.sentNeedsRetrans_iff _ _ _ _).mpr (.inl text)))
  | empty _ noText _ => exact absurd text noText
  | @text_cold _ largest _ _ _ _ _ ran =>
    have cold := sent_cold_all (row := TcpEffect.sentWithLargest row largest) sound ran
    refine SentCold.arm (mid := TcpEffect.sentTextRow _ now) ?_ _ _
    exact ⟨cold.sound, cold.cwr, cold.ece, cold.reduced, cold.hold, cold.stamps, cold.ts_offset, cold.path, cold.probe,
      cold.r2⟩
  | @text_hot _ largest _ _ _ hot =>
    have quiet (cold : coldTx row = true) : False :=
      bne_iff_ne.mp (textColdTail_of_tx _ (sound.1 cold)).1 hot
    refine SentCold.arm (mid := TcpEffect.sentTextRow (TcpEffect.sentWithLargest row largest) now) ?_ _ _
    exact {
      sound, ece := rfl, reduced := rfl, hold := rfl, ts_offset := rfl, path := rfl, r2 := rfl
      cwr := sent_text_cwr iR iM eR eM row (TcpEffect.sentWithLargest row largest) plan self.incarnation.send.max
        endSeq now largest sound (ite_eq_right fun cold => bne_iff_ne.mp cold hot)
      stamps := ⟨fun on _ => (quiet (by unfold coldTx; simp [on])).elim, fun _ => ⟨rfl, rfl⟩⟩
      probe := ⟨fun _ => rfl, fun shut synced _ _ => (cold_tx_of_shut sound shut synced (by
        by_contra tx
        exact bne_iff_ne.mp (textColdTail_of_tx _ fun clear => tx (UScalar.eq_of_val_eq clear)).1 hot)).elim⟩ }

/-- The text step without text writes only the deadline and the retry limits. -/
private theorem sent_empty_text (sound : ColdMaskSound row) (noText : ¬ plan.text > 0#u64)
    (run : TcpEffect.SentRetransRun iR iM eR eM self row plan endSeq now changed sent changed') :
    ∃ deadline retrans, sent = { row with
        incarnation.timers.retransmit := deadline, incarnation.retrans := retrans } ∧
      ColdMaskSound sent ∧ retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms := by
  rcases sent_mid run with ⟨_, rfl⟩ | ⟨_, mid, _, _, kept, rfl⟩
  · exact ⟨_, _, rfl, sound, rfl⟩
  · obtain rfl := kept.no_text noText
    exact ⟨_, _, rfl, TcpLayerTopTimersRowUnsent.sent_arm_preserves_cold_mask _ _ _ _ _ _ _ _ sound,
      TcpEffect.sentArmFields_r2 _ _ _ _ _ _ _ _⟩

/-- The two cold steps of `sent` together. -/
theorem sent_cold_steps (sound : ColdMaskSound row)
    (text : TcpEffect.SentRetransRun iR iM eR eM self row plan endSeq now changed mid changed')
    (control : TcpEffect.SentSynFinColdRun iR iM eR eM mid plan self.incarnation.send.max endSeq now sent) :
    SentCold row sent plan self.incarnation.send.max now := by
  by_cases some_ : plan.text > 0#u64
  · cases control with
    | skip _ => exact sent_cold_text sound some_ text
    | cold _ none _ _ => rw [none] at some_; exact absurd some_ (by decide)
  · have none : plan.text = 0#u64 := UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos some_)
    obtain ⟨_, _, frame, sound', r2⟩ := sent_empty_text sound some_ text
    cases control with
    | cold _ _ _ ran =>
      have cold := sent_cold_all sound' ran
      rw [frame] at cold
      exact ⟨cold.sound, cold.cwr, cold.ece, cold.reduced, cold.hold, cold.stamps, cold.ts_offset, cold.path, cold.probe,
        cold.r2.trans r2⟩
    | skip skipped =>
      have mask : mid.incarnation.cold_mask = row.incarnation.cold_mask := by rw [frame]
      refine ⟨sound', ?_, by rw [frame], by rw [frame], by rw [frame], ⟨fun _ pos => absurd pos some_, fun _ => ?_⟩,
        by rw [frame], by rw [frame], ⟨fun _ => by rw [frame], fun shut synced _ asks => ?_⟩, by rw [frame]; exact r2⟩
      · rw [frame]; simp [sentCwrAfter, none]
      · rw [frame]; exact ⟨rfl, rfl⟩
      · rcases skipped with noFlags | text | clear
        · exact absurd asks (TcpEffect.not_asksWindow_of_empty none (and_fin_of_no_syn_fin noFlags))
        · exact absurd none text
        · exact (cold_tx_of_shut sound shut synced (mask ▸ clear)).elim

/-- When the text step says that no timer moved, the timers are the old ones. -/
theorem sent_retrans_unmoved
    (run : TcpEffect.SentRetransRun iR iM eR eM self row plan endSeq now changed sent changed')
    (still : changed' = false) : sent.incarnation.timers = row.incarnation.timers ∧ changed = false := by
  let armed (mid : conn.Conn B E) (at_ : U64) : conn.Timers := { mid.incarnation.timers with retransmit := at_ }
  cases run with
  | skip _ => exact ⟨rfl, still⟩
  | empty _ _ _ | text_hot _ _ _ _ =>
    obtain ⟨same, still⟩ := TcpEffect.sentArmFields_unmoved _ _ _ _ _ _ _ _ still
    exact ⟨congrArg (armed row) same, still⟩
  | @text_cold _ _ cold _ _ _ _ ran =>
    obtain ⟨same, still⟩ := TcpEffect.sentArmFields_unmoved _ _ _ _ _ _ _ _ still
    have timers := congrArg (·.incarnation.timers)
      (TcpLayerTopTimersBurstSent.sent_cold_fields iR iM eR eM _ _ _ _ _ _ ran).1
    exact ⟨(congrArg (armed cold) same).trans timers, still⟩

end TcpLayerTopTimersRowEmitResidual
