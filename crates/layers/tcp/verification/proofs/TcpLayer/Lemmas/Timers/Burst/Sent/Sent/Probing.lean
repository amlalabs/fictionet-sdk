import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.FinKept
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix

/-! # A segment without text, SYN or FIN leaves the row probing or not, as it was -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersBurstSent

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem sent_probing {c c1 : conn.Conn B E} {built : output.Built} {now : U64}
    (run : output.Conn.sent iR iM eR eM c built now = ok c1)
    (empty : ¬ (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8))
    (seq_le_max : built.plan.seq.val ≤ c.incarnation.send.max.val) :
    TcpEffect.probing c1 = TcpEffect.probing c := by
  have finKept := sent_fin_kept run
  apply sent_walk_prefix iR iM eR eM now c c1 built run
  intro self1 self2 self3 self4 self5 self6 self7 _ _ _ end1 next1 max1
    shape1 shape2 shape3 shape4 shape5 _ _ _ _ _ _ _ _ _ _ _ _ end_ne next_v max_v _ _ retransRun controlRun tailRun _
  have shape6 := sent_retrans_frame retransRun
  have shape7 := sent_control_frame controlRun
  have shape8 := sent_tail_frame tailRun
  have send : c1.incarnation.send = { c.incarnation.send with
      fin := self5.incarnation.send.fin, next := next1, max := max1 } := by
    rw [shape8, shape7, shape6, shape5, shape4, shape3, shape2, shape1]
  have buffer : c1.send_buffer = c.send_buffer := by
    rw [shape8, shape7, shape6, shape5, shape4, shape3, shape2, shape1]
  have same : end1 = built.plan.seq := not_not.mp (empty ∘ end_ne.mp)
  have none : TcpEffect.sentHasFin built.plan = 0#u64 := by
    unfold TcpEffect.sentHasFin TcpEffect.sentSynFin
    simp [not_not.mp (not_or.mp empty).2]
    decide
  rw [ite_eq_left same] at next_v
  rw [same, max_eq_right seq_le_max] at max_v
  exact TcpEffect.probing_congr (by rw [send]) (by rw [send]; exact UScalar.eq_of_val_eq max_v) (by rw [send])
    (by rw [send]) (by rw [send]; exact UScalar.eq_of_val_eq next_v) (finKept none) buffer

end TcpLayerTopTimersBurstSent
