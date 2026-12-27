import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanTextAtMax
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Effect.Output.PlanAgain

/-! # Where a lost segment sent again lies

`lost_plan_facts`: on a prepared row that owes its lost segments again
(`Resend::Lost`) with SND.NXT at SND.MAX, a planned segment with text
below SND.MAX is the one `plan_lost` gives (`plan_owed_origin`): it starts
at or past SND.UNA and past HighRxt's last octet (`rxt`), ends below
SND.MAX, and carries no SYN (`plan_again`, `crates/layers/tcp/src/output.rs`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstSent TcpLayerTopTimersBurstHost
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerNoHangs

private theorem plan_again_no_syn {B E : Type} (c : conn.Conn B E) (start t : U64) (fin : Bool) :
    ((TcpEffect.planAgainFlags c start t fin &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) = 0#u8 := by
  cases fin <;> simp only [TcpEffect.planAgainFlags, TcpEffect.planAgainBaseFlags] <;> split
  all_goals (try rewrite [arrive.PSH_eq])
  all_goals (rewrite [arrive.SYN_eq, arrive.FIN_eq, arrive.ACK_eq]; decide)

private theorem plan_again_flags_no_syn {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {self : conn.Conn B E} {start text : U64} {out : output.Plan}
    (h : output.Conn.plan_again iR iM eR eM self start text = ok out) :
    ((out.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) = 0#u8 := by
  cases TcpEffect.plan_again_to_run iR iM eR eM h with
  | not_sent _ _ => exact plan_again_no_syn self start text false
  | sent _ _ => exact plan_again_no_syn self start text _

theorem lost_plan_facts {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c : conn.Conn B E} {built : output.Built} {len : Usize}
    (ready : PreparedRowReady iR iM eR eM c built len)
    (lost : c.incarnation.resend = .Lost)
    (atMax : c.incarnation.send.next = c.incarnation.send.max)
    (below : built.plan.seq.val < c.incarnation.send.max.val)
    (pos : 0 < built.plan.text.val)
    (lw : PoolProofs.Lawful eR eM)
    (hap : TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len))
    (hin : ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len,
      r.2 ≤ c.send.max.val) :
    c.incarnation.send.una.val ≤ built.plan.seq.val ∧
      c.incarnation.send_cold.rxt.val < built.plan.seq.val + built.plan.text.val ∧
      built.plan.seq.val + built.plan.text.val < c.incarnation.send.max.val ∧
      ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) = 0#u8 := by
  obtain ⟨source, rowEq, _, planned⟩ := ready.plan_source (Or.inl pos)
  have sendEq : source.incarnation.send = c.incarnation.send := by
    have read := congrArg (fun row : conn.Conn B E => row.incarnation.send) rowEq
    exact read
  have resendEq : source.incarnation.resend = c.incarnation.resend := by
    have read := congrArg (fun row : conn.Conn B E => row.incarnation.resend) rowEq
    exact read
  have coldEq : source.incarnation.send_cold = c.incarnation.send_cold := by
    have read := congrArg (fun row : conn.Conn B E => row.incarnation.send_cold) rowEq
    exact read
  have sackEq : source.sacked = c.sacked := by
    have read := congrArg (fun row : conn.Conn B E => row.sacked) rowEq
    exact read
  rcases plan_owed_origin iR iM eR eM source built.plan
      (fun _ => by rw [sendEq]; exact ready.iss_una)
      (fun _ => by rw [sendEq]; exact ready.iss_next)
      (fun _ _ => by rw [sendEq, atMax]; exact ready.una_max)
      (fun _ => by rw [sendEq]; exact ready.next_max)
      (fun _ => by rw [sendEq]; exact ready.una_max) planned (Or.inl pos) with
    atNext | ⟨first, _⟩ | ⟨_, hlost_ok⟩ | ⟨no, _, _⟩
  · exfalso
    have e : built.plan.seq = c.incarnation.send.max :=
      atNext.trans ((congrArg conn.Sending.next sendEq).trans atMax)
    rw [e] at below
    exact Nat.lt_irrefl _ below
  · rw [resendEq, lost] at first; cases first
  · have hap' : TcpProtoSpec.SackRecovery.Apart
        (TcpLayerSackInv.boardOf (lw.view source.sacked.rows) source.sacked.len) := by
      rw [sackEq]; exact hap
    have hin' : ∀ r ∈ TcpLayerSackInv.boardOf (lw.view source.sacked.rows) source.sacked.len,
        r.2 ≤ source.send.max.val := by
      rw [sackEq]; intro r hr
      have := hin r hr
      change r.2 ≤ source.incarnation.send.max.val
      rw [sendEq]; exact this
    have hpl := TcpLayerSackRecovery.plan_lost_within iR iM eR eM lw source built.plan hlost_ok hap' hin'
    match (TcpEffect.plan_lost_effect iR iM eR eM source (some built.plan)).mp hlost_ok with
    | .planned (frm := frm) (hStart := hs) (text := text)
        (from_ok := hfrm) (hole_ok := hhole) (plan_ok := hp1) .. =>
      have hfrm_v : frm.val = max source.incarnation.send.una.val source.incarnation.send_cold.rxt.val := by
        simp only [TcpEffect.max64_eq, TcpEffect.greater] at hfrm
        split at hfrm
        · rename_i hlt; obtain rfl := ok_inj hfrm
          have hlt' : source.incarnation.send.una.val < source.incarnation.send_cold.rxt.val := hlt; omega
        · rename_i hge; obtain rfl := ok_inj hfrm
          have hge' : ¬ source.incarnation.send.una.val < source.incarnation.send_cold.rxt.val := hge; omega
      have hpa := TcpLayerSegmentOut.plan_again_fields iR iM eR eM source hs text built.plan hp1
      have hfb : frm.val ≤ hs.val := by
        match (TcpEffect.runs_first_hole_effect _ _ _ _ _ _).mp hhole with
        | .mk (hole := hhole') .. => exact (TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ _ hhole').1
      have noSyn := plan_again_flags_no_syn iR iM eR eM hp1
      simp only [conn.Conn.send, conn.Conn.agreed] at hpl
      rw [sendEq] at hpl
      rw [sendEq, coldEq] at hfrm_v
      have pos' : 0 < text.val := by rw [← hpa.2]; exact pos
      rw [hpa.1, hpa.2] at hpl ⊢
      refine ⟨hpl.1, ?_, hpl.2.1, noSyn⟩
      have : hs.val ≥ c.incarnation.send_cold.rxt.val := by omega
      omega
  · rw [resendEq, lost] at no; cases no

end TcpLayerNoHangs
