import FictionetLayerTcp
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanNewTxFacts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits

/-! # A segment without SYN leaves the SYN cursor (`syn_cursor_kept_of_no_syn`)

With SND.NXT at ISS the planner plans the SYN (`plan_unsent_syn`). A prepared segment without
SYN there is the bare ACK of TIME-WAIT (`PlanFlagFacts.tw_ack_only`) or the standalone ACK
`prepare` selects when `retransmission_allowed` holds the SYN,ACK back
(`PreparedRowReady.planner_source`). Either occupies no sequence space, so `Conn::sent`
leaves SND.NXT where it was (`SentCursor.next_val`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)
set_option autoImplicit false

namespace TcpLayerTopTimersRowEmitResidual

theorem syn_cursor_kept_of_no_syn {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row row' : conn.Conn B E} {built : output.Built} {len : Usize} {end1 : U64}
    (ready : PreparedRowReady iR iM eR eM row built len)
    (flags : PlanFlagFacts row built.plan)
    (cursor : SentCursor row built.plan row' end1)
    (iss : row'.send.iss = row.send.iss)
    (atIss : row.send.next = row.send.iss)
    (noSyn : built.plan.flags.val.testBit 1 = false) :
    row'.send.next = row'.send.iss := by
  have empty : built.plan.text = 0#u64 ∧
      (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
    by_cases tw : row.incarnation.state = .TimeWait
    · exact flags.tw_ack_only tw
    · rcases ready.planner_source with ⟨source, frame, _, run⟩ | ⟨text, ack, _, _, _⟩
      · exfalso
        have send := congrArg (fun r : conn.Conn B E => r.incarnation.send) frame
        have state := congrArg (fun r : conn.Conn B E => r.incarnation.state) frame
        change source.incarnation.send = row.incarnation.send at send
        change source.incarnation.state = row.incarnation.state at state
        obtain ⟨syn, _⟩ := TcpLayerTopTimersBurstSent.plan_unsent_syn iR iM eR eM source
          built.plan run (by rw [send]; exact atIss) (by rw [state]; exact tw)
        exact Bool.noConfusion (noSyn.symm.trans syn)
      · exact ⟨text, by rw [ack]; exact TcpLayerTopTimersBurstSent.ack_bits_syn_fin⟩
  have same : end1 = built.plan.seq := by
    by_contra moved
    rcases cursor.end_ne.mp moved with positive | occupied
    · rw [empty.1] at positive
      exact Nat.lt_irrefl 0 positive
    · exact occupied empty.2
  have next := cursor.next_val
  rw [ite_eq_left same] at next
  apply UScalar.eq_of_val_eq
  change row'.incarnation.send.next.val = row'.send.iss.val
  rw [next, iss]
  exact congrArg UScalar.val atIss

#print axioms syn_cursor_kept_of_no_syn

end TcpLayerTopTimersRowEmitResidual
