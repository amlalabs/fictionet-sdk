import TcpLayer.Inv.TopInv.RowDefs.InitialNone
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout

/-! # A segment sent keeps the count of the initial window at none before text goes

Text goes only once our SYN is acknowledged, so a segment with text moves SND.MAX past ISS + 1. A segment
without text does not count. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersRowEmit

theorem initial_none_sent {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {now : U64} {c c1 : conn.Conn B E} {built : output.Built}
    (kept : InitialNone c.send.iss c.send.max c.send_cold.iw_sent)
    (rto : 1000 ≤ c.incarnation.rtt.rto.val) (run : output.Conn.sent iR iM eR eM c built now = ok c1)
    (span : TcpLayerSegmentFin.PlanTextSpan c built.plan)
    (acked : 0 < built.plan.text.val → c.incarnation.send.iss.val < c.incarnation.send.una.val)
    (iss : c1.incarnation.send.iss = c.incarnation.send.iss) :
    InitialNone c1.send.iss c1.send.max c1.send_cold.iw_sent := by
  obtain ⟨endSeq, cursor, count⟩ := TcpLayerTopTimersBurstSent.sent_initial_count iR iM eR eM now c c1 built rto run
  have place := cursor.end_val
  have top := cursor.max_val
  by_cases text : 0 < built.plan.text.val
  · have past := acked text
    have from_ := (span text).1
    refine .of_past ?_
    change c1.incarnation.send.iss.val + 1 < c1.incarnation.send.max.val
    rw [iss]
    omega
  · rw [ite_eq_right (show ¬ built.plan.text > 0#u64 from text)] at count
    refine kept.of_frame iss count ?_
    change c.incarnation.send.max.val ≤ c1.incarnation.send.max.val
    omega

#print axioms initial_none_sent

end TcpLayerTopTimersRowEmit
