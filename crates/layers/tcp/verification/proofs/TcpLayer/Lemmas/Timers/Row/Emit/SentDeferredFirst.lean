import TcpLayer.Lemmas.Emit.Sent.Handoff
import TcpLayer.Lemmas.Emit.Sent.HandoffCleared
import TcpLayer.Lemmas.Timers.Row.Emit.SentTimersPast

/-! # After a send a first segment waits for the link only with nothing in flight -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)

set_option autoImplicit false

namespace TcpLayerTopTimersRowEmit

theorem deferred_first_sent {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {now end1 : U64} {c c1 : conn.Conn B E} {built : output.Built} {len : Usize}
    (kept : DeferredFirst c.retrans.first_handoff c.send.una c.send.max)
    (ready : PreparedRowReady iR iM eR eM c built len) (run : output.Conn.sent iR iM eR eM c built now = ok c1)
    (cursor : SentCursor c built.plan c1 end1)
    (starts : 0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 →
      c.send.una.val ≤ built.plan.seq.val) :
    DeferredFirst c1.retrans.first_handoff c1.send.una c1.send.max := by
  intro put
  have idle := kept (TcpLayerTopRowEmitRecords.sent_handoff_deferred iR iM eR eM now c c1 built run put)
  have takes (occ : 0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) : False :=
    nomatch (TcpLayerTopRowEmitRecords.sent_handoff_cleared iR iM eR eM now c c1 built run idle occ
      (starts occ)).symm.trans put
  have most : built.plan.seq.val ≤ c.incarnation.send.max.val := ready.plan_facts.seq_le_max
  have top := cursor.max_val
  rw [not_not.mp (takes ∘ cursor.end_ne.mp), Nat.max_eq_right most] at top
  exact cursor.una.trans (idle.trans (UScalar.eq_of_val_eq top).symm)

end TcpLayerTopTimersRowEmit
