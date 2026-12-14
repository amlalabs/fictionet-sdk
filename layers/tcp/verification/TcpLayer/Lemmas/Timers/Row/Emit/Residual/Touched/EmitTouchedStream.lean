import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SndSyncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Active.WrittenEqAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs RowAgree Inc.appendOwn appendOwn_log appendOwn_entries
  appendOwn_proto)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts emitCallsEvs)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section TouchedFields

/-- `sent_before` and `written_eq` after `Layer.emit` (`sent_before_after_emit`,
`written_eq_after_emit`), their premises from the prepared plan: a FIN-bearing segment ends at
or past the queue end (`FinOk`; at SND.UNA = ISS nothing is queued and the FIN is past ISS,
`hfin_cur2`); text is planned only once our SYN is acknowledged (`htext_acked`), inside the
buffer (`PlanTextSpan`) and within `hend_span` of SND.UNA; a SYN carries no text and goes at
ISS (`PlanFlagFacts.syn_at_iss`). -/
theorem emit_touched_stream {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {built : output.Built} {len : Usize} {tx : Tx} {more : SendMore} {end1 : U64}
    (ready : PreparedRowReady bR bM eR eM row built len)
    (hfinOk : TcpLayerSegmentFin.FinOk row built.plan)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row built.plan row' end1)
    (hff : PlanFlagFacts row built.plan)
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat built.plan.seq.val)
    (hdlen : tx.seg.data.length = built.plan.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = built.plan.flags.val.testBit 0)
    (hbit0_iff : built.plan.flags.val.testBit 0 =
      (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8))
    (hbit1_iff : built.plan.flags.val.testBit 1 =
      (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8))
    (hend_span : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (f_iss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (f_max_span : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (htext_acked : 0 < built.plan.text.val →
      row.incarnation.send.iss.val < row.incarnation.send.una.val)
    (hfin_cur2 : tx.seg.header.flags.fin = true →
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (built.plan.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ built.plan.seq.val ∧
        built.plan.seq.val ≤ row.incarnation.send.max.val)) :
    Fld.holds deviceMtu lwB lwE l' nm row' (Inc.appendOwn inc [.entry (.sent tx more)]) .sent_before ∧
    Fld.holds deviceMtu lwB lwE l' nm row' (Inc.appendOwn inc [.entry (.sent tx more)]) .written_eq := by
  have hseq_max : built.plan.seq.val ≤ row.incarnation.send.max.val := ready.plan_facts.seq_le_max
  have hts_def : textStart row = max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) := rfl
  have hsyn_no_text : tx.seg.header.flags.syn = true → built.plan.text = 0#u64 := fun h =>
    (hff.syn_at_iss (hsyn_bit.symm.trans h)).2.1
  have hnsyn_mask : tx.seg.header.flags.syn = false →
      (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
    intro h; rw [← hbit1_iff, ← hsyn_bit]; exact h
  have hsyn_seq : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
      built.plan.seq = row.send.iss := fun h =>
    (hff.syn_at_iss (hbit1_iff.trans h)).1
  have hfin_end : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      textStart row + row.send_buffer.len.val ≤ built.plan.seq.val + built.plan.text.val := by
    intro h
    have hb : built.plan.flags.val.testBit 0 = true := hbit0_iff.trans h
    have h1 := (hfinOk hb).2.2.2.1
    rcases hfin_cur2 (hfin_bit.trans hb) with h2 | ⟨_, h3, h4, _⟩ <;> omega
  have hfin_all_sent : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      built.plan.text.val = 0 → textStart row + row.send_buffer.len.val ≤ row.send.max.val := by
    intro h ht0
    have hb : built.plan.flags.val.testBit 0 = true := hbit0_iff.trans h
    have h1 := (hfinOk hb).2.2.2.1
    change textStart row + row.send_buffer.len.val ≤ row.incarnation.send.max.val
    rcases hfin_cur2 (hfin_bit.trans hb) with h2 | ⟨_, h3, h4, _⟩ <;> omega
  have htext_ge_ts : 0 < built.plan.text.val → textStart row ≤ built.plan.seq.val := by
    intro hpos
    have h1 := (hspan hpos).1
    have h2 := htext_acked hpos
    omega
  have htext_in_buf : 0 < built.plan.text.val →
      built.plan.seq.val + built.plan.text.val ≤ textStart row + row.send_buffer.len.val := by
    intro hpos
    have h1 := (hspan hpos).2.1
    have h2 := htext_acked hpos
    omega
  have hend_ge : built.plan.seq.val + built.plan.text.val ≤ end1.val := by
    have hev := hcur.end_val
    split_ifs at hev <;> omega
  have hmax'_span : row'.send.max.val - row.send.una.val < 2147483648 := by
    change row'.incarnation.send.max.val - row.incarnation.send.una.val < 2147483648
    rw [hcur.max_val]
    omega
  refine ⟨?_, ?_⟩
  · dsimp only [Fld.holds]
    exact TcpLayerTopTimersRowEmitActive.sent_before_after_emit hft hrm0 hcore hcur hno_rst hseq hdlen
      hsyn_no_text hnsyn_mask hsyn_seq hfin_end hfin_all_sent htext_ge_ts (fun _ => hseq_max)
      (fun _ _ _ => hseq_max) hmax'_span (le_max_left _ _)
  · dsimp only [Fld.holds]
    exact TcpLayerTopTimersRowEmitActive.written_eq_after_emit hft hrm0 hcore hcur hno_rst hseq hdlen
      hsyn_no_text hnsyn_mask hsyn_seq hfin_end htext_ge_ts (fun _ => hseq_max) htext_in_buf
      (fun _ => by change _ ≤ row.incarnation.send.una.val + 2147483648; omega)
      (fun _ _ _ => hseq_max) hfin_all_sent
      (by change row.incarnation.send.max.val - row.incarnation.send.una.val < 2147483648; omega)

end TouchedFields
end TcpLayerTopTimersRowEmitResidual
