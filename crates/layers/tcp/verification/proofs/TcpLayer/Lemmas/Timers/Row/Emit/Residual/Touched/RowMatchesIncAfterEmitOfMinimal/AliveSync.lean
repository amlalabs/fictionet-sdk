import TcpLayer.Lemmas.Row.Reads.ProbeSegment
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Kept
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RetransSyncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.KeepAliveForm
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec.Statement
import TcpLayer.Lemmas.Timers.Tick.Row.ProbingNotKeepAlive

/-! # The keep-alive counters and the answered probe after `Layer.emit`

The row counts the segment as a keep-alive exactly when the log does: a segment below SND.UNA that the row
sends while it probes a closed window is that window's probe (`isWindowProbe`, RFC 9293 section 3.8.4). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Fld Inc.appendOwn)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)
open TcpLayerTopTimersRowEmit (SentCorePreserved)

set_option autoImplicit false

namespace TcpLayerTopTimersRowEmitResidual

theorem rowMatchesInc_after_emit_alive_sync {deviceMtu : Aeneas.Std.U32} {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {matched : Prop}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {built : output.Built} {len : Usize} {tx : Tx} {more : SendMore} {now end1 : U64}
    (wf : ConnectedRowWfWith laws matched row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row built len)
    (finOk : TcpLayerSegmentFin.FinOk row built.plan)
    (clock : row.now = now)
    (run : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row built now = ok row')
    (kept : SentCorePreserved row row')
    (cursor : SentCursor row built.plan row' end1)
    (post : SentPost (bufLaw laws) row row' built now end1)
    (flags : PlanFlagFacts row built.plan)
    (same : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (time : tx.t = now.val)
    (noRst : tx.seg.header.flags.rst = false)
    (seq : tx.seg.header.seq = UInt32.ofNat built.plan.seq.val)
    (dataLen : tx.seg.data.length = built.plan.text.val)
    (syn : tx.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (fin : tx.seg.header.flags.fin = built.plan.flags.val.testBit 0)
    (ack : tx.seg.header.flags.ack = true ↔ (built.plan.flags &&& arrive.ACK) ≠ 0#u8)
    (span : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (textAcked : 0 < built.plan.text.val → row.incarnation.send.iss.val < row.incarnation.send.una.val)
    (held : HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row built.plan)
    (noUrg : built.plan.flags = arrive.ACK → built.plan.seq.val < row.incarnation.send.una.val →
      tx.seg.header.flags.urg = false)
    (finPast : TcpLayerTopRowReads.FinPastIss row)
    (owedOn : row.keep_alive_owed = conn.KeepAlive.Owed → row.idle = conn.Idle.On) :
    Fld.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm row' (Inc.appendOwn inc [.entry (.sent tx more)])
      .alive_sync := by
  have four : HasFourTuple row.state := ready.live
  have issUna := wf.iss_le_una
  have unaNext := wf.una_le_next
  have nextMax := wf.next_le_max
  have room := wf.send_room
  have high := ready.plan_facts.seq_le_max
  simp only [conn.Conn.send] at issUna unaNext nextMax room
  obtain ⟨form, shape⟩ := keepAliveForm_iff_plan four same
    (held.2.2.1 (runsLaw laws) issUna unaNext nextMax) held.2.2.2.2.1 high issUna unaNext nextMax
    (by have := room.1; omega) noRst seq dataLen syn fin ack noUrg
  have counts := TcpLayerTopTimersTickRow.keepAlive_counted_iff same four
    (fun at_ sent => (finPast four at_ sent).2) (fun at_ sent => (wf.fin_sent at_ sent).2) form fun below => by
      obtain ⟨-, flat, -, -, acked⟩ := shape below.1
      exact ⟨(ready.plan_facts.asks (below.1.trans_le unaNext) below.1 below.2.1 below.2.2).2, acked.le, flat,
        UScalar.eq_of_val_eq (by have := below.1; have := congrArg UScalar.val flat; omega), by rw [dataLen, below.2.1]; rfl⟩
  have counted := post.probes_unanswered_eq
  have starts := post.keep_alive_from_eq
  have last := TcpLayerTopTimersBurstSent.sent_last_keep_alive _ _ _ _ now row row' built run
  refine TcpLayerTopTimersRowEmitActive.alive_sync_after_emit four same kept (time.trans (congrArg UScalar.val clock.symm))
    counts (fun goes => ?_) (fun stays => ?_) wf.keep_alive_from (fun live => ?_) ready.una_max
    (by change _ ≤ row'.incarnation.send.max.val; rw [cursor.max_val]; exact Nat.le_max_right _ _)
  · have goes := And.intro goes.1.1 (And.intro goes.1.2.1 (And.intro goes.1.2.2 goes.2))
    have on : row.incarnation.idle = .On := owedOn (TcpEffect.keep_alive_owed_of_askDue
      (ready.plan_facts.asks (goes.1.trans_le unaNext) goes.1 goes.2.1 goes.2.2.1).1 goes.2.2.2)
    rw [on] at counted starts
    dsimp only at counted starts
    rw [ite_eq_left goes] at counted starts
    rw [ite_eq_left ⟨on, goes⟩] at last
    refine ⟨?_, starts.trans clock.symm, last.trans clock.symm⟩
    change row'.incarnation.probes_unanswered.val ≤ row.incarnation.probes_unanswered.val + 1
    rw [counted, core.num.U8.saturating_add_val_eq]
    exact Nat.min_le_right _ _
  · have stays := fun goes : _ ∧ _ ∧ _ ∧ _ => stays ⟨⟨goes.1, goes.2.1, goes.2.2.1⟩, goes.2.2.2⟩
    simp only [ite_eq_right stays] at counted starts
    rw [ite_eq_right fun goes => stays goes.2] at last
    refine ⟨counted.trans ?_, starts.trans ?_, last⟩ <;> cases row.incarnation.idle <;> rfl
  · have probe := TcpLayerTopRowEmitRecords.isEffProbe_iff wf flags finOk textAcked same four live span high seq dataLen
      syn fin
    refine ⟨fun asks => ?_, fun other => post.probe_sent.1 (mt probe.mpr (by rw [other]; decide))⟩
    obtain ⟨shut, noSyn, asks⟩ := probe.mp asks
    refine post.probe_sent.2 shut ?_ noSyn asks
    have opened : row.incarnation.state ≠ .SynSent := fun opening => by
      have bit := (flags.synSent_only opening).2.2
      rw [(TcpLayerTopEmitRetransProbe.synMask_zero_iff _).mp noSyn] at bit
      cases bit
    change HasFourTuple row.incarnation.state at four
    revert four opened
    cases row.incarnation.state <;> simp [HasFourTuple]

end TcpLayerTopTimersRowEmitResidual
