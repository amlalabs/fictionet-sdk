import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Emit.Sent.ProbeNative
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.Reads.ProbeSegment
import TcpLayer.Lemmas.Row.Reads.ProbeSync
import TcpLayer.Lemmas.Timers.Row.Emit.Stream.SendData

/-! # A row emit and the mark of a segment that asked for the window

`Conn::sent` marks text or a FIN that goes at SND.UNA into a closed window
(`sent_probe_seen`): the probes the specification counts (`isEffProbe_iff`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopEmitRetransProbe (synMask_zero_iff cold_tx_of_closed)
open TcpLayerTopDataGeneralGoProcAlive (effProbeSent effProbeSent_snoc isEffProbeEv)
open TcpLayerTopDataGeneralGoProcProbe (ProbeSync)

set_option autoImplicit false

namespace TcpLayerTopRowEmitRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}
  (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out
    out' seg tx more end1)
include C

private theorem text_acked (h : RowReads deviceMtu row inc) :
    0 < s'.built.plan.text.val → row.send.iss.val < row.send.una.val :=
  TcpLayerTopTimersRowEmitStreamSendData.text_iss_lt_una C.hplan.1 C.hspan C.ready.iss_una
    (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot C.hfour).2
    (fun state una => C.hrm0.syn_unacked_no_text C.hfour una state) h.closing_no_text

/-- `Conn::sent` on the mark of the emitting row. -/
private theorem probe_seen_sent : row'.retrans.probe_seen =
    (if row.incarnation.send.window = 0#u64 ∧ (s'.built.plan.flags &&& arrive.SYN) = 0#u8 ∧
        TcpEffect.AsksWindow row.incarnation.send s'.built.plan
      then true else row.retrans.probe_seen) :=
  TcpLayerTopEmitSentProbeNative.sent_probe_seen _ _ _ _ s'.clock row row' s'.built C.hsent
    (cold_tx_of_closed C.ready C.hplan.1) fun text => (synMask_zero_iff _).mpr (C.hspan text).2.2

private theorem live_before (live : row'.state ≠ .TimeWait) : row.state ≠ .TimeWait := by
  intro waited
  have waited : row.incarnation.state = .TimeWait := waited
  rcases C.hcore.state_step with same | ⟨was, _⟩ | ⟨was, _⟩ | ⟨was, _⟩
  · exact live (same.trans waited)
  all_goals rw [waited] at was; cases was

/-- Before our SYN is acknowledged no segment asks for the window. -/
theorem emit_reads_after_syn_unseen (h : RowReads deviceMtu row inc)
    (live : row'.state ≠ .TimeWait) (_ : HasFourTuple row'.state)
    (unacked : row'.send.una = row'.send.iss) : row'.retrans.probe_seen = false := by
  have same : row.send.una = row.send.iss :=
    C.hcore.send_una_eq.symm.trans (unacked.trans C.hcore.send_iss_eq)
  rw [probe_seen_sent C, ite_eq_right]
  · exact h.syn_unseen (live_before C live) C.hfour same
  · rintro ⟨-, -, asks⟩
    exact absurd (congrArg UScalar.val same) (Nat.ne_of_gt (iss_lt_una_of_asks
      ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour) C.hplan.1 C.hfinOk (text_acked C h) asks))

/-- The mark stands for a probe on the log, after the emit as before it. -/
theorem emit_reads_after_probe_sync (h : RowReads deviceMtu row inc) :
    ProbeSync row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  intro _ live
  have live0 := live_before C live
  obtain ⟨marked, answered⟩ := h.probe_sync C.hfour live0
  have eff : effProbeSent inc.agreed (Inc.appendOwn inc [.entry (.sent tx more)]).proto =
      (isEffProbe inc.agreed inc.proto seg || effProbeSent inc.agreed inc.proto) := by
    have sent : (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] := by
      rw [TcpLayerTopFrame.appendOwn_proto]; rfl
    rw [sent, effProbeSent_snoc, C.htx]
    simp [isEffProbeEv, opensWindow]
  change (_ ↔ effProbeSent inc.agreed _ = true) ∧ _
  rw [eff, probe_seen_sent C, Bool.or_eq_true, isEffProbe_iff
    ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour) C.hplan.1 C.hfinOk (text_acked C h) C.hrm0 C.hfour live0
    C.hspan C.ready.plan_facts.seq_le_max C.hseq C.hdlen C.hsyn C.hfin, ← marked]
  constructor
  · split_ifs with asks <;> simp [asks]
  · intro yes
    split_ifs
    · rfl
    · exact answered (C.hpost.probe_answered_le yes)

end TcpLayerTopRowEmitRecords
