import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Host.TakeGeneralGoSameAckQuiet
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Scoreboard

/-! # The SACK entry on text that reaches a retained FIN (`TcpLayerTopDataArriveOtherGoKeptEntry`)

RFC 6675 section 5: an ACK at SND.UNA carrying text can put the row into fast recovery (the
scoreboard marks SND.UNA + 1 lost). When that text reaches a retained FIN (RFC 9293 section
3.10.7.4, eighth check) the receive tail moves the row to CLOSE-WAIT. This module holds the
pieces of that step that do not read the receive geometry: `ecn_sync` for the loss reaction over
any receive tail (`same_ack_ecn_sync_loss_tail`), and the SACK-entry test of a segment that is
not a duplicate ACK (`nonAdv_entered_of_nodup`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoSameAckFields (SameAckFirst eceBlock ece_bit)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveOtherGoKeptEntry
open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)

section Tail
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_loss` for any receive tail that keeps
the send state, the agreement and the retransmission timer of the row `c2` the ACK check left and
takes the tail's ECN steps (`same_ack_ecn_sync_slice_tail`). -/
theorem same_ack_ecn_sync_loss_tail (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {u : Option Nat}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hseg : SegRel sg x.seg)
    (hsyn : x.seg.header.flags.syn = false)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (vsend : c'.send = c2.send) (tagr : c'.agreed = c2.agreed)
    (tecn : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce)
    (sameTimer : c'.timers.retransmit = c2.timers.retransmit)
    (est2 : c2.state = c.state) (hsyn' : c'.state ≠ .SynSent)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hsfin : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      c.send.iss.val < at'.val ∧ at'.val < c.send.max.val)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hceh : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hestL1 : established inc.agreed (inc.proto ++ [.received x]) = true)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hloss : SameAckFirst c sg ∨
      (¬ SameAckFirst c sg ∧ c2.congestion.recovery ≠ c.congestion.recovery)) :
    Fld.ecn_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m ::
        (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
          TcpLayerTopDataGeneralGoReact.lossSuffix c c' x.t (ecnOn c)))) := by
  refine TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_slice_tail (hsfin := hsfin) lwB lwE env hm hseg hsyn hgo
    hest hkf1 (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) vsend tagr tecn sameTimer est2 hsyn' hiu hact hceh hxt hestL1
    (TcpLayerTopDataGeneralGoSameAckReact.urgent_quiet_entries x.t u _
      (TcpLayerTopDataGeneralGoSameAckReact.lossSuffix_quiet c c' x.t _)) ?_ hoff
    ?_
  rotate_left
  · -- with ECN on the loss reaction records `cwndReduced`, so `hquietRed` is vacuous
    intro h0 hon
    have hon' : ecnOn c = true := by unfold ecnOn; simp [hon]
    rw [hon', TcpLayerTopDataRfc.proj_append, TcpLayerTopDataGeneralGoReact.urgent_proj,
      List.nil_append,
      show proj (TcpLayerTopDataGeneralGoReact.lossSuffix c c' x.t true : List (Entry Msg)) =
        [.cwndReduced x.t] from rfl] at h0
    cases h0
  cases hon : ecnOn c
  · left
    have hoff' : c.agreed.ecn = .Off := by
      unfold ecnOn at hon; cases h : c.agreed.ecn <;> simp_all
    refine ⟨?_, fun hc => ?_, fun _ => hoff', fun _ => Or.inr hoff'⟩
    · rw [TcpLayerTopDataRfc.proj_append, TcpLayerTopDataGeneralGoReact.urgent_proj, List.nil_append]
      rfl
    have := hc.1
    unfold eceBlock at this
    rw [hon] at this; cases this
  · right
    have hon' : c.agreed.ecn = .On := by
      unfold ecnOn at hon; cases h : c.agreed.ecn <;> simp_all
    have hsig : congestionSignal inc.agreed (entries inc.log ++ Entry.received x m ::
        (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
          [Entry.lossDetected x.t (UInt32.ofNat c.send.una.val),
            Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
              c'.congestion.mss.val⟩])) = true := by
      unfold congestionSignal
      rw [show entries inc.log ++ Entry.received x m ::
          (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
            [Entry.lossDetected x.t (UInt32.ofNat c.send.una.val),
              Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
                c'.congestion.mss.val⟩]) =
          (entries inc.log ++ Entry.received x m ::
            TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n))) ++
            Entry.lossDetected x.t (UInt32.ofNat c.send.una.val) ::
              [Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
                c'.congestion.mss.val⟩] by simp,
        TcpLayerTopDataProcTail.lastTrigger_append_head_react _ _ _ rfl
          (fun e he => by rw [List.mem_singleton] at he; rw [he]; rfl)]
    refine ⟨TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
      [Entry.lossDetected x.t (UInt32.ofNat c.send.una.val),
        Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩], x.t, by cases u <;> rfl, ?_, hsig⟩
    rcases hloss with hthird | ⟨hnf, hrc⟩
    · exact Or.inr (Or.inl ⟨hak, hthird, hon'⟩)
    · exact Or.inr (Or.inr ⟨fun h => hnf h.2, hrc, hon'⟩)


end Tail

section Rows
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem}

/-- `TcpLayerTopCloseArrivePeerFinResidual.peerFin_nonAdv_entered` for any segment the duplicate
stage does not take (`hnodup_cond`: text, or a FIN, or nothing in flight, or a new window): on
an ACK that does not advance, the ACK check takes the SACK entry (`advEntered`) exactly when it
changes the recovery state, and then SEG.ACK is SND.UNA. -/
theorem nonAdv_entered_of_nodup {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hfu : TcpLayerTopRowReads.FastUnaLe c)
    (hnodup_cond : ¬ (sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
      c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
      c.last_rx_ack_window = sg.window))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hle : ack.val ≤ c.send.una.val) :
    (TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack →
      c2.congestion.recovery ≠ c.congestion.recovery ∧ ack = c.send.una) ∧
    (¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack →
      c2.congestion.recovery = c.congestion.recovery) := by
  have hft : HasFourTuple c.state := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨cg, c3, hframe, -, -, hnod, hentry, -⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
      env.cold (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim)
      env.state hgo hlift hle
  have hc3 : c3.recovery = c.congestion.recovery :=
    (congrArg congestion.Congestion.recovery (hnod (fun _ _ => hnodup_cond)).1).trans hframe.recovery_kept
  rcases hentry with ⟨same, -⟩ | ⟨r3, hua, pre, sec, -⟩
  · have hk : c2.congestion.recovery = c.congestion.recovery := by rw [same]; exact hc3
    refine ⟨fun hE => ?_, fun _ => hk⟩
    have hcF : c.congestion.recovery = .Fast := hk.symm.trans hE.1
    exact absurd ⟨hcF, Nat.le_trans hle (hfu hft hcF)⟩ hE.2
  · obtain ⟨enone, -, -, -, efast, -⟩ := id sec
    have hcN : c.congestion.recovery = .None := by rw [← hc3, ← pre.2.2.2.1]; exact enone
    refine ⟨fun _ => ⟨(by rw [efast, hcN]; intro h; cases h), hua⟩, fun hn => absurd ⟨efast, ?_⟩ hn⟩
    rintro ⟨h, -⟩
    rw [hcN] at h
    cases h

end Rows

section Reaction
variable {B E : Type}

/-- The reaction list after the burst of a receive whose ACK does not advance (SEG.ACK at or
below SND.UNA): the SACK entry's loss reaction (`lossSuffix`, `cwndReduced` with ECN on) when the
ACK check takes the entry (`advEntered`), the same-ACK quiet reaction otherwise. -/
def keptReaction (c c2 c' : conn.Conn B E) (ack : U64) (sg : arrive.Seg) (t : Nat) :
    List (Entry Msg) :=
  if TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack then
    TcpLayerTopDataGeneralGoReact.lossSuffix c c' t (ecnOn c)
  else TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t
    (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg))

theorem keptReaction_entered {c c2 c' : conn.Conn B E} {ack : U64} {sg : arrive.Seg} {t : Nat}
    (h : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) :
    keptReaction c c2 c' ack sg t = TcpLayerTopDataGeneralGoReact.lossSuffix c c' t (ecnOn c) := by
  unfold keptReaction; exact ite_eq_left h

theorem keptReaction_quiet {c c2 c' : conn.Conn B E} {ack : U64} {sg : arrive.Seg} {t : Nat}
    (h : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) :
    keptReaction c c2 c' ack sg t = TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t
      (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) := by
  unfold keptReaction; exact ite_eq_right h

theorem keptReaction_loss_una (c c2 c' : conn.Conn B E) (ack : U64) (sg : arrive.Seg)
    (time t : Nat) (y : UInt32) (una : c'.send.una = c.send.una)
    (member : Entry.lossDetected t y ∈ keptReaction c c2 c' ack sg time) :
    y = UInt32.ofNat c'.send.una.val := by
  unfold keptReaction at member
  split at member
  · rw [una]
    exact TcpLayerTopDataGeneralGoReact.lossSuffix_loss_una c c' _ _ member
  · exact False.elim (TcpLayerTopDataGeneralGoSameAckCong.quietReaction_no_loss c c' _ _ t y member)

/-- Every entry of `keptReaction` is a quiet reaction entry. -/
theorem keptReaction_quietReact (c c2 c' : conn.Conn B E) (ack : U64) (sg : arrive.Seg) (t : Nat) :
    ∀ e ∈ keptReaction c c2 c' ack sg t, TcpLayerTopDataGeneralGoSameAckReact.QuietReact e := by
  unfold keptReaction
  split
  · exact TcpLayerTopDataGeneralGoSameAckReact.lossSuffix_quiet c c' t _
  · exact TcpLayerTopDataGeneralGoSameAckReact.quietReaction_quiet c c' t _

/-- Every entry of `keptReaction` is a reaction at `t` and no RTT sample. -/
theorem keptReaction_facts (c c2 c' : conn.Conn B E) (ack : U64) (sg : arrive.Seg) (t : Nat) :
    ∀ e ∈ keptReaction c c2 c' ack sg t,
      (TcpLayerTopDataGeneralGoReact.Reaction e ∧ e.time = t) ∧ e.isRtt = false := by
  intro e he
  have hq := keptReaction_quietReact c c2 c' ack sg t e he
  have htime : e.time = t := by
    unfold keptReaction at he
    split at he
    · exact (TcpLayerTopDataGeneralGoReact.lossSuffix_reaction c c' t _ e he).2
    · exact TcpLayerTopDataGeneralGoSameAckFields.quietReaction_time c c' t _ e he
  refine ⟨⟨TcpLayerTopDataGeneralGoSameAckReact.quietReact_reaction hq, htime⟩, ?_⟩
  rcases hq with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- `keptReaction` carries at most one congestion record. -/
theorem keptReaction_single (c c2 c' : conn.Conn B E) (ack : U64) (sg : arrive.Seg) (t : Nat) :
    ((keptReaction c c2 c' ack sg t).filter Entry.isCongestion).length ≤ 1 := by
  unfold keptReaction
  split
  · unfold TcpLayerTopDataGeneralGoReact.lossSuffix
    cases ecnOn c <;>
      simp [TcpLayerTopDataProcBurst.optEntry, TcpLayerTopDataProcBurst.optCwnd,
        TcpProtoSpec.Entry.isCongestion, List.filter_cons]
  · exact TcpLayerTopCloseArrivePeerFinResidual.quietReaction_single c c' t _

end Reaction

end TcpLayerTopDataArriveOtherGoKeptEntry
