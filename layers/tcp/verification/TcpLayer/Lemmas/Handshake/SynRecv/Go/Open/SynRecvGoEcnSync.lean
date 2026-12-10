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
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Retransmit
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveTextFinBoard
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.AdvEcnWalk
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.EnterSackRecoveryHold
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.Row.AdvEntryEcnSyncRow
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.Row.AdvNoNewOfRow
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoKeep
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoProcRowOk
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoSentBefore
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Row.SynRecvGoTailOut
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.RtoMs

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataProcText (ArriveTextOpenPost)
open TcpLayerTopHandshakeSynRecvGoMatch

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvGoOpen

open TcpLayerTopDataGeneralGoSameAckFields (eceBlock eceGuard eceCut tailEcnCe tailEcnCe_cwr ece_bit)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAdvCong (headEs)
open TcpLayerTopDataProcBurst (optCwnd optEntry)

section Ecn

variable {M B E Rw Ow : Type}

/-! ## `ecn_sync` -/

/-- The SACK entry's marker (`TcpLayerTopDataGeneralGoAdvEcn.SackEntryMark`) on the
processed SYN-RECEIVED row: with ECN on, CWR owed and `reduced_until` at SND.MAX, which
needs data in flight past the ACK (RFC 6675 section 5), so SND.MAX is above SND.UNA + 1. -/
def SynRecvEntryMark {B E : Type} (c c' : conn.Conn B E) : Prop :=
  c.agreed.ecn = .On ∧ c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max ∧
    c.send.una.val + 1 < c.send.max.val

/-- **The ECN state and the retransmission timer the run leaves on the
processed SYN-RECEIVED row.** The ACK stage is `accept_ack` on `synAckedRow`
(`arrive_ack_syn_received_stage`), which keeps the old row's ECN state,
timers, SND.UNA, SND.MAX and agreement, so `accept_ack_ecn_walk` reads it
against the old row: `ece_owed` kept; a `handle_ece` cut (`eceCut`, RFC 3168
section 6.1.2) owes CWR and sets `reduced_until` to SND.MAX, else both kept,
unless the SACK entry leaves its marker (`SynRecvEntryMark`);
the hold is kept, and set by a cut at one segment of window; under the hold
the retransmission timer moved only later and is at least now plus the RTO,
and a held deadline at `seq.FAR` was held at `seq.FAR` on the old row or
allocated saturated (`AckHoldSource`, `accept_ack_sync_hold_source_any`).
The receive tail takes the CE mark and `<CWR>` into `ece_owed`
(`tailEcnCe`) and keeps the rest, the retransmission timer and the RTT state.
The receive premises are `open_tail_shape`'s. -/
theorem synRecv_go_ecn_native
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnot : ¬ inBoard (boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true)
    (ownFin : seg.header.flags.fin = true → c.send.fin = .None ∨ c.send.fin = .Queued)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c')) :
    c'.ecn.ece_owed =
      (if (rxInWin c seg && ce && ecnOn c) = true then true
       else if (TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn &&
           (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr) = true then false
       else c.ecn.ece_owed) ∧
    (eceCut c sg →
      (c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.send) ∨
        SynRecvEntryMark c c') ∧
    (¬ eceCut c sg →
      (c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until) ∨
        SynRecvEntryMark c c') ∧
    (c.ecn.timer_hold = true → c'.ecn.timer_hold = true) ∧
    (eceCut c sg → c.congestion.cwnd.val ≤ c.congestion.mss.val → c'.ecn.timer_hold = true) ∧
    (c'.ecn.timer_hold = true →
      ((c.timers.retransmit ≠ seq.FAR ∨ c.ecn.timer_hold = true) →
        c.timers.retransmit.val ≤ c'.timers.retransmit.val) ∧
      (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c')).val ≤
        c'.timers.retransmit.val) ∧
    TcpLayerTopCloseArriveAckSpec.AckHoldSource c c' := by
  · have hst : c.state = .SynReceived := state
    have connected : HasFourTuple c.state := by rw [hst]; trivial
    have wf0 := wf
    have recvRing := wf0.recv_ring
    have sendRing := wf0.send_ring
    have board := wf0.sack_board
    have hConnected := wf0.connected
    obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, _, shift, _, _, _,
      nxtEdge, _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ :=
      hConnected connected
    have edge : c.recv.edge.val < seq.LIMIT.val := by omega
    have recvLimit := nxtEdge.trans_lt edge
    have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
    have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
    -- The ACK check: `accept_ack` on the row `synAckedRow` makes.
    obtain ⟨ack0, lifted, hout, hle0, hadv0⟩ :=
      TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c sg sack sack_len state (by rw [limit] at unaLimit; exact unaLimit)
        (by rw [limit] at recvLimit; exact recvLimit) shift
    have ackInside : TcpEffect.AckInside c ack0 := by
      by_contra outside
      have := hout outside
      rw [hgo] at this
      cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
    have hin2 : ack0.val ≤ c.incarnation.send.max.val := ackInside.high
    have hin1 : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack0.val :=
      ackInside.window_low
    have advancing : c.incarnation.send.una.val < ack0.val := by
      by_contra h
      have := hle0 ackInside (by omega)
      rw [hgo] at this
      cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
    obtain ⟨echo, cut, quiet, holds, small, timer, -⟩ :=
      TcpLayerTopDataGeneralGoAdvEcn.adv_ecn_walk (bufLaw laws) (runsLaw laws)
        (fun hs => (hs state).elim) sendRing wf0.flight.planning.bounds board issCycle maxLimit congestion
        rttConfig rtt (span_of_room span) recvLimit shift
        (by change c.incarnation.state ≠ .TimeWait; rw [state]; intro no; cases no) issUna hgo lifted advancing hin2
    -- Where a saturated held deadline of `c2` was allocated (`accept_ack` on `synAckedRow`).
    obtain ⟨w, mw, wl1, cm, -, -, -, -, mask, hacc⟩ := hadv0 hin1 hin2 advancing
    have hgo' := hgo
    rw [hacc] at hgo'
    let opened := synAckedRow c w mw wl1 ack0 cm
    have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack0 cm
    have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
      apply (span_of_room span).trans_lt
      simp only [UScalarTy.numBits]
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    have inRange : opened.send.una.val - opened.send.max_window.val ≤ ack0.val ∧
        ack0.val ≤ opened.send.max.val :=
      ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), hin2⟩
    obtain ⟨stepH, c2H, runH, holdH⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_hold_source_any
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack0 inRange
        (by rcases openedState with e | f
            · exact Or.inl e
            · exact Or.inr (Or.inl f))
        mask sendRing
        (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
        (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
    obtain ⟨-, sameH⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo'.symm.trans runH))
    subst sameH
    -- `c2`: its state, receive side and agreement
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, -, -, -, h2agr, -⟩ :=
      synRecv_go_ack_send state wf hgo
    have h2 : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 :=
      (TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_ack_row state wf hgo).1
    -- The receive tail, with or without <FIN>.
    obtain ⟨-, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, -, -, -, -, -, keep, -, -, -, -, hfinal⟩ :=
      TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_tail_out state wf hlo hwnd hruns hroom hnot
        hseg hrst hsyn hack ownFin hverd hrfin hnoKept hbytes hgo hrun
    have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
      rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
      · rw [received]
      · rw [outside]
    obtain ⟨hc5s, -, -, h5rt, -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
        (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
    have shape6 := keep.frame
    unfold TcpLayerTopCloseArriveTextSpec.TailFrame at shape6
    have t_rt := keep.retransmit
    -- `heard` and `note_timestamp` keep the agreement and the ECN state.
    obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c2 c2.now
    rw [hc3] at hc3'
    obtain rfl := TcpLayerArrive.ok_inj hc3'
    have v3 : c3.agreed = c2.agreed ∧ c3.ecn = c2.ecn := by rw [hc3eq]; exact ⟨rfl, rfl⟩
    have v4 : c4.agreed = c3.agreed ∧ c4.ecn = c3.ecn := by
      cases hin : rxInWin c seg
      · rw [hc4b (fun h => by rw [hin] at h; cases h)]; exact ⟨rfl, rfl⟩
      · cases hs : c3.agreed.stamps
        · rw [hc4b (fun _ => hs)]; exact ⟨rfl, rfl⟩
        · obtain ⟨c4', hc4', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec
            (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
            (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
            (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
            (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst) c3 sg
            (by rw [hc3eq]; show c2.recv.next.val < _; rw [h2recv]; exact recvLimit)
          rw [hc4a hin hs] at hc4'
          obtain rfl := TcpLayerArrive.ok_inj hc4'
          revert hform
          cases sg.stamps with
          | none => intro hform; rw [hform]; exact ⟨rfl, rfl⟩
          | some q0 =>
            rcases q0 with ⟨v, e⟩
            rintro ⟨pos, -, hform⟩
            rw [hform]
            split <;> exact ⟨rfl, rfl⟩
    have h4agr : c4.agreed = c2.agreed := v4.1.trans v3.1
    have h4ecn : c4.ecn = c2.ecn := v4.2.trans v3.2
    have htail4 : TcpLayerTopDataGeneralGo.tailEcn c4 sg = TcpLayerTopDataGeneralGo.tailEcn c2 sg := by
      unfold TcpLayerTopDataGeneralGo.tailEcn; rw [h4agr, h4ecn]
    -- The CE and `<CWR>` steps.
    have v5 : c5.ecn = tailEcnCe c2 sg (rxInWin c seg && ce) := by
      by_cases hce : rxInWin c seg = true ∧ ce = true ∧ c4.agreed.ecn = .On
      · obtain ⟨mask5, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
        rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5
        obtain rfl := TcpLayerArrive.ok_inj hm5
        have hb : ((rxInWin c seg && ce) && ecnOn c2) = true := by
          have h2e := hce.2.2
          rw [h4agr] at h2e
          simp [ecnOn, hce.1, hce.2.1, h2e]
        unfold tailEcnCe
        simp only [hb, ↓reduceIte, htail4]
      · have hoff : rxInWin c seg = true → ce = true → c4.agreed.ecn = .Off := by
          intro hin hc
          cases he : c4.agreed.ecn
          · rfl
          · exact absurd ⟨hin, hc, he⟩ hce
        rw [hc5b hoff]
        have hb : ((rxInWin c seg && ce) && ecnOn c2) = false := by
          cases hin : rxInWin c seg
          · rfl
          · cases hc : ce
            · rfl
            · have := hoff hin hc
              rw [h4agr] at this
              simp [ecnOn, this]
        unfold tailEcnCe
        simp only [hb, Bool.false_eq_true, ↓reduceIte, htail4]
    obtain ⟨tc1, tc2, tc3, tc4⟩ := tailEcnCe_cwr c2 sg (rxInWin c seg && ce)
    have e_ecn : c'.ecn = tailEcnCe c2 sg (rxInWin c seg && ce) := by
      have e : c'.ecn = c5.ecn := by rw [hc', shape6]
      rw [e, v5]
    have e_rt : c'.timers.retransmit = c2.timers.retransmit := by
      have e : c'.timers.retransmit = c6.timers.retransmit := by rw [hc']
      rw [e, t_rt, h5rt]
    have e_rtt : c'.rtt = c2.rtt := by rw [hc', shape6, hc5s]
    have echo' : c2.ecn.ece_owed = c.ecn.ece_owed := echo
    have entry_mark : TcpLayerTopDataGeneralGoAdvEcn.SackEntryMark c c2 ack0 →
        SynRecvEntryMark c c' := by
      intro hm
      have h1 : c.send.una.val < ack0.val := advancing
      have h2 : ack0.val < c.send.max.val := hm.2.1
      refine ⟨hm.2.2.1, ?_, ?_, by omega⟩
      · rw [e_ecn, tc1]; exact hm.2.2.2.1
      · rw [e_ecn, tc2]; exact hm.2.2.2.2
    have hon : ecnOn c2 = ecnOn c := by unfold ecnOn; rw [h2agr]
    refine ⟨?_, fun hc => ?_, fun hc => ?_, fun h => ?_, fun hc hcw => ?_, fun hh => ?_,
      fun hh hfar => ?_⟩
    · rw [e_ecn, tc4, echo', hon, h2agr]
    · rcases cut hc with ⟨a1, a2⟩ | hm
      · left
        rw [e_ecn]
        exact ⟨tc1.trans a1, tc2.trans a2⟩
      · right
        exact entry_mark hm
    · rcases quiet hc with ⟨a1, a2⟩ | hm
      · left
        rw [e_ecn]
        exact ⟨tc1.trans a1, tc2.trans a2⟩
      · right
        exact entry_mark hm
    · rw [e_ecn]
      exact tc3.trans (holds h)
    · rw [e_ecn]
      exact tc3.trans (small hc hcw)
    · have h2nt : c2.state ≠ .TimeWait := by
        rcases h2 with e | e | e <;> rw [e] <;> intro h <;> cases h
      have hh2 : c2.ecn.timer_hold = true := by
        rw [e_ecn] at hh
        rw [← tc3]
        exact hh
      have hrto : TcpEffect.rtoMs c' = TcpEffect.rtoMs c2 := by
        simp only [TcpEffect.rtoMs, conn.Conn.rtt] at e_rtt ⊢; rw [e_rtt]
      obtain ⟨m1, m2⟩ := timer h2nt hh2
      rw [e_rt, hrto]
      exact ⟨m1, m2⟩
    · have h2nt : c2.state ≠ .TimeWait := by
        rcases h2 with e | e | e <;> rw [e] <;> intro h <;> cases h
      have h2nc : c2.state ≠ .Closed := by
        rcases h2 with e | e | e <;> rw [e] <;> intro h <;> cases h
      have hh2 : c2.ecn.timer_hold = true := by
        rw [e_ecn] at hh
        rw [← tc3]
        exact hh
      have e_now : c'.now = c2.now := by rw [hc', shape6, hc5s]
      rw [e_rt] at hfar
      rcases holdH h2nc h2nt hh2 hfar with src | alloc
      · exact Or.inl src
      · right
        rw [e_now, e_rtt]
        exact alloc

#print axioms synRecv_go_ecn_native

/-- **`EcnHoldClock` of the processed SYN-RECEIVED row** (the `ecn_hold_clock`
clause of `ProcRowOk`): a held, saturated retransmission deadline of the
processed row was held and saturated on the old row `c`, or allocated
saturated (`synRecv_go_ecn_native`'s hold source); either way the host clock
is in the upper half of its range (`TcpLayerTopDataGeneralGo.ack_hold_source_at_host`:
the old row's `EcnHoldClock` at the old clock, or an RTO of at most 60 s).
`prior` is the old row's clause at the old clock `clk`, `hrto` and `hrto'`
the old and the processed row's RTO bounds, `hclk` and `hnow` the clocks. -/
theorem synRecv_go_ecn_hold_clock
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E} {clk clk' : U64}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnot : ¬ inBoard (boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    (prior : EcnHoldClock c clk)
    (hrto : c.rtt.rto.val ≤ 60000) (hrto' : c'.rtt.rto.val ≤ 60000)
    (hclk : clk.val ≤ clk'.val) (hnow : c.now.val ≤ clk'.val) :
    EcnHoldClock c' clk' := by
  have hst : c.state = .SynReceived := state
  have src := (synRecv_go_ecn_native state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack
    (fun _ => hfin0) hverd hrfin hnoKept hbytes hgo hrun).2.2.2.2.2.2
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack (fun _ => hfin0) hverd hrfin
    hnoKept hbytes hgo hrun
  exact TcpLayerTopDataGeneralGo.ack_hold_source_at_host src prior (by rw [hst]; trivial)
    (by rw [hst]; intro h; cases h) hrto hrto' hclk hnow (by rw [k.now]; exact hnow)

#print axioms synRecv_go_ecn_hold_clock

/-- A SYN-RECEIVED row whose SYN,ACK has gone out (ISS < SND.MAX) has sent no
FIN (RFC 9293 section 3.10.4: CLOSE in SYN-RECEIVED moves to FIN-WAIT-1): the
log is in SYN-RECEIVED (`phase_eq`), which holds no FIN of ours
(`ourFinSeq = none`), so the row's FIN is not sent (`fin_sent_iff`) and its
data end (`TcpLayerTier1.eceDataEnd`) is SND.MAX, past ISS. -/
theorem synRecv_go_iss_lt_dataEnd {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {nm : Nat} {l : List (CallsEv Msg)} {c : conn.Conn B E} {inc : Inc Msg}
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (state : c.incarnation.state = .SynReceived)
    (hlt : c.send.iss.val < c.send.max.val) :
    c.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd c.send).val := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hph : phase inc.agreed inc.proto = .synReceived := by
    have h := hm.phase_eq
    unfold rowPhase at h
    rw [hst] at h
    exact h
  have hnone : ourFinSeq inc.proto = none := by
    have hps := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph
    cases h : ourFinSeq inc.proto with
    | none => rfl
    | some f =>
      unfold phase at hph
      rw [hps, h] at hph
      simp at hph
  have hns : ∀ x, c.send.fin ≠ conn.Fin.Sent x := by
    intro x hx
    have h := (hm.fin_sent_iff hft).1 x hx
    rw [hnone] at h
    cases h
  rw [TcpLayerTier1.eceDataEnd_of_not_sent hns]
  omega

open TcpLayerTopDataGeneralGoAdvEcnRow (adv_ecn_sync_row headEs_advQuiet) in
/-- **`ecn_sync` of the processed SYN-RECEIVED row**, for the record's new log
`inc.log ++ .received x m :: (headEs t optRtt optUrg ++ [.congestion t cv] ++
optCwnd (decide (eceCut c sg)) t)`: the receive, its RTT sample and urgent
report, the first congestion record, and `cwndReduced` exactly on a
`handle_ece` cut (RFC 3168 section 6.1.2). `adv_ecn_sync_row` on the run's
ECN facts (`synRecv_go_ecn_native`); the old log holds no congestion record
(`congestionNow_none_of_not_established`: it is not established). Premises
beyond the run's: `hcex` the CE mark the decision honors, `hoff` a row with
ECN off owes no ECN-Echo, `hmay` a cut answers an ECN-Echo on a connection
that may mark (RFC 3168 section 6.1.1), `hrto'` the processed row's
`rto_sync`. -/
theorem synRecv_go_ecn_sync
{cookie : Bool}    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {net : Network}
    {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState}
    {offer : Nat → List (Option Bool)} {handed : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened offer handed (cookie := inc.own.any Ev.isRebuilt))
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : TcpLayerTopHandshakeSynRecvClassifyEnv.SynRecvEnv (bufLaw laws) (runsLaw laws) c
      inc.agreed inc.proto rs)
    (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnot : ¬ inBoard (boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat} {cv : CongestionVars}
    (hxseg : x.seg = seg) (hact : x.d.action = .process) (hxt : x.t = c.now.val)
    (hcex : x.d.ceHonored = (rxInWin c seg && ce && ecnOn c))
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hmay : eceCut c sg → ecnMayMark inc.proto = true)
    (hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t cv] ++ optCwnd (decide (eceCut c sg)) t))).rto ≤
        (c'.rtt.rto.val : Rat)) :
    Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t cv] ++ optCwnd (decide (eceCut c sg)) t))) := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hntw : c.state ≠ .TimeWait := by rw [hst]; intro h; cases h
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack (fun _ => env.fin) hverd hrfin
    hnoKept hbytes hgo hrun
  obtain ⟨n1, n2, n3, n4, n5, n6, -⟩ :=
    synRecv_go_ecn_native state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack (fun _ => env.fin)
      hverd hrfin hnoKept hbytes hgo hrun
  have hsynx : x.seg.header.flags.syn = false := by rw [hxseg]; exact hsyn
  have hfl : x.seg.header.flags = Flags.ofNat sg.flags.val := by rw [hxseg]; exact hseg.flags
  -- the old log has no congestion record: it is not established (SND.UNA = ISS)
  have hui := env.una_iss
  have hiss_max : c.send.iss.val < c.send.max.val := by
    have := k.una_gt; have := k.una_le; have := congrArg UScalar.val k.max
    have := congrArg UScalar.val hui
    omega
  have hnest : established inc.agreed inc.proto = false := by
    have hsa := (hm.snd_sync hft hiss_max).2.2.2.1
    unfold established
    rw [hsa, hui]
    simp
  have hnoCong : congestionNow (entries inc.log) = none := by
    have h := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
      htr.congestion_records hnest (entries inc.log).length
    rwa [List.take_length] at h
  have hb : TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn = ecnOn c := by
    unfold TcpLayerTopDataGeneralGo.ecnB ecnOn; rfl
  have hsat : (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c')).val =
      min (c.now.val + c'.rtt.rto.val) seq.FAR.val := by
    rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far,
      TcpEffect.rtoMs_val]
    by_cases fits : c'.rtt.rto.val ≤ seq.FAR.val
    · rw [Nat.min_eq_left fits]
    · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge fits)),
        Nat.min_eq_right (Nat.le_add_left _ _), Nat.min_eq_right
          (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge fits)) (Nat.le_add_left _ _))]
  have hcut_of : x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      ¬ TcpLayerTopDataGeneralGoSameAckFields.eceGuard c →
      eceCut c sg := by
    intro hece hon hng
    refine ⟨?_, hng⟩
    unfold eceBlock ecnOn
    rw [hon, ece_bit, ← hfl]
    simp [hece]
  have hsig : eceCut c sg → congestionSignal inc.agreed
      (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t cv])) = true := fun hc =>
    TcpLayerTopDataGeneralGoAdvEcn.ece_cut_signal hfl hact (headEs_advQuiet t optRtt optUrg cv) hc
      (hmay hc)
  refine adv_ecn_sync_row hm hft hntw (Or.inr hnoCong) hact hsynx env.snd_una huna' hxt
    (headEs_advQuiet t optRtt optUrg cv) k.agreed (Nat.le_of_lt k.una_gt) ?_ k.max k.fin
    (by
      apply Nat.lt_of_le_of_lt env.send_iss_una
      rw [← k.max]
      exact k.una_gt.trans_le k.una_le)
    ?_ hoff ?_ ?_ ?_ hrto' ?_ k.iss
    (by rcases k.state with (h0 | h0 | h0) | ⟨-, h0 | h0⟩ <;> rw [h0] <;> intro h1 <;> cases h1)
    (fun _ => synRecv_go_iss_lt_dataEnd hm state hiss_max)
    (fun _ => TcpLayerTopDataGeneralGoAdvEcnRow.adv_noNew_reduction inc.agreed (entries inc.log)
      x m t optRtt optUrg cv (fun pc hpc => by rw [hnoCong] at hpc; cases hpc))
  · -- SND.UNA moves by the SYN alone
    have := k.una_le; have := congrArg UScalar.val k.max
    have := congrArg UScalar.val hui
    omega
  · -- ECN-Echo owed
    rw [n1, hcex, hfl, hb]
  · -- CWR owed and the reduction window: no SACK entry, as SND.MAX ≤ ISS + 1 = SND.UNA + 1
    have noMark : ¬ SynRecvEntryMark c c' := by
      intro hm
      have := hm.2.2.2
      have := congrArg UScalar.val hui
      omega
    by_cases hc : eceCut c sg
    · right
      obtain ⟨a1, a2⟩ := (n2 hc).resolve_right noMark
      exact ⟨decide_eq_true hc, a1, a2, hsig hc⟩
    · left
      obtain ⟨a1, a2⟩ := (n3 hc).resolve_right noMark
      exact ⟨decide_eq_false hc, a1, a2⟩
  · -- the hold kept
    exact n4
  · -- the timer under the hold moved only later
    intro _ h
    exact (n6 (n4 h)).1 (Or.inr h)
  · -- an ECN-Echo at one segment of window sets the hold and resets the timer
    intro _ hece hon hng hcw
    have hh2 := n5 (hcut_of hece hon hng) hcw
    refine ⟨hh2, ?_⟩
    have hr := (n6 hh2).2
    rw [hsat] at hr
    exact_mod_cast hr

#print axioms synRecv_go_ecn_sync

end Ecn

section Fields

variable {M B E Rw Ow : Type}

/-! ## `SynRecvGoOpenFields` -/

/-- The receive's own entries, in the order the log step writes them
(`burstEs`), are its RTT sample and urgent report, the congestion record, and
`cwndReduced` on a window cut. -/
theorem burstEs_cv (t : Nat) (optRtt optUrg : Option Nat) (cv : CongestionVars) (b : Bool) :
    TcpLayerTopDataGeneralGoAdvReact.burstEs t optRtt optUrg (some cv) b ++ [] =
      headEs t optRtt optUrg ++ [Entry.congestion t cv] ++ optCwnd b t := by
  simp [TcpLayerTopDataGeneralGoAdvReact.burstEs, headEs, optEntry, optCwnd]

end Fields
end TcpLayerTopHandshakeSynRecvGoOpen
