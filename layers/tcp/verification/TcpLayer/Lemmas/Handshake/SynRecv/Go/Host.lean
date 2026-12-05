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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Retransmit
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.PeerFin.GoRow
import TcpLayer.Lemmas.Close.Arrive.PeerFin.GoRow.Walk
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Open.Total
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.Text.Fin.TextFinAccept
import TcpLayer.Lemmas.Data.General.Go.Text.Fin.TextFinZeroQueue
import TcpLayer.Lemmas.Data.General.Go.Text.Fin.TextOpenQueue
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Go.Text.Zero
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Text.ArriveTextNofinOpenBytesSpec
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinWait1FinUnackedOfGo
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Handshake.SynRecv.ProcGo.AcceptAckSynAckedGo
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Scoreboard

/-! # The urgent report and the host-step clauses of the processed SYN-RECEIVED row (`TcpLayerTopHandshakeSynRecvGoHost`)

RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE: "If SND.UNA <
SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue processing";
sixth check, ESTABLISHED STATE: "If the URG bit is set, RCV.UP <-
max(RCV.UP,SEG.UP), and signal the user that the remote side has urgent data
if the urgent pointer (RCV.UP) is in advance of the data consumed".

The host-step clauses (generation, ends, not CLOSED or LISTEN, the clock,
the deferred cold bit, the negative advice owed) and the processed row's
reports, for any segment past the ACK check, with or without <FIN>:

* `synRecv_ack_go`: the ACK stage answers `Go` and keeps them, the receiving
  side and the reports;
* `synRecv_go_host`: the whole run keeps the host fields and leaves a
  synchronized state (`TcpLayerTopCloseArrivePeerFinGoRow.arrive_text_host`;
  the text stage keeps RCV.NXT at most the receive edge, so its closing
  `reset` does not run); its reports are the row's with the urgent report set
  (`UrgentSet`) when the run's report `urgentReport` is `some n`, and the
  row's when it is `none`, and the remaining count is RCV.UP less the octets
  consumed (`note_urgent`, `arrive_note_urgent_exact_spec`), which
  `TcpLayerTopDataGeneralGo.go_urgent_report_log` reads against the log.

The decision's queue, which queues the positions the processed row holds and
the FIN it keeps (`synRecv_go_queue`, `ReceiveQueueOk`), for any segment past
the ACK check, on the text stage of `open_tail_shape_any`: for an acceptable
segment, `TcpLayerTopDataGeneralGoTextFin.text_open_queue` (no <FIN>) or
`text_fin_queue` (<FIN>); for one the zero-window allowance lets through,
`TcpLayerTopDataGeneralGoTextZero.text_open_zero_window` (no <FIN>; the text
stage keeps no FIN, `arrive_text_nofin_open_bytes_with_fin_frame`) or
`text_fin_zero_queue` (<FIN>).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvGoHost

/-! ## The host fields for any segment past the ACK check -/

open TcpLayerTopCloseArriveTextSpec (TextHostFrame)
open TcpLayerTopCloseArrivePeerFinGoRow (Synced)

/-- **The ACK stage of a SYN-RECEIVED row whose ACK passes SND.UNA** (RFC 9293
section 3.10.7.4, fifth check, SYN-RECEIVED STATE: "If SND.UNA < SEG.ACK =<
SND.NXT, then enter ESTABLISHED state"): `arrive_ack_with` is `accept_ack` on
the row `synAckedRow` makes
(`TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage`), which
answers `Go` (`TcpLayerTopHandshakeSynRecvProcGo.accept_ack_synAcked_go`)
with a row in ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 that keeps the host
fields (`TextHostFrame`) and the receiving side, its cold mask sound. It
reads no FIN and no verdict. -/
theorem synRecv_ack_go {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    {sg : arrive.Seg} (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (ackMax : ack.val ≤ c.send.max.val)
    (ackLow : c.send.una.val - c.send.max_window.val ≤ ack.val) :
    ∃ c2 : conn.Conn B E,
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) ∧
      TextHostFrame c c2 ∧ ColdMaskSound c2 ∧
      (c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2) ∧
      c2.recv = c.recv ∧ c2.recv_cold = c.recv_cold ∧ c2.reports = c.reports := by
  have hst : c.state = .SynReceived := state
  have connected : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨_, sendRing, _, _, _, _, board, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, _, shift, _, _, _,
    nxtEdge, _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ :=
    hConnected connected
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨ack0, hlift0, -, -, hadv0⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg sack sack_len state (by rw [limit] at unaLimit; exact unaLimit)
      (by rw [limit] at recvLimit; exact recvLimit) shift
  -- The ACK the stage lifts is the run's.
  have e0 : ack0 = ack := TcpLayerArrive.ok_inj (hlift0.symm.trans hlift)
  rw [e0] at hadv0
  obtain ⟨w, mw, wl1, cm, -, -, -, cmDef, mask, hacc⟩ := hadv0 ackLow ackMax advancing
  let opened := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow c w mw wl1 ack cm
  have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
  have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
    apply (span_of_room span).trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have inRange : opened.send.una.val - opened.send.max_window.val ≤ ack.val ∧
      ack.val ≤ opened.send.max.val :=
    ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), ackMax⟩
  obtain ⟨step', next', run', core, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_retransmit_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack inRange
      (by rcases openedState with e | f
          · exact Or.inl e
          · exact Or.inr (Or.inl f))
      mask sendRing board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  -- `accept_ack` on the opened row answers `Go`.
  have goStep : step' = .Go :=
    TcpLayerTopHandshakeSynRecvProcGo.accept_ack_synAcked_go (mem := mem) c state wf sg sack
      sack_len w mw wl1 ack cm advancing ackMax mask run'
  subst goStep
  have inRangeFacts := core
  have sound2 := inRangeFacts.cold_mask_sound
  have deferred2 := inRangeFacts.deferred_mask
  have recv2 := inRangeFacts.recv_kept
  have now2 := inRangeFacts.clock_kept
  have ends2 := inRangeFacts.ends_kept
  have gen2 := inRangeFacts.generation_kept
  have cold2 := inRangeFacts.recv_cold_kept
  have advice2 := inRangeFacts.negative_advice_kept
  have afterAck := inRangeFacts.fin_transition
  dsimp only at afterAck
  have state2 : next'.state = .Established ∨ next'.state = .FinWait1 ∨
      next'.state = .FinWait2 := by
    cases done : (match opened.send.fin with
        | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
        | _ => false) with
    | false =>
      obtain ⟨-, hs, -⟩ := afterAck.1 done
      rw [hs]
      rcases openedState with e | f
      · exact Or.inl e
      · exact Or.inr (Or.inl f)
    | true =>
      rcases openedState with established | waiting
      · obtain ⟨-, hs, -⟩ := (afterAck.2 done).2.2.2 (by rw [established]; nofun)
          (by rw [established]; nofun) (by rw [established]; nofun)
        rw [hs]; exact Or.inl established
      · obtain ⟨-, hs, -⟩ := (afterAck.2 done).1 waiting
        rw [hs]; exact Or.inr (Or.inr rfl)
  -- The deferred cold bit: `synAckedRow`'s refreshed mask keeps it, and `accept_ack` on a
  -- row that stays open keeps the opened row's.
  have def2 : (next'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [deferred2]
    have hncl : next'.state ≠ .Closed := by
      rcases state2 with h | h | h <;> rw [h] <;> intro h' <;> cases h'
    cases h2s : next'.state with
    | Closed => exact absurd h2s hncl
    | _ => exact cmDef
  -- The reports: `accept_ack` keeps the opened row's in every case that answers `Go`, and
  -- `synAckedRow` keeps the row's.
  have rep2 : next'.reports = c.reports := by
    cases done : (match opened.send.fin with
        | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
        | _ => false) with
    | false => exact (afterAck.1 done).2.2.2.2.1
    | true =>
      rcases openedState with established | waiting
      · exact ((afterAck.2 done).2.2.2 (by rw [established]; nofun)
          (by rw [established]; nofun) (by rw [established]; nofun)).2.2.2.2.1
      · exact ((afterAck.2 done).1 waiting).2.2.2.2.2.1
  exact ⟨next', by rw [hacc]; exact run', ⟨gen2, ends2, now2, advice2, def2⟩, sound2, state2,
    recv2, cold2, rep2⟩

#print axioms synRecv_ack_go

/-- **The host fields of the processed SYN-RECEIVED row past the ACK check**, for
any segment the first check lets through (`GoVerdict`: acceptable, or the
zero-window allowance) without <RST> or <SYN>, with <ACK> past SND.UNA, with
or without <FIN> (RFC 9293 section 3.10.7.4): the ACK stage keeps them
(`synRecv_ack_go`); the steps up to the text stage keep them
(`TcpLayerTopDataGeneralOpenBranch.aogw_ack_with_text`); the text stage keeps
them and leaves a synchronized state
(`TcpLayerTopCloseArrivePeerFinGoRow.arrive_text_host`), since it keeps RCV.NXT
at most the receive edge, below `seq.LIMIT`
(`TcpLayerTopCloseArriveTextSpec.arrive_text_open_total_timer_spec`), so its
closing `reset` does not run. The processed row is therefore neither CLOSED
nor LISTEN. -/
theorem synRecv_go_host {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (ackMax : ack.val ≤ c.send.max.val)
    (ackLow : c.send.una.val - c.send.max_window.val ≤ ack.val)
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c')) :
    TextHostFrame c c' ∧ c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧
      (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = none → c'.reports = c.reports) ∧
      (∀ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n →
        TcpLayerTopDataGeneralGo.UrgentSet c.reports c'.reports n) ∧
      (TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = true →
        c'.reports.urgent_remaining.val =
          max c.recv.urgent.val
            (TcpLayerAcceptable.lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)) -
            (c.recv.next.val - c.recv_buffer.len.val)) := by
  have hst : c.state = .SynReceived := state
  have connected : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨recvRing, _, _, _, _, _, _, hruns, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, irsCycle, irsNext, nxtEdge, hwnd, _, edgeLimit, _⟩ :=
    hConnected connected
  have cyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; decide
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have hlo : 4294967296 ≤ c.recv.next.val := by rw [← cyc]; exact irsCycle.trans irsNext
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit : c.recv.next.val < seq.LIMIT.val := nxtEdge.trans_lt edge
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have h := recvLimit
    rw [limit] at h
    exact h
  -- The flags as the run reads them.
  have hfl : seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  -- The checks before the SYN check passed (`GoVerdict`).
  have hv : rxVerd c seg = .accept ∨ rxVerd c seg = .outsideWindow := by
    rcases hverd with h0 | h0
    · exact Or.inl h0
    · exact Or.inr h0.1
  have hmiss : rxMissing c seg = false := by
    cases h0 : rxMissing c seg
    · rfl
    · rcases hv with hv | hv <;> simp [rxVerd, h0] at hv
  have hrej : rxPawsRej c seg = false := by
    cases h0 : rxPawsRej c seg
    · rfl
    · rcases hv with hv | hv <;> simp [rxVerd, hmiss, h0] at hv
  have hm' : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false := by
    rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : TcpLayerTopDataGeneralOpenBranch.pawsRejects c sg = false := by
    rw [pawsRejects_eq c hseg]; exact hrej
  have hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg := by
    refine ⟨hp', fun L W isAcc ls hL hW hacc hls => ?_⟩
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rcases hverd with h0 | ⟨-, hw0, hseq⟩
    · have hin : rxInWin c seg = true := by
        cases h1 : rxInWin c seg
        · simp [rxVerd, hmiss, hrej, h1] at h0
        · rfl
      left
      rw [acceptable_eq c hseg hlo hB2 hwnd L W isAcc hL hWv hacc]
      exact hin
    · right
      exact (zeroWindowAllow_iff c hseg hlo hB2 W ls hWv hls).mpr ⟨hw0, hsyn, hseq⟩
  -- The ACK stage.
  obtain ⟨c2, hgo, host2, sound2, state2, recv2, cold2, rep2⟩ :=
    synRecv_ack_go state wf sack sack_len hlift advancing ackMax ackLow
  have storage := TcpLayerArrive.arrive_ack_with_go_receive_storage
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c c2 sg sack sack_len hgo
  have finKept := TcpLayerArrive.arrive_ack_with_go_early_fin
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c c2 sg sack sack_len hgo
  have hunsent := TcpLayerSackEcn.syn_ack_unsent_false_of_ack_go
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c c2 sg sack sack_len hgo
  -- The rest of the run: the steps up to the text stage, the text stage, the final row.
  obtain ⟨step', c2', ackRun', -, tail⟩ :=
    TcpLayerTopDataGeneralOpenBranch.aogw_ack_with_text
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg bytes sack sack_len ce reply c' c hrun hr' hunsent hm' hpass ⟨hsyn', rfl⟩ hack'
  rw [hgo] at ackRun'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj ackRun')
  obtain ⟨-, -, input, output, textRun, -, -, -, entered, finalState, -, finalRecv, -, -,
    finalFields, finalHost, -, -⟩ := tail rfl
  obtain ⟨-, -, -, inRecv, inState, inBuf, inEarly, inFields, inHost, inSound⟩ :=
    entered (by rw [recv2]; exact recvLimit)
  have inRecvC : input.recv = c.recv := inRecv.trans recv2
  have inBufC : input.recv_buffer = c.recv_buffer := inBuf.trans storage.1
  have inEarlyC : input.early = c.early := inEarly.trans storage.2
  have inFin : input.recv_cold.early_fin = c.recv_cold.early_fin :=
    (congrArg (fun z => z.1.1) inFields).trans finKept
  have inOpen : input.state = .Established ∨ input.state = .FinWait1 ∨
      input.state = .FinWait2 := by
    rw [inState]; exact state2
  have hskip : ∀ pos : U64, seq.lift_seq input.recv.next sg.seq = ok pos →
      input.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits := by
    intro pos liftRun
    have hb : input.recv.next.val < 2 ^ 62 := by rw [inRecvC]; exact hB2
    obtain ⟨actual, liftedRun, value⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec input.recv.next sg.seq hb)
    rw [liftRun] at liftedRun
    obtain rfl := TcpLayerArrive.ok_inj liftedRun
    have size : 2147483648 < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at value
    split at value <;> omega
  have noKeptIn : ¬ TcpLayerArrive.KeptFin input := by
    change ¬ (input.recv.next.val ≤ input.recv_cold.early_fin.val ∧
      input.recv_cold.early_fin.val < input.recv.edge.val)
    rw [inRecvC, inFin]
    exact hnoKept
  -- The text stage keeps RCV.NXT at most the receive edge, below `seq.LIMIT`.
  obtain ⟨output', textRun', -, -, -, -, -, -, -, bounds, -⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_open_total_timer_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) input sg bytes inOpen
      (by rw [inRecvC]; exact hrfin) (inSound.1 sound2) (by rw [inBufC]; exact recvRing)
      (by rw [inEarlyC, inRecvC, inBufC]; exact hruns) (by rw [inRecvC]; exact nxtEdge)
      (by rw [inRecvC]; exact recvLimit) (by rw [inRecvC]; exact edge) hbytes hskip noKeptIn
      (by have := hseg.text_le; omega)
  rw [textRun] at textRun'
  obtain rfl := TcpLayerArrive.ok_inj textRun'
  have goodIn : Synced input.state = true := by
    rcases inOpen with h | h | h <;> simp [h, Synced]
  obtain ⟨textHost, goodOut, -, -⟩ :=
    TcpLayerTopCloseArrivePeerFinGoRow.arrive_text_host
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      textRun goodIn bounds.1
  have goodFinal : Synced c'.state = true := by rw [finalState]; exact goodOut
  obtain ⟨ncl, nls, -⟩ := TcpLayerTopCloseArrivePeerFinGoRow.synced_ne goodFinal
  -- The reports (RFC 9293 section 3.10.7.4, sixth check): the steps before the text stage
  -- keep the row's, the text stage queues the urgent report exactly when `note_urgent`
  -- signals (`urgentNotify`, read on the text stage's input, whose receiving side, receive
  -- buffer and urgent signal are the row's), and the final row keeps the text stage's.
  have inRep : input.reports = c.reports := (congrArg Prod.snd inFields).trans rep2
  have inSig : input.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled :=
    (congrArg (fun z => z.1.2.1) inFields).trans (congrArg conn.RecvCold.urgent_signaled cold2)
  have outRep : c'.reports = output.reports := congrArg Prod.snd finalFields
  have inFin : input.recv.fin = false := by rw [inRecvC]; exact hrfin
  have notifyEq : TcpLayerTopDataGeneralGoTextUrg.urgentNotify input sg =
      TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg := by
    simp only [TcpLayerTopDataGeneralGoTextUrg.urgentNotify, inRecvC, inBufC, inSig]
  obtain ⟨textSet, textKeep⟩ :=
    TcpLayerTopCloseArrivePeerFinGoRow.arrive_text_reports
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      textRun bounds.1 inFin inOpen
      (by rw [inBufC]; have := recvRing.1; have := recvRing.2.1; omega) (by rw [inRecvC]; exact hB2)
  rw [notifyEq, inRecvC, inBufC, inRep, ← outRep] at textSet
  rw [notifyEq, inRep, ← outRep] at textKeep
  obtain ⟨hnone, hsome⟩ :=
    TcpLayerTopCloseArrivePeerFinGoRow.urgentReport_reports (fun ht => (textSet ht).1) textKeep
  exact ⟨((host2.trans inHost).trans textHost).trans finalHost, ncl, nls, hnone, hsome,
    fun ht => (textSet ht).2⟩

#print axioms synRecv_go_host

/-! ## The decision's queue for any segment past the ACK check -/

open TcpLayerTopDataGeneralGoTextSpec (RcvSyncAt RecvEarlyAt)
open TcpLayerTopDataRunsMem (boardSeqs)

/-- **The decision's queue of a SYN-RECEIVED arrival past the ACK check** (see
the module comment): the decision queuing the positions the processed row
holds and the FIN it keeps meets `ReceiveQueueOk`, with or without <FIN>.
`hest1` is `synRecv_go_established`. -/
theorem synRecv_go_queue {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hph : phase inc.agreed inc.proto = .synReceived)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (ackMax : ack.val ≤ c.send.max.val)
    (ackLow : c.send.una.val - c.send.max_window.val ≤ ack.val)
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    -- the record's new last log
    {x : Rx}
    (hxseg : x.seg = seg)
    (hact : x.d.action = .process) (hacc : x.d.verdict = rxVerd c seg)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hrwnd : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (hq : x.d.queued = boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
      (keptPeerFin c').toList)
    (hest1 : established inc.agreed (inc.proto ++ [.received x]) = true) :
    ReceiveQueueOk inc.agreed inc.proto x := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hst]; intro h0; cases h0
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨recvRing, _, _, _, _, _, _, hruns, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, irsCycle, irsNext, nxtEdge, hwnd, _, edgeLimit,
    _, _, _, _, _, _, _, _, _, _, _, hroom, _⟩ := hConnected hft
  have cyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; decide
  have hlo : 4294967296 ≤ c.recv.next.val := by rw [← cyc]; exact irsCycle.trans irsNext
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit : c.recv.next.val < seq.LIMIT.val := nxtEdge.trans_lt edge
  -- No run starts at RCV.NXT (`early_above_next`).
  have hnot : ¬ inBoard (boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  -- The ACK stage, then the receive tail.
  obtain ⟨c2, hgo, -, sound2, state2, recv2, cold2, -⟩ :=
    synRecv_ack_go state wf sack sack_len hlift advancing ackMax ackLow
  obtain ⟨-, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, h5st, h5recv, h5buf, h5early, h5fin,
    hc6, postF, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape_any (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge edge hnot hseg hrst hsyn hack hverd hrfin
      hbytes hgo hrun state2 recv2 (fun _ => sound2)
  have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
    rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
    · rw [received]
    · rw [outside]
  have keptEq : keptPeerFin c' = keptPeerFin c6 := (congrArg keptPeerFin hc').trans rfl
  have hst5 : c5.state = .Established ∨ c5.state = .FinWait1 ∨ c5.state = .FinWait2 := by
    rw [h5st]; exact state2
  have noKept5 : ¬ TcpLayerArrive.KeptFin c5 := by
    change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
      c5.recv_cold.early_fin.val < c5.recv.edge.val)
    rw [h5recv, h5fin]
    exact hnoKept
  have hmin : min c.recv.edge.val
      (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  have hrunsE := hruns
  rw [hmin] at hrunsE
  -- The text stage's input `c5`: its cold mask sound, its receive clauses the row's.
  obtain ⟨-, hcold5, -, -, -, -, -, -, h5sound, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [recv2]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
  have hcms5 : ColdMaskSound c5 := h5sound sound2
  have hu5 : c5.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled := by rw [hcold5, cold2]
  have hcons5 : c5.recv_cold.consumed = c.recv_cold.consumed := by rw [hcold5, cold2]
  have hcg := TcpLayerTopDataGeneralGo.rx_clauses_congr (bufLaw laws) (runsLaw laws) h5recv hu5
    hcons5 h5fin h5buf h5early inc.agreed inc.proto (receivedStream (entries inc.log)).length
  have hrcv5 : RcvSyncAt (runsLaw laws) c5 inc.agreed inc.proto := hcg.1.mpr (hm.rcv_sync hft hnss)
  have hearly5 : RecvEarlyAt (bufLaw laws) (runsLaw laws) c5 inc.agreed inc.proto :=
    hcg.2.2.mpr (hm.recv_early_bytes hft hnss)
  have hq6 : x.d.queued = boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
      (keptPeerFin c6).toList := by
    rw [hq, keptEq, hc']
  have hpeer := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph
  have hfin5 : c5.recv.fin = false := by rw [h5recv]; exact hrfin
  have hring5 : RingWf (bufLaw laws) c5.recv_buffer := by rw [h5buf]; exact recvRing
  have hruns5 : RunsInv (runsLaw laws) c5.early c5.recv.next.val c5.recv.edge.val := by
    rw [h5early, h5recv]; exact hrunsE
  have hroom5 : c5.recv.edge.val - c5.recv.next.val ≤
      ((bufLaw laws).view c5.recv_buffer.storage).length - c5.recv_buffer.len.val := by
    rw [h5buf, h5recv]; exact hroom
  have hnot5 : ¬ inBoard (boardOf ((runsLaw laws).view c5.early.rows) c5.early.len)
      c5.recv.next.val := by
    rw [h5early, h5recv]; exact hnot
  have hseg' : TcpLayerTopDataGeneralRxBridge.SegRel sg x.seg := by rw [hxseg]; exact hseg
  have hsyn' : x.seg.header.flags.syn = false := by rw [hxseg]; exact hsyn
  cases hF : seg.header.flags.fin with
  | false =>
    have hF' : x.seg.header.flags.fin = false := by rw [hxseg]; exact hF
    rcases hverd with h0 | ⟨h0, hw0, -⟩
    · exact TcpLayerTopDataGeneralGoTextFin.text_open_queue (bufLaw laws) (runsLaw laws)
        (c := c5) (c' := c6) (x := x) hst5 hfin5 hseg' hbytes hsyn' hF'
        (hacc.trans h0) hact (by rw [h5recv]; exact hnxt) (by rw [h5recv]; exact hrwnd) hq6
        hpeer hest1 hring5 hruns5 hroom5 (by rw [h5recv]; exact hlo)
        (by rw [h5recv]; exact nxtEdge) (by rw [h5recv]; exact hwnd) (by rw [h5recv]; exact edge)
        hnot5 hrcv5 hearly5 noKept5 hc6
    · -- Let through by the zero-window allowance: nothing taken, nothing held.
      have hz : c5.recv.edge.val = c5.recv.next.val := by
        rw [h5recv]; unfold rxRcvWnd at hw0; omega
      have hbuf5 : TcpLayerTopDataGeneralGoTextSpec.RecvBufAt (bufLaw laws) c5 inc.agreed inc.proto
          (receivedStream (entries inc.log)).length := hcg.2.1.mpr (hm.recv_buf_bytes hft hnss)
      have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
        TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn sg.flags)
          (by rw [← hseg.flags]; exact hsyn)
      have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
        TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
          (by rw [← hseg.flags]; exact hF)
      obtain ⟨c0, hrun0, -, hnk0, -⟩ :=
        TcpLayerTopDataProcText.arrive_text_nofin_open_bytes_with_fin_frame (bufLaw laws)
          (runsLaw laws) c5 sg bytes hst5 hfin5 hsyn0 hfin0 hring5 hruns5 hroom5
          (by rw [h5recv]; exact nxtEdge) (by rw [h5recv]; exact edge) hnot5 hbytes noKept5
      have e0 : c0 = c6 := TcpLayerArrive.ok_inj (hrun0.symm.trans hc6)
      have hk6 : keptPeerFin c6 = none := by
        rw [← e0]; exact (keptPeerFin_none_iff _).2 (fun ⟨_, lo, hi⟩ => hnk0 ⟨lo, hi⟩)
      have hq' : x.d.queued = boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) := by
        rw [hq6, hk6]
        exact List.append_nil _
      exact (TcpLayerTopDataGeneralGoTextZero.text_open_zero_window (bufLaw laws) (runsLaw laws)
        (postF hF hnoKept) hfin5 (by rw [hacc, h0]; intro h; cases h) (by rw [h5recv]; exact hnxt) hq'
        hpeer hruns5 hz hrcv5 hbuf5).1
  | true =>
    have hF' : x.seg.header.flags.fin = true := by rw [hxseg]; exact hF
    rcases hverd with h0 | ⟨h0, hw0, -⟩
    · exact TcpLayerTopDataGeneralGoTextFin.text_fin_queue (bufLaw laws) (runsLaw laws)
        (c := c5) (c' := c6) (x := x) hst5 hfin5 hseg' hbytes hsyn' hF'
        (hacc.trans h0) hact (by rw [h5recv]; exact hnxt) (by rw [h5recv]; exact hrwnd) hq6
        hpeer (Bool.or_eq_true_iff.mpr (Or.inl hest1)) hcms5 hring5 hruns5 hroom5 (by rw [h5recv]; exact hlo)
        (by rw [h5recv]; exact nxtEdge) (by rw [h5recv]; exact hwnd) (by rw [h5recv]; exact edge)
        hnot5 hrcv5 hearly5 noKept5 hc6
    · -- Let through by the zero-window allowance.
      have hz : c5.recv.edge.val = c5.recv.next.val := by
        rw [h5recv]; unfold rxRcvWnd at hw0; omega
      exact TcpLayerTopDataGeneralGoTextFin.text_fin_zero_queue (bufLaw laws) (runsLaw laws)
        (c := c5) (c' := c6) (x := x) hst5 hfin5 hseg' hbytes hsyn' hF'
        (by rw [hacc, h0]; intro h; cases h) hq6 hz hcms5 hring5 hruns5 hroom5
        (by rw [h5recv]; exact nxtEdge) (by rw [h5recv]; exact edge) hnot5 hrcv5 noKept5 hc6

#print axioms synRecv_go_queue

end TcpLayerTopHandshakeSynRecvGoHost
