import TcpLayer.Lemmas.Frame.DeviceMssSync
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.MssKept
import FictionetLayerTcp
import TcpLayer.Lemmas.Frame.ButKarn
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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Retransmit
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Fin.Step.ActiveCloseOfCloseRequested
import TcpLayer.Lemmas.Close.Arrive.Rfc.ActiveCloseOfOurFinSeqSomePeerFinSeqNone
import TcpLayer.Lemmas.Close.Arrive.Rfc.SnocReceivedCloseReads
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Open.Frame
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.TakeWindowGoFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoSentBefore
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Row.SynRecvGoTailOut
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinWait1FinUnackedOfGo
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Frame.V6Device

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataProcText (ArriveTextOpenPost)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvGoMatch

section Keep

variable {B E : Type}

/-- **What the processed SYN-RECEIVED row keeps** (`SynRecvGoKeep`). The
receive premises are `open_tail_shape`'s. -/
theorem synRecv_go_keep {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    -- the receive premises of `open_tail_shape`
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
    SynRecvGoKeep c c' sg seg.header.flags.fin := by
  obtain ⟨ack, hsend, hstFin, -, hgen', hiss', hmax', huna', hadv, hle, ⟨h2, cms2⟩, recvFinFree, finTransition, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun
  have hst : c.state = .SynReceived := state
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
  -- The ACK check: an advancing ACK, through `synAckedRow`.
  obtain ⟨ack0, -, hout, hle0, hadv0⟩ :=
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
  obtain ⟨step', next', run', core, _, _, _, ackRepair⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_retransmit_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack0 inRange
      (by rcases openedState with e | f
          · exact Or.inl e
          · exact Or.inr (Or.inl f))
      mask sendRing
      (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo'.symm.trans run'))
  subst sameNext
  have ackMss : c2.congestion.mss = c.congestion.mss :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_mss_kept
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack0 inRange
      (by rcases openedState with e | f
          · exact Or.inl e
          · exact Or.inr (Or.inl f))
      mask sendRing
      (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight run'
  have inRangeFacts := core
  have hrecv2 := inRangeFacts.recv_kept
  have hnow2 := inRangeFacts.clock_kept
  have hends2 := inRangeFacts.ends_kept
  have hagr2 := inRangeFacts.agreed_kept
  have hnagle2 := inRangeFacts.nagle_kept
  have hidle2 := inRangeFacts.idle_kept
  have hopened2 := inRangeFacts.opened_kept
  have hisn2 := inRangeFacts.isn_kept
  have hkam2 := inRangeFacts.keep_alive_ms_kept
  have hutm2 := inRangeFacts.user_timeout_ms_kept
  have hgen2 := inRangeFacts.generation_kept
  have htos2 := inRangeFacts.tos_kept
  have hhop2 := inRangeFacts.hop_limit_kept
  have hset2 := inRangeFacts.settings_kept
  have hps2 := inRangeFacts.probe_seen_kept
  have hnao2 := inRangeFacts.negative_advice_kept
  have hhas2 := inRangeFacts.has_rx_ack_window
  have hlast2 := inRangeFacts.last_rx_ack_window
  have afterAck := inRangeFacts.fin_transition
  dsimp only at afterAck
  -- The ACK stage keeps our FIN, and leaves FIN-WAIT-2 only from FIN-WAIT-1.
  have hfin2 : c2.send.fin = c.send.fin ∧
      (c2.state ≠ .Established → opened.state = .FinWait1) ∧
      (c2.state = .FinWait2 → ∃ at' : U64, c.send.fin = .Sent at') := by
    rcases Bool.eq_false_or_eq_true (match opened.send.fin with
        | .Sent at' => decide ((if opened.send.una.val < ack0.val then ack0.val else opened.send.una.val) > at'.val)
        | _ => false) with done | done
    · have sent : ∃ at' : U64, c.send.fin = .Sent at' := by
        revert done
        change (match c.incarnation.send.fin with
          | .Sent at' => decide ((if opened.send.una.val < ack0.val then ack0.val
              else opened.send.una.val) > at'.val)
          | _ => false) = true → _
        cases c.incarnation.send.fin with
        | Sent at' => exact fun _ => ⟨at', rfl⟩
        | None => intro h; cases h
        | Queued => intro h; cases h
      rcases openedState with e | f
      · obtain ⟨-, hs, -⟩ := (afterAck.2 done).2.2.2 (by rw [e]; nofun) (by rw [e]; nofun)
          (by rw [e]; nofun)
        obtain ⟨-, -, -, -, hf, -⟩ := (afterAck.2 done).2.2.2 (by rw [e]; nofun)
          (by rw [e]; nofun) (by rw [e]; nofun)
        exact ⟨hf, fun hne => absurd (hs.trans e) hne, fun _ => sent⟩
      · obtain ⟨-, -, -, -, -, hf, -⟩ := (afterAck.2 done).1 f
        exact ⟨hf, fun _ => f, fun _ => sent⟩
    · obtain ⟨-, hs, -, -, hf, -⟩ := afterAck.1 done
      refine ⟨hf, fun hne => ?_, fun h2 => ?_⟩
      · rcases openedState with e | f
        · exact absurd (hs.trans e) hne
        · exact f
      · rcases openedState with e | f
        · rw [hs, e] at h2; cases h2
        · rw [hs, f] at h2; cases h2
  -- The receive tail.
  obtain ⟨-, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, h5st, h5recv, h5buf, h5early, -,
    h5text, frame, -, -, -, -, -, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_frame (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge
      edge hnot hseg hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun h2 hrecv2
      (fun _ => cms2)
  obtain ⟨-, -, -, -, -, -, -, -, h5sound, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [hrecv2]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
  have step := TcpLayerTopCloseArriveTextSpec.arrive_text_open_frame
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) (runsLaw laws)
    (by rw [h5st]; exact h2) (h5sound cms2) (by rw [h5buf]; exact recvRing)
    (by rw [h5early, h5recv, h5buf]; exact hruns) (by rw [h5recv]; exact nxtEdge)
    (by rw [h5recv]; exact edge) hbytes h5text
  have hfinAck : c'.recv.fin = true → c'.ack_owed = true := by
    intro hf
    rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
    · rw [received] at hf ⊢
      rcases step.fin with ⟨-, r6⟩ | ⟨-, o6, -⟩
      · change c6.recv.fin = true at hf
        rw [r6, h5recv, hrfin] at hf
        cases hf
      · exact o6
    · rw [outside]
  have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
    rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
    · rw [received]
    · rw [outside]
  obtain ⟨hc5s, hc5rc, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [hrecv2]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
  have hclosingEarly : c'.state = .Closing → c'.early.len = 0#usize := by
    intro closing
    have e6 : c'.early = c6.early ∧ c'.state = c6.state := by rw [hc']; exact ⟨rfl, rfl⟩
    rw [e6.1]
    apply step.cleared
    rw [← e6.2, closing, h5st]
    rcases h2 with e | e | e <;> rw [e] <;> nofun
  unfold TcpLayerTopCloseArriveTextSpec.TailFrame at frame
  have k : c'.now = c2.now ∧ c'.ends = c2.ends ∧ c'.agreed = c2.agreed ∧ c'.nagle = c2.nagle ∧
      c'.idle = c2.idle ∧ c'.opened = c2.opened ∧ c'.keep_alive_ms = c2.keep_alive_ms ∧
      c'.user_timeout_ms = c2.user_timeout_ms ∧ c'.tos = c2.tos ∧ c'.hop_limit = c2.hop_limit ∧
      c'.settings = c2.settings ∧ c'.has_rx_ack_window = c2.has_rx_ack_window ∧
      c'.last_rx_ack_window = c2.last_rx_ack_window := by
    rw [hc', frame, hc5s]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨kNow, kEnds, kAgr, kNagle, kIdle, kOpened, kKam, kUtm, kTos, kHop, kSet, kHas, kLast⟩ := k
  have kNao : c'.retrans.negative_advice_owed = c2.retrans.negative_advice_owed := by
    rw [hc', frame, hc5s]
  have transitions : (c'.state = c2.state ∧ c'.recv.fin = false) ∨
      (seg.header.flags.fin = true ∧
        ((c2.state = .Established ∧ c'.state = .CloseWait) ∨
          (c2.state = .FinWait1 ∧ c'.state = .Closing)) ∧ c'.recv.fin = true) := by
    cases hf : seg.header.flags.fin
    · exact Or.inl ⟨hstFin hf, (recvFinFree hf).trans hrfin⟩
    · have unsent := ownFin hf
      have notWait2 : c2.state ≠ .FinWait2 := by
        intro wait
        obtain ⟨at', sent⟩ := hfin2.2.2 wait
        rw [sent] at unsent
        rcases unsent with h | h <;> cases h
      rcases finTransition notWait2 (by rw [hsend, hfin2.1]; exact unsent) with stayed | taken
      · exact Or.inl ⟨stayed.1, stayed.2.trans hrfin⟩
      · exact Or.inr ⟨rfl, taken⟩
  have hclosed2 : c2.state ≠ .Established → c.send.fin ≠ .None := by
    intro hne hnone
    have hf : opened.state = .FinWait1 := hfin2.2.1 hne
    change (if TcpLayerTopHandshakeSynRecvClassifyAck.finNone c.incarnation.send.fin then
      conn.State.Established else .FinWait1) = .FinWait1 at hf
    have hn : c.incarnation.send.fin = .None := hnone
    rw [hn] at hf
    simp [TcpLayerTopHandshakeSynRecvClassifyAck.finNone] at hf
  have hclosed : c'.state ≠ .Established → c'.state ≠ .CloseWait → c.send.fin ≠ .None := by
    intro hne notCloseWait
    rcases transitions with stayed | ⟨_, closeWait | closing, _⟩
    · apply hclosed2
      rw [← stayed.1]
      exact hne
    · exact absurd closeWait.2 notCloseWait
    · exact hclosed2 (by rw [closing.1]; nofun)
  have hstate : (c'.state = .Established ∨ c'.state = .FinWait1 ∨ c'.state = .FinWait2) ∨
      (seg.header.flags.fin = true ∧ (c'.state = .CloseWait ∨ c'.state = .Closing)) := by
    rcases transitions with stayed | ⟨flag, closeWait | closing, _⟩
    · exact Or.inl (by rw [stayed.1]; exact h2)
    · exact Or.inr ⟨flag, Or.inl closeWait.2⟩
    · exact Or.inr ⟨flag, Or.inr closing.2⟩
  have hwait2 (h : c'.state = .FinWait2) : ∃ at' : U64, c.send.fin = .Sent at' := by
    rcases transitions with stayed | ⟨_, closeWait | closing, _⟩
    · exact hfin2.2.2 (stayed.1.symm.trans h)
    · rw [closeWait.2] at h; cases h
    · rw [closing.2] at h; cases h
  have recvFin : c'.recv.fin = true ↔ c'.state = .CloseWait ∨ c'.state = .Closing := by
    rcases transitions with stayed | ⟨_, taken, received⟩
    · rw [stayed.1, stayed.2]
      constructor
      · intro h; cases h
      · rcases h2 with state | state | state <;> rw [state] <;> intro h <;>
          rcases h with h | h <;> cases h
    · exact ⟨fun _ => taken.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2),
        fun _ => received⟩
  have hcw : c'.state = .CloseWait → c.send.fin = .None := by
    intro hcw
    obtain ⟨-, hest2, -, hfeq, -⟩ := TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_ack_row state wf hgo
    rcases transitions with stayed | ⟨_, closeWait | closing, _⟩
    · rw [stayed.1] at hcw
      rcases h2 with h | h | h <;> rw [h] at hcw <;> cases hcw
    · rw [← hfeq]; exact hest2 closeWait.1
    · rw [closing.2] at hcw; cases hcw
  exact
    { state := hstate
      recv_fin := recvFin
      fin_of_close := hclosed
      fw2_sent := hwait2
      cw_none := hcw
      iss := hiss', max := hmax', una_gt := by rw [huna']; exact hadv
      una_le := by rw [huna', hmax']; exact hle
      fin := by rw [hsend]; exact hfin2.1
      isn := by
        rw [show c'.incarnation.isn = c2.incarnation.isn by rw [hc', frame, hc5s]]
        exact hisn2
      now := kNow.trans hnow2, ends := kEnds.trans hends2, agreed := kAgr.trans hagr2
      nagle := kNagle.trans hnagle2, idle := kIdle.trans hidle2
      opened := kOpened.trans hopened2, keep_alive_ms := kKam.trans hkam2
      user_timeout_ms := kUtm.trans hutm2
      generation := hgen'
      tos := kTos.trans htos2, hop_limit := kHop.trans hhop2, settings := kSet.trans hset2
      orphaned := by
        rw [show c'.orphaned = c2.orphaned by rw [hc', frame, hc5s]]
        exact inRangeFacts.orphaned_kept
      has_rx_ack_window := kHas.trans hhas2, last_rx_ack_window := kLast.trans hlast2
      negative_advice_owed := kNao.trans hnao2
      repair := by rw [hc', frame, hc5s]; exact ackRepair
      mss := by rw [hc', frame, hc5s]; exact ackMss
      probe_seen := by rw [hc', frame, hc5s]; exact hps2
      probe_at := by
        rw [hc', frame, hc5s]
        exact TcpLayerArrive.arrive_ack_with_go_probe_at _ _ _ _ c c2 sg sack sack_len hgo
      fin_ack := hfinAck
      closing_early := hclosingEarly
      invalid_ack_at := by
        have hns5 : c5.incarnation.state ≠ .SynReceived := by
          change c5.state ≠ .SynReceived
          rw [h5st]; rcases h2 with e | e | e <;> intro h <;> rw [e] at h <;> cases h
        have h6ia : c6.incarnation.recv_cold.invalid_ack_at = c5.incarnation.recv_cold.invalid_ack_at :=
          TcpEffect.arrive_text_invalid_ack_at _ _ _ _ hns5 h5text
        have h5ia : c5.incarnation.recv_cold.invalid_ack_at = c2.incarnation.recv_cold.invalid_ack_at :=
          congrArg (fun rc => rc.invalid_ack_at) hc5rc
        have h2ia : c2.incarnation.recv_cold.invalid_ack_at = c.incarnation.recv_cold.invalid_ack_at :=
          congrArg (fun rc => rc.invalid_ack_at) inRangeFacts.recv_cold_kept
        rw [hc']
        exact h6ia.trans (h5ia.trans h2ia) }

#print axioms synRecv_go_keep

end Keep

section Log

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoAckObs (cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoLog (procInc_entries go_log)

/-- **The log-observer fields of the processed SYN-RECEIVED row**
(`SynRecvGoLogFields`) against the record's new last log, for any call log
`l ++ r`. The log leaves SYN-RECEIVED for the synchronized phase: the ACK
sets the acknowledged-SYN latch (`hsnd'`, the processed row's `snd_sync`,
`synRecv_go_snd_sync`). `hph`, `hui` and `hfin0` are the old row's
`SynRecvEnv.phase`, `una_iss` and `fin`. -/
theorem synRecv_go_log_fields {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l r : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {sg : arrive.Seg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    {b : Bool} (k : SynRecvGoKeep c c' sg b)
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .SynReceived) (hph : phase inc.agreed inc.proto = .synReceived)
    (hui : c.send.una = c.send.iss) (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    (hrfin : c.recv.fin = false)
    (hact : x.d.action = .process)
    (hacc : x.d.verdict = .accept ∨ x.d.verdict = .outsideWindow)
    (hsynx : x.seg.header.flags.syn = false)
    (hackx : x.seg.header.flags.ack = true)
    (hwinx : x.seg.header.window = UInt16.ofNat sg.window.val)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hsnd' : Fld.snd_sync.holds deviceMtu lwB lwE (l ++ r) nm c' (procInc inc (Entry.received x m :: es)))
    (hrcv' : Fld.rcv_sync.holds deviceMtu lwB lwE (l ++ r) nm c' (procInc inc (Entry.received x m :: es)))
    (hwire : ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log) :
    SynRecvGoLogFields deviceMtu lwB lwE (l ++ r) nm c' (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hft' : HasFourTuple c'.state := by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by rw [hst]; intro h; cases h
  have hnss' : c'.state ≠ .SynSent := by
    rcases k.live_state with h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hnsr' : c'.state ≠ .SynReceived := by
    rcases k.live_state with h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  -- FIN-WAIT-2 needs a FIN we sent, which SYN-RECEIVED has not.
  have hnfw2 : c'.state ≠ .FinWait2 := by
    intro h
    obtain ⟨at', hs⟩ := k.fw2_sent h
    rcases hfin0 with h0 | h0 <;> rw [h0] at hs <;> cases hs
  set inc' := procInc inc (Entry.received x m :: es) with hinc'
  have hoff : ∀ f : Fld, f.offIn c'.state = true → f.holds deviceMtu lwB lwE (l ++ r) nm c' inc' :=
    fun f h => f.off_holds h
  have hiu : c.send.iss.val = c.send.una.val := (congrArg UScalar.val hui).symm
  have hacked : c'.send.iss.val < c'.send.una.val ∧ c'.send.una.val ≤ c'.send.max.val := by
    have := k.una_gt; have := congrArg UScalar.val k.iss
    exact ⟨by omega, k.una_le⟩
  have hoffA : ∀ f : Fld, f.offAcked = true → f.holds deviceMtu lwB lwE (l ++ r) nm c' inc' :=
    fun f h => f.offAcked_holds h hacked
  have hws := cwndOnly_proj hes
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  have hentries : entries inc'.log = entries inc.log ++ [Entry.received x m] ++ es := by
    rw [hinc', procInc_entries]; simp
  have hagreed : inc'.agreed = inc.agreed := rfl
  obtain ⟨hps, hpeer_syns, hcrossing, hours, -, -⟩ :=
    TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsynx
  obtain ⟨-, -, o_fin, o_bytes, -⟩ :=
    TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x (proj es) hws
  obtain ⟨-, -, -, -, -, -, -, -, o_pss, o_tw, o_cl, o_la, o_ofa⟩ :=
    TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
      (proj es) hws
  have hest1 : established inc.agreed (inc.proto ++ [.received x]) = true :=
    synRecv_go_established k hph hui hsynx hes hsnd'
  have hph1 : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized := by
    unfold phase; simp [hest1]
  have hended1 : ended (inc.proto ++ [.received x]) = false := by
    have h0 := hm.not_ended
    unfold ended at h0 ⊢
    rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.any_append, List.any_cons, List.any_nil]
    simp [h0, hact]
  have hawaiting1 : awaitingRstClose (inc.proto ++ [.received x]) = false := by
    unfold awaitingRstClose lastRxTx
    rw [List.filter_append]
    simp [hact]
  -- The replies owed after the arrival: the old ones settled, and for a segment outside the
  -- window (the zero-window allowance) the ACK it demands (RFC 9293 section 3.8.6.1).
  have howed1 : owedReplies inc.agreed (inc.proto ++ [.received x]) =
      settleOwed inc.agreed inc.proto x (owedReplies inc.agreed inc.proto) ∨
      owedReplies inc.agreed (inc.proto ++ [.received x]) =
      settleOwed inc.agreed inc.proto x (owedReplies inc.agreed inc.proto) ++
        [TcpProtoSpec.Reply.ack x.d.rcvNxt] := by
    have e : owedReplies inc.agreed (inc.proto ++ [.received x]) =
        TcpProtoSpec.owedStep inc.agreed (owedReplies inc.agreed inc.proto)
          (inc.proto, .received x) := by
      unfold owedReplies
      rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [e]
    unfold TcpProtoSpec.owedStep demandedReply
    rcases hacc with h0 | h0
    · left; simp [hact, hph, h0]
    · right; simp [hact, hph, h0, queueDemand]
  obtain ⟨g_settings, g_abort, g_closecall, g_mss, -, -, -⟩ :=
    go_log (row' := c') (es := Entry.received x m :: es) hm
      (fun e he => by
        rcases List.mem_cons.mp he with h | h
        · exact Or.inl ⟨x, m, h⟩
        · exact burstEntry_of_react (hes e h))
      hft hft' hnss' hnsr' k.nagle (by rw [k.settings]) (by rw [k.settings]) k.user_timeout_ms
      k.keep_alive_ms (by rw [k.settings]) k.tos k.hop_limit k.opened (by rw [k.agreed]) k.fin
  -- The peer's FIN: none before; after, taken exactly when the row took it (`hrcv'`).
  obtain ⟨-, -, -, -, -, hpf, -⟩ := hm.rcv_sync hft hnss
  have hpf0 : peerFinSeq inc.agreed inc.proto = none := by
    rw [hrfin] at hpf
    cases h : peerFinSeq inc.agreed inc.proto with
    | none => rfl
    | some v => rw [h] at hpf; cases hpf
  have hpf1' : (peerFinSeq inc.agreed (inc.proto ++ [.received x])).isSome = c'.recv.fin := by
    obtain ⟨-, o_pfin, -⟩ :=
      TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
        (proj es) hws
    obtain ⟨-, -, -, -, -, h, -⟩ := hrcv' hft' hnss'
    rw [hagreed, hproto, o_pfin] at h
    exact h
  have hof0 : ourFinSeq inc.proto = none := (hm.fin_sent_iff hft).2 hfin0
  have hof1 : ourFinSeq (inc.proto ++ [.received x]) = none := by
    rw [TcpLayerTopCloseArriveRfc.ourFinSeq_snoc_received, hof0]
  have hfa1' : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = false := by
    simp [ourFinAcked, hof1]
  obtain ⟨-, -, la0, -⟩ := hm.state_sync hft
  rw [hst] at la0
  refine
    { in_names := ?_, pair_eq := ?_, receive_mss_ok := fun _ => by rw [k.agreed, k.ends]; exact hm.receive_mss_ok hft,
      device_mss_sync := TcpLayerTopFrame.device_mss_sync_kept hm.device_mss_sync (fun _ => hft)
        k.agreed k.ends,
      v6_device := TcpLayerTopFrame.v6_device_frame hm.v6_device (fun _ => hft) (by rw [k.ends]),
      sent_le_now := ?_,
      fin_sent_iff := ?_, no_abort_call := g_abort, fin_called_iff := fun _ => g_closecall,
      settings_sync := g_settings, path_room := ?_, our_syns_ws := ?_, not_ended := ?_,
      not_awaiting_rst := ?_, not_pending_abort := ?_, no_owed_rst := ?_, listening_eq := ?_,
      phase_eq := ?_, live_sync := ?_, state_sync := ?_, agreed_scaling_sync := ?_,
      agreed_sack_sync := fun _ _ _ => by
        rw [k.agreed, hproto,
          TcpLayerTopDataGeneralGoAdvRow.cwnd_list TcpProtoSpec.peerSyn
            (fun p _ => TcpLayerTopInv.peerSyn_snoc_nonRx_keep p _ (fun _ h => by cases h)) _ _ hws,
          TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hps, hours]
        exact hm.agreed_sack_sync hft hnss (by rw [hst]; intro h; cases h),
      repair_sack_sync := fun _ => by rw [k.repair, k.agreed]; exact hm.repair_sack_sync hft,
      agreed_sync := ?_, rx_ack_window_sync := ?_, fin_in_closing := ?_,
      listen_sync := hoff _ (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> rfl),
      syn_sent_syns := hoff _ (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> rfl),
      syn_recv_passive := hoff _ (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> rfl),
      syn_recv_reopened := hoff _ (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> rfl),
      syn_recv_not_resumed := hoff _ (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> rfl),
      syn_recv_listen_carried := hoff _ (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> rfl),
      tw_una_max := hoff _ (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> rfl),
      tw_retransmit_clear := hoff _ (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> rfl),
      unsent_syn_no_syns := hoffA _ rfl, syn_unacked_fin_sent := hoffA _ rfl, syn_unacked_no_text := hoffA _ rfl,
      syn_unacked_syn_acks := hoffA _ rfl,
      syn_ack_ts_offer := hoffA _ rfl,
      syn_ack_peer_sync := hoffA _ rfl, ecn_setup_syn_ack := hoffA _ rfl,
      syn_probe_unanswered := hoffA _ rfl,
      syn_sent_edge := hoff _ (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> rfl),
      syn_ack_ts_stamps := TcpLayerTopInv.syn_ack_ts_stamps_of_live hm.syn_ack_ts_stamps hft hnss' (by rw [k.agreed])
        (by
          rw [hproto, TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hours]),
      crossing_offers := ?_ }
  · change nm ∈ names (toHostLog (l ++ r))
    rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
    exact Or.inl hm.in_names
  · change HasFourTuple c'.state → endsToPair c'.ends = inc'.pair
    intro _
    rw [k.ends]
    exact hm.pair_eq hft
  · change ∀ t, c'.now.val ≤ t → bytesSent inc'.proto t = bytesSent inc'.proto c'.now.val
    intro t ht
    rw [hproto, o_bytes, o_bytes, k.now]
    exact hm.sent_le_now t (by rwa [k.now] at ht)
  · intro _
    rw [k.fin, hproto, o_fin]
    exact hm.fin_sent_iff hft
  · dsimp only [Fld.holds]
    rw [hproto]
    intro e he t n hmtu
    rcases List.mem_append.mp he with hn | hn
    · rcases List.mem_append.mp hn with hn | hn
      · exact hm.path_room e hn t n hmtu
      · rw [List.mem_singleton] at hn
        subst e
        rcases hmtu with hm' | hm' <;> cases hm'
    · obtain ⟨t', rfl⟩ := hws e hn
      rcases hmtu with hm' | hm' <;> cases hm'
  · dsimp only [Fld.holds]
    rw [hproto, TcpLayerTopDataGeneralGoAdvRow.crossingSyns_cwnd _ _ hws,
      TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hcrossing, hours]
    exact hm.our_syns_ws
  · change ended inc'.proto = false
    rw [hproto, TcpLayerTopDataGeneralGoAdvRow.ended_cwnd _ _ hws]
    exact hended1
  · change awaitingRstClose inc'.proto = false
    rw [hproto, TcpLayerTopDataGeneralGoAdvRow.awaitingRstClose_cwnd _ _ hws]
    exact hawaiting1
  · change pendingAbort inc'.agreed inc'.proto = false
    rw [hproto, hagreed]
    exact TcpLayerTopDataGeneralGoAdvRow.pendingAbort_rx_cwnd _ _ _ _ hws
  · change ∀ o, TcpProtoSpec.Reply.rst o ∉ TcpProtoSpec.owedReplies inc'.agreed inc'.proto
    rw [hproto, hagreed, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws]
    rcases howed1 with e | e
    · rw [e]
      exact fun o ho => hm.no_owed_rst o (mem_settleOwed_rst ho)
    · rw [e]
      intro o ho
      rcases List.mem_append.mp ho with ho | ho
      · exact hm.no_owed_rst o (mem_settleOwed_rst ho)
      · simp at ho
  · change listening (entries inc'.log) =
      (match c'.state with | .Listen => true | _ => false)
    have hl1 := (TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed
      tcpEndpointConfig (entries inc.log) x m hact hsynx hm.not_ended).2.2.2.2.2.2.2.2.2.1
    rw [hentries, TcpLayerTopDataGeneralGoAdvRow.listening_react _ _ hes, hl1, hm.listening_eq,
      hst]
    rcases k.live_state with h | h | h | h | h <;> rw [h]
  · change phase inc'.agreed inc'.proto = rowPhase c'
    rw [hproto, hagreed, TcpLayerTopDataGeneralGoAdvRow.phase_cwnd _ _ _ hws, hph1]
    unfold rowPhase
    rcases k.live_state with h | h | h | h | h <;> rw [h]
  · intro _
    refine ⟨?_, fun h => absurd h hnss'⟩
    change connectionLive inc.agreed (entries inc'.log) inc.start.isReopened = true
    have hph0 : phase inc.agreed (proj (entries inc.log)) = .synReceived := hph
    have hph1' : phase inc.agreed (proj (entries inc.log) ++ [.received x]) = .synchronized := hph1
    have hend0 : ended (proj (entries inc.log)) = false := hm.not_ended
    have hend1 : ended (proj (entries inc.log) ++ [.received x]) = false := hended1
    have hlive : connectionLive inc.agreed (entries inc.log ++ [Entry.received x m])
        inc.start.isReopened = connectionLive inc.agreed (entries inc.log) inc.start.isReopened := by
      unfold connectionLive
      have e1 : (Phase.synchronized != Phase.start) = (Phase.synReceived != Phase.start) := by
        decide
      rw [List.any_append, TcpLayerTopDataRfcRx.proj_snoc_received, hph0, hph1', hend0, hend1]
      simp [Entry.openCall, e1]
    rw [hentries, TcpLayerTopDataGeneralGoAdvRow.connectionLive_react _ _ _ _ hes, hlive]
    exact (hm.live_sync hft).1
  · intro _
    change timeWait inc'.agreed inc'.proto = (match c'.state with | .TimeWait => true | _ => false) ∧
      closing inc'.agreed inc'.proto = (match c'.state with | .Closing => true | _ => false) ∧
      lastAck inc'.agreed inc'.proto = (match c'.state with | .LastAck => true | _ => false) ∧
      ourFinAcked inc'.agreed inc'.proto =
        (match c'.state with | .FinWait2 | .TimeWait => true | _ => false)
    rw [hproto, hagreed, o_tw, o_cl, o_la, o_ofa, hfa1']
    cases hrf : c'.recv.fin
    · -- The FIN not taken: the log's peer FIN stays none.
      have hpf1 : peerFinSeq inc.agreed (inc.proto ++ [.received x]) = none := by
        rw [hrf] at hpf1'
        cases h : peerFinSeq inc.agreed (inc.proto ++ [.received x]) with
        | none => rfl
        | some v => rw [h] at hpf1'; cases hpf1'
      obtain ⟨-, hla1, htw1, hcl1⟩ :=
        TcpLayerTopDataProcSnd.state_flags_snoc_process_open_nofin inc.agreed inc.proto x hsynx
          (hpf1.trans hpf0.symm)
      rw [htw1, hcl1, hla1, hfa1', hpf0, la0]
      rcases k.live_state with h | h | h | h | h
      · rw [h]; simp
      · rw [h]; simp
      · exact absurd h hnfw2
      · exact absurd (k.recv_fin.mpr (Or.inl h)) (by rw [hrf]; exact Bool.false_ne_true)
      · exact absurd (k.recv_fin.mpr (Or.inr h)) (by rw [hrf]; exact Bool.false_ne_true)
    · -- The FIN taken: CLOSE-WAIT (no CLOSE before) or CLOSING (our FIN queued by a CLOSE).
      obtain ⟨fs, hfs⟩ : ∃ fs, peerFinSeq inc.agreed (inc.proto ++ [.received x]) = some fs := by
        rw [hrf] at hpf1'
        cases h : peerFinSeq inc.agreed (inc.proto ++ [.received x]) with
        | none => rw [h] at hpf1'; cases hpf1'
        | some v => exact ⟨v, rfl⟩
      rcases k.recv_fin.mp hrf with h | h
      · have hncr : ∀ t, Event.closeRequested t ∉ inc.proto :=
          hm.no_close_requested_of_fin_none hft (k.cw_none h) hwire
        obtain ⟨tw1, cl1, la1, -⟩ :=
          TcpLayerTopCloseArriveRfc.arrive_fin_to_closeWait inc.agreed inc.proto x hof0 hncr
        rw [tw1, cl1, la1, h]
        simp
      · have hq : c.send.fin = .Queued := by
          have hne : c.send.fin ≠ .None :=
            k.fin_of_close (by rw [h]; intro h'; cases h') (by rw [h]; intro h'; cases h')
          rcases hfin0 with h0 | h0
          · exact absurd h0 hne
          · exact h0
        have hac : activeClose inc.agreed inc.proto = true := by
          have hcl_any : List.any (entries inc.log) Entry.closeCall = true :=
            (hm.fin_called_iff hft).mp (by rw [hq]; intro h'; cases h')
          obtain ⟨e, he, hcc⟩ := List.any_eq_true.mp hcl_any
          cases e with
          | user t u =>
            cases u with
            | close =>
              have hmem_p : Event.closeRequested t ∈ inc.proto := by
                show Event.closeRequested t ∈ proj (entries inc.log)
                unfold proj; rw [List.mem_filterMap]
                exact ⟨.user t .close, he, rfl⟩
              exact TcpLayerTopCloseArriveFinStep.activeClose_of_closeRequested inc.agreed
                inc.proto hmem_p hpf0
            | _ => simp [Entry.closeCall] at hcc
          | _ => simp [Entry.closeCall] at hcc
        have hac' : activeClose inc.agreed (inc.proto ++ [.received x]) = true := by
          rw [TcpLayerTopCloseArriveRfc.activeClose_snoc_received]; exact hac
        rw [h]
        refine ⟨?_, ?_, ?_, rfl⟩
        · unfold timeWait; simp [hfa1']
        · unfold closing; simp [hac', hfs, hfa1']
        · unfold lastAck; simp [hac']
  · intro _ _
    rw [k.agreed, hproto, o_pss, hpeer_syns]
    exact hm.agreed_scaling_sync hft hnss
  · dsimp only [Fld.holds]
    intro _ _
    rw [k.agreed, k.ends, hagreed, hproto]
    obtain ⟨hmss, hrcv, hsnd, hts, hpaws, -⟩ := hm.agreed_sync hft hnss
    -- the new log is established, so a crossed handshake was completed by a
    -- processed ACK of our SYN (`crossingAckSeen_of_established`)
    refine ⟨hmss, hrcv, hsnd, hts, hpaws, fun hest' hc => ?_⟩
    unfold crossingOptionsSettled
    rw [TcpProtoSpec.crossingAckSeen_of_established _ hest' hc]
    rfl
  · exact TcpLayerTopDataGeneralGoAckSnd.rx_ack_window_go hes hact hackx
      k.has_rx_ack_window k.last_rx_ack_window hwinx
  · intro hs
    rw [k.fin]
    apply k.fin_of_close
    · intro he
      rw [he] at hs
      rcases hs with h | h | h | h | h <;> cases h
    · intro he
      rw [he] at hs
      rcases hs with h | h | h | h | h <;> cases h
  · -- The log is established: nothing to say about unsettled crossing SYNs.
    intro _ hne
    have hest' : established inc'.agreed inc'.proto = true := by
      rw [hproto, hagreed]
      unfold established
      rw [TcpLayerTopDataGeneralGoAdvRow.peerSyn_cwnd _ _ hws,
        TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws]
      exact hest1
    rw [hest'] at hne
    cases hne

#print axioms synRecv_go_log_fields

end Log
end TcpLayerTopHandshakeSynRecvGoMatch
