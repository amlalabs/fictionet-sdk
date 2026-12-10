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
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Class.D.Adv
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ClassAEcn
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ClassBAdvOut
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ClassFCong
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.NonadvFinKept
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTimingFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTsSync
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinNonAdvEcnSync
import TcpLayer.Lemmas.Close.Arrive.Rfc.ActiveCloseOfOurFinSeqSomePeerFinSeqNone
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Iff
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Spec
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.EceCutReaction
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.ReducedWindowCut
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.NoRebuiltKeyless

/-! # Class D of a CLOSE-WAIT, CLOSING or LAST-ACK row past the ACK check (`TcpLayerTopCloseArriveClosingGoClassD`)

Class D: outside fast recovery before and after the ACK check, the ECN-Echo cut
(`eceCut`, RFC 3168 section 6.1.2). `handle_ece` lowers cwnd and ssthresh, owes CWR and moves
`reduced_until` to the data end; the ACK then advances SND.UNA (`classD_adv_out`) or leaves it
(`classD_nonadv_out`). The receive records the lowered congestion state and `cwndReduced`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopFrame (Fld)

open TcpLayerTopCloseArriveClosingGoClasses

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoClassD

variable {cookieKey : Option TcpCookieKey}

section Classes

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
  {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
  {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
  {ack : U64} {tv : U32}

set_option hygiene false in
local notation "CTX" => Ctx mem laws config key cookieKey s s' cs l h now at_ c c2 c' init inc rs net bts arv
  m sg bytes netR decoded sack sack_len ce ack tv

set_option hygiene false in
local notation "OUT" => Out mem laws config key cookieKey s' l at_ c c' inc net bts arv m sg ack tv

set_option hygiene false in
local notation "X" => xOf c bts arv sg ack tv

set_option hygiene false in
local notation "NM" => slotRecordId at_ c

/-! ### The log side of an arrival that starts no fast retransmit -/

/-- **No third duplicate ACK on the log** when the ACK check leaves the row outside fast
recovery: a log third duplicate ACK (`entersFastRecovery`: a duplicate ACK after two, outside a
loss episode and a NewReno recovery) is, by `cong_sync` and `newreno_sync`, the native one
(`DuplicateFirstGuard`), which puts the row in fast recovery (`close_go_third_fast`). -/
theorem enters_false (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hnf2 : c2.congestion.recovery ≠ .Fast) :
    entersFastRecovery inc.agreed (entries inc.log) X = false := by
  by_contra hne
  have hE : entersFastRecovery inc.agreed (entries inc.log) X = true := by simpa using hne
  unfold entersFastRecovery at hE
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hE
  obtain ⟨⟨⟨hdup0, hd2⟩, hep⟩, hnr⟩ := hE
  have hdup : isDuplicateAck inc.agreed inc.proto X = true := hdup0
  have hep' : (lossEpisode inc.agreed (entries inc.log)).1 = none := Option.isNone_iff_eq_none.mp hep
  have hnr' : newRenoRecoveryEnd inc.agreed (entries inc.log) = none :=
    Option.isNone_iff_eq_none.mp hnr
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hestL := TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu
  have issMax := Nat.lt_of_lt_of_le hiu H.env.una_le_max
  have hss0 := H.match0.snd_sync hft issMax
  obtain ⟨-, -, -, o4, o5, o6, o7, -, -, -, -, -⟩ := H.match0.cong_sync hft hestL
  -- the native duplicate count, recovery state and recovery point
  have hcd : c.congestion.duplicate_acks.val = 2 := by
    have hlt : c.congestion.duplicate_acks.val < 3 := by
      by_contra hge
      have := o4.mp (by omega)
      omega
    rw [o5 hlt, hd2]
  have hcnf : c.congestion.recovery ≠ .Fast := by
    intro hf
    rcases o6.mp hf with hr | hr
    · have := o7 hr
      simp [hep'] at this
    · simp [hep'] at hr
  have hrec : c.congestion.recover.val + 1 < c.send.una.val := H.recs.1.newrenoNone hft issMax hnr'
  -- the native duplicate test
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim
  have hge : 4294967296 ≤ c.send.una.val := by
    rw [← show seq.CYCLE.val = 4294967296 by rewrite [seq.CYCLE_eq]; rfl]
    exact Nat.le_trans H.env.iss_lo H.env.iss_le_una
  have hlt62 : c.send.una.val < 2 ^ 62 := by
    rw [← show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide]
    exact hlim
  obtain ⟨ack', lifted', value⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hlt62)
  rw [H.lift] at lifted'
  obtain rfl := TcpLayerArrive.ok_inj lifted'
  have hb32 : sg.ack.val < 4294967296 := sg.ack.hBounds
  have hwire : arv.segment.header.ack = UInt32.ofNat c.send.una.val ↔ ack = c.send.una := by
    have wire : arv.segment.header.ack = UInt32.ofNat c.send.una.val ↔
        sg.ack.val = c.send.una.val % 4294967296 := by
      rw [hseg.ack, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hb32]
    rw [wire, ← TcpLayerAcceptable.at_next _ _ hge hb32, ← value]
    exact ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
  cases hfinb : arv.segment.header.flags.fin with
  | true =>
    rw [TcpLayerTopCloseArrivePeerFinInputs.peerFin_isDuplicateAck_false inc.agreed inc.proto X
      hfinb] at hdup
    cases hdup
  | false =>
    have iss : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
    have synced : (sndState inc.agreed inc.proto).synAcked = true := by
      rw [hss0.2.2.2.1]; exact decide_eq_true hiu
    have test := hdup
    rw [TcpLayerTopDataProcSnd.isDuplicateAck_open _ _ _ rfl H.ackf iss synced H.syn hfinb]
      at test
    simp only [Bool.and_eq_true, beq_iff_eq] at test
    have hak := test.1.2.trans H.env.snd_una
    have iff := TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff (bufLaw laws) (runsLaw laws)
      H.env H.match0 hft hseg hiu rfl H.ackf H.syn hak
    obtain ⟨text, noFin, flight, has, lastW⟩ := iff.mp hdup
    exact hnf2 (close_go_third_fast H hiu H.lift ⟨hwire.mp hak, text, noFin, flight,
      ⟨has, lastW, hcnf, hcd, by show c.congestion.recover.val < c.send.una.val - 1; omega⟩⟩)

#print axioms enters_false

/-- The log's record of a fast retransmit after the arrival is false
(`enters_false`). -/
theorem fastRetransmitRecord_false (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hnf2 : c2.congestion.recovery ≠ .Fast) :
    fastRetransmitRecord inc.agreed (entries inc.log ++ [Entry.received X m]) = false := by
  rw [fastRetransmitRecord_snoc_received]
  exact enters_false H hiu hnf2

/-- **The open-log flags after the receive** on a row whose ACK leaves our FIN unacknowledged
(SEG.ACK ≤ SND.UNA, or an advancing ACK in CLOSE-WAIT, CLOSING or LAST-ACK that the Go path
keeps in its state): not ended, no RST close or abort owed, not LAST-ACK with our FIN
acknowledged, not TIME-WAIT. -/
theorem open_flags (H : CTX)
    (hofa : ourFinAcked inc.agreed (inc.proto ++ [.received X]) = false) :
    ended (inc.proto ++ [.received X]) = false ∧
      awaitingRstClose (inc.proto ++ [.received X]) = false ∧
      pendingAbort inc.agreed (inc.proto ++ [.received X]) = false ∧
      (lastAck inc.agreed (inc.proto ++ [.received X]) = true →
        ourFinAcked inc.agreed (inc.proto ++ [.received X]) = false) ∧
      timeWait inc.agreed (inc.proto ++ [.received X]) = false := by
  have hact : (X).d.action = .process := rfl
  refine ⟨?_, ?_, TcpLayerTopHandshakePreEstRxTrace.pendingAbort_snoc_rx _ _ _,
    fun _ => hofa, ?_⟩
  · rw [TcpLayerTopHandshakePreEstRxTrace.ended_snoc_rx, H.match0.not_ended]; simp [hact]
  · rw [TcpLayerTopHandshakePreEstRxTrace.awaitingRstClose_snoc_rx, hact]; rfl
  · unfold timeWait
    rw [hofa]
    simp

/-! ### SEG.ACK ≤ SND.UNA with a cut -/

/-- SND.UNA on the log is kept by an ACK of nothing new. -/
theorem nonadv_una_kept (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hle : ack.val ≤ c.send.una.val) :
    (sndState inc.agreed (inc.proto ++ [.received X])).una =
      (sndState inc.agreed inc.proto).una := by
  have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hle
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hss0 := H.match0.snd_sync hft (Nat.lt_of_lt_of_le hiu H.env.una_le_max)
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hnew_f : acksNew inc.agreed inc.proto X = false := by
    rw [TcpLayerTopCloseArrivePeerFinInputs.peerFin_go_acks_new (mem := mem) (laws := laws) H.env
      hiss_some hseg H.ackf H.go H.lift]
    exact decide_eq_false hnadv
  have hlt_f : lt32 (sndState inc.agreed inc.proto).una
      (sndState inc.agreed (inc.proto ++ [.received X])).una = false := hnew_f
  have h1 := (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto X rfl H.ackf
    hiss_some).1
  rw [h1] at hlt_f ⊢
  cases hc : (lt32 (sndState inc.agreed inc.proto).una (X).seg.header.ack &&
      le32 (X).seg.header.ack (sndState inc.agreed inc.proto).nxt) with
  | false => rfl
  | true =>
    simp only [hc, ↓reduceIte] at hlt_f
    have hlt_t := (Bool.and_eq_true_iff.mp hc).1
    rw [hlt_t] at hlt_f; cases hlt_f

/-- Our FIN stays unacknowledged after an ACK of nothing new. -/
theorem nonadv_ofa (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hle : ack.val ≤ c.send.una.val) :
    ourFinAcked inc.agreed (inc.proto ++ [.received X]) = false := by
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hofa0 : ourFinAcked inc.agreed inc.proto = false := by
    have h := (H.match0.state_sync hft).2.2.2
    rcases H.st with h0 | h0 | h0 <;> rw [h0] at h <;> exact h
  unfold ourFinAcked at hofa0 ⊢
  rw [TcpLayerTopCloseArriveRfc.ourFinSeq_snoc_received, nonadv_una_kept H hiu hle]
  exact hofa0

/-- **The congestion state after a cut on an ACK of nothing new**, both rows outside fast
recovery: `handle_ece` only lowers cwnd and ssthresh and keeps the SMSS (`EceAckFrame`), the
duplicate stage keeps cwnd outside fast recovery (`DupQuiet`, or no duplicate), and the receive
tail keeps the ACK check's congestion state (`close_tail_any`). -/
theorem nonadv_cut_cong (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hle : ack.val ≤ c.send.una.val) (hnf : c.congestion.recovery ≠ .Fast)
    (hnf2 : c2.congestion.recovery ≠ .Fast) :
    c'.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
      c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val ∧
      c'.congestion.mss = c.congestion.mss := by
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have vcong : c'.congestion = c2.congestion := by rw [hshape]
  obtain ⟨cg, c3, hframe, -, hdupq, hnodup, hentry, -, -, -, -, hfirst, -, -⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) H.env.sacked hlim H.env.cong
      H.env.cold (Nat.le_trans H.env.iss_lo H.env.iss_le_una) (Nat.le_of_lt H.env.max_lim) hopen
      H.go H.lift hle
  have fmss := hframe.mss_kept
  have frecov := hframe.recovery_kept
  have fcw := hframe.cwnd_le
  have fss := hframe.ssthresh_le
  rcases hentry with ⟨same, -⟩ | ⟨r3, -, -, entered, -⟩
  · rw [vcong, same]
    have hcgnf : cg.recovery ≠ .Fast := by rw [frecov]; exact hnf
    by_cases hA : ack = c.send.una ∧ sg.text = 0#usize ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val ∧
        c.has_rx_ack_window = true ∧ c.last_rx_ack_window = sg.window
    · by_cases hg : TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una
      · have h3 := hfirst hA.1 hiu hA.2 hg
        exact absurd (by rw [← same] at h3; exact h3) hnf2
      · obtain ⟨heq, -, -, hkeep, -⟩ := hdupq hA.1 hiu hA.2 hg
        have hcw3 : c3.cwnd = cg.cwnd := hkeep hcgnf
        refine ⟨by rw [hcw3]; exact fcw, ?_, ?_⟩
        · rw [heq]; exact fss
        · rw [heq]; exact fmss
    · obtain ⟨heq, hcw⟩ := hnodup (fun ha _ t => hA ⟨ha, t⟩)
      refine ⟨Nat.le_trans hcw fcw, ?_, ?_⟩
      · rw [heq]; exact fss
      · rw [heq]; exact fmss
  · exact absurd entered.2.2.2.2.1 hnf2

/-- **`classD_nonadv_out`**: the ECN-Echo cut on an ACK of nothing new (SEG.ACK ≤ SND.UNA), both
rows outside fast recovery. The reaction is the cut's congestion record and `cwndReduced`
(`same_ack_record_step`, `cwndReduced` caused by the ECN-Echo receive itself:
`eceCut_facts`); `cong_sync` is `nonadv_cong_rq` with that record; `ecn_sync` the cut arm of
`same_ack_ecn_sync_open`. -/
theorem classD_nonadv_out [noCookie : NoCookieKey cookieKey] (H : CTX) (hD : ClassD c c2 sg ack) (hle : ack.val ≤ c.send.una.val) :
    ∃ optCong emit rr, OUT (rttOf c sg.stamps ack tv) optCong emit rr := by
  obtain ⟨hiu, hnf, hnf2, hcut⟩ := hD
  have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hle
  have hr : rttOf c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf; simp [hnadv]
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hntw : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hnss : c.state ≠ .SynSent := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hnsr : c.state ≠ .SynReceived := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := ctx_cw_fin H
  have hrfin := ctx_recv_fin H
  have hreads := H.recs.2.1
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases H.st with h0 | h0 | h0
    · exact fun at' hs => absurd hs (ctx_cw_fin H h0 at')
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inl h0)
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inr (Or.inl h0))
  have hfinmax : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → at'.val < c.send.max.val := by
    intro at' hs
    have := (hfin_flight at' hs).2
    omega
  have hestL := TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu
  have issMax := Nat.lt_of_lt_of_le hiu H.env.una_le_max
  have hss0 := H.match0.snd_sync hft issMax
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
  have hmem : inc ∈ cs (slotRecordId at_ c) := List.mem_of_getLast? hlast
  -- the row after the receive (`close_go_same_ack_ecn_row`)
  obtain ⟨rst, ragr, runa, rmax, rece, rcut, -, -, -, rhold, -, rfloor, -, -, rmono, -, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_same_ack_ecn_row (bufLaw laws) (runsLaw laws)
      H.env hst3 hrfin hcwfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run H.lift hle hfin_flight
  obtain ⟨hcwr, hru_ge, hru_le⟩ := rcut hcut
  have hru : c'.ecn.reduced_until ≠ c.ecn.reduced_until := by
    intro heq
    apply hcut.2
    right; right
    rw [← heq]
    exact hru_ge
  have hfinS : c'.send.fin = c.send.fin := nonadv_fin_kept H hle
  have hissK : c'.send.iss = c.send.iss :=
    (TcpLayerTopCloseArriveClosingGoFields.close_go_send_any (bufLaw laws) (runsLaw laws) H.env
      hst3 hrfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run).2.2.2.1
  have hsynS : c'.state ≠ .SynSent := by
    rw [rst]; exact hnss
  obtain ⟨hcw', hss', hmss'⟩ := nonadv_cut_cong H hiu hle hnf hnf2
  have hun := nonadv_una_kept H hiu hle
  -- the cut's facts on the log
  obtain ⟨_, -, -, htr⟩ := (H.reads.1 (slotRecordId at_ c) H.match0.in_names).2.2.2.2.2.2.2.2 inc
    hmem
  replace htr := htr.cookie_eq (TcpLayerCookie.own_rebuilt_false_keyless H.reads H.match0.in_names hmem)
  have hsent := TcpLayerTopReducedWindowCut.sentNew_le_of_trace htr H.match0 hft issMax
    H.env.una_le_max H.env.flight_le
  obtain ⟨hece, hmay, hred⟩ := TcpLayerTopEceCutReaction.eceCut_facts H.match0 hreads hft hnss
    (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv hnsr) rfl rfl rfl hsent hseg hcut
  -- the reaction: the cut's congestion record and `cwndReduced`
  have hqr := TcpLayerTopEceCutReaction.quietReaction_of_ru_ne (t := c.now.val) (r := true) hru
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := H.rel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now := by
        rw [H.rel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [H.now_eq]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads H.reads htimeH H.match0.in_names inc
      hmem
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) H.rel H.reads H.rows H.slot
    (H.st.imp_left fun hcw => by rw [hcw]; trivial) H.cs_nm H.match0 H.recs H.net_eq H.syn
  have hsmssCap : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
        (entries inc.log ++ [Entry.received X m]) := by
    simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
      hrb.smss_cap hestL H.ret (arv.ce && rxInWin c arv.segment && ecnOn c)
        (sampOf c sg.stamps ack tv) none none []
  obtain ⟨⟨pc, hpc, hpcw, hpss, hpsm⟩, -⟩ := H.match0.cong_sync hft hestL
  have hpc' : congestionNow (entries inc.log) =
      some ⟨c.congestion.cwnd.val, c.congestion.ssthresh.val, c.congestion.mss.val⟩ := by
    rw [hpc, ← hpcw, ← hpss, ← hpsm]
  have hproj1 : proj (entries inc.log ++ [Entry.received X m]) = inc.proto ++ [.received X] :=
    TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received _ X m
  obtain ⟨f1, f2, f3, f4, f5⟩ := open_flags H (nonadv_ofa H hiu hle)
  refine ⟨_, _, _, out_of_parts (hloss := fun t y h =>
    False.elim (TcpLayerTopDataGeneralGoSameAckCong.quietReaction_no_loss c c' _ true t y h)) H hiu (close_go_retransmit_armed H) none false
    (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val true) ?_ ?_ ?_ ?_
    (fun _ hl0 _ h3 => absurd (close_go_third_fast H hiu hl0 h3) hnf2)
    (nonadv_reaction H hiu hle) ?_ ?_ ?_ (quietCut_es_closed _ _ _)⟩
  · -- the reactions
    rw [hqr]
    intro e he
    rw [TcpLayerTopDataProcBurst.optCwnd_true] at he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨Or.inr (Or.inl ⟨_, _, rfl⟩), rfl⟩
    rw [List.mem_singleton] at he
    subst he
    exact ⟨Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)), rfl⟩
  · rw [hqr]
    intro e he
    rw [TcpLayerTopDataProcBurst.optCwnd_true] at he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    rw [List.mem_singleton] at he
    subst he
    rfl
  · intro _
    rw [hr, hqr]
    exact TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inl ⟨rfl, by
      rw [TcpLayerTopDataProcBurst.optCwnd_true]; exact Nat.le_of_eq rfl⟩)
  · -- `ReactionStep`: the cut's record (`same_ack_quiet_cut_step`)
    rw [hr]
    change ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received X m ::
        TcpLayerTopDataProcBurst.optEntry (none : Option Nat)
          (fun n => Entry.report (X).t (.urgent n)))
      (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' (X).t true)
    refine TcpLayerTopEceCutReaction.same_ack_quiet_cut_step config.receive_bytes key net
      htime hun ?_ hru hpc' hcw' hss' (Nat.le_of_eq (congrArg UScalar.val hmss'))
      (fun _ hE => absurd hE (by rw [enters_false H hiu hnf2]; decide)) ?_ ?_ rfl hece hmay hred
    · intro _
      change ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648
      rw [hss0.2.1, hss0.2.2.1, UInt32.toNat_sub]
      simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
      have := H.env.una_le_max; have := H.env.flight_le
      omega
    · show c'.congestion.mss.val ≤ _
      rw [hmss']
      simpa [TcpLayerTopDataProcBurst.optEntry] using hsmssCap
    · intro _
      have hp : proj (entries inc.log ++ Entry.received X m ::
          TcpLayerTopDataProcBurst.optEntry (none : Option Nat)
            (fun n => Entry.report (X).t (.urgent n))) = inc.proto ++ [.received X] := hproj1
      simp only [hp]
      exact ⟨f1, f2, f3, f4, f5⟩
  · -- `cong_sync`
    exact nonadv_cong_rq H hiu hle hnf hnf2 _ (Or.inr ⟨c.now.val, true, hqr⟩)
      (fun _ h => by rw [fastRetransmitRecord_false H hiu hnf2] at h; cases h)
      (fun _ => ⟨hcw', hss'⟩)
  · -- `ecn_sync`: the cut arm of `same_ack_ecn_sync_open`
    intro _
    rw [hr]
    have hb : TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn = ecnOn c := by
      unfold TcpLayerTopDataGeneralGo.ecnB ecnOn; rfl
    have hceq : (rxInWin c arv.segment && ce && ecnOn c) =
        (arv.ce && rxInWin c arv.segment && ecnOn c) := by
      cases hE : c.agreed.ecn with
      | Off => simp [ecnOn, hE]
      | On =>
        have hce : ce = arv.ce :=
          Bool.eq_iff_iff.mpr ⟨fun h0 => H.ce_arv h0, fun h0 => H.ce_back h0 hE⟩
        rw [hce]
        cases arv.ce <;> cases rxInWin c arv.segment <;> rfl
    have hfl : arv.segment.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
    obtain ⟨rs0, t0, hsplit, hcwr0, hle0, hsig⟩ :=
      TcpLayerTopEceCutReaction.quietReaction_cut_case (a := inc.agreed) (tr := entries inc.log)
        (x := X) (m := m) (t := c.now.val) hfl rfl hcut hmay hru hcwr hru_le
    refine TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_open
      (rs := TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val true) (x := X)
      H.match0 hft hntw (fun h => by rw [hestL] at h; cases h)
      (fun _ => TcpLayerTopCloseArriveClosingGoTiming.established_snoc_rx inc.agreed inc.proto X
        H.syn hestL)
      rfl H.syn hun rfl ?_ ragr runa rmax hfinS issMax ?_
      (hreads.ecn_off_quiet hft) (Or.inr ⟨rs0, t0, hsplit, hcwr0, hle0, hsig⟩) rhold rmono ?_
      hissK hsynS ?_ ?_ (fun e => absurd e (by omega)) ?_
    · rw [hqr]
      intro e he
      rw [TcpLayerTopDataProcBurst.optCwnd_true] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inl (Or.inl ⟨_, _, rfl⟩)
      rw [List.mem_singleton] at he
      subst he
      exact Or.inl (Or.inr (Or.inl ⟨_, rfl⟩))
    · rw [rece, hb, hceq, ← hfl]
      try rfl
    · intro _ _ _ _ hcw
      obtain ⟨th, hdl, -⟩ := rfloor hcut hcw
      refine ⟨th, ?_⟩
      rw [core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val] at hdl
      have hfar : seq.FAR.val = 18446744073709551615 := by
        simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
      have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
        simp [U64.max, U64.numBits]
      rw [hmax, hfar] at hdl
      have hnat : min (c.now.val + c.rtt.rto.val) seq.FAR.val ≤ c'.timers.retransmit.val := by
        have _rtt_0 : c.rtt.rto.val = c.incarnation.rtt.rto.val := rfl
        rw [hfar]; omega
      have hcast : (min ((c.now.val : Rat) + (c.rtt.rto.val : Rat)) (seq.FAR.val : Rat)) =
          ((min (c.now.val + c.rtt.rto.val) seq.FAR.val : Nat) : Rat) := by
        push_cast; rfl
      rw [hcast]
      exact_mod_cast hnat
    · intro rs1 t1 _
      exact ⟨TcpLayerTopCloseArrivePeerFinResidual.peerFin_iss_lt_dataEnd H.env H.match0 hst6
        hreads.fin_past_iss hfinmax, hru_ge⟩
    · intro hnil
      rw [hqr, TcpLayerTopDataProcBurst.optCwnd_true] at hnil
      cases hnil
    · intro hnil
      rw [hqr, TcpLayerTopDataProcBurst.optCwnd_true] at hnil
      cases hnil
  · -- `stream_closed`: the arrival closes its own closures (`sc_rx_cut`: the cut's record, then
    -- `.cwndReduced`)
    have vcong := tail_cong H
    rw [hqr, TcpLayerTopDataProcBurst.optCwnd_true]
    refine sc_rx_cut H hiu hle hcut _
      (k := (burstEs (X).t (rttOf c sg.stamps ack tv) none none false).length)
      (k' := (burstEs (X).t (rttOf c sg.stamps ack tv) none none false).length + 1)
      (t := c.now.val) (t' := c.now.val)
      ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ ?_
      (by rw [vcong]; exact ⟨rfl, rfl, rfl⟩) ?_
    · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      rfl

/-! ### An advancing ACK with a cut -/

theorem classD_adv_out [noCookie : NoCookieKey cookieKey] (H : CTX) (hD : ClassD c c2 sg ack) (hadv : c.send.una.val < ack.val) :
    ∃ optCong emit rr, OUT (rttOf c sg.stamps ack tv) optCong emit rr :=
  TcpLayerTopCloseArriveClosingGoClassDAdv.classD_adv_out H hD hadv

/-- **Class D**: the ECN-Echo cut outside fast recovery, on an advancing ACK or one of nothing
new. -/
theorem classD_out [noCookie : NoCookieKey cookieKey] (H : CTX) (hD : ClassD c c2 sg ack) :
    ∃ optCong emit rr, OUT (rttOf c sg.stamps ack tv) optCong emit rr := by
  by_cases hadv : c.send.una.val < ack.val
  · exact classD_adv_out H hD hadv
  · exact classD_nonadv_out H hD (Nat.le_of_not_lt hadv)

end Classes

end TcpLayerTopCloseArriveClosingGoClassD
