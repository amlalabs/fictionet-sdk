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
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ClassBAdvOut
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.NonadvFinKept
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTimingFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTsSync
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TakesTextIssLtUnaOfFast
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Iff
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.RecordBounds
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.SameAckCongSyncQuiet
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.SameAckRoundCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Host.TakeGeneralGoSameAckQuiet
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Observers
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Spec
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.ReducedWindowCut
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.Close
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag

/-! # Class B on an ACK of nothing new (`TcpLayerTopCloseArriveClosingGoClassBNonadv`)

A CLOSE-WAIT, CLOSING or LAST-ACK row in fast recovery (`c.congestion.recovery = .Fast`) past the
ACK check on an ACK of nothing new (SEG.ACK ≤ SND.UNA). In fast recovery there is no ECN-Echo cut
(`TcpLayerTopReducedWindowCut.not_eceCut_of_fast`) and no first or third duplicate ACK
(`DupFirstGuard` needs the row outside fast recovery), and the ACK check keeps the recovery state.
The reaction after the receive is the same-ACK quiet reaction (`quietReaction c c' t false`): the
ACK check's congestion record when it moved cwnd or ssthresh (the window inflation of RFC 5681
section 3.2 step 4, or the SACK recovery window of RFC 6675), its step from
`TcpLayerTopDataGeneralGoReactCong.same_ack_record_step`.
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
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

open TcpLayerTopCloseArriveClosingGoClasses

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoClassBNonadv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Classes

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
  {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
  {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
  {ack : U64} {tv : U32}

set_option hygiene false in
local notation "CTX" => Ctx mem laws config key cookieKey deviceMtu s s' cs l h now at_ c c2 c' init inc rs net bts arv
  m sg bytes netR decoded sack sack_len ce ack tv

set_option hygiene false in
local notation "OUT" => Out mem laws (config.places (slotRecordId at_ c)) key cookieKey deviceMtu s' l at_ c c' inc net bts arv m sg ack tv

set_option hygiene false in
local notation "X" => xOf (runsLaw laws) c bts arv sg ack tv

set_option hygiene false in
local notation "NM" => slotRecordId at_ c


theorem fast_recovery_kept (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hle : ack.val ≤ c.send.una.val) (hf : c.congestion.recovery = .Fast) :
    c2.congestion.recovery = c.congestion.recovery := by
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim
  -- the ACK check: the recovery state kept, the round's send count read
  obtain ⟨cg0, c30, hframe0, -, hdupq0, hnodup0, hentry0, -, -⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) H.env.sacked hlim H.env.cong
      H.env.cold (Nat.le_trans H.env.iss_lo H.env.iss_le_una) (Nat.le_of_lt H.env.max_lim) hopen
      H.go H.lift hle
  obtain ⟨-, f0rec, f0recov, f0dup, -, -, -⟩ := hframe0
  rcases hentry0 with ⟨same, -⟩ | ⟨r3, -, -, entered, -⟩
  · rw [same]
    by_cases hA : ack = c.send.una ∧ sg.text = 0#usize ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val ∧
        c.has_rx_ack_window = true ∧ c.last_rx_ack_window = sg.window
    · have hng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg0 c.send.una := by
        rintro ⟨g1, -, -⟩
        exact g1 (by rw [f0recov]; exact hf)
      have e := congrArg congestion.Congestion.recovery (hdupq0 hA.1 hiu hA.2 hng).1
      exact e.trans f0recov
    · have e := congrArg congestion.Congestion.recovery
        (hnodup0 (fun ha _ t => hA ⟨ha, t⟩)).1
      exact e.trans f0recov
  · rw [show c2.congestion.recovery = .Fast from entered.2.2.2.2.1, hf]

/-- An ACK of nothing new in fast recovery does not pass SND.UNA on the wire, and is no first
duplicate (`DupFirstGuard` needs the row outside fast recovery). -/
theorem nonadv_noadv (H : CTX) (hle : ack.val ≤ c.send.una.val)
    (hf : c.congestion.recovery = .Fast) :
    lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false ∧
      (arv.segment.header.ack = UInt32.ofNat c.send.una.val →
        ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
          TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window)) := by
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  refine ⟨?_, fun _ g => g.2.2.2.2.1 hf⟩
  rcases Nat.lt_or_ge ack.val c.send.una.val with hlt | hge
  · exact (TcpLayerTopDataArriveQuietResidual.quiet_slice_noadv_guard H.env hseg H.lift
      (Or.inl hlt)).1
  · have hlim : c.send.una.val < seq.LIMIT.val :=
      Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim
    have hge4 : 4294967296 ≤ c.send.una.val := by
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
    have wire : arv.segment.header.ack = UInt32.ofNat c.send.una.val ↔
        sg.ack.val = c.send.una.val % 4294967296 := by
      rw [hseg.ack, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hb32]
    have hw : arv.segment.header.ack = UInt32.ofNat c.send.una.val := by
      rw [wire, ← TcpLayerAcceptable.at_next _ _ hge4 hb32, ← value]
      omega
    exact TcpLayerTopDataGeneralGo.not_lt32_of_eq hw

theorem classB_nonadv_ecn (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hle : ack.val ≤ c.send.una.val) (hf : c.congestion.recovery = .Fast) :
    Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false
        (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val false)) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false
        (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val false)) := by
  have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hle
  have hr : rttOf (runsLaw laws) c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf; simp [hnadv]
  rw [hr]
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hntw : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := by
    exact ctx_cw_fin H
  have hrfin := ctx_recv_fin H
  have hreads := H.recs.records.2.1
  have hnc : ¬ eceCut c sg := TcpLayerTopReducedWindowCut.not_eceCut_of_fast hreads hft hf
  obtain ⟨hnoadv, -⟩ := nonadv_noadv H hle hf
  have hkept := fast_recovery_kept H hiu hle hf
  obtain ⟨-, -, hst', -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      hrfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have vcong : c'.congestion = c2.congestion := by rw [hshape]
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases H.st with h0 | h0 | h0
    · exact fun at' hs => absurd hs (ctx_cw_fin H h0 at')
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inl h0)
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inr (Or.inl h0))
  have hestL := TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu
  -- the row: the ECN state (`close_go_same_ack_ecn_row`)
  obtain ⟨rst, ragr, runa, rmax, rece, -, rkeep, -, -, rhold, -, -, -, -, holdLater, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_same_ack_ecn_row (bufLaw laws) (runsLaw laws)
      H.env hst3 hrfin hcwfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run H.lift hle hfin_flight
  have hfinS : c'.send.fin = c.send.fin := nonadv_fin_kept H hle
  -- the reduction marker's row facts (clause 11): ISS kept, the state kept (not SYN-SENT)
  have hissK : c'.send.iss = c.send.iss :=
    (TcpLayerTopCloseArriveClosingGoFields.close_go_send_any (bufLaw laws) (runsLaw laws) H.env
      hst3 hrfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run).2.2.2.1
  have hsynS : c'.state ≠ .SynSent := by
    rw [rst]; rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  -- the spec: SND.UNA kept
  have hss0 := H.match0.snd_sync hft (Nat.lt_of_lt_of_le hiu H.env.una_le_max)
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hnew_f : acksNew inc.agreed inc.proto X = false := by
    rw [TcpLayerTopCloseArrivePeerFinInputs.peerFin_go_acks_new (mem := mem) (laws := laws) H.env
      hiss_some hseg H.ackf H.go H.lift]
    exact decide_eq_false hnadv
  have hun : (sndState inc.agreed (inc.proto ++ [.received X])).una =
      (sndState inc.agreed inc.proto).una := by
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
  -- the ECN-Echo owed: the CE mark the native run takes is the arrival's when ECN is on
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
  -- no first duplicate: it would put the ACK check's row in fast recovery
  have hnofirst : ¬ (ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
      TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) := by
    rintro ⟨-, -, -, -, guard, -⟩
    exact guard.2.2.1 hf
  obtain ⟨kcwr, kru⟩ := rkeep hnc hnofirst hkept
  have hproj : proj (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val false) = [] := by
    unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
    split <;> rfl
  have hcongL : ∀ pc, congestionNow (entries inc.log) = some pc →
      pc.cwnd = c.congestion.cwnd.val := by
    intro pc hpc
    obtain ⟨⟨c0, h0, hcw, -⟩, -⟩ := H.match0.cong_sync hft hestL
    rw [h0] at hpc
    cases hpc
    exact hcw
  have hclose : c.state = .Closing → c2.state ≠ .TimeWait := by
    intro hcl h2
    have e : c2.state = c.state := hst'.symm.trans rst
    rw [e, hcl] at h2
    cases h2
  refine TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_open (rs := (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val false)) (x := X) H.match0
    hft hntw (fun h => by rw [hestL] at h; cases h)
    (fun _ => TcpLayerTopCloseArriveClosingGoTiming.established_snoc_rx inc.agreed inc.proto X
      H.syn hestL)
    rfl H.syn hun rfl (TcpLayerTopDataGeneralGoSameAckReact.urgent_quiet_entries c.now.val none _
      (TcpLayerTopDataGeneralGoSameAckReact.quietReaction_quiet c c' c.now.val false))
    ragr runa rmax hfinS
    (Nat.lt_of_lt_of_le hiu H.env.una_le_max) ?_
    (hreads.ecn_off_quiet hft) (Or.inl ⟨hproj, kcwr, kru⟩) rhold
    (.of_later holdLater) ?_ hissK hsynS
    (fun rs0 t h => by
      exfalso
      unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction at h
      split at h
      · simp at h
      · rcases rs0 with _ | ⟨a, _ | ⟨b, l0⟩⟩ <;>
          simp [TcpLayerTopDataProcBurst.optCwnd] at h) ?_ (fun e => absurd e (by omega))
    (fun hp _ => TcpLayerTopDataGeneralGoSameAckFields.quietReaction_quietRed (u := none) rfl hcongL
      (fun _ hlt => TcpLayerTopDataGeneralGoSameAckFields.same_ack_quiet_drop_sack (x := X)
        (bufLaw laws) (runsLaw laws) H.env H.match0 hseg H.go hopen hclose hnoadv
        (fun _ g => g.2.2.1.2.2.1 hf) hkept (hreads.cwnd_le_largest hft).1 hnc
        (by rw [vcong] at hlt; exact hlt)) hp)
  · rw [rece, hb, hceq, ← hfl]
    try rfl
  · intro _ hece hon hng _
    have hece' : arv.segment.header.flags.ece = true := hece
    have hblk : TcpLayerTopDataGeneralGoSameAckFields.eceBlock c sg = true := by
      unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock ecnOn
      rw [hon, TcpLayerTopDataGeneralGoSameAckFields.ece_bit, ← hfl]
      simp [hece']
    exact absurd ⟨hblk, hng⟩ hnc
  · intro _ hece hon hne'
    by_contra hng
    have hece' : arv.segment.header.flags.ece = true := hece
    have hblk : TcpLayerTopDataGeneralGoSameAckFields.eceBlock c sg = true := by
      unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock ecnOn
      rw [hon, TcpLayerTopDataGeneralGoSameAckFields.ece_bit, ← hfl]
      simp [hece']
    exact hnc ⟨hblk, fun g => g.elim hne' hng⟩

theorem classB_nonadv_cong (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hle : ack.val ≤ c.send.una.val) (hf : c.congestion.recovery = .Fast) :
    Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false
        (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val false)) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false
        (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val false)) := by
  have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hle
  have hr : rttOf (runsLaw laws) c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf; simp [hnadv]
  rw [hr]
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hntw : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hnss : c.state ≠ .SynSent := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hrfin := ctx_recv_fin H
  have hestL := TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim
  have issMax := Nat.lt_of_lt_of_le hiu H.env.una_le_max
  have hss0 := H.match0.snd_sync hft issMax
  -- the receive tail keeps the ACK check's row
  obtain ⟨-, -, -, -, -, -, -, -, vsend, vagr, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      hrfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have vcong : c'.congestion = c2.congestion := by rw [hshape]
  have vcold : c'.send_cold = c2.send_cold := by rw [hshape]
  have vends : c'.ends = c2.ends := by rw [hshape]
  have vhas : c'.has_rx_ack_window = c2.has_rx_ack_window := by rw [hshape]
  have vlast : c'.last_rx_ack_window = c2.last_rx_ack_window := by rw [hshape]
  -- no first duplicate: it would put the ACK check's row in fast recovery
  have hquiet : ack = c.send.una → sg.text = 0#usize → ((sg.flags &&& arrive.FIN) != 0#u8) = false →
      c.send.una.val < c.send.max.val →
      ¬ TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window :=
    fun _ _ _ _ g => g.2.2.1 hf
  -- the ACK check: the recovery state kept, the round's send count read
  obtain ⟨cg0, c30, hframe0, -, hdupq0, hnodup0, hentry0, -, quietRound⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) H.env.sacked hlim H.env.cong
      H.env.cold (Nat.le_trans H.env.iss_lo H.env.iss_le_una) (Nat.le_of_lt H.env.max_lim) hopen
      H.go H.lift hle
  have hkept : c2.congestion.recovery = c.congestion.recovery :=
    fast_recovery_kept H hiu hle hf
  -- the ACK check's row: SND.UNA, SND.MAX, the agreement, the ends, the window heard
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := H.env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack1, step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      _ _ _ _ (bufLaw laws) (runsLaw laws) c sg sack sack_len H.env.state H.env.cold
      H.env.send_buf H.env.flight.planning H.env.sacked H.env.iss_lo
      (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
      H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
      (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
      H.env.cong H.env.rtt_valid H.env.rtt_bounded hflight
  rw [H.go] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [H.lift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have rangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out outside (by intro h; cases h)
  have inRangeFacts := inside rangeInside
  have una2 := inRangeFacts.una_after
  have max2 := inRangeFacts.max_kept
  have ends2 := inRangeFacts.ends_kept
  have agr2 := inRangeFacts.agreed_kept
  have has2 := inRangeFacts.has_rx_ack_window
  have last2 := inRangeFacts.last_rx_ack_window
  simp only [hnadv, ↓reduceIte] at una2
  -- the duplicate count and the recovery point (`same_ack_quiet_cong`), round_end and the cold
  -- send fields (`same_ack_round_cold`)
  obtain ⟨cg, hframe, -, hdupq, hnodup, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckCong.same_ack_quiet_cong
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) H.env.sacked hlim H.env.cong
      H.env.cold (Nat.le_trans H.env.iss_lo H.env.iss_le_una) (Nat.le_of_lt H.env.max_lim) hopen
      H.go H.lift hle hkept
  have fmss := hframe.mss_kept
  have frec := hframe.recover_kept
  have frecov := hframe.recovery_kept
  have fdup := hframe.duplicate_acks_kept
  obtain ⟨cg', hframe', hround', hq1, hq2⟩ :=
    TcpLayerTopDataGeneralGoSameAckCong.same_ack_round_cold
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) H.env.sacked hlim H.env.cong
      H.env.cold (Nat.le_trans H.env.iss_lo H.env.iss_le_una) (Nat.le_of_lt H.env.max_lim) hopen
      H.go H.lift hle hkept
  have fmss' := hframe'.mss_kept
  have frec' := hframe'.recover_kept
  have frecov' := hframe'.recovery_kept
  have fdup' := hframe'.duplicate_acks_kept
  -- the arrival's SEG.ACK against SND.UNA on the wire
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
  -- RFC 5681's duplicate ACK against the native duplicate test
  let duplicateTest := sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
    c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
    c.last_rx_ack_window = sg.window
  have hiff : isDuplicateAck inc.agreed inc.proto X = true ↔ ack = c.send.una ∧ duplicateTest := by
    cases hfinb : arv.segment.header.flags.fin
    · have iss : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
      have synced : (sndState inc.agreed inc.proto).synAcked = true := by
        rw [hss0.2.2.2.1]; exact decide_eq_true hiu
      constructor
      · intro dup
        have test := dup
        rw [TcpLayerTopDataProcSnd.isDuplicateAck_open _ _ _ rfl H.ackf iss synced H.syn hfinb]
          at test
        simp only [Bool.and_eq_true, beq_iff_eq] at test
        have hak := test.1.2.trans H.env.snd_una
        have iff := TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff (bufLaw laws) (runsLaw laws)
          H.env H.match0 hft hseg hiu rfl H.ackf H.syn hak
        exact ⟨hwire.mp hak, iff.mp dup⟩
      · rintro ⟨positionEq, tests⟩
        exact (TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff (bufLaw laws) (runsLaw laws)
          H.env H.match0 hft hseg hiu rfl H.ackf H.syn (hwire.mpr positionEq)).mpr tests
    · have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
        have h1 := TcpLayerArrive.has_fin sg.flags
        rw [TcpLayerHas.has_eq] at h1
        exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hfinb)
      rw [TcpLayerTopCloseArrivePeerFinInputs.peerFin_isDuplicateAck_false inc.agreed inc.proto X
        hfinb]
      constructor
      · intro h0; cases h0
      · rintro ⟨-, t⟩
        exact Bool.noConfusion (hfin_u8.symm.trans t.2.1)
  have hrow : c2.congestion.mss = c.congestion.mss ∧
      c2.congestion.recover = c.congestion.recover ∧
      c2.congestion.recovery = c.congestion.recovery ∧
      c2.congestion.duplicate_acks.val =
        (if isDuplicateAck inc.agreed inc.proto X then
          min (2 ^ 64 - 1) (c.congestion.duplicate_acks.val + 1)
        else c.congestion.duplicate_acks.val) := by
    by_cases hA : ack = c.send.una ∧ duplicateTest
    · obtain ⟨positionEq, tests⟩ := hA
      have hng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una := by
        rintro ⟨g1, g2, g3⟩
        exact hquiet positionEq tests.1 tests.2.1 tests.2.2.1 ⟨tests.2.2.2.1, tests.2.2.2.2,
          by rw [← frecov]; exact g1, by rw [← fdup]; exact g2, by rw [← frec]; exact g3⟩
      obtain ⟨heq, hd, -, -⟩ := hdupq positionEq hiu tests hng
      rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr ⟨positionEq, tests⟩))]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [heq, fmss]
      · rw [heq, frec]
      · rw [heq, frecov]
      · rw [hd, fdup]
    · have heq := (hnodup (fun ack0 _ tests => hA ⟨ack0, tests⟩)).1
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hA (hiff.mp h)))]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [heq, fmss]
      · rw [heq, frec]
      · rw [heq, frecov]
      · rw [heq, fdup]
  have cold : c2.congestion.round_end = cg'.round_end ∧
      TcpLayerTopDataGeneralGoSameAckCong.ColdKeep c c2 := by
    by_cases duplicate : ack = c.send.una ∧ sg.text = 0#usize ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val
    · exact hq1 duplicate (fun hhas hlast hg =>
        hquiet duplicate.1 duplicate.2.1 duplicate.2.2.1 duplicate.2.2.2 ⟨hhas, hlast,
          by rw [← frecov']; exact hg.1, by rw [← fdup']; exact hg.2.1,
          by rw [← frec']; exact hg.2.2⟩)
    · exact hq2 duplicate
  have hround : c2.congestion.round_end = c.congestion.round_end ∨
      c2.congestion.round_end = c.send.max := by rw [cold.1]; exact hround'
  -- the round's send count: kept, or reset by the SACK blocks with SACK agreed
  have hagreedOn : c.agreed.sack = conn.Sack.On → sackAgreed inc.proto = true := by
    obtain ⟨hpeerOn, hourOn⟩ := H.match0.agreed_sack_sync hft hnss hntw
    have hsynsNe : ourSyns inc.proto ≠ [] := by
      intro hnil
      have hnone :=
        TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil
      have hiss1 := hss0.1
      rw [hnone] at hiss1; cases hiss1
    intro on
    unfold sackAgreed
    simp only [Bool.and_eq_true]
    exact ⟨hourOn on hsynsNe, hpeerOn.mp on⟩
  have roundSent : c'.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨
      (c'.send_cold.ep_seg_sent = 0#u64 ∧
        (sackAgreed inc.proto = true ∨ c.send.una = c.send.max)) := by
    have hsent : TcpLayerTopDataGeneralGoReactCong.SackRoundRead c c2 := by
      rcases Nat.lt_or_ge ack.val c.send.una.val with hlt | hge
      · exact quietRound.2.2.2.1 hlt
      · exact quietRound.2.2.2.2.1 (UScalar.eq_of_val_eq (by omega)) hkept
          (H.match0.repair_sack_sync hft)
    rw [vcold]
    rcases hsent with same | ⟨reset, on⟩
    · exact Or.inl same
    · exact Or.inr ⟨reset, Or.inl (hagreedOn on)⟩
  -- the log: SND.UNA kept
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hnew : acksNew inc.agreed inc.proto X = false := by
    rw [TcpLayerTopCloseArrivePeerFinInputs.peerFin_go_acks_new (mem := mem) (laws := laws) H.env
      hiss_some hseg H.ackf H.go H.lift]
    exact decide_eq_false hnadv
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := TcpLayerTopDataGeneralGoSameAckCong.ColdKeep.trans cold.2
    (TcpLayerTopDataGeneralGoSameAckCong.ColdKeep.of_eq vcold)
  refine TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_quiet (ur := []) (rq := (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val false))
    H.match0 hft hestL rfl H.ackf hnew
    (by rw [vsend, una2]) (by rw [vsend, max2]) (by rw [vagr, agr2]) (by rw [vends, ends2])
    (by rw [vcong]; exact hrow.1) (by rw [vcong]; exact hrow.2.1) (by rw [vcong]; exact hrow.2.2.1)
    (by rw [vcong]; exact hrow.2.2.2) (by rw [vcong]; exact hround)
    ⟨k1, k2, k3, k4, k5, k6⟩ roundSent (by rw [vhas, has2]) ?_ (Or.inl rfl)
    ?_ (fun _ _ => hf) (fun h => absurd hf h) hntw
  · rw [vlast, last2]
    change sg.window.val = arv.segment.header.window.toNat
    rw [hseg.window, UInt16.toNat_ofNat']
    have hb : sg.window.val < 65536 := sg.window.hBounds
    exact (Nat.mod_eq_of_lt hb).symm
  · by_cases hu : c'.congestion.cwnd = c.congestion.cwnd ∧
        c'.congestion.ssthresh = c.congestion.ssthresh ∧ c'.ecn.reduced_until = c.ecn.reduced_until
    · left
      refine ⟨?_, hu.1, hu.2.1⟩
      unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
      rw [ite_eq_left_of_eq_true _ _ (eq_true hu)]
    · right
      refine ⟨c.now.val, false, ?_⟩
      unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
      rw [ite_eq_right_of_eq_false _ _ (eq_false hu)]

/-- `ReactionStep` of the quiet reaction in fast recovery: nothing when the ACK check kept cwnd,
ssthresh and `reduced_until`, else its congestion record
(`TcpLayerTopDataGeneralGoReactCong.same_ack_record_step`, no cut; the third-duplicate premise is
vacuous: fast recovery is a loss episode or recovery on the log, `cong_sync`). -/
theorem classB_nonadv_step (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hle : ack.val ≤ c.send.una.val) (hf : c.congestion.recovery = .Fast) :
    ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received X m ::
        burstEs c.now.val (rttOf (runsLaw laws) c sg.stamps ack tv) none none false)
      (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val false) := by
  have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hle
  have hr : rttOf (runsLaw laws) c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf; simp [hnadv]
  rw [hr]
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hestL := TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu
  intro offer handed
  by_cases hu : c'.congestion.cwnd = c.congestion.cwnd ∧
      c'.congestion.ssthresh = c.congestion.ssthresh ∧ c'.ecn.reduced_until = c.ecn.reduced_until
  · have hnil : (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val false) = [] := by
      unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
      exact ite_eq_left_of_eq_true _ _ (eq_true hu)
    rw [hnil]
    exact TcpLayerTopDataGeneralGoReact.reactionStep_nil _ _ _ _ _ _
  have hrs_eq : (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val false) =
      Entry.congestion c.now.val
        ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ ::
      TcpLayerTopDataProcBurst.optCwnd false c.now.val := by
    unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
    rw [ite_eq_right_of_eq_false _ _ (eq_false hu)]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have vcong : c'.congestion = c2.congestion := by rw [hshape]
  rw [hrs_eq, vcong]
  obtain ⟨hnoadv, hquietc⟩ := nonadv_noadv H hle hf
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [H.cs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := H.rel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [H.rel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [H.now_eq]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads H.reads htimeH H.match0.in_names inc
      hmem
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) H.rel H.reads H.rows H.slot
    (H.st.imp_left fun hcw => by rw [hcw]; trivial) H.cs_nm H.match0 H.recs H.net_eq H.syn
  have hsmssCap : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed
        (entries inc.log ++ [Entry.received X m]) := by
    simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
      hrb.smss_cap hestL H.ret (arv.ce && rxInWin c arv.segment && ecnOn c)
        (sampOf (runsLaw laws) c sg.stamps ack tv) none none []
  exact TcpLayerTopDataGeneralGoReactCong.same_ack_record_step (optUrg := none) (reduced := false)
    (config.receive_bytes (slotRecordId at_ c)) key net (bufLaw laws) (runsLaw laws) H.env H.match0 hiu H.go hseg rfl
    H.ackf H.syn hnoadv (fun h _ => hquietc h) (fast_recovery_kept H hiu hle hf) htime
    (fun _ _ _ hinRec hnoEp => by
      exfalso
      rcases (H.match0.cong_sync hft hestL).2.2.2.2.2.1.mp hf with h1 | h2
      · rw [hinRec] at h1; cases h1
      · rw [hnoEp] at h2; cases h2)
    (fun h0 => by cases h0) hsmssCap

/-- **The congestion closures of class B on an ACK of nothing new**: the quiet reaction's record,
when it lowers cwnd, is the SACK recovery window (RFC 6675 section 5, `sack_window`), so in fast
recovery with SACK agreed (`same_ack_quiet_drop_sack`) it is the recovery's deflation
(`deflation_of_sack`); otherwise it does not lower cwnd. -/
theorem classB_nonadv_closed (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hf : c.congestion.recovery = .Fast) (hle : ack.val ≤ c.send.una.val) :
    ∀ j e, (burstEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none none false ++
        TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val false)[j]? = some e →
      TcpLayerTopStreamClosed.QuietEntry e ∨
        TcpLayerTopStreamClosed.CongClosed inc.agreed (entries inc.log)
          (Entry.received X m :: (burstEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none none false ++
            TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val false)) (j + 1) e := by
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hreads := H.recs.records.2.1
  have hnc : ¬ eceCut c sg := TcpLayerTopReducedWindowCut.not_eceCut_of_fast hreads hft hf
  obtain ⟨hnoadv, -⟩ := nonadv_noadv H hle hf
  have hkept := fast_recovery_kept H hiu hle hf
  obtain ⟨-, -, hst', -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have vcong : c'.congestion = c2.congestion := by rw [hshape]
  have hestL := TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu
  have hrst : c'.state = c.state := by
    obtain ⟨rst, -⟩ :=
      TcpLayerTopCloseArriveClosingGoTiming.close_go_same_ack_ecn_row (bufLaw laws) (runsLaw laws)
        H.env hst3 (ctx_recv_fin H) (ctx_cw_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
        H.lift hle (fun at' hs => by
          rcases H.st with h0 | h0 | h0
          · exact absurd hs (ctx_cw_fin H h0 at')
          · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
              H.match0 (Or.inl h0) at' hs
          · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
              H.match0 (Or.inr (Or.inl h0)) at' hs)
    exact rst
  have hclose : c.state = .Closing → c2.state ≠ .TimeWait := by
    intro hcl h2
    have e : c2.state = c.state := hst'.symm.trans hrst
    rw [e, hcl] at h2
    cases h2
  obtain ⟨⟨c0, h0, hcw, -⟩, -⟩ := H.match0.cong_sync hft hestL
  have hb : ∀ e ∈ (burstEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none none false : List (Entry Msg)),
      TcpLayerTopStreamClosed.QuietEntry e ∧ (e.isReaction = true ∧ e.isCongestion = false) ∧
        ((∀ t c, e ≠ .congestion t c) ∧ (∀ t c, e ≠ .idleRestart t c)) := by
    intro e he
    cases hr : rttOf (runsLaw laws) c sg.stamps ack tv <;>
      simp [hr, burstEs, TcpLayerTopDataProcBurst.optEntry] at he
    subst he
    exact ⟨trivial, ⟨rfl, rfl⟩, by simp, by simp⟩
  unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
  split
  · rw [List.append_nil]
    exact TcpLayerTopStreamClosedClose.esClosed_quiet (fun e he => (hb e he).1)
  · rw [TcpLayerTopDataProcBurst.optCwnd_false]
    refine TcpLayerTopStreamClosedClose.esClosed_one (fun e he => (hb e he).1)
      (fun _ he => nomatch he) ?_
    by_cases hlt : c'.congestion.cwnd.val < c.congestion.cwnd.val
    · obtain ⟨hrec, hsack⟩ := TcpLayerTopDataGeneralGoSameAckFields.same_ack_quiet_drop_sack
        (x := X) (bufLaw laws) (runsLaw laws) H.env H.match0 hseg H.go hopen hclose hnoadv
        (fun _ g => g.2.2.1.2.2.1 hf) hkept (hreads.cwnd_le_largest hft).1 hnc
        (by rw [vcong] at hlt; exact hlt)
      exact Or.inr (Or.inr (Or.inl (TcpLayerTopStreamClosedClose.deflation_of_sack
        (fun e he => (hb e he).2.1) hsack hrec)))
    · refine Or.inr (Or.inl fun pc hpc => ?_)
      rw [TcpLayerTopStreamClosedClose.congestionNow_rx_pre (fun e he => (hb e he).2.2), h0] at hpc
      cases hpc
      show c0.cwnd ≤ c'.congestion.cwnd.val
      omega

/-- **Class B on an ACK of nothing new** (SEG.ACK ≤ SND.UNA in fast recovery): the reaction after
the receive is the quiet reaction (`classB_nonadv_step`), with `nonadv_reaction`,
`classB_nonadv_cong` and `classB_nonadv_ecn`. -/
theorem classB_nonadv_out (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hf : c.congestion.recovery = .Fast) (hle : ack.val ≤ c.send.una.val) :
    ∃ optCong emit rr, OUT (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr :=
  ⟨_, _, _, out_of_parts (hloss := fun t y h =>
    False.elim (TcpLayerTopDataGeneralGoSameAckCong.quietReaction_no_loss c c' _ false t y h)) H hiu (close_go_retransmit_armed H) none false (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val false)
    (fun e he => ⟨TcpLayerTopDataGeneralGoSameAckReact.quietReact_reaction
        (TcpLayerTopDataGeneralGoSameAckReact.quietReaction_quiet c c' c.now.val false e he),
      TcpLayerTopDataGeneralGoSameAckFields.quietReaction_time c c' c.now.val false e he⟩)
    (fun e he => by
      rcases TcpLayerTopDataGeneralGoSameAckReact.quietReaction_quiet c c' c.now.val false e he with
        ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    (fun _ => TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inl ⟨rfl, by
      unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
      split <;> simp [TcpLayerTopDataProcBurst.optCwnd, List.filter_cons, Entry.isCongestion]⟩))
    (classB_nonadv_step H hiu hle hf)
    (fun _ _ _ h3 => (h3.2.2.2.2.2.2.1 hf).elim)
    (nonadv_reaction H hiu hle) (classB_nonadv_cong H hiu hle hf)
    (fun _ => classB_nonadv_ecn H hiu hle hf)
    (sc_rx_noCut H hiu (TcpLayerTopReducedWindowCut.not_eceCut_of_fast H.recs.records.2.1
      (by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial) hf) _)
    (classB_nonadv_closed H hiu hf hle)⟩

end Classes

end TcpLayerTopCloseArriveClosingGoClassBNonadv
