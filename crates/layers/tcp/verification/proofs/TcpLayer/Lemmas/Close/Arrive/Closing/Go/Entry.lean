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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ClassAEcn
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ClassBAdvOut
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.NonadvFinKept
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.AdvAck
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CongSync.PeerFinCongSyncPinned
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CongSync.PeerFinReactionStepPinned
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinEntryEcnSync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Pin
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Cubic.Sync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.Fw1JoinGeomCase
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TailAckKeepOfGeometry
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TakesTextIssLtUnaOfFast
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AdvOpenCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncOfAckViewCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.AdvCongSyncSliceEntry
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvFastCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvPrevLossFull
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.AdvEcnWalk
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.EnterSackRecoveryHold
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.ReducedWindowCut
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.Close
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Stream.Closed.PeerFin.ScPinAdv
import TcpLayer.Lemmas.Stream.Closed.Rx
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.AdvCutCong
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.Base
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.EnterSackRecoveryEceLe
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # The advancing SACK entry on a CLOSE-WAIT, CLOSING or LAST-ACK row (`TcpLayerTopCloseArriveClosingGoEntry`)

`Out` for an advancing ACK that takes the SACK entry (`advEntered`: from outside fast recovery,
or after a full ACK in it; RFC 6675 section 5, RFC 6582 section 3.2): the receive's burst carries
the congestion record of the values the ACK left before the entry (`exitCong`), no
`cwndReduced`, and the reaction list is the entry's loss reaction (`entryReaction`, with
`cwndReduced` when the window was reduced, `pinEntryRed`).

* `entry_reaction`: `AdvReactionOk` of the pre-entry record. After a full ACK the record is the
  deflated window (`adv_reaction_ok_fast`); outside fast recovery it is `open_ack`'s (Reno,
  `adv_reaction_ok_open`; CUBIC, `adv_cubic_reaction_ok_core` with the native CUBIC call's bound),
  or, with ECN-Echo, `handle_ece`'s values, which raise neither cwnd nor ssthresh (`AdvShape`'s
  cut case; CUBIC: `adv_cubic_reaction_ok_frame`).
* `cong_sync` and `ReactionStep` are the peer-`<FIN>` lemmas, stated over every open data state
  (`peerFin_est_bare_adv_cong_sync_any`, `peerFin_est_bare_adv_reaction_step`); `ecn_sync` is
  `peerFin_entry_ecn_sync`. The receive tail keeps the ACK check's row (`close_tail_any`), and the
  entry leaves SND.UNA below SND.MAX, so the ACK check keeps the state (`entry_state_kept`).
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
open TcpLayerTopCloseArrivePeerFinResidual (exitCong pinEntryRed)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoEntry

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- `exitCong` of a row whose recovery exit holds the values of `cg`. -/
theorem exitCong_of {Bf Rn : Type} {c2 : conn.Conn Bf Rn} {cg : congestion.Congestion}
    (h : c2.recovery_exit = some ⟨cg.cwnd, cg.ssthresh, cg.mss⟩) :
    exitCong c2 = some ⟨cg.cwnd.val, cg.ssthresh.val, cg.mss.val⟩ := by
  unfold exitCong; rw [h]; rfl

section Entry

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

/-- The saved loss flight's bound in fast recovery, read from the log. -/
theorem entry_saved (H : CTX) (hiu : c.send.iss.val < c.send.una.val) :
    c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821 := by
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hss0 := H.match0.snd_sync hft (Nat.lt_of_lt_of_le hiu H.env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established
    rw [H.env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  exact TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight H.reads H.cs_nm H.match0 hft hestL

/-- **The SACK entry leaves SND.UNA below SND.MAX** (`adv_entry_row`). -/
theorem entry_ack_lt_max (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hadv : c.send.una.val < ack.val)
    (hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) :
    ack.val < c.send.max.val := by
  have hnsr : c.state ≠ .SynReceived := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hntw : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  obtain ⟨-, -, hack_le, -⟩ := adv_tail H hiu hadv
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim
  have hsaved := entry_saved H hiu
  obtain ⟨-, -, -, -, -, -, hlt, -⟩ :=
    TcpLayerTopDataGeneralGoAdvCongCc.adv_entry_row
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) H.env.sacked hlim H.env.cong
      hnsr hntw hiu H.env.next_lim H.env.send_shift H.go H.lift hadv hack_le H.env.cold
      (fun hF => by
        have hLv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
        have := H.env.max_lim; have := hsaved hF
        have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
        omega) hent
  exact hlt

/-- **The ACK check keeps the state on the SACK entry**: SND.UNA stays below SND.MAX, so our
FIN, if sent, is not acknowledged. -/
theorem entry_state_kept (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hadv : c.send.una.val < ack.val)
    (hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) :
    c2.state = c.state := by
  have hlt := entry_ack_lt_max H hiu hadv hent
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases H.st with h0 | h0 | h0
    · exact fun at' hs => absurd hs (ctx_cw_fin H h0 at')
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm H.match0
        (Or.inl h0)
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm H.match0
        (Or.inr (Or.inl h0))
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := H.env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step', c3, hstep', hlift, hout, hin2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len H.env.state H.env.cold H.env.send_buf H.env.flight.planning
      H.env.sacked H.env.iss_lo
      (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
      H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
      (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
      H.env.cong H.env.rtt_valid H.env.rtt_bounded hflight
  rw [H.go] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  rw [H.lift] at hlift
  obtain rfl := TcpLayerArrive.ok_inj hlift
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have inRangeFacts := hin2 hrangeInside
  have hfa := inRangeFacts.fin_transition
  cases hf : c.send.fin with
  | Sent at' =>
    have hnot : ¬ ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val) := by
      have h1 := (hfin_flight at' hf).2
      simp only [hadv, ↓reduceIte]
      omega
    obtain ⟨-, hs, -⟩ := hfa.1 (by simp only [hf]; exact decide_eq_false hnot)
    exact hs
  | None =>
    obtain ⟨-, hs, -⟩ := hfa.1 (by simp only [hf])
    exact hs
  | Queued =>
    obtain ⟨-, hs, -⟩ := hfa.1 (by simp only [hf])
    exact hs

/-- **`AdvReactionOk` of the pre-entry record on an advancing ACK that takes the SACK entry, on
any open-data, CLOSING or LAST-ACK row past our SYN**, for the decision of any CE mark and queue
(see the module comment): after a full ACK the deflated window (`adv_reaction_ok_fast`); outside
fast recovery `open_ack`'s record (Reno, `adv_reaction_ok_open`; CUBIC,
`adv_cubic_reaction_ok_core` with the native CUBIC call's bound) or, with ECN-Echo, `handle_ece`'s
values (`AdvShape`'s cut case; CUBIC: `adv_cubic_reaction_ok_frame`). The facts every advancing
ACK reads are `adv_base_any`'s. -/
theorem adv_entry_reaction_ok_any {ceHon : Bool} {q : List UInt32} {optUrg : Option Nat}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : TcpLayerTopRowsInvPlus.LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (htailSend : c'.send = c2.send)
    (hiu : c.send.iss.val < c.send.una.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) :
    AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process ceHon q (sampOf (runsLaw laws) c sg.stamps ack tv)) m
      (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg (exitCong c2) false (inc.own.any Ev.isRebuilt) := by
  have hft : HasFourTuple c.state := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnsr : c.state ≠ .SynReceived := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hntw : c.state ≠ .TimeWait := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hnss : c.state ≠ .SynSent := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  obtain ⟨hestL, hack_le, hunaq, hnew, hrtt, hcap, honce⟩ :=
    TcpLayerTopDataArriveQuietResidual.adv_base_any (net := net) (m := m) ceHon q hrel hR hRows
      hslot hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo htailSend hiu
      hlift hadv htv
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hsaved0 : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821 :=
    TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0 hft hestL
  have hspan : c.send.max.val - c.send.una.val < 4294967296 := by have := env.flight_le; omega
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hLv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hmss0 : c.congestion.mss.val ≤ 65535 := env.cong.1
  by_cases hf : c.congestion.recovery = .Fast
  · -- after a full ACK in fast recovery: the deflated window
    have hsaved := hsaved0 hf
    have hsum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
      have := env.max_lim
      have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
      omega
    have hgt : c.congestion.recover.val < ack.val := by
      by_contra hn
      exact hent.2 ⟨hf, by omega⟩
    obtain ⟨ece0, x, d, -, full, -, xuna, xmax, -, -, tail, branch, -, xfin⟩ :=
      TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_fast_cases
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim
        env.cong hnsr hntw hiu hgo hlift hadv hack_le hf env.cold hsum
    obtain ⟨f1, -, f3, f4, -, f6, f7, -⟩ := full hgt
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hex, -⟩ :=
      TcpLayerTopDataGeneralGoAdvCongCc.entry_core (by rw [f3]; exact hmss0) f1 f4 xuna xmax
        hadv tail hent.1 (branch.imp (fun ⟨_, _, h⟩ => by rw [h]) id) xfin.1
    rw [exitCong_of (hex rfl)]
    exact TcpLayerTopDataGeneralGoAdvCongCc.adv_reaction_ok_fast
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net hmatch0 hft hnss hntw hestL hf hnew
      (hcap optUrg) hss0.2.1 hss0.2.2.1 env.una_le_max (by have := env.flight_le; omega) hunaq
      hadv hack_le f3 f7 (fun _ => f6) (fun hp => absurd hp (by omega)) hrtt honce
  by_cases hE : c.agreed.ecn = .On ∧ (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = true
  · -- ECN-Echo taken: `handle_ece`'s values, which raise neither cwnd nor ssthresh
    obtain ⟨ce0, x, d, frame, -, round, xcong, -, xuna, xmax, -, -, tail, branch, -, xfin, -⟩ :=
      TcpEffect.ackCongestion_of_past_iss (ack := ack) hiu ▸ TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_ece
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.iss_le_una env.sacked hlim
        env.cong hnsr hntw env.next_lim env.send_shift hgo hlift hadv hack_le hf hE.1 hE.2
    have m1 := frame.mss_kept
    have m5 := frame.cwnd_le
    have m6 := frame.ssthresh_le
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hex, -⟩ :=
      TcpLayerTopDataGeneralGoAdvCongCc.entry_core
        (by rw [xcong]; show ce0.mss.val ≤ 65535; rw [m1]; exact hmss0) (by rw [xcong])
        (by rw [xcong]) xuna xmax hadv tail hent.1 (branch.imp (fun ⟨_, _, h⟩ => by rw [h]) id) xfin
    rw [exitCong_of (hex rfl)]
    have hms : x.congestion.mss = c.congestion.mss := by rw [xcong]; exact m1
    have hss : x.congestion.ssthresh.val ≤ c.congestion.ssthresh.val := by rw [xcong]; exact m6
    have hcw : x.congestion.cwnd.val ≤ c.congestion.cwnd.val := by rw [xcong]; exact m5
    have hre : x.congestion.round_end = c.congestion.round_end ∨
        x.congestion.round_end = c.send.max := by rw [xcong]; exact round
    cases halg : c.settings.algorithm with
    | Reno =>
      have hcub : cubicOn (entries inc.log) = false := by
        rw [hmatch0.settings_sync.2.1, halg]
      have hshape : TcpLayerTopDataGeneralGoAdvCong.AdvShape c.congestion x.congestion
          c.send.una.val c.send.max.val := by
        refine ⟨hms, hss, by omega, ?_⟩
        rcases hre with h0 | h0
        · exact Or.inl ⟨h0, fun _ => hcw⟩
        · exact Or.inr (Or.inl ⟨congrArg UScalar.val h0, hcw⟩)
      exact TcpLayerTopDataGeneralGoAdvCong.adv_reaction_ok_open
        (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net hmatch0 hft hestL hf hnew hcub hshape
        (hcap optUrg) hss0.2.1 hss0.2.2.1 env.una_le_max hspan
        ⟨hrtt, TcpLayerTopDataGeneralGoReactInputs.record_repair_open hmatch0 hft hestL hntw hcub
          hshape hss0.2.1 hss0.2.2.1 env.una_le_max hspan, honce⟩
    | Cubic =>
      exact TcpLayerTopDataArriveQuietResidual.adv_cubic_reaction_ok_frame (c' := x) hmatch0 env
        hft hiu hestL halg hf hms hss hre hnew (hcap optUrg) hrtt (fun hlt => absurd hlt (by omega))
        honce
  · -- no ECN-Echo: `open_ack`'s values, or CUBIC's call
    have hnoece : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = false := by
      cases h1 : c.agreed.ecn
      · exact Or.inl rfl
      · cases h2 : (TcpProtoSpec.Flags.ofNat sg.flags.val).ece
        · exact Or.inr rfl
        · exact (hE ⟨h1, h2⟩).elim
    obtain ⟨bytes0, _, r0, cg, x, d, step, xcong, -, -, xuna, xmax, -, -, tail, branch, -, call, -, -,
        xfin⟩ :=
      TcpEffect.ackCongestion_of_past_iss (ack := ack) hiu ▸ TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_cc
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.iss_le_una env.sacked hlim hmss0
        hnsr hntw env.next_lim env.send_shift hgo hlift hadv hack_le hf hnoece env.cold
    have hcc : TcpLayerTopDataGeneralGoAdvCongCc.CcAck c.settings.algorithm c.congestion cg
        c.send.una.val c.send.max.val := TcpLayerTopDataGeneralGoAdvCongCc.cc_ack_hyAcked_of step
    have hrec0 : cg.recovery = .None ∧ cg.duplicate_acks = 0#u64 := by
      rcases hcc with ⟨heq, -⟩ | ⟨-, hsh⟩
      · rw [heq]; exact ⟨rfl, rfl⟩
      · rw [hsh.1]; exact ⟨rfl, rfl⟩
    have hmsscg : cg.mss = c.congestion.mss :=
      (TcpLayerTopDataArriveQuietResidual.ccAck_frame hcc).1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hex, -⟩ :=
      TcpLayerTopDataGeneralGoAdvCongCc.entry_core
        (by rw [xcong, hmsscg]; exact hmss0) (by rw [xcong]; exact hrec0.1)
        (by rw [xcong]; exact hrec0.2) xuna xmax hadv tail hent.1 (branch.imp (fun h => h.1) id) xfin
    rw [exitCong_of (hex rfl)]
    cases halg : c.settings.algorithm with
    | Reno =>
      have hcub : cubicOn (entries inc.log) = false := by
        rw [hmatch0.settings_sync.2.1, halg]
      have hopen : TcpLayerTopDataGeneralGoAdvCong.OpenAck c.congestion cg c.send.una.val
          c.send.max.val := by
        rcases hcc with h0 | ⟨h0, -⟩
        · exact h0
        · rw [halg] at h0; cases h0
      rw [xcong]
      exact TcpLayerTopDataGeneralGoAdvCong.adv_reaction_ok_open
        (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net hmatch0 hft hestL hf hnew hcub hopen.toShape
        (hcap optUrg) hss0.2.1 hss0.2.2.1 env.una_le_max hspan
        ⟨hrtt, TcpLayerTopDataGeneralGoReactInputs.record_repair_open hmatch0 hft hestL hntw hcub
          hopen.toShape hss0.2.1 hss0.2.2.1 env.una_le_max hspan, honce⟩
    | Cubic =>
      have hcub : cubicOn (entries inc.log) = true := by
        have h0 := hmatch0.settings_sync.2.1
        rw [halg] at h0
        exact h0
      obtain ⟨⟨pc, hpc, hpcw, hpss, hpsm⟩, -, -, -, -, hfastIff, -⟩ := hmatch0.cong_sync hft hestL
      have hno := fun h0 => hf (hfastIff.mpr h0)
      have hnorec : inRecovery inc.agreed (entries inc.log) = false := by
        cases hr : inRecovery inc.agreed (entries inc.log) with
        | false => rfl
        | true => exact absurd (Or.inl hr) hno
      have hnoep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
        cases hr : (lossEpisode inc.agreed (entries inc.log)).1 with
        | none => rfl
        | some ep => exact absurd (Or.inr (by rw [hr]; rfl)) hno
      have hes : ∀ e ∈ (TcpLayerTopDataGeneralGoAdvCong.headEs (openRx c c.now.val bts arv .process ceHon q (sampOf (runsLaw laws) c sg.stamps ack tv)).t (rttOf (runsLaw laws) c sg.stamps ack tv)
          optUrg : List (Entry Msg)),
          (∀ x m, e ≠ .received x m) ∧ (∀ k c, e ≠ .congestion k c) ∧
            (∀ t, e ≠ .timerExpired t) := by
        intro e he
        simp only [TcpLayerTopDataGeneralGoAdvCong.headEs, List.mem_append] at he
        rcases he with he | he
        · cases hr : rttOf (runsLaw laws) c sg.stamps ack tv with
          | none => rw [hr] at he; simp [TcpLayerTopDataProcBurst.optEntry] at he
          | some r =>
            rw [hr] at he
            simp only [TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at he
            subst he; simp
        · cases hu : optUrg with
          | none => rw [hu] at he; simp [TcpLayerTopDataProcBurst.optEntry] at he
          | some n =>
            rw [hu] at he
            simp only [TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at he
            subst he; simp
      have hAeq : ((sndState inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon q (sampOf (runsLaw laws) c sg.stamps ack tv))])).una -
          (sndState inc.agreed inc.proto).una).toNat = ack.val - c.send.una.val := by
        rw [hunaq, env.snd_una]
        exact TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
          (by have := env.flight_le; omega)
      obtain ⟨hbytes, ack1, rtt1, now1, app1, hrun1⟩ := call halg
      have hbound := TcpLayerTopDataArriveQuietResidual.cubic_hcw_bound_hyAcked (x := openRx c c.now.val bts arv .process ceHon q (sampOf (runsLaw laws) c sg.stamps ack tv)) (m := m)
        (es := TcpLayerTopDataGeneralGoAdvCong.headEs (openRx c c.now.val bts arv .process ceHon q (sampOf (runsLaw laws) c sg.stamps ack tv)).t (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg)
        hmatch0.cubic_sync hft hntw hf hpc hpcw hpss hpsm hcub hnew hnorec hnoep hes hrun1
        (hbytes.trans_eq hAeq.symm)
      exact TcpLayerTopDataArriveQuietResidual.adv_cubic_reaction_ok_core (c' := x) hmatch0 env
        hft hiu hestL halg hf (by rw [xcong]; exact hcc) hnew (hcap optUrg) hrtt
        (by rw [xcong]; exact hbound) honce

#print axioms adv_entry_reaction_ok_any

/-- **`AdvReactionOk` of the pre-entry record** on a CLOSE-WAIT, CLOSING or LAST-ACK row:
`adv_entry_reaction_ok_any` with the receive tail of `adv_tail`. -/
theorem entry_reaction (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hadv : c.send.una.val < ack.val)
    (hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) :
    AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log) X m
      (rttOf (runsLaw laws) c sg.stamps ack tv) none (exitCong c2) false (inc.own.any Ev.isRebuilt) := by
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  obtain ⟨-, -, -, -, -, -, hsend, -⟩ := adv_tail H hiu hadv
  exact adv_entry_reaction_ok_any H.rel H.reads H.rows H.slot H.cs_nm H.match0 H.recs H.env
    H.now_eq hseg H.syn H.ackf H.net_eq H.dst H.src H.ret H.go hsend hiu H.lift hadv H.tsval
    hent

#print axioms entry_reaction

/-- **`ecn_sync` of the processed row on the SACK entry**: `peerFin_entry_ecn_sync` (any open
data state) with the closing tail's ECN state (`close_tail_any`), as `adv_ecn`. -/
theorem entry_ecn (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hadv : c.send.una.val < ack.val)
    (hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack)
    (hrto : Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (exitCong c2) false
        (TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' c.now.val (pinEntryRed c c2 sg))) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (exitCong c2) false
        (TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' c.now.val (pinEntryRed c c2 sg)))) :
    Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (exitCong c2) false
        (TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' c.now.val (pinEntryRed c c2 sg))) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (exitCong c2) false
        (TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' c.now.val (pinEntryRed c c2 sg))) := by
  have hrec : TcpLayerTopRowsInvPlus.LiveRecords deviceMtu (runsLaw laws) c inc := H.recs
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  obtain ⟨-, hst2, hst', -, hrtt', -, -, -, -, -, -, -, -, -, -, htimers, -, hshape, -, hecnS, hece', -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  obtain ⟨-, hunaq, -, -, -, -, hsend, hagr, -⟩ := adv_tail H hiu hadv
  have hc2 := entry_state_kept H hiu hadv hent
  have hc2tw : c2.state ≠ .TimeWait := by
    rw [hc2]; rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hsynS : c'.state ≠ .SynSent := by
    rw [hst', hc2]; rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hfinmax : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → at'.val < c.send.max.val := by
    intro at' hs
    rcases H.st with h0 | h0 | h0
    · exact absurd hs (ctx_cw_fin H h0 at')
    · have := (TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inl h0) at' hs).2
      omega
    · have := (TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inr (Or.inl h0)) at' hs).2
      omega
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) H.rel H.reads H.rows H.slot
    (H.st.imp_left fun hcw => by rw [hcw]; trivial) H.cs_nm H.match0 hrec H.net_eq H.syn
  have hecn' : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg
      (rxInWin c arv.segment && ce) := by
    have htl : ∃ b, TcpLayerTopDataGeneralGo.tailEcn c2 sg = { c2.ecn with ece_owed := b } := by
      unfold TcpLayerTopDataGeneralGo.tailEcn
      split
      · exact ⟨false, rfl⟩
      · exact ⟨c2.ecn.ece_owed, rfl⟩
    obtain ⟨b, hb2⟩ := htl
    have hb : TcpLayerTopDataGeneralGo.ecnB c2.agreed.ecn = ecnOn c2 := by
      unfold TcpLayerTopDataGeneralGo.ecnB ecnOn
      cases c2.agreed.ecn <;> rfl
    rw [hecnS, hece']
    unfold TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe
    rw [hb, hb2]
    cases h1 : (rxInWin c arv.segment && ce && ecnOn c2)
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
  have hcex : (X).d.ceHonored = ((rxInWin c arv.segment && ce) && ecnOn c) := by
    show (arv.ce && rxInWin c arv.segment && ecnOn c) = _
    unfold ecnOn
    cases hE : c.agreed.ecn with
    | Off => cases arv.ce <;> cases rxInWin c arv.segment <;> cases ce <;> rfl
    | On =>
      have hce : ce = arv.ce :=
        Bool.eq_iff_iff.mpr ⟨fun h0 => H.ce_arv h0, fun h0 => H.ce_back h0 hE⟩
      rw [hce]
      cases arv.ce <;> cases rxInWin c arv.segment <;> rfl
  have hrt' : c'.state ≠ .TimeWait → c'.timers.retransmit = c2.timers.retransmit := by
    intro hn
    rcases htimers with h0 | h0
    · exact h0.1
    · exact absurd (hst'.trans h0.1) hn
  have hft' : HasFourTuple c'.state := by
    rw [hst']; rcases hst2 with h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have heq : incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (exitCong c2) false
      (TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' c.now.val (pinEntryRed c c2 sg)) =
      procInc inc (Entry.received X m ::
        ((TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none ++
          TcpLayerTopDataProcBurst.optEntry (exitCong c2) (Entry.congestion (X).t)) ++
        (Entry.lossDetected (X).t (UInt32.ofNat c'.send.una.val) ::
          Entry.congestion (X).t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
            c'.congestion.mss.val⟩ ::
          TcpLayerTopDataProcBurst.optCwnd (pinEntryRed c c2 sg) (X).t))) := by
    show procInc inc (Entry.received X m ::
        (burstEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none (exitCong c2) false ++
          TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' c.now.val (pinEntryRed c c2 sg))) = _
    rw [TcpLayerTopCloseArrivePeerFinResidual.burstEs_exit_eq]
    rfl
  rw [heq] at hrto ⊢
  dsimp only [Fld.holds] at hrto
  have hrto' := (hrto hft').1
  rw [TcpLayerTopDataGeneralGoLog.procInc_entries] at hrto'
  exact TcpLayerTopCloseArrivePeerFinResidual.peerFin_entry_ecn_sync (nm' := NM) (x := X) (m := m)
    (ce := rxInWin c arv.segment && ce) (t := (X).t) (optRtt := rttOf (runsLaw laws) c sg.stamps ack tv)
    (optUrg := none) (hfiniss := hrec.records.2.1.fin_past_iss) (hfinmax := hfinmax)
    H.env H.match0 (Or.inr (Or.inr (Or.inr H.st))) hseg H.syn H.go hc2tw hagr hsend hrtt' hecn'
    hrt' (Or.inl hiu) rfl hcex rfl H.lift hadv hunaq hrb.ecn_off_quiet hrto' hent hsynS
    (entry_saved H hiu)

#print axioms entry_ecn

/-- **`Out` on the SACK entry of an advancing ACK** (class C, and class B after a full ACK):
`out_of_parts` with the pre-entry record (`exitCong`), no `cwndReduced` in the burst and the
entry's loss reaction (`entryReaction`). -/
theorem entry_out (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hadv : c.send.una.val < ack.val)
    (hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack)
    (hsack : SackArg c decoded sack sack_len) :
    ∃ optCong emit rr, OUT (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr := by
  have hRows := H.rows
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
  have hmem : inc ∈ cs (slotRecordId at_ c) := List.mem_of_getLast? hlast
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hss0 := H.match0.snd_sync hft (Nat.lt_of_lt_of_le hiu H.env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established
    rw [H.env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  obtain ⟨-, -, hack_le, -⟩ := adv_tail H hiu hadv
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  obtain ⟨-, hst2, hst', -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, hrc', -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  -- the send side the reaction reads; the reply may move only the pacing time
  obtain ⟨sendKept, congKept, coldKept, agreedKept, endsKept,
      hasWindowKept, lastWindowKept, ccKept⟩ :
      c'.send = c2.send ∧ c'.congestion = c2.congestion ∧ c'.send_cold = c2.send_cold ∧
      c'.agreed = c2.agreed ∧ c'.ends = c2.ends ∧ c'.has_rx_ack_window = c2.has_rx_ack_window ∧
      c'.last_rx_ack_window = c2.last_rx_ack_window ∧ c'.cc = c2.cc := by
    rw [hshape]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hft' : HasFourTuple c'.state := by
    rw [hst']; rcases hst2 with h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hfin : ∀ at' : U64, c.send.fin = .Sent at' → at'.val + 1 = c.send.max.val := by
    intro at' hs
    rcases H.st with h0 | h0 | h0
    · exact absurd hs (ctx_cw_fin H h0 at')
    · exact (TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads hRows H.slot H.cs_nm
        H.match0 (Or.inl h0) at' hs).2
    · exact (TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads hRows H.slot H.cs_nm
        H.match0 (Or.inr (Or.inl h0)) at' hs).2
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
    (arv := arv) (m := m) (sg := sg) H.rel H.reads hRows H.slot
    (H.st.imp_left fun hcw => by rw [hcw]; trivial) H.cs_nm H.match0 H.recs H.net_eq H.syn
  have hsmssCap : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed
        (entries inc.log ++ [Entry.received X m]) := by
    simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
      hrb.smss_cap hestL H.ret (arv.ce && rxInWin c arv.segment && ecnOn c)
        (sampOf (runsLaw laws) c sg.stamps ack tv) none none []
  -- `ReactionStep`: the pinned witnesses on the SACK entry
  have hstep : TcpLayerTopDataGeneralGoReact.ReactionStep deviceMtu _ _ _ _ _ _ _ := fun {_ _} =>
    TcpLayerTopCloseArrivePeerFinResidual.peerFin_est_bare_adv_reaction_step
    (optRtt := rttOf (runsLaw laws) c sg.stamps ack tv) (q := []) (optUrg := none) H.reads H.cs_nm H.match0 H.recs
    H.env hst6 hiu hseg H.syn H.ackf H.go H.lift hadv hack_le sendKept congKept hft' H.rep hsack
    hfin htime hsmssCap
  obtain ⟨hcg, hcr, hpr⟩ := (TcpLayerTopCloseArrivePeerFinResidual.pin_facts (c := c) (c2 := c2)
    (c' := c') (ack := ack) (sg := sg) (t := c.now.val)).2.2.1 hent
  rw [hcg hadv, hcr, hpr] at hstep
  -- `cong_sync`
  have hcong := (TcpLayerTopCloseArrivePeerFinResidual.peerFin_est_bare_adv_cong_sync_any
    (l' := logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (exitCong c2) false
      (TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' c.now.val (pinEntryRed c c2 sg)))
    (nm' := NM) (m := m) (t := c.now.val) (optRtt := rttOf (runsLaw laws) c sg.stamps ack tv)
    (reduced := pinEntryRed c c2 sg) (bts := bts) (ceHon := arv.ce && rxInWin c arv.segment && ecnOn c)
    (samp := sampOf (runsLaw laws) c sg.stamps ack tv) (q := []) (optUrg := none)
    H.reads H.cs_nm H.match0 H.recs H.env hst6 hiu hseg H.syn H.ackf H.go H.lift hadv sendKept
    congKept coldKept agreedKept endsKept hasWindowKept lastWindowKept
    hft').2 hent
  -- one congestion record wherever `cubic_sync` reads it: no CUBIC epoch after the entry
  have hepoch : c'.cc.cubic.epoch_active = false := by
    rw [ccKept]
    exact TcpLayerTopCloseArrivePeerFinResidual.peerFin_adv_entry_epoch H.reads H.cs_nm H.match0
      H.env hst6 hiu H.go H.lift hadv hent
  have hrr := TcpLayerTopCloseArrivePeerFinResidual.pinned_reactions (c := c) (c2 := c2) (c' := c')
    (ack := ack) (t := c.now.val) (red := pinEntryRed c c2 sg)
    (rs := TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' c.now.val (pinEntryRed c c2 sg))
    (fun hn => absurd hent hn) (fun _ => rfl)
  -- `stream_closed`: the arrival closes its own closures (a cut: the entry's record within the
  -- cut, `adv_cut_cong`, then `.cwndReduced`), and each record of the reaction is followed by
  -- `.cwndReduced` with ECN on (`adv_ecn_walk`), or no ECT was sent (ECN off)
  have hntw : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hnsr : c.state ≠ .SynReceived := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hesEq : burstEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none (exitCong c2) false ++
      TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' c.now.val (pinEntryRed c c2 sg) =
      (TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none ++
          TcpLayerTopDataProcBurst.optEntry (exitCong c2) (Entry.congestion (X).t)) ++
        (Entry.lossDetected (X).t (UInt32.ofNat c'.send.una.val) ::
          Entry.congestion (X).t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
            c'.congestion.mss.val⟩ ::
          TcpLayerTopDataProcBurst.optCwnd (pinEntryRed c c2 sg) (X).t) := by
    rw [TcpLayerTopCloseArrivePeerFinResidual.burstEs_exit_eq]
    rfl
  obtain ⟨hhd, hsend⟩ := TcpLayerTopStreamClosedPeerFin.entry_head_facts (X).t
    (rttOf (runsLaw laws) c sg.stamps ack tv) none (exitCong c2)
  have hred : c.agreed.ecn = .On → pinEntryRed c c2 sg = true := by
    intro hon
    have hside : c.congestion.recovery = .Fast → c.congestion.recover.val < ack.val →
        ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := fun hf _ => by
      have h1 := entry_saved H hiu hf
      have h2 := H.env.max_lim
      rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at h2
      omega
    have mark := (TcpLayerTopDataGeneralGoAdvEcn.adv_ecn_walk (bufLaw laws) (runsLaw laws)
      (fun _ => H.env.cold) H.env.send_buf H.env.flight.planning.bounds H.env.sacked H.env.iss_lo H.env.max_lim H.env.cong
      H.env.rtt_valid H.env.rtt_bounded H.env.flight_le H.env.next_lim H.env.send_shift hntw
      H.env.iss_le_una H.go H.lift hadv hack_le).2.2.2.2.2.2.1 hent.1 hent.2 hon hside
    unfold TcpLayerTopCloseArrivePeerFinResidual.pinEntryRed
    simp [ecnOn, hon, mark.2.2.2.1, mark.2.2.2.2]
  have hredE : pinEntryRed c c2 sg = true ∨ ectEver (proj (entries inc.log)) = false := by
    cases hecn : c.agreed.ecn
    · right; exact TcpLayerTopStreamClosedRx.ectEver_false_of_off H.match0 hft hecn
    · left; exact hred hecn
  have hscEs := TcpLayerTopStreamClosedClose.esClosed_entry (a := inc.agreed)
    (tr := entries inc.log) (x := X) (m := m) (t := (X).t) (lost := UInt32.ofNat c'.send.una.val)
    (cv := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
    (red := pinEntryRed c c2 sg) _ hhd hsend hredE
  rw [← hesEq] at hscEs
  have hscRx : TcpLayerTopStreamClosed.RxClosed inc.agreed (entries inc.log)
      (Entry.received X m :: (burstEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none (exitCong c2) false ++
        TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' c.now.val (pinEntryRed c c2 sg))) 0
      (Entry.received X m) := by
    by_cases hcut : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg
    · have hnf : c.congestion.recovery ≠ .Fast := fun hf =>
        TcpLayerTopReducedWindowCut.not_eceCut_of_fast H.recs.records.2.1 hft hf hcut
      obtain ⟨bm, bcw, bss⟩ := TcpLayerTopStreamClosedRxCut.adv_cut_cong (runsLaw laws)
        H.env.iss_le_una H.env.sacked (Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim) H.env.cong hnsr hntw
        H.env.next_lim H.env.send_shift H.go H.lift hadv hack_le hnf hcut
      rw [← tail_cong H] at bm bcw bss
      have hpin : pinEntryRed c c2 sg = true := by
        unfold TcpLayerTopCloseArrivePeerFinResidual.pinEntryRed; rw [decide_eq_true hcut]; rfl
      rw [hesEq, hpin]
      set hd := (TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none ++
        TcpLayerTopDataProcBurst.optEntry (exitCong c2) (Entry.congestion (X).t) :
          List (Entry Msg)) with hhdd
      exact TcpLayerTopStreamClosedRxCut.rxClosed_cut_of_cong H.match0 hft hestL hiu
        H.env.una_le_max H.env.flight_le _ (k := hd.length + 1) (t := (X).t)
        (cv := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        (by
          rw [List.getElem?_append_right (by omega), show hd.length + 1 - hd.length = 1 by omega]
          rfl)
        (by show c'.congestion.mss.val = _; rw [bm]) bcw bss
        ⟨hd.length + 2, (X).t, by
          rw [List.getElem?_append_right (by omega), show hd.length + 2 - hd.length = 2 by omega]
          rfl⟩
    · exact sc_rx_noCut H hiu hcut _
  exact ⟨_, _, _, out_of_parts H hiu (close_go_retransmit_armed H) (exitCong c2) false
    (TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' c.now.val (pinEntryRed c c2 sg))
    (fun e he => (hrr e he).1) (fun e he => (hrr e he).2)
    (fun _ _ h => TcpLayerTopDataGeneralGoAdvCongCc.entryReaction_loss_una c' _ _ h)
    (fun hon => by rw [hepoch] at hon; cases hon)
    hstep
    (fun ack0 hl0 hn _ => by
      rw [H.lift] at hl0
      obtain rfl := TcpLayerArrive.ok_inj hl0
      exact absurd hadv hn)
    (entry_reaction H hiu hadv hent) hcong (entry_ecn H hiu hadv hent) hscRx hscEs⟩

#print axioms entry_out

end Entry

end TcpLayerTopCloseArriveClosingGoEntry
