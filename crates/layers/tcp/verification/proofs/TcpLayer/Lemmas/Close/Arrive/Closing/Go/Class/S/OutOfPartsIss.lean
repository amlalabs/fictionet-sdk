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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Deadlines
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.NonadvFinKept
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoRecvFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Replies.CloseGoAliveSync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest.CloseGoReceivedSender
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Syn
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timers
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTimingFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTsSync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseWaitGoRetransmitArmed
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinEntryEcnSync
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.AcceptAckOpenedCong
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.Fw1IssMaxLe
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ProcAdvRestAwaits
import TcpLayer.Lemmas.Cookie.Tag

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
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)

open TcpLayerTopCloseArriveClosingGoClasses

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoClassS

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Native

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-! # Class S of `CloseGoInputs` (`TcpLayerTopCloseArriveClosingGoClassS`)

SND.UNA = ISS on a row past the ACK check: a CLOSE in SYN-RECEIVED, then the peer's FIN
acknowledging only ISS (RFC 9293 section 3.10.7.4), so the row is CLOSING
(`RowsInv.syn_una_iss_sync`: SND.UNA = ISS only in SYN-SENT, SYN-RECEIVED, FIN-WAIT-1 and
CLOSING). Our SYN and FIN are all that was sent (`RowReads.closing_no_text`), so SND.MAX is at
most ISS + 2 and our FIN sits at ISS + 1.

* An ACK of our SYN (SEG.ACK > SND.UNA): the old log is not established, so the processed row
  writes the first congestion record (`synRecv_adv_reaction_none`, `synRecv_go_cong_sync`), at
  most the old window (the ACK covers no text: `accept_ack_opened_cong`), and no `cwndReduced`.
* An ACK of nothing new (SEG.ACK ≤ SND.UNA): no duplicate is counted at SND.UNA = ISS
  (`fw1_iss_dup_cong`), the log stays unestablished, so no congestion record is written and
  `cong_sync` holds vacuously.
* No ECN-Echo cut: at SND.UNA = ISS `handle_ece` returns at its guard (RFC 3168 section 6.1.1:
  nothing we sent before our SYN was acknowledged was ECN-Capable;
  `not_eceCut_of_una_iss`).

The processed row's `ProcRowOk` is `out_of_parts_iss`, `out_of_parts` at SND.UNA = ISS.
-/

/-- **The ACK of our SYN on the FIN-WAIT-1 or CLOSING row a CLOSE in SYN-RECEIVED left** (SND.UNA = ISS,
SND.MAX ≤ ISS + 2): `arrive_ack_with` runs `ack_of_syn` and then `accept_ack`, which takes no
SACK entry, counts no duplicate, leaves no fast recovery and no previous loss window, and, since
the ACK covers no text (SEG.ACK ≤ ISS + 1, or our FIN at most at ISS + 1), does not grow cwnd
(RFC 5681 section 3.1) nor start a CUBIC epoch (`accept_ack_opened_cong`). -/
theorem closing_iss_ack_cong (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn Bf Rn} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ack pos : U64} {st : arrive.Step}
    (hgo : arrive.Conn.arrive_ack_with bR bM eR eM c sg sack sack_len = ok (st, c2))
    (hst : c.state = .FinWait1 ∨ c.state = .Closing) (hui : c.send.una = c.send.iss)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hring : RingWf lwB c.send_buffer) (hflightWf : RowFlightWf lwE c) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hmax_lt : c.send.max.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hvalid : (RttProofs.config c.rtt_config).Valid) (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (hnf : c.congestion.recovery ≠ .Fast) (hprev : c.send_cold.prev_loss_end = 0#u64)
    (hmax2 : c.send.max.val ≤ c.send.iss.val + 2)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hpos : seq.lift_seq c.recv.next sg.seq = ok pos)
    (hin1 : c.send.una.val - c.send.max_window.val ≤ ack.val) (hin2 : ack.val ≤ c.send.max.val)
    (hadv : c.send.una.val < ack.val)
    (hcover : ack.val ≤ c.send.iss.val + 1 ∨
      ∃ at' : U64, c.send.fin = .Sent at' ∧ at'.val ≤ c.send.iss.val + 1) :
    c2.congestion.mss = c.congestion.mss ∧ c2.congestion.duplicate_acks = 0#u64 ∧
      c2.congestion.recovery ≠ .Fast ∧ c2.send_cold.prev_loss_end = 0#u64 ∧
      c2.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
      (c2.cc.cubic.epoch_active = true → c.cc.cubic.epoch_active = true) := by
  have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
  have inside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_window_unacked hui hin1 hin2
  have hns : c.incarnation.state ≠ .SynReceived := by
    intro e
    rcases hst with h | h <;> rw [show c.incarnation.state = _ from h] at e <;> cases e
  obtain ⟨-, initial⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    bR bM eR eM c sg sack sack_len ack hlift inside hns
  obtain ⟨wnd, hwnd, -⟩ :=
    TcpEffect.offered_by_val bR bM eR eM c sg hsh
  obtain ⟨cm, -, -, hcms1, hrun⟩ := initial ⟨hui, hadv⟩ wnd pos hpos hwnd
  rw [hrun] at hgo
  have h := TcpLayerTopHandshakeSynRecvGoCong.accept_ack_opened_cong lwB lwE hgo hsacked
    (show c.send.una.val < seq.LIMIT.val by omega) hwfc (Or.inr hst) hcms1 hring hflightWf hiss_lo
    (show c.send.iss.val < seq.LIMIT.val by omega) (show c.send.iss.val ≤ c.send.una.val by omega)
    (show c.send.max.val ≤ seq.LIMIT.val by omega) hvalid hbound hflight hadv hin2
    (show c.send.max.val ≤ ack.val + 1 by omega) hnf hprev
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, (h.2.2.2.2.1 hcover).1, (h.2.2.2.2.1 hcover).2⟩

#print axioms closing_iss_ack_cong

end Native

section Classes

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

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
local notation "CTX" => Ctx mem laws config key cookieKey deviceMtu s s' cs l h now at_ c c2 c' init inc rs net bts arv
  m sg bytes netR decoded sack sack_len ce ack tv

set_option hygiene false in
local notation "OUT" => Out mem laws config key cookieKey deviceMtu s' l at_ c c' inc net bts arv m sg ack tv

set_option hygiene false in
local notation "X" => xOf (runsLaw laws) c bts arv sg ack tv

set_option hygiene false in
local notation "NM" => slotRecordId at_ c

/-- A class S row is CLOSING (`RowsInv.syn_una_iss_sync`). -/
theorem classS_closing (H : CTX) (hS : ClassS c c2 sg ack) : c.state = .Closing := by
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  rcases (H.rows.syn_una_iss_sync at_ c H.slot hft).2 hS with h0 | h0 | h0 | h0 <;>
    rcases H.st with h1 | h1 | h1 <;> first | exact h0 | (rw [h1] at h0; cases h0)

/-- The row facts of class S: the congestion state of SYN-RECEIVED (`RowReads.fw1_syn_cong`),
SND.MAX past ISS and at most ISS + 2 (no text queued, `RowReads.closing_no_text`), and our FIN,
if sent, at most at ISS + 1. -/
theorem classS_rows (H : CTX) (hS : ClassS c c2 sg ack) :
    TcpLayerTopRowReads.SynUnackedCong c ∧
    (synLost inc.proto = true → c.congestion.cwnd.val ≤ c.congestion.mss.val) ∧
    c.send.iss.val < c.send.max.val ∧ c.send.max.val ≤ c.send.iss.val + 2 ∧
    (∀ at' : U64, c.send.fin = .Sent at' → at'.val ≤ c.send.iss.val + 1) := by
  have hcl := classS_closing H hS
  have hft : HasFourTuple c.state := by rw [hcl]; trivial
  obtain ⟨hcong, hlost⟩ := H.recs.records.2.1.fw1_syn_cong (Or.inr hcl) hS
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by simp [hcl]
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot H.rows H.reads H.slot hst6
    hlast H.match0
  have hmax2 := TcpLayerTopHandshakeSynRecvGoCong.iss_max_le_of_no_text H.rows H.slot hft
    (H.recs.records.2.1.closing_no_text hcl hS) hS
  refine ⟨hcong, fun hl => hlost hl, hiss_max, hmax2, fun at' hs => ?_⟩
  have := (TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
    H.match0 (Or.inl hcl) at' hs).2
  omega

/-- Every ACK up to SND.MAX covers no text on a class S row: it is at most ISS + 1, or our FIN
is sent at most at ISS + 1 (with no text queued SND.MAX is ISS + 1 until the FIN goes). -/
theorem classS_ack_cover (H : CTX) (hS : ClassS c c2 sg ack) (a : Nat)
    (ha : a ≤ c.send.max.val) :
    a ≤ c.send.iss.val + 1 ∨
      ∃ at' : U64, c.send.fin = .Sent at' ∧ at'.val ≤ c.send.iss.val + 1 := by
  have hcl := classS_closing H hS
  have hft : HasFourTuple c.state := by rw [hcl]; trivial
  obtain ⟨-, -, -, -, hfin1⟩ := classS_rows H hS
  have hlen := H.recs.records.2.1.closing_no_text hcl hS
  have hmb := H.rows.send_max_le_buf at_ c H.slot hft
  have hlenv : c.send_buffer.len.val = 0 := by
    have h0 := congrArg UScalar.val hlen
    have hz : (0#usize : Usize).val = 0 := rfl
    omega
  have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hS
  unfold textStart at hmb
  cases hf : c.send.fin with
  | Sent at' => exact Or.inr ⟨at', rfl, hfin1 at' hf⟩
  | None =>
    left
    simp only [hf] at hmb
    omega
  | Queued =>
    left
    simp only [hf] at hmb
    omega

/-- **The ACK check on a class S row**: the ACK lies in the acceptable range; the check keeps
SMSS and the previous loss window, leaves no fast recovery, does not grow cwnd and starts no
CUBIC epoch; an advancing one counts no duplicate and keeps `recover` (`closing_iss_ack_cong`,
`AckSackStage.advancing_recovery`), one of nothing new keeps the recovery state
(`fw1_iss_dup_cong`). -/
theorem classS_stage (H : CTX) (hS : ClassS c c2 sg ack) :
    c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val ∧
    c2.congestion.mss = c.congestion.mss ∧ c2.congestion.recovery ≠ .Fast ∧
    c2.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
    c2.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧
    (c2.cc.cubic.epoch_active = true → c.cc.cubic.epoch_active = true) ∧
    (c.send.una.val < ack.val → c2.congestion.duplicate_acks = 0#u64 ∧
      c2.congestion.recover = c.congestion.recover) ∧
    (¬ c.send.una.val < ack.val → c2.congestion.recovery = c.congestion.recovery) := by
  have hcl := classS_closing H hS
  obtain ⟨hcong0, -, -, hmax2, -⟩ := classS_rows H hS
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := H.env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨a0, st0, r0, hs0, hl0, ho0, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len H.env.state H.env.cold H.env.send_buf H.env.flight.planning
      H.env.sacked H.env.iss_lo
      (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
      H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
      (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
      H.env.cong H.env.rtt_valid H.env.rtt_bounded hfl
  rw [H.go] at hs0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs0)
  rw [H.lift] at hl0
  have ha0 : a0 = ack := (TcpLayerArrive.ok_inj hl0).symm
  subst ha0
  have hrngInside : TcpEffect.AckInside c a0 := TcpEffect.AckInside.of_out ho0 (by intro h; cases h)
  have hrng : c.send.una.val - c.send.max_window.val ≤ a0.val ∧ a0.val ≤ c.send.max.val :=
    hrngInside.window_range
  have hlt62 : c.recv.next.val < 2 ^ 62 := by
    rw [← show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide]
    exact H.env.next_lim
  obtain ⟨pos, hpos, -⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hlt62)
  by_cases hadv : c.send.una.val < a0.val
  · obtain ⟨n_mss, n_dup, n_nf, n_prev, n_cwnd, n_ep⟩ :=
      closing_iss_ack_cong (bufLaw laws) (runsLaw laws) H.go (Or.inr hcl) hS H.env.sacked H.env.send_buf
        H.env.flight.planning.bounds H.env.cong H.env.iss_lo H.env.max_lim H.env.send_shift H.env.rtt_valid H.env.rtt_bounded
        hfl hcong0.not_fast hcong0.prev_loss_zero hmax2 H.lift hpos hrng.1 hrng.2 hadv
        (classS_ack_cover H hS a0.val hrng.2)
    obtain ⟨_step, c3, r, hrun3, -, stage, -, -, -, -, hcr, -⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sack_stage_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sack_len a0 H.lift hrngInside H.env.state H.env.cold
        H.env.send_buf H.env.flight.planning H.env.sacked H.env.iss_lo
        (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
        H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
        (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
        H.env.cong H.env.rtt_valid H.env.rtt_bounded hfl
    rw [H.go] at hrun3
    obtain ⟨-, hc3⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
    subst hc3
    have hrecover : c2.congestion.recover = c.congestion.recover := by
      rcases TcpLayerTopCloseArriveAckSyncSpec.AckSackStage.advancing_recovery _ _ _ _ stage hadv
        with h0 | ⟨-, -, hfast, -⟩
      · rw [hcr]; exact h0
      · rw [← hcr] at hfast; exact absurd hfast n_nf
    exact ⟨hrng.1, hrng.2, n_mss, n_nf, n_cwnd, by rw [n_prev, hcong0.prev_loss_zero], n_ep,
      fun _ => ⟨n_dup, hrecover⟩, fun h0 => absurd hadv h0⟩
  · have hft : HasFourTuple c.state := by rw [hcl]; trivial
    have hsd : c.send_cold.sack_dups.val < 3 := by
      by_cases hlt : c.send.iss.val < c.send.max.val
      · have hnsyn : (sndState inc.agreed (proj (entries inc.log))).synAcked = false := by
          change (sndState inc.agreed inc.proto).synAcked = false
          rw [(H.match0.snd_sync hft hlt).2.2.2.1, hS]; simp
        have hle := H.recs.records.2.2.2.sack_dups_le hft
        rw [TcpLayerTopHandshakeSynRecvGoCong.sackDupAcks_zero_of_not_synAcked _ _ hnsyn] at hle
        omega
      · have h0 := H.recs.records.2.2.2.sack_dups_idle hft (by rw [hS]; omega)
        rw [h0]; decide
    obtain ⟨d_mss, d_rec, d_cwnd, d_prev, -, -, d_ep, -⟩ :=
      TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_dup_cong (runsLaw laws) H.go (Or.inr hcl) hS
        H.env.sacked H.env.cong H.env.max_lim H.env.una_le_max hmax2 H.lift hrng.1
        (Nat.le_of_not_lt hadv) hsd
    exact ⟨hrng.1, hrng.2, d_mss, by rw [d_rec]; exact hcong0.not_fast, d_cwnd, d_prev, d_ep,
      fun h0 => absurd h0 hadv, fun _ => d_rec⟩

/-- No CUBIC epoch on a processed class S row outside TIME-WAIT: the old row has none (its log
is not established, `RowMatchesInc.cubic_sync`), the ACK check starts none (`classS_stage`) and
the receive tail keeps the CUBIC state (`close_tail_any`). -/
theorem classS_epoch (H : CTX) (hS : ClassS c c2 sg ack) :
    c'.state ≠ .TimeWait → c'.cc.cubic.epoch_active = false := by
  intro _
  have hcl := classS_closing H hS
  have hft : HasFourTuple c.state := by rw [hcl]; trivial
  have hntw : c.state ≠ .TimeWait := by rw [hcl]; intro h0; cases h0
  have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hS
  have hold : c.cc.cubic.epoch_active = false := by
    cases hep : c.cc.cubic.epoch_active
    · rfl
    · have sync := H.match0.cubic_sync hft hntw hep
      have := sync.2.2.2.1
      omega
  obtain ⟨-, -, -, -, -, -, h2, -⟩ := classS_stage H hS
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env H.st
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have hcc : c'.cc = c2.cc := by rw [hshape]
  cases hep' : c'.cc.cubic.epoch_active
  · rfl
  · rw [hcc] at hep'
    rw [h2 hep'] at hold
    cases hold

theorem karn_iss (H : CTX) (hui : c.send.una = c.send.iss) :
    ∀ ack0 : U64, seq.lift_seq c.send.una sg.ack = ok ack0 → c.send.una.val < ack0.val →
      c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack0.val := by
  intro ack0 hl0 hadv off cleared wasActive
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := by
    exact ctx_cw_fin H
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  obtain ⟨ack1, r, hl1, hack_le, -, -, -, -, -, -, hagreed, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_stage (bufLaw laws) (runsLaw laws) H.env
      hst3 (ctx_recv_fin H) hcwfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  rw [hl0] at hl1
  obtain rfl := TcpLayerArrive.ok_inj hl1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have hkarn : c'.karn = c2.karn := by rw [hshape]
  have offBefore : c.agreed.stamps = .Off := by rw [← hagreed]; exact off
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := H.env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hlt62 : c.recv.next.val < 2 ^ 62 := by
    rw [← show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide]
    exact H.env.next_lim
  obtain ⟨pos, hpos, -⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hlt62)
  have kept := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept_syn _ _ _ _
    (bufLaw laws) (runsLaw laws) c sg sack sack_len ack0 pos H.env.send_buf H.env.flight.planning H.env.sacked
    H.env.iss_lo
    (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
    H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
    (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
    H.env.cong H.env.rtt_valid H.env.rtt_bounded hflight c2 hst6 hui hadv hack_le hl0 hpos H.go
  by_contra covered
  have active := kept offBefore wasActive (Nat.lt_of_not_le covered)
  rw [← hkarn, cleared] at active
  cases active

theorem adv_tail_iss (H : CTX) (hui : c.send.una = c.send.iss)
    (hadv : c.send.una.val < ack.val) :
    c'.congestion = c2.congestion ∧
      (sndState inc.agreed (inc.proto ++ [.received X])).una = UInt32.ofNat ack.val ∧
      ack.val ≤ c.send.max.val ∧ c'.ends = c2.ends ∧
      c'.has_rx_ack_window = c2.has_rx_ack_window ∧
      c'.last_rx_ack_window = c2.last_rx_ack_window ∧ c'.send = c2.send ∧
      c'.agreed = c2.agreed ∧ ColdKeep c2 c' ∧
      (sndState inc.agreed (inc.proto ++ [.received X])).synAcked = true ∧
      c'.send.una = ack ∧ c'.send.max = c.send.max ∧ c'.send.iss = c.send.iss ∧
      c'.agreed = c.agreed ∧ c'.ends = c.ends ∧ c'.has_rx_ack_window = true ∧
      c'.last_rx_ack_window = sg.window ∧ c'.send_cold = c2.send_cold := by
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hrfin := ctx_recv_fin H
  have hverd := ctx_verd H
  -- the receive tail keeps the ACK check's row's state, send side and congestion state
  obtain ⟨-, hst2, hst', -, -, -, -, -, hsend', hagr', -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      hrfin hseg H.rst H.syn H.ackf hverd H.go H.run
  have hkeep : c'.congestion = c2.congestion := by rw [hshape]
  -- the ACK check's send side
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := H.env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨a0, st0, r0, hs0, hl0, ho0, hi0, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len H.env.state H.env.cold H.env.send_buf H.env.flight.planning
      H.env.sacked H.env.iss_lo
      (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
      H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
      (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
      H.env.cong H.env.rtt_valid H.env.rtt_bounded hfl
  rw [H.go] at hs0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs0)
  rw [H.lift] at hl0
  obtain rfl := TcpLayerArrive.ok_inj hl0
  have hrngInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out ho0 (by intro h; cases h)
  have hrng : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    hrngInside.window_range
  have iss2 : c2.send.iss = c.send.iss := (hi0 hrngInside).iss_kept
  have una2 : c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) :=
    (hi0 hrngInside).una_after
  have max2 : c2.send.max = c.send.max := (hi0 hrngInside).max_kept
  have hc'una : c'.send.una = ack := by rw [hsend', una2]; simp [hadv]
  have hc'im : c'.send.iss.val < c'.send.max.val := by
    rw [hsend', iss2, max2]
    exact TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot H.rows H.reads H.slot
      (by rcases H.st with h0 | h0 | h0 <;> simp [h0]) hlast H.match0
  have hft' : HasFourTuple c'.state := by
    rw [hst']; rcases hst2 with h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  -- the receive acknowledges new data
  have hshift := TcpLayerTopCloseArriveClosingGoRest.close_shift H.reads hlast H.match0 hst3
    H.recs.records.2.1.shift_off
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hiss_max0 : c.send.iss.val < c.send.max.val := by rw [← iss2, ← max2, ← hsend']; exact hc'im
  have hsnd := TcpLayerTopCloseArriveClosingGoMatch.go_snd_sync_syn (bufLaw laws) (runsLaw laws)
    (l' := l) (nm' := NM) (m := m) (x := X) (es := []) H.env H.match0 hft hui hiss_max0 hshift hseg
    H.syn H.ackf rfl rfl H.go hsend' (fun _ h0 => nomatch h0) (by rw [hc'una]; exact hadv)
  dsimp only [Fld.holds] at hsnd
  have hunaq : (sndState inc.agreed (inc.proto ++ [.received X])).una = UInt32.ofNat ack.val := by
    have h1 := (hsnd hft' hc'im).2.1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc X m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una] at h1
    exact h1
  have hsaq : (sndState inc.agreed (inc.proto ++ [.received X])).synAcked = true := by
    have h1 := (hsnd hft' hc'im).2.2.2.1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc X m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una, hsend', iss2] at h1
    have h2 : (sndState inc.agreed (inc.proto ++ [.received X])).synAcked =
        decide (c.send.iss.val < ack.val) := h1
    rw [h2]
    exact decide_eq_true (by have := congrArg UScalar.val hui; omega)
  have kept := hi0 hrngInside
  exact ⟨hkeep, hunaq, hrng.2, by rw [hshape], by rw [hshape], by rw [hshape], hsend', hagr',
    ColdKeep.of_eq (by rw [hshape]), hsaq, hc'una, by rw [hsend', max2], by rw [hsend', iss2],
    hagr'.trans kept.agreed_kept, (show c'.ends = c2.ends by rw [hshape]).trans kept.ends_kept,
    (show c'.has_rx_ack_window = c2.has_rx_ack_window by rw [hshape]).trans kept.has_rx_ack_window,
    (show c'.last_rx_ack_window = c2.last_rx_ack_window by rw [hshape]).trans kept.last_rx_ack_window,
    by rw [hshape]⟩

theorem out_of_parts_iss (H : CTX) (hui : c.send.una = c.send.iss)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hepoch : c'.state ≠ .TimeWait → c'.cc.cubic.epoch_active = false)
    (hretx : RetxArmed c' s'.clock)
    (optCong : Option CongestionVars) (emit : Bool) (rr : List (Entry Msg))
    (hrs : ∀ e ∈ rr, Reaction e ∧ e.time = c.now.val)
    (hrs_rtt : ∀ e ∈ rr, e.isRtt = false)
    (hloss : ∀ t y, Entry.lossDetected t y ∈ rr → y = UInt32.ofNat c'.send.una.val)
    (hsingle : ((burstEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none optCong emit ++ rr).filter
      Entry.isCongestion).length ≤ 1)
    (hstep : ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received X m ::
        burstEs c.now.val (rttOf (runsLaw laws) c sg.stamps ack tv) none optCong emit) rr)
    (hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed
      (entries inc.log) X m (rttOf (runsLaw laws) c sg.stamps ack tv) none optCong emit (inc.own.any Ev.isRebuilt))
    (hcong : Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr))
    (hecn : Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr) →
      Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr))
    (hscRx : TcpLayerTopStreamClosed.RxClosed inc.agreed (entries inc.log)
      (Entry.received X m :: (burstEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none optCong emit ++ rr)) 0 (Entry.received X m))
    (hscEs : ∀ j e, (burstEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none optCong emit ++ rr)[j]? = some e →
      TcpLayerTopStreamClosed.QuietEntry e ∨
        TcpLayerTopStreamClosed.CongClosed inc.agreed (entries inc.log)
          (Entry.received X m :: (burstEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none optCong emit ++ rr)) (j + 1) e) :
    OUT (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr := by
  have hRows := H.rows
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
  have hmem : inc ∈ cs (slotRecordId at_ c) := List.mem_of_getLast? hlast
  have hrec := H.recs.records.1
  have hreads := H.recs.records.2.1
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnss : c.state ≠ .SynSent := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hrfin := ctx_recv_fin H
  have hverd := ctx_verd H
  -- the old row's facts
  have hle_rcv := ((hRows.slot_wf at_ c H.slot).connected hft).next_le_edge
  have o_rhi := ((hRows.slot_wf at_ c H.slot).connected hft).rto_max
  have o_rlo := ((hRows.slot_wf at_ c H.slot).connected hft).rto_min
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows H.reads H.slot hst6
    hlast H.match0
  obtain ⟨_, -, -, htr⟩ := (H.reads.1 (slotRecordId at_ c) H.match0.in_names).2.2.2.2.2.2.2.2 inc
    hmem
  have hshift := TcpLayerTopCloseArriveClosingGoRest.close_shift H.reads hlast H.match0 hst3
    hreads.shift_off
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases H.st with h0 | h0 | h0
    · exact fun at' hs => absurd hs (ctx_cw_fin H h0 at')
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads hRows H.slot H.cs_nm H.match0
        (Or.inl h0)
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads hRows H.slot H.cs_nm H.match0
        (Or.inr (Or.inl h0))
  -- no out-of-order position is queued after the peer's FIN
  obtain ⟨rs1, hrs1, -, hrfd, -⟩ := H.match0.rcv_sync hft hnss
  rw [H.env.rcv] at hrs1
  obtain rfl := Option.some.inj hrs1
  have hq0 : rs.queued = [] :=
    TcpLayerTopCloseArriveTwSpec.receiveState_queued_empty_of_finDone
      htr.events_ok H.env.rcv (hrfd.trans hrfin)
  -- the clocks and the ECN hold
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [H.clk, H.rel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
  have hnow' : c.now.val ≤ s'.clock.val := by rw [H.now_eq, H.clk]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, t_rlo, t_rhi, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTimers.close_go_timer_clauses hRows H.nb H.slot H.cs_nm H.match0
      H.env hst3 hrfin hseg H.rst H.syn H.ackf hverd H.go H.run
      (H.rel.clock_inv.row_ecn_hold_clock at_ c H.slot)
  have hecn_hold_clock : EcnHoldClock c' s'.clock :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_ecn_hold_clock (bufLaw laws) (runsLaw laws) H.env
      hst3 hrfin hseg H.rst H.syn H.ackf hverd H.go H.run
      (H.rel.clock_inv.row_ecn_hold_clock at_ c H.slot) o_rhi t_rhi o_rlo t_rlo hs_le hnow'
  -- the reaction's entries and the call log after `l`
  have hes0 : ∀ e ∈ burstEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none optCong emit ++ rr, ReactEntry e :=
    TcpLayerTopCloseArrivePeerFinResidual.burstEs_react hrs
  have hes2 : ∀ e ∈ es2Of (X).t optCong emit rr, ReactEntry e := by
    rw [es2Of_eq]; exact TcpLayerTopCloseArrivePeerFinResidual.burstEs_react hrs
  have hes1 : ∀ e ∈ TcpLayerTopDataProcBurst.optEntry (rttOf (runsLaw laws) c sg.stamps ack tv) (Entry.rtt (X).t) ++
      es2Of (X).t optCong emit rr, ReactEntry e := by
    rw [← burstEs_split]; exact hes0
  have hrest_log : toHostLog (advRest NM (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none optCong emit rr) =
      (burstEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none optCong emit ++ rr).map
        fun e => HostEv.conn NM (TcpLayerTopDataGeneralGoReads.reactTag e) :=
    TcpLayerTopDataGeneralGoAdvReact.toHostLog_advRest NM (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none
      optCong emit rr
  have hr_names : ∀ n ∈ names (toHostLog (procEv NM inc.pair X m ::
      advRest NM (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none optCong emit rr)), n = NM := by
    intro n hn
    simp only [toHostLog, procEv, names, List.mem_cons] at hn
    rcases hn with hn | hn
    · exact hn
    · rw [hrest_log] at hn
      exact TcpLayerTopDataGeneralGoAdvRow.names_react _ _ _ hn
  -- the host reads the record's new log with no endpoint obligation pending
  have hrq : ReceiveQueueOk inc.agreed inc.proto X := by
    unfold ReceiveQueueOk
    split
    · rfl
    · intro y hy; cases hy
  have hsamp := TcpLayerTopDataGeneralGoRttInputs.open_ts_sample (config := config)
    (key := key) hRows H.slot H.match0 H.env hseg H.rst H.syn H.ackf H.net_eq H.dst H.src H.go
    H.lift H.tsval
  have hrecvx : RecvOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto X :=
    TcpLayerTopDataGeneralGoTextRecv.recvOk_go config.receive_bytes key net H.env c.now.val bts arv
      H.recv rfl H.disc H.v2 H.rst H.syn H.ackf (arv.ce && rxInWin c arv.segment)
      (fun h0 => by simp only [Bool.and_eq_true] at h0; exact h0.1)
      (fun h0 hacc _ => by simp [h0, rxInWin_of_accept hacc])
      (fun h0 => (H.match0.ecn_sync hft).2.2.1 h0 H.env.peer_syn) [] (sampOf (runsLaw laws) c sg.stamps ack tv)
      (H.act _ _ _) hrq (hsamp bts (arv.ce && rxInWin c arv.segment && ecnOn c) [])
  have hnpo := TcpLayerTopCloseArriveClosingGoReplies.close_go_no_pending_obl (m := m) H.rel H.reads
    hRows H.slot hst3 hrfin H.cs_nm H.match0 H.env H.now_eq H.net_eq H.loc H.dst H.src
    (fun h => by simp [H.ret] at h) H.syn
    H.ingress (arv.ce && rxInWin c arv.segment && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv) hrecvx
    hreads.shift_off (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit hreact rr hrs hstep
    (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr) NM c'
  -- the timing fields
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := H.rel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [H.rel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [H.now_eq]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads H.reads htimeH H.match0.in_names inc
      hmem
  have w_rtt_native : ∀ ack0 : U64, seq.lift_seq c.send.una sg.ack = ok ack0 →
      c.send.una.val < ack0.val → ∀ tv0 : U32, conn.Conn.tx_tsval
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c =
          ok tv0 →
      rttOf (runsLaw laws) c sg.stamps ack tv =
        (TcpLayerTopCloseArriveAckSpec.ackRttSample mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg.stamps
          c.incarnation.send.una ack0 tv0).map
          fun sample => sample.acknowledged_at.val - sample.sent_at.val := by
    intro ack0 hl0 hadv0
    rw [H.lift] at hl0
    obtain rfl := TcpLayerArrive.ok_inj hl0
    exact TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv0 H.tsval
  have w_rtt_stay : ∀ ack0 : U64, seq.lift_seq c.send.una sg.ack = ok ack0 →
      ¬ c.send.una.val < ack0.val → rttOf (runsLaw laws) c sg.stamps ack tv = none := by
    intro ack0 hl0 hadv0
    rw [H.lift] at hl0
    obtain rfl := TcpLayerArrive.ok_inj hl0
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf
    simp [hadv0]
  have hcfg := (TcpLayerTopTimersTickCloseRow.tick_premises
    (TcpLayerTopTimersTickSlot.slotInv_of_invs H.rel.clock_inv H.rel.host_queue hRows H.nb H.due
      H.slot) hft).2.2.2.2.1
  have hsnd : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr) NM c'
      (procInc inc (Entry.received X m ::
        (TcpLayerTopDataProcBurst.optEntry (rttOf (runsLaw laws) c sg.stamps ack tv) (Entry.rtt (X).t) ++
          es2Of (X).t optCong emit rr))) := by
    obtain ⟨ack1, _r, hl1, -, s_una, -⟩ :=
      TcpLayerTopCloseArriveClosingGoTiming.close_go_stage (bufLaw laws) (runsLaw laws) H.env hst3
        hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match H.match0 hrfin) hseg
        H.rst H.syn H.ackf hverd H.go H.run
    rw [H.lift] at hl1
    obtain rfl := TcpLayerArrive.ok_inj hl1
    by_cases hadv : c.send.una.val < ack.val
    · obtain ⟨-, -, -, -, -, -, -, -, hsend', -⟩ :=
        TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env
          hst3 hrfin hseg H.rst H.syn H.ackf hverd H.go H.run
      exact TcpLayerTopCloseArriveClosingGoMatch.go_snd_sync_syn (bufLaw laws) (runsLaw laws)
        (l' := logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr) (nm' := NM) (m := m)
        (x := X) H.env H.match0 hft hui hiss_max hshift hseg H.syn H.ackf rfl rfl H.go hsend' hes1
        (by rw [s_una]; simp [hadv])
    · exact TcpLayerTopCloseArriveClosingGoFields.close_go_snd_sync (bufLaw laws) (runsLaw laws)
        (l' := logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr) (nm' := NM) (m := m)
        (x := X) H.env H.match0 hst3 hrfin (Or.inr (by rw [s_una]; simp [hadv])) hshift hseg H.rst
        H.syn H.ackf hverd rfl rfl H.go H.run hes1
  obtain ⟨t_ts, t_rto, t_ls, t_rt, t_rs, t_karn, t_est⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_timing_fields (bufLaw laws) (runsLaw laws)
      (l' := logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr) (nm' := NM) (m := m)
      (x := X) (t := (X).t) (es2 := es2Of (X).t optCong emit rr) H.env H.match0 hst3 hrfin hle_rcv
      hseg H.rst H.syn H.ackf hverd rfl H.go H.run hiss_max htr.1 hes2
      (es2Of_nortt (X).t optCong emit hrs_rtt)
      hfin_flight htime w_rtt_native w_rtt_stay (karn_iss H hui) hcfg
      (hrec.rto_est_sync hft) hsnd
      (by intro _ _ _ hiu'; rw [hui] at hiu'; exact absurd hiu' (Nat.lt_irrefl _))
  rw [← burstEs_split] at t_ts t_rto t_ls t_rt t_rs t_karn t_est
  unfold Out
  refine ⟨hrs, hstep, hreact, ?_, (fun _ => t_est), hloss⟩
  exact TcpLayerTopCloseArriveClosingGoSyn.close_go_procRowOk_reads (x := X)
    (hawaits := TcpLayerTopCloseArriveClosingGoClasses.awaitsAt_proc_advRest _ _ _ _ _ _ _ _ _ _ _
      (fun e he => (hrs e he).1)) H.reads hRows H.nb
    H.due H.slot
    H.cs_nm H.match0 H.env hst3 hrfin hseg H.rst H.syn H.ackf hverd rfl rfl rfl rfl rfl hq0.symm H.go
    H.run hes0 (H.rel.clock_inv.row_ecn_hold_clock at_ c H.slot) hs_le hr_names
    (fun hcw hlt => TcpLayerTopCloseArriveClosingGoTiming.closeWait_go_rto_armed (bufLaw laws)
      (runsLaw laws) H.env H.match0 hcw hrfin hseg H.rst H.syn H.ackf hverd H.go H.run
      (TcpLayerTopCloseArriveClosingGoRest.close_go_old_rto H.reads hRows H.due H.slot H.cs_nm
        H.match0 H.env hst3)
      (H.rel.clock_inv.row_ecn_hold_clock at_ c H.slot) o_rhi hs_le hnow' hlt)
    hretx hreads hnpo ⟨t_ts, hcong, hecn t_rto, t_rs, t_rto, t_rt, t_ls, t_karn⟩ hecn_hold_clock
    (Or.inr hepoch) (fun _ => hsingle)
    (fun hf => absurd hf hnf) hscRx hscEs

theorem adv_ecn_iss (H : CTX) (hui : c.send.una = c.send.iss)
    (hadv : c.send.una.val < ack.val)
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack)
    (hnoCong : congestionNow (entries inc.log) = none)
    (hrto : Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) [])
        NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) [])) :
    Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) [])
        NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) []) := by
  have hrec : TcpLayerTopRowsInvPlus.LiveRecords deviceMtu (runsLaw laws) c inc :=
    H.recs
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  obtain ⟨-, hst2, hst', -, hrtt', -, -, -, -, -, -, -, -, -, -, htimers, -, hshape, -, hecnS, hece', -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  obtain ⟨-, hunaq, -, -, -, -, hsend, hagr, -⟩ := adv_tail_iss H hui hadv
  -- the reduction marker's facts (clause 11): the row stays out of SYN-SENT, our FIN (if sent)
  -- lies past ISS and below SND.MAX, and the tail keeps the ACK check's cwnd
  have hsynS : c'.state ≠ .SynSent := by
    rw [hst']; rcases hst2 with h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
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
  have hkeepC : c'.congestion = c2.congestion := by rw [hshape]
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) H.rel H.reads H.rows H.slot (H.st.imp_left fun hcw => by rw [hcw]; trivial) H.cs_nm
    H.match0 hrec H.net_eq H.syn
  -- the closing tail's ECN state is the CE and `<CWR>` steps on the ACK check's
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
  -- the CE mark honored: in the window, with ECN on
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
  have heq : incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) [] =
      procInc inc (Entry.received X m ::
        (TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none ++
          [Entry.congestion (X).t (congOf c')] ++
          TcpLayerTopDataProcBurst.optCwnd (decide (eceCut c sg)) (X).t)) := by
    simp [incOf, burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs,
      TcpLayerTopDataProcBurst.optEntry]
  rw [heq] at hrto ⊢
  dsimp only [Fld.holds] at hrto
  have hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries (procInc inc (Entry.received X m ::
        (TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none ++
          [Entry.congestion (X).t (congOf c')] ++
          TcpLayerTopDataProcBurst.optCwnd (decide (eceCut c sg)) (X).t))).log)).rto ≤
        (c'.rtt.rto.val : Rat) := (hrto hft').1
  rw [TcpLayerTopDataGeneralGoLog.procInc_entries] at hrto'
  exact TcpLayerTopCloseArrivePeerFinResidual.peerFin_adv_ecn_sync (nm' := NM) (x := X) (m := m)
    (ce := rxInWin c arv.segment && ce) (t := (X).t) (optRtt := rttOf (runsLaw laws) c sg.stamps ack tv)
    (optUrg := none) (cv := congOf c') H.env H.match0 (Or.inr (Or.inr (Or.inr (H.st))))
    hseg H.syn H.go (fun hn h2 => hn (hst'.trans h2)) hagr hsend hrtt' hecn' hrt' (Or.inr hnoCong) rfl
    hcex rfl H.lift hadv hunaq hrb.ecn_off_quiet hrb.ecn_may_mark hrto' hno_ent
    hsynS hrec.records.2.1.fin_past_iss hfinmax
    (by show c'.congestion.cwnd.val = _; rw [hkeepC])

end Classes
end TcpLayerTopCloseArriveClosingGoClassS
