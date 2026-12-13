import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Challenge.Wire.ConnectedSynRecvOfRoutesOfTcpTopInvPlus
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest.CloseGoReceivedSender
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Observers
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.Fw1IssMaxLe
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.SynRecvGoCongNative
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoKeep
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoProcRowOk
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoSentBefore
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Open.SynRecvGoEcnSync
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.OpenGo.Reads.OpenTailFin
import TcpLayer.Lemmas.Row.Iw.Ack
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Go.Rows
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.RowRecords
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Cookie.Tag

/-! # The row reads of the processed SYN-RECEIVED row (route 1)

`goRowReads`: `TcpLayerTopRowsInvPlusArriveSynRecvGoRows.GoRowReads`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopHandshakeSynRecvClassifyRfc
open TcpLayerTopDataGeneralGo
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusArriveSynRecvGoRows

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynRecvGoReads

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- **The row reads of the processed SYN-RECEIVED row.** -/
theorem goRowReads : (GoRowReads cookieKey deviceMtu) := by
  unfold GoRowReads
  intro M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net bytes syns ce segIn
    decoded seg at_ row eff s0 s2 back2 sg ends cs init inc rs reply c' sack sack_len ce'
    F hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hloc hret hce_eq hbelow hnet_pair htake
    wr hrw hnot env hnc hopen hce'1 hceOn hgen hverd hflags hact hstep hreply hseg
    ceHon q samp rest inc' urg hout
  have hag : inc'.agreed = inc.agreed := hout.agreed (peerSyn_of_synReceived env.phase)
  obtain ⟨hsyn, timedSlot, hlo, hwnd, hruns, hroomR, hnotB, hgv, hrfin, hnoKept, hbytes,
    ⟨c2a, hgoA⟩, hu1, hmx⟩ :=
    TcpLayerTopRowsInvPlusArriveSynRecvRowRecords.synRecvGo_ctx F hRel hR hRowsPlus hslot hsr
      hcs_nm hm env hgen hverd hflags hact hstep hseg
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hlastR : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [hcs_nm]; simp
  have oldRec := hRowsPlus.recovery hslot hlastR
  have oldReads := hRowsPlus.reads hslot hlastR
  have k := TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_keep
    (c := ({ row with now := eff } : conn.Conn Bf Rn)) hsr timedSlot hlo
    hwnd hruns hroomR hnotB hseg hflags.1 hsyn hflags.2 (fun _ => env.fin) hgv hrfin hnoKept
    hbytes hgoA hgen
  obtain ⟨es, hlog, hes⟩ := hout.burst
  have hui : row.send.una.val = row.send.iss.val := congrArg UScalar.val env.una_iss
  have hiss' : c'.send.iss = row.send.iss := k.iss
  have hmax' : c'.send.max = row.send.max := k.max
  have hidle : c'.send.max.val ≤ c'.send.una.val := by
    rw [hmax']; omega
  have hpast : c'.send.una ≠ c'.send.iss := by
    intro e
    have := congrArg UScalar.val e
    rw [hiss'] at this
    omega
  have hfinNS : ∀ at' : U64, c'.send.fin ≠ conn.Fin.Sent at' := by
    intro at' e
    rw [k.fin] at e
    rcases env.fin with h | h <;> rw [h] at e <;> cases e
  have hstates : c'.state ∈ [.Established, .FinWait1, .CloseWait, .Closing] := by
    rcases k.live_state with e | e | e | e | e <;> rw [e] <;> simp
    obtain ⟨at', h⟩ := k.fw2_sent e
    exact absurd h (by rcases env.fin with h' | h' <;> rw [h'] <;> intro c <;> cases c)
  set x := openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes
    (arrOf srcA dstA segIn seg).arrival .process ceHon q samp with hx
  -- the old row read at the arrival's clock
  have hn : row.now.val ≤ eff.val := by
    rw [F.eff_eq]
    exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (Nat.le_max_right _ _)
  have oldE := TcpLayerTopChallengeWire.rowReads_of_now_bump oldReads hn
  have hftE : HasFourTuple ({ row with now := eff } : conn.Conn Bf Rn).state := hft
  have hntwE : ({ row with now := eff } : conn.Conn Bf Rn).state ≠ .TimeWait := by
    rw [show ({ row with now := eff } : conn.Conn Bf Rn).state = row.state from rfl, hsr]
    intro e; cases e
  have hnssE : ({ row with now := eff } : conn.Conn Bf Rn).state ≠ .SynSent := by
    rw [show ({ row with now := eff } : conn.Conn Bf Rn).state = row.state from rfl, hsr]
    intro e; cases e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hch, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpa, -,
    hidleOff, hidleOn, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_tail_rows
      (c := ({ row with now := eff } : conn.Conn Bf Rn)) hsr timedSlot hlo hwnd hruns hroomR hnotB
      hseg hflags.1 hsyn hflags.2 (fun _ => env.fin) hgv hrfin hnoKept hbytes hgoA hgen
  have ecnN := TcpLayerTopHandshakeSynRecvGoOpen.synRecv_go_ecn_native
    (c := ({ row with now := eff } : conn.Conn Bf Rn)) hsr timedSlot hlo hwnd hruns hroomR hnotB
    hseg hflags.1 hsyn hflags.2 (fun _ => env.fin) hgv hrfin hnoKept hbytes hgoA hgen
  have freshR := oldReads.syn_recv_fresh hsr
  have cg := TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_native
    (c := ({ row with now := eff } : conn.Conn Bf Rn)) hsr timedSlot hlo hwnd hruns hroomR hnotB
    hseg hflags.1 hsyn hflags.2 hgv hrfin hnoKept hbytes hgoA hgen freshR.not_fast
    freshR.prev_loss_zero env.una_iss (oldReads.synrecv_max hsr)
  have gk : TcpLayerTopOpenGoReads.GoKeeps ({ row with now := eff } : conn.Conn Bf Rn) c' :=
    { probes_on := fun h => (hidleOn h).1
      probes_off := hidleOff
      challenge := hch
      now := k.now
      agreed := k.agreed
      iss := k.iss
      una_le := Nat.le_of_lt k.una_gt
      probe_seen := k.probe_seen
      answered := hpa
      ece := fun h => by
        rw [ecnN.1] at h
        cases hon : ({ row with now := eff } : conn.Conn Bf Rn).agreed.ecn with
        | On => exact Or.inr rfl
        | Off =>
          left
          simp only [TcpLayerTopDataGeneralGoTextRecv.ecnOn, TcpLayerTopDataGeneralGo.ecnB, hon,
            Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
          exact h }
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj es := by
    show proj (entries inc'.log) = proj (entries inc.log) ++ _ ++ _
    rw [hlog, TcpLayerTopDataRfc.proj_append, List.append_assoc]
    rfl
  have hps : (peerSyn inc.proto).isSome = true :=
    TcpLayerTopRowsInvPlusArriveSynRecvGoRows.peerSyn_of_synReceived env.phase
  refine TcpLayerTopRowReads.RowReads.of_states _ hstates ?_
  states_rest
  case ka_off_probes =>
    intro _ hka
    have hka' : row.keep_alive_ms = seq.FAR := k.keep_alive_ms.symm.trans hka
    exact TcpLayerTopOpenGoReads.reads_probes_zero gk hftE oldE (fun _ => hka')
  case ecn_off_quiet => exact TcpLayerTopOpenGoReads.reads_ecnOffQuiet gk hftE oldE
  case challenge_sync => exact TcpLayerTopOpenGoReads.reads_challengeSync gk hftE oldE hag hlog
  case probe_sync =>
    exact TcpLayerTopOpenGoReads.reads_probeSync gk hftE oldE
      (by rw [hag, hproto]
          exact TcpLayerTopOpenGoReads.eff_received_cwnd
            (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes))
  case rto_armed => exact TcpLayerTopRowReads.rtoArmed_of_idle hidle
  case fin_past_iss => exact TcpLayerTopRowReads.finPastIss_of_not_sent hfinNS
  case fast_una_le => exact TcpLayerTopRowReads.fastUnaLe_of_not_fast cg.not_fast
  case cwnd_le_largest =>
    intro _
    obtain ⟨h1, h2⟩ := oldE.cwnd_le_largest hftE
    exact ⟨Nat.le_trans cg.cwnd_le h1, Nat.le_trans cg.ssthresh_le h2⟩
  case cwnd_floor =>
    intro _
    obtain ⟨fss, fcw, fpr⟩ := oldE.cwnd_floor hftE
    have hcw : row.congestion.mss.val ≤ row.congestion.cwnd.val := fcw (Or.inl freshR.not_fast)
    obtain ⟨m', cw', ss'⟩ := TcpLayerTopRowIwAck.synRecv_go_floor
      (c := ({ row with now := eff } : conn.Conn Bf Rn)) hsr timedSlot hlo hwnd hruns hroomR hnotB
      hseg hflags.1 hsyn hflags.2 hgv hrfin hnoKept hbytes hgoA hgen freshR.not_fast
      freshR.prev_loss_zero env.una_iss (oldReads.synrecv_max hsr) hcw fss
    have hpa : c'.retrans.probe_at = seq.FAR := by
      rw [k.probe_at]
      rcases fpr with h | ⟨h, -⟩
      · exact h
      · exact absurd h (by change ¬ row.send.iss.val < row.send.una.val; omega)
    refine ⟨?_, fun _ => ?_, Or.inl hpa⟩
    · rw [m']; exact ss'
    · rw [m']; exact cw'
  case mss_pos =>
    intro _
    rw [cg.mss]
    exact oldE.mss_pos hftE
  case fast_recover_lt_ru => exact TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast cg.not_fast
  case timer_resend_cursor =>
    exact TcpLayerTopRowReads.timeoutResendCursor_of_not_timeout (by rw [cg.recovery_none]; intro h; cases h)
  case ecn_may_mark =>
    intro _ _ _ on
    have old : TcpProtoSpec.ecnMayMark inc.proto = true :=
      oldE.ecn_may_mark hftE hnssE (fun _ => show row.send.iss.val < row.send.max.val by omega) (by rw [← k.agreed]; exact on)
    have hxs : x.seg.header.flags.syn = false := hsyn
    have hcw := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
    rw [hproto]
    unfold TcpProtoSpec.ecnMayMark
    rw [TcpLayerTopDataGeneralGoAckObs.txs_cwnd _ _ hcw,
      TcpLayerTopCloseArriveClosingGoRest.peerSyns_cwnd _ _ hcw,
      TcpLayerTopDataGeneralGoSameAckFields.txs_snoc_rx,
      TcpLayerTopDataGeneralGoSameAckFields.peerSyns_snoc_nonsyn _ _ hxs]
    unfold TcpProtoSpec.ecnMayMark at old
    exact old
  case shift_off =>
    intro _ _ off
    rw [k.agreed] at off ⊢
    exact oldE.shift_off hftE hnssE off
  case fin_ack_owed =>
    intro _ _ fin _
    exact k.fin_ack fin
  case syn_unseen =>
    intro _
    refine TcpLayerTopRowSynUnacked.unseen_of_iss_lt_una ?_
    rw [hiss']
    omega
  case synack_head =>
    -- the processed ACK is no answered segment, so no passive SYN retry
    exact TcpLayerTopOpenGoReads.reads_synackHead hftE hntwE oldE hag hproto hps
      (fun answered => nomatch answered) (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes)
  case closing_no_text => exact fun _ hu => absurd hu hpast
  case first_syn_ack =>
    -- the ACK of our SYN,ACK moves SND.UNA past the ISS and leaves SYN-RECEIVED
    intro _
    refine ⟨fun _ hu => absurd hu hpast, fun _ => ⟨fun e => ?_, fun _ hu => absurd hu hpast⟩⟩
    rw [e] at hstates
    simp at hstates
  case closing_tw_early =>
    rintro (closing | tw)
    · exact k.closing_early closing
    · rw [tw] at hstates
      simp at hstates
  case synack_ack => exact TcpLayerTopRowReads.synAckAck_of_acked hpast
  case fw1_syn_cong => exact TcpLayerTopRowReads.fw1SynCong_of_past hpast
  case recv_fin_state =>
    refine ⟨fun st => k.recv_fin.mpr (Or.inl st), fun st => ?_⟩
    cases hf : c'.recv.fin with
    | false => rfl
    | true =>
      rcases k.recv_fin.mp hf with e | e <;> rw [e] at st <;> cases st
  case iss_guard => exact TcpLayerTopRowReads.issGuard_of_past hpast

#print axioms goRowReads

end TcpLayerTopRowsInvPlusArriveSynRecvGoReads
