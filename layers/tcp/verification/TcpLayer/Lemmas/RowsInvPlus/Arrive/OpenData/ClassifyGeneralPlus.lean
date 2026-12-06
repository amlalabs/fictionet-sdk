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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Action
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.FinishOpenDueUntakenPlus
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickReturnRun (R2Hit)
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusClose
open TcpLayerTopDataGeneralDefs (TcpObsEq tcpTopRel_of_obsEq tcpTopRel_of_obsEq_with_records)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralOpenBranch TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet)
open TcpLayerTopDataKept TcpLayerTopDataHostBurst TcpLayerTopDataRelOnTime
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcHostRx TcpLayerTopDataRfcReact
open TcpLayerTopDataArrivePrep TcpLayerTopDataArriveRfcCore TcpLayerTopDataArriveRst
open TcpLayerTopDataArriveQuiet (effNow_route_eq fin_bit_u8_false_of_nat flags_fin_false_of_u8)
open TcpLayerTopDataArriveQuietInputs (DataQuietGoPlusStep recordsInv_of_now_bump
  tcpTopInvPlus_of_obsEq)
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken (takes_arrive_of_take_with_ce decode_received_ok_hdr_facts
  NetMatches dg_addresses_ok find_for_conn_ends toAddr)
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts runSack runSackLen)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_state_ne
  open_data_sync_state open_data_open_with_state open_data_state6 open_data_ack_always_go
  take_general_open_ticked take_general_open_ticked_closed fin_bit_u8_of_nat flags_fin_of_u8)
open TcpLayerTopCloseArriveDuePlus (IsCloseOrOpenState)
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopFrameHost TcpLayerTopFrameHostDue
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArriveOpenData

section ClassifierPlus

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem classify_checked_ack_plus (rb : Usize) (key : Std.Array U8 32#usize) (net : TcpProtoSpec.Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    {sg : arrive.Seg} {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {reply : arrive.Reply}
    (t : Nat) (bts : Bytes) (arv : Arrival) (hseg : SegRel sg arv.segment) (ht : t = c.now.val)
    (hrecv : Received net bts (.accept arv.segment))
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr' : (Flags.ofNat sg.flags.val).rst = false)
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false) (hm' : missingStamp c sg = false)
    (hpass : ChecksPass iR iM eR eM c sg) (hpost : PostSyn iR iM eR eM c sg c)
    (hack : (Flags.ofNat sg.flags.val).ack = true)
    (hrs : arv.segment.header.flags.rst = false) (hss : arv.segment.header.flags.syn = false)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck) (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hpass_spec : arv.segment.header.flags.rst = true ∨ rxInWin c arv.segment = true ∨
      (rxRcvWnd c = 0 ∧ arv.segment.header.flags.syn = false ∧
        (arv.segment.header.seq = rxRcvNxt c ∨
          (arv.segment.header.flags.ack = true ∧ arv.segment.header.seq = rxRcvNxt c + 1)))) :
    OutcomePlus iR iM eR eM rb key net c c' a p rs t bts arv sg sack sack_len reply := by
  have has : arv.segment.header.flags.ack = true := by rw [hseg.flags]; exact hack
  obtain ⟨step, c2, hstep, hng, hg⟩ :=
    aogw_ack iR iM eR eM c sg bytes sack sack_len ce reply c' c h hr' hunsent hm' hpass hpost hack
  have hcycle : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hU : 4294967296 ≤ c.send.una.val := by rw [← hcycle]; exact Nat.le_trans env.iss_lo env.iss_le_una
  have hUnaLim := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hU2 : c.send.una.val < 2 ^ 62 := by rw [seq.LIMIT_val] at hUnaLim; exact hUnaLim
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;>
      exact Nat.lt_of_le_of_lt env.flight_le (by decide)
  have hspan : c.send.max.val ≤ c.send.una.val + 1073741826 := calc
    _ = c.send.max.val - c.send.una.val + c.send.una.val := (Nat.sub_add_cancel env.una_le_max).symm
    _ ≤ 1073741826 + c.send.una.val := Nat.add_le_add_right env.flight_le _
    _ = _ := Nat.add_comm _ _
  obtain ⟨ack, step', c2', hstep', hack_l, hout, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_retransmit_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (Nat.lt_of_le_of_lt env.iss_le_una hUnaLim)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      hUnaLim env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hstep] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hstep')
  obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
  rw [hack_l] at hack''; obtain rfl := ok_inj hack''
  have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have haa : ackAction true false (sndState a p).una (sndState a p).nxt
      (ackReach (tcpLocalConfigOf rb key) a p) arv.segment.header.ack =
      (if TcpEffect.ackLow c ≤ ack.val ∧ ack.val ≤ c.send.max.val
       then .process else .replyAck) := by
    rw [env.ackReach_eq rb key, env.snd_una, env.snd_nxt, hseg.ack, hackv]
    exact ackAction_open_low _ _ _ _ hU env.una_le_max hspan (TcpEffect.ackLow_le_una c)
      (by
        have h1 := TcpEffect.window_low_le_ackLow c
        have h2 : c.incarnation.send.max_window.val ≤ 1073725440 := env.max_window_le
        have h3 : c.send.una.val = c.incarnation.send.una.val := rfl
        omega) hw
  by_cases hrange : TcpEffect.ackLow c ≤ ack.val ∧ ack.val ≤ c.send.max.val
  · refine OutcomePlus.ackStage ⟨hv1, hv2⟩ ⟨hrs, hss, has⟩ (fun ceHon q samp => ?_)
      ⟨ack, step, c2, hstep, hack_l, hrange.1,
        hrange.2, hng, fun hs => (hg hs).1⟩ ⟨hm', hpass⟩
    refine actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec ?_
    refine synced_ack rb key a p _ _ env.phase hrs hss has ?_
    show RxAction.process = ackAction true false (sndState a p).una (sndState a p).nxt
      (ackReach (tcpLocalConfigOf rb key) a p) arv.segment.header.ack
    rw [haa, ite_eq_left_of_eq_true _ _ (eq_true hrange)]
  · obtain ⟨hst_d, hc2⟩ := hout (fun h => hrange ⟨h.low, h.high⟩)
    subst hst_d hc2
    obtain ⟨hrep, hcc⟩ := hng (by intro hh; cases hh)
    rw [hcc]
    refine OutcomePlus.nonProc .replyAck false hrep (Or.inr rfl) ?_
      (NonProcRow.owing env.cold env.challenge_le true (true || c.owes) (fun _ => rfl) (fun _ => by simp))
      rfl (Or.inl rfl) (fun _ => ⟨by simp, rfl⟩) (by simp)
    refine recvOk_unprocessed rb key net env t bts arv hrecv ht hdisc
      .replyAck false false (by decide) (fun hh => by cases hh) ?_
    refine actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec ?_
    refine synced_ack rb key a p _ _ env.phase hrs hss has ?_
    show RxAction.replyAck = ackAction true false (sndState a p).una (sndState a p).nxt
      (ackReach (tcpLocalConfigOf rb key) a p) arv.segment.header.ack
    rw [haa, ite_eq_right_of_eq_false _ _ (eq_false hrange)]

/-- Classifier for `arrive_open_general_with` on an open row, carrying exact `ecn.ece_owed`
and RFC 5961 challenge-window witnesses on every `nonProc` branch. -/
theorem classify_general_plus (rb : Usize) (key : Std.Array U8 32#usize) (net : TcpProtoSpec.Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    {sg : arrive.Seg} {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {reply : arrive.Reply}
    (t : Nat) (bts : Bytes) (arv : Arrival) (hseg : SegRel sg arv.segment) (ht : t = c.now.val)
    (hrecv : Received net bts (.accept arv.segment))
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    OutcomePlus iR iM eR eM rb key net c c' a p rs t bts arv sg sack sack_len reply := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by have := env.next_lim; rw [seq.LIMIT_val] at this; exact this
  have hns : c.state ≠ .SynReceived := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> exact conn.State.noConfusion
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl hns)
  have hntw : c.state ≠ .TimeWait := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> exact conn.State.noConfusion
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have heff : ∀ act ceHon q samp,
      effectiveRcvWnd a p (openRx c t bts arv act ceHon q samp) = rxRcvWnd c :=
    fun act ceHon q samp => env.eff_wnd _ rfl rfl
  have hunproc := fun act ceHon throttled (hne : act ≠ .process)
      (hce1 : ceHon = true → arv.ce = true ∧ arv.segment.header.flags.rst = false) hact =>
    recvOk_unprocessed rb key net env t bts arv hrecv ht hdisc act ceHon throttled hne hce1 hact
  by_cases hr : (Flags.ofNat sg.flags.val).rst = true
  · have hrs : arv.segment.header.flags.rst = true := by rw [hfl]; exact hr
    obtain ⟨hrep, hreset⟩ := aogw_rst iR iM eR eM c sg bytes sack sack_len ce reply c' h hr
    have hmiss : rxMissing c arv.segment = false := by simp [rxMissing, hrs]
    have hrej : rxPawsRej c arv.segment = false := by simp [rxPawsRej, hrs]
    have hv1 : rxVerd c arv.segment ≠ .rejectSendAck := by
      unfold rxVerd; rw [hmiss, hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
    have hv2 : rxVerd c arv.segment ≠ .dropMissingTs := by
      unfold rxVerd; rw [hmiss, hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
    obtain ⟨_, a2, a3⟩ := TcpLayerArrive.arrive_reset_eq iR iM eR eM c c' sg.seq env.next_lo hB2
      env.wnd_le hreset
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseqeq : arv.segment.header.seq = rxRcvNxt c ↔ sg.seq.val = c.recv.next.val % 4294967296 := by
      rw [hseg.seq, rxRcvNxt, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hsq]
    have hsub : (UInt32.ofNat sg.seq.val - UInt32.ofNat c.recv.next.val) =
        arv.segment.header.seq - rxRcvNxt c := by rw [hseg.seq]; rfl
    by_cases hq : arv.segment.header.seq = rxRcvNxt c
    · refine OutcomePlus.reset hrep ?_ hq hrs
      refine hunproc .reset false false (by decide) (fun hh => by cases hh) ?_
      exact actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs)
        (synced_rst_at rb key a p _ _ env.phase hrs hq rfl)
    · have hq' : sg.seq.val ≠ c.recv.next.val % 4294967296 := fun e => hq (hseqeq.mpr e)
      by_cases hw : rstInCurrentWindow 0 (rxRcvWnd c)
          ((arv.segment.header.seq - rxRcvNxt c).toNat : Int)
      · obtain ⟨c1, howe, hc'⟩ := a2 hq' (by rw [hsub]; exact hw)
        obtain ⟨c1', howe', sent, ch, hc1, _, _, hle⟩ :=
          TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec iR iM eR eM c
        rw [howe] at howe'; obtain rfl := ok_inj howe'
        subst hc1
        obtain ⟨hrow, _, hreply⟩ := challenge_row env.cold env.challenge_le sent ch hle
        rw [← hc'] at hrow hreply
        let challenge : conn.Conn B E :=
          { c with incarnation.ack_owed := if sent then true else c.ack_owed
                   incarnation.challenge := ch }
        let bit := challenge.incarnation.ack_owed
        let act := if bit then RxAction.replyAck else .dropSilent
        refine OutcomePlus.nonProc act (!bit) hrep (by dsimp [act]; split <;> simp)
          ?_ hrow (by rw [hc']; split_ifs <;> rfl)
          (Or.inr ⟨challenge, howe, by rw [hc']; split_ifs <;> rfl, fun havail =>
            challenge_answered_of_available a p c challenge rs t bts arv env.phase hv1 hv2
              (Or.inl hrs) howe havail⟩)
          hreply ?_
        · refine hunproc act false (!bit) (ite_ne_process' _) (by simp) ?_
          refine actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs) ?_
          refine synced_rst_challenge rb key a p _ _ hrs hq ?_ (challengeOk_of rb key bit)
          change rstInCurrentWindow 0 (effectiveRcvWnd a p (openRx c t bts arv act false rs.queued none))
            ((arv.segment.header.seq - rxRcvNxt c).toNat : Int)
          rw [heff]; exact hw
        · intro held
          have noAck : challenge.incarnation.ack_owed = false := by simpa [bit] using held
          exact ⟨by simp [act, bit, noAck], challenge, howe, noAck⟩
      · have hcc : c' = c := a3 hq' (by rw [hsub]; exact hw)
        rw [hcc]
        refine OutcomePlus.nonProc .dropSilent false hrep (Or.inl rfl) ?_
          (NonProcRow.owing env.cold env.challenge_le c.ack_owed c.owes id id)
          rfl (Or.inl rfl) (fun hh => by cases hh) (by simp)
        refine hunproc .dropSilent false false (by decide) (fun hh => by cases hh) ?_
        refine actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs) ?_
        refine synced_rst_drop rb key a p _ _ hrs hq ?_ rfl
        rw [openRxWithThrottle_false, heff]; exact hw
  · have hr' : (Flags.ofNat sg.flags.val).rst = false := Bool.eq_false_iff.mpr hr
    have hrs : arv.segment.header.flags.rst = false := by rw [hfl]; exact hr'
    by_cases hm : missingStamp c sg = true
    · obtain ⟨hrep, hcc⟩ := aogw_missing iR iM eR eM c sg bytes sack sack_len ce reply c' h hr' hunsent hm
      rw [hcc]
      have hmiss : rxMissing c arv.segment = true := by rw [← missingStamp_eq c hseg hrs]; exact hm
      have hv : rxVerd c arv.segment = .dropMissingTs := by simp [rxVerd, hmiss]
      refine OutcomePlus.nonProc .dropSilent false hrep (Or.inl rfl) ?_
        (NonProcRow.owing env.cold env.challenge_le c.ack_owed c.owes id id)
        rfl (Or.inl rfl) (fun hh => by cases hh) (by simp)
      exact hunproc .dropSilent false false (by decide) (fun hh => by cases hh)
        (actionOk_missing rb key a p _ env.phase env.time_wait hv rfl)
    · have hm' : missingStamp c sg = false := Bool.eq_false_iff.mpr hm
      have hmiss : rxMissing c arv.segment = false := by rw [← missingStamp_eq c hseg hrs]; exact hm'
      obtain ⟨L, W, isAcc, ls, hL, hW, hacc, hls, hpaws_case, hout_case⟩ :=
        aogw_checks iR iM eR eM c sg bytes sack sack_len ce reply c' h hr' hunsent hm'
      obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
      rw [hW] at hW'; obtain rfl := ok_inj hW'
      have hacc_eq : isAcc = rxInWin c arv.segment :=
        acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc
      have hzw_iff := zeroWindowAllow_iff c hseg env.next_lo hB2 W ls hWv hls
      have hprej := pawsRejects_eq c hseg
      by_cases hp : pawsRejects c sg = true
      · obtain ⟨hrep, hcc⟩ := hpaws_case hp
        rw [hcc]
        have hrej : rxPawsRej c arv.segment = true := by rw [← hprej]; exact hp
        have hv : rxVerd c arv.segment = .rejectSendAck := by simp [rxVerd, hmiss, hrej]
        refine OutcomePlus.nonProc .replyAck false hrep (Or.inr rfl) ?_
          (NonProcRow.owing env.cold env.challenge_le true true (fun _ => rfl) (fun _ => rfl))
          rfl (Or.inl rfl) (fun _ => ⟨rfl, rfl⟩) (by simp)
        exact hunproc .replyAck false false (by decide) (fun hh => by cases hh)
          (actionOk_reject rb key a p _ env.phase env.time_wait hv rfl)
      · have hp' : pawsRejects c sg = false := Bool.eq_false_iff.mpr hp
        have hrej : rxPawsRej c arv.segment = false := by rw [← hprej]; exact hp'
        have hv1 : rxVerd c arv.segment ≠ .rejectSendAck := by
          unfold rxVerd; rw [hmiss, hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
        have hv2 : rxVerd c arv.segment ≠ .dropMissingTs := by
          unfold rxVerd; rw [hmiss, hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
        by_cases hgo : isAcc = true ∨ zeroWindowAllow c sg W ls = true
        · have hpass : ChecksPass iR iM eR eM c sg := by
            refine ⟨hp', fun L' W'' isAcc' ls' hL' hW'' hacc' hls' => ?_⟩
            rw [hL] at hL'; obtain rfl := ok_inj hL'
            rw [hW] at hW''; obtain rfl := ok_inj hW''
            rw [hacc] at hacc'; obtain rfl := ok_inj hacc'
            rw [hls] at hls'; obtain rfl := ok_inj hls'
            exact hgo
          have hpass_spec : arv.segment.header.flags.rst = true ∨ rxInWin c arv.segment = true ∨
              (rxRcvWnd c = 0 ∧ arv.segment.header.flags.syn = false ∧
                (arv.segment.header.seq = rxRcvNxt c ∨
                  (arv.segment.header.flags.ack = true ∧ arv.segment.header.seq = rxRcvNxt c + 1))) := by
            rcases hgo with hg | hg
            · exact Or.inr (Or.inl (by rw [← hacc_eq]; exact hg))
            · obtain ⟨hw0, hsy, hsq⟩ := hzw_iff.mp hg
              refine Or.inr (Or.inr ⟨hw0, hsy, ?_⟩)
              rcases hsq with ⟨h1, _⟩ | ⟨h1, h2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨h2, h1⟩
          by_cases hsyn : (Flags.ofNat sg.flags.val).syn = true
          · have hss : arv.segment.header.flags.syn = true := by rw [hfl]; exact hsyn
            obtain ⟨hrep, hsy1⟩ :=
              aogw_syn_handled iR iM eR eM c sg bytes sack sack_len ce reply c' h hr' hunsent hm' hpass hsyn
            obtain ⟨c2, hsy2, sent, ch, hc2, _, _, hle, hchallenge⟩ :=
              TcpLayerTopCloseArriveSyncSpec.arrive_open_syn_sync_spec iR iM eR eM c sg hns env.next_lim
            rw [hsy1] at hsy2; obtain rfl := ok_inj hsy2
            rw [hc2]
            obtain ⟨hrow, _, hreply⟩ := challenge_row env.cold env.challenge_le sent ch hle
            let challenge : conn.Conn B E :=
              { c with incarnation.ack_owed := if sent then true else c.ack_owed
                       incarnation.challenge := ch }
            let bit := challenge.incarnation.ack_owed
            let act := if bit then RxAction.replyAck else .dropSilent
            refine OutcomePlus.nonProc act (!bit) hrep (by dsimp [act]; split <;> simp)
              ?_ hrow (by split_ifs <;> rfl)
              (Or.inr ⟨challenge, hchallenge, by split_ifs <;> rfl, fun havail =>
                challenge_answered_of_available a p c challenge rs t bts arv env.phase hv1 hv2
                  (Or.inr ⟨hss, hrs⟩) hchallenge havail⟩)
              hreply ?_
            · refine hunproc act false (!bit) (ite_ne_process' _) (by simp) ?_
              refine actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec ?_
              exact synced_syn rb key a p _ _ env.phase hrs hss (challengeOk_of rb key bit)
            · intro held
              have noAck : challenge.incarnation.ack_owed = false := by simpa [bit] using held
              exact ⟨by simp [act, bit, noAck], challenge, hchallenge, noAck⟩
          · have hsyn' : (Flags.ofNat sg.flags.val).syn = false := Bool.eq_false_iff.mpr hsyn
            have hss : arv.segment.header.flags.syn = false := by rw [hfl]; exact hsyn'
            have hpost : PostSyn iR iM eR eM c sg c := ⟨hsyn', rfl⟩
            by_cases hack : (Flags.ofNat sg.flags.val).ack = true
            · exact classify_checked_ack_plus rb key net lwB lwE env t bts arv hseg ht hrecv hdisc
                h hr' hunsent hm' hpass hpost hack hrs hss hv1 hv2 hpass_spec
            · have hack' : (Flags.ofNat sg.flags.val).ack = false := Bool.eq_false_iff.mpr hack
              have has : arv.segment.header.flags.ack = false := by rw [hfl]; exact hack'
              obtain ⟨hrep, hcc⟩ :=
                aogw_no_ack iR iM eR eM c sg bytes sack sack_len ce reply c' c h hr' hunsent hm' hpass hpost hack'
              subst c'
              refine OutcomePlus.nonProc .dropSilent false hrep (Or.inl rfl) ?_
                (NonProcRow.owing env.cold env.challenge_le c.ack_owed c.owes id id)
                rfl (Or.inl rfl) (fun hh => by cases hh) (by simp)
              refine hunproc .dropSilent false false (by decide) (fun hh => by cases hh) ?_
              refine actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec ?_
              exact synced_no_ack rb key a p _ _ hrs hss has rfl
        · have hgo' : isAcc = false ∧ zeroWindowAllow c sg W ls = false := by
            constructor
            · cases hh : isAcc with | false => rfl | true => exact absurd (Or.inl hh) hgo
            · cases hh : zeroWindowAllow c sg W ls with | false => rfl | true => exact absurd (Or.inr hh) hgo
          obtain ⟨hrep, crossed, hcrossed, htwa⟩ := hout_case hp' hgo'.1 hgo'.2
          simp only [TcpLayerArrive.crossing_arrived_inactive iR iM eR eM
            { c with owes := true, incarnation.ack_owed := true } sg (Or.inl hns), ite_self] at hcrossed
          obtain rfl := (ok_inj hcrossed).symm
          obtain ⟨-, htw2⟩ := TcpLayerArrive.time_wait_again_eq iR iM eR eM
            { c with owes := true, incarnation.ack_owed := true } c' sg.flags sg.seq
            sg.text hB2 htwa
          have hcc : c' = { c with owes := true, incarnation.ack_owed := true } :=
            htw2 (fun hh => hntw hh.1)
          rw [hcc]
          have hinw : rxInWin c arv.segment = false := by rw [← hacc_eq]; exact hgo'.1
          have hv : rxVerd c arv.segment = .outsideWindow := by simp [rxVerd, hmiss, hrej, hinw]
          refine OutcomePlus.nonProc .replyAck false hrep (Or.inr rfl) ?_
            (NonProcRow.owing env.cold env.challenge_le true true (fun _ => rfl) (fun _ => rfl))
            rfl (Or.inl rfl) (fun _ => ⟨rfl, rfl⟩) (by simp)
          refine hunproc .replyAck false false (by decide) (fun hh => by cases hh) ?_
          refine actionOk_outside rb key a p _ env.phase env.time_wait
            (by show rxVerd c arv.segment ≠ _; rw [hv]; decide)
            (by show rxVerd c arv.segment ≠ _; rw [hv]; decide) hrs hinw ?_ rfl
          rintro ⟨hw0, hsy, hsq, hu⟩
          have : zeroWindowAllow c sg W ls = true := hzw_iff.mpr ⟨hw0, hsy, Or.inl ⟨hsq, Or.inr hu⟩⟩
          rw [hgo'.2] at this; cases this

end ClassifierPlus

/-! ## Axiom checks -/

#print axioms classify_general_plus
end TcpLayerTopRowsInvPlusArriveOpenData
