import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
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
import TcpLayer.Lemmas.Data.General.Predicted.Fall
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Action
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Data.General.Rx.PacedLog

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopCloseArriveAckSpec (AckRtoArmed)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralOpenBranch TcpLayerTopDataGeneralClassify

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralClassifyRun

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! # Classifying a run of `arrive_open_general_with` (`TcpLayerTopDataGeneralClassifyRun`)

`classify_general_with`: a run of `arrive_open_general_with` on an open row
(`OpenEnv`) answers no reply and ends in one of the `Outcome`s. The run is
read branch by branch through `TcpLayerTopDataGeneralOpenBranch`, the
callees through their own specs (`arrive_reset_eq`, `owe_challenge_ack_spec`,
`arrive_open_syn_sync_spec`, `refresh_cold_mask_spec`, `time_wait_again_eq`,
`arrive_ack_with_sync_total_retransmit_spec`), and each branch's decision against
`rfc/tcp` through `TcpLayerTopDataGeneralRxAction` and
`TcpLayerTopDataGeneralRxBridge`.
-/

theorem ok_pair_inj {α β : Type} {a a' : α} {b b' : β}
    (h : (ok (a, b) : Result (α × β)) = ok (a', b')) : a = a' ∧ b = b' :=
  Prod.mk.inj (TcpLayerArrive.ok_inj h)

private theorem ite_ne_process (b : Bool) :
    (if b = true then RxAction.replyAck else RxAction.dropSilent) ≠ .process := by
  cases b <;> decide

/-- The checked non-SYN ACK branch uses the decoded window and the
retransmission outcome of the actual ACK call. -/
private theorem classify_checked_ack (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    {sg : arrive.Seg} {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {reply : arrive.Reply}
    (t : Nat) (bts : Bytes) (arv : Arrival) (hseg : SegRel sg arv.segment) (ht : t = c.now.val)
    (hrecv : Received net bts (.accept arv.segment))
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr' : (Flags.ofNat sg.flags.val).rst = false)
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false)
    (hpass : ChecksPass iR iM eR eM c sg) (hpost : PostSyn iR iM eR eM c sg c)
    (hack : (Flags.ofNat sg.flags.val).ack = true)
    (hrs : arv.segment.header.flags.rst = false) (hss : arv.segment.header.flags.syn = false)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck) (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hpass_spec : arv.segment.header.flags.rst = true ∨ rxInWin c arv.segment = true ∨
      (rxRcvWnd c = 0 ∧ arv.segment.header.flags.syn = false ∧
        (arv.segment.header.seq = rxRcvNxt c ∨
          (arv.segment.header.flags.ack = true ∧ arv.segment.header.seq = rxRcvNxt c + 1))))
    (hnow : c.now.val < seq.FAR.val) :
    Outcome deviceMtu iR iM eR eM rb key net c c' a p rs t bts arv sg sack sack_len reply := by
  have hfl := hseg.flags
  have has : arv.segment.header.flags.ack = true := by rw [hfl]; exact hack
  obtain ⟨step, c2, hstep, hng, hg⟩ :=
    aogw_ack iR iM eR eM c sg bytes sack sack_len ce reply c' c h hr' hunsent hpass hpost hack
  have hcycle : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hU : 4294967296 ≤ c.send.una.val := by
    rw [← hcycle]
    exact Nat.le_trans env.iss_lo env.iss_le_una
  have hUnaLim := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hU2 : c.send.una.val < 2 ^ 62 := by
    rw [seq.LIMIT_val] at hUnaLim
    exact hUnaLim
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;>
      exact Nat.lt_of_le_of_lt env.flight_le (by decide)
  have hspan : c.send.max.val ≤ c.send.una.val + 1073741826 := calc
    _ = c.send.max.val - c.send.una.val + c.send.una.val :=
      (Nat.sub_add_cancel env.una_le_max).symm
    _ ≤ 1073741826 + c.send.una.val := Nat.add_le_add_right env.flight_le _
    _ = _ := Nat.add_comm _ _
  obtain ⟨ack, step', c2', hstep', hack_l, hout, _, harm, _, _⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_retransmit_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (Nat.lt_of_le_of_lt env.iss_le_una hUnaLim)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      hUnaLim env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hstep] at hstep'
  obtain ⟨rfl, rfl⟩ := ok_pair_inj hstep'
  obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
  rw [hack_l] at hack''
  obtain rfl := TcpLayerArrive.ok_inj hack''
  have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have haa : ackAction true false (sndState a p).una (sndState a p).nxt
      (ackReach (tcpLocalConfigOf rb deviceMtu key) a p) arv.segment.header.ack =
      (if TcpEffect.ackLow c ≤ ack.val ∧ ack.val ≤ c.send.max.val
       then .process else .replyAck) := by
    rw [env.ackReach_eq rb key, env.snd_una, env.snd_nxt, hseg.ack, hackv]
    exact ackAction_open_low _ _ _ _ hU env.una_le_max hspan (TcpEffect.ackLow_le_una c)
      (by
        have h1 := TcpEffect.window_low_le_ackLow c
        have h2 : c.incarnation.send.max_window.val ≤ 1073725440 := env.max_window_le
        have h3 : c.send.una.val = c.incarnation.send.una.val := rfl
        omega) hw
  by_cases hrange : TcpEffect.AckInside c ack
  · -- In range: the segment goes on to be processed.
    refine Outcome.ackStage ⟨hv1, hv2⟩ ⟨hrs, hss, has⟩ (fun ceHon q samp => ?_)
      ⟨ack, step, c2, hstep, hack_l, hrange.low, hrange.high, hng, fun hs => (hg hs).1⟩
      (by
        intro actualAck actualStep actual run lifted
        rw [hstep] at run
        obtain ⟨rfl, rfl⟩ := ok_pair_inj run
        rw [hack_l] at lifted
        obtain rfl := TcpLayerArrive.ok_inj lifted
        exact harm) hpass
    refine actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec
      (TcpLayerPacedLog.throttled_process env.invalid_ack_sync hnow ht rb key) ?_
    refine synced_ack rb key a p _ _ env.phase hrs hss has ?_ (by simp [openRx])
    show RxAction.process = ackAction true false (sndState a p).una (sndState a p).nxt
      (ackReach (tcpLocalConfigOf rb deviceMtu key) a p) arv.segment.header.ack
    rw [haa, ite_eq_left_of_eq_true _ _ (eq_true ⟨hrange.low, hrange.high⟩)]
  · -- RFC 5961 section 5.2: an ACK outside the window is answered with an ACK
    -- unless zero-length and paced.
    obtain ⟨hst_d, hc2⟩ := hout hrange
    subst hst_d hc2
    obtain ⟨hrep, hcc⟩ := hng (by intro hh; cases hh)
    have hpaced : ∀ (rb' : Usize) (k' : Std.Array U8 32#usize),
        TcpEffect.invalidAckWithinPace c = invalidAckPaced (tcpLocalConfigOf rb' deviceMtu k') a p t :=
      fun rb' k' => TcpLayerTopInv.invalidAckWithinPace_eq_paced_raw env.invalid_ack_sync hnow rb' k' ht
    have hhasLen : TcpEffect.segHasLen sg = !(arv.segment.data.isEmpty && !arv.segment.header.flags.fin) := by
      rw [segHasLen_eq hseg.flags hseg.text.symm, hss]; simp
    let paceable : Bool := arv.segment.data.isEmpty && !arv.segment.header.flags.fin
    let act : RxAction := if paceable && TcpEffect.invalidAckWithinPace c then .dropSilent else .replyAck
    have hact_or : act = .dropSilent ∨ act = .replyAck := by dsimp [act]; split <;> simp
    have hbad : ackAction true false (sndState a p).una (sndState a p).nxt
        (ackReach (tcpLocalConfigOf rb deviceMtu key) a p) arv.segment.header.ack = .replyAck := by
      rw [haa, ite_eq_right_of_eq_false _ _ (eq_false fun h => hrange ⟨h.1, h.2⟩)]
    have hcc' : c' = { TcpEffect.dropBadAckRow c sg with
        owes := (TcpEffect.dropBadAckRow c sg).ack_owed || c.owes } := by
      rw [hcc]
      congr 1; congr 1
      rw [TcpEffect.dropBadAckRow_frame c sg]
    obtain ⟨hnp, hece, hreply, hinv⟩ :=
      badAck_nonProc_row env.cold env.challenge_le sg paceable hhasLen
    have hpass_zw : (openRxWithThrottle c t bts arv act false rs.queued none false).d.inWindow = true ∨
        zeroWindowAllowed (openRxWithThrottle c t bts arv act false rs.queued none false) = true := by
      rcases hpass_spec with hr0 | hiw | ⟨hw0, hsy0, hsq0⟩
      · rw [hrs] at hr0; cases hr0
      · exact Or.inl hiw
      · right; unfold zeroWindowAllowed
        rcases hsq0 with h1 | ⟨_, h1⟩ <;> simp [openRxWithThrottle, openRx, Rx.seg, hw0, hsy0, h1, has]
    rw [hcc']
    refine Outcome.nonProc act false false hrep hact_or ?_ hnp hece hreply (by simp) ?_
    · refine recvOk_unprocessed rb key net env t bts arv hrecv ht hdisc
        act false false (by dsimp [act]; split <;> decide) (fun hh => by cases hh) ?_
      refine actionOk_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec (by dsimp [openRxWithThrottle, openRx, act]; split <;> decide) ?_
      refine synced_ack_bad rb key a p _ _ env.phase env.our_syns hrs hss has hbad ?_
      have hwp := hpaced rb key
      simp [act, paceable, openRxWithThrottle, openRx, hwp, Bool.and_assoc]
    · intro rb' k'
      have hel := invalidAckPaceEligible_bad_ack (deviceMtu := deviceMtu) rb' k' a p
        (openRxWithThrottle c t bts arv act false rs.queued none false)
        (Or.inl env.phase) env.time_wait hact_or hrs hv1 hv2 hpass_zw hss has env.our_syns
        (by rw [env.phase]; exact hbad)
      rw [hel]
      exact hinv

private theorem classify_checked (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    {sg : arrive.Seg} {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {reply : arrive.Reply}
    (t : Nat) (bts : Bytes) (arv : Arrival) (hseg : SegRel sg arv.segment) (ht : t = c.now.val)
    (hrecv : Received net bts (.accept arv.segment))
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (_hce : ce = true → arv.ce = true)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (notReset : (Flags.ofNat sg.flags.val).rst = false)
    (hnow : c.now.val < seq.FAR.val) :
    Outcome deviceMtu iR iM eR eM rb key net c c' a p rs t bts arv sg sack sack_len reply := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by have := env.next_lim; rw [seq.LIMIT_val] at this; exact this
  have hns : c.state ≠ .SynReceived := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro hh <;> cases hh
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl hns)
  have hntw : c.state ≠ .TimeWait := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro hh <;> cases hh
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  -- The decision's verdict and window fields.
  have hd_nxt : ∀ act ceHon q samp, (openRx c t bts arv act ceHon q samp).d.rcvNxt = rxRcvNxt c :=
    fun _ _ _ _ => rfl
  have hd_wnd : ∀ act ceHon q samp, (openRx c t bts arv act ceHon q samp).d.rcvWnd = rxRcvWnd c :=
    fun _ _ _ _ => rfl
  have heff : ∀ act ceHon q samp,
      effectiveRcvWnd a p (openRx c t bts arv act ceHon q samp) = rxRcvWnd c :=
    fun act ceHon q samp => env.eff_wnd _ (hd_nxt act ceHon q samp) (hd_wnd act ceHon q samp)
  have hunproc := fun act ceHon throttled (hne : act ≠ .process)
      (hce1 : ceHon = true → arv.ce = true ∧ arv.segment.header.flags.rst = false) hact =>
    recvOk_unprocessed rb key net env t bts arv hrecv ht hdisc act ceHon throttled hne hce1 hact
  have hr' := notReset
  have hrs : arv.segment.header.flags.rst = false := by rw [hfl]; exact hr'
  obtain ⟨L, W, isAcc, ls, hL, hW, hacc, hls, hpaws_case, hout_case⟩ :=
    aogw_checks iR iM eR eM c sg bytes sack sack_len ce reply c' h hr' hunsent (fun _ _ retry =>
      hns (TcpEffect.retry_passive_syn_guard iR iM eR eM retry).state)
  obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
  rw [hW] at hW'
  obtain rfl := TcpLayerArrive.ok_inj hW'
  have hacc_eq : isAcc = rxInWin c arv.segment :=
    acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc
  have hzw_iff := zeroWindowAllow_iff c hseg env.next_lo hB2 W ls hWv hls
  have hprej := pawsRejects_eq c hseg
  have hsyncNonTw : TcpEffect.isSyncedNonTw c.incarnation.state = true := by
    change TcpEffect.isSyncedNonTw c.state = true
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> rfl
  have hpaced : ∀ (rb' : Usize) (k' : Std.Array U8 32#usize),
      TcpEffect.invalidAckWithinPace c = invalidAckPaced (tcpLocalConfigOf rb' deviceMtu k') a p t :=
    fun rb' k' => TcpLayerTopInv.invalidAckWithinPace_eq_paced_raw env.invalid_ack_sync hnow rb' k' ht
  have hLs := (segLen_eq hseg L hL).1
  let pl : U64 := if (Flags.ofNat sg.flags.val).syn && TcpEffect.isSyncedNonTw c.incarnation.state
    then 0#u64 else L
  let oowPaceable : Bool :=
    arv.segment.header.flags.syn ||
      (arv.segment.data.isEmpty && !arv.segment.header.flags.syn && !arv.segment.header.flags.fin)
  have hpl_iff : (pl.val = 0) ↔ oowPaceable = true := by
    dsimp only [pl, oowPaceable]
    rw [hsyncNonTw, Bool.and_true, ← hfl]
    cases hs : arv.segment.header.flags.syn
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.not_false, Bool.true_and]
      rw [← hLs]; unfold Segment.segLen
      cases arv.segment.data <;> cases arv.segment.header.flags.fin <;> simp [hs]
    · simp
  by_cases hp : pawsRejects c sg = true
  · -- PAWS R1.
    obtain ⟨hrep, hcc⟩ := hpaws_case hp
    rw [hcc]
    have hrej : rxPawsRej c arv.segment = true := by rw [← hprej]; exact hp
    have hv : rxVerd c arv.segment = .rejectSendAck := by simp [rxVerd, hrej]
    let act : RxAction := if oowPaceable && TcpEffect.invalidAckWithinPace c then .dropSilent else .replyAck
    have hact_or : act = .dropSilent ∨ act = .replyAck := by dsimp [act]; split <;> simp
    obtain ⟨hnp, hece, hreply, hinv⟩ := oow_nonProc_row env.cold env.challenge_le pl oowPaceable hpl_iff
    refine Outcome.nonProc act false false hrep hact_or ?_ hnp hece hreply (by simp) ?_
    · refine hunproc act false false (by dsimp [act]; split <;> decide) (fun hh => by cases hh) ?_
      refine actionOk_reject rb key a p _ env.phase env.time_wait hv ?_
      have hwp := hpaced rb key
      simp [act, oowReplyActionOf, oowPaceableOf, oowPaceable, openRxWithThrottle, openRx,
        env.phase, env.time_wait, hwp,
          passiveSynRetry_of_synchronized a p _ env.phase]
    · intro rb' k'
      have hel := invalidAckPaceEligible_paws (deviceMtu := deviceMtu) rb' k' a p
        (openRxWithThrottle c t bts arv act false rs.queued none false)
        (Or.inl env.phase) env.time_wait hact_or hrs hv
      have hoow_eq : oowPaceableOf a p (openRxWithThrottle c t bts arv act false rs.queued none false) =
          oowPaceable := by
        dsimp only [oowPaceableOf, oowPaceable, openRxWithThrottle, openRx]
        rw [env.phase, env.time_wait]; simp
      rw [hel, hoow_eq]
      exact hinv
  · have hp' : pawsRejects c sg = false := Bool.eq_false_iff.mpr hp
    have hrej : rxPawsRej c arv.segment = false := by rw [← hprej]; exact hp'
    have hv1 : rxVerd c arv.segment ≠ .rejectSendAck := by
      unfold rxVerd; rw [hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
    have hv2 : rxVerd c arv.segment ≠ .dropMissingTs := rxVerd_ne_dropMissingTs c arv.segment
    by_cases hgo : isAcc = true ∨ zeroWindowAllow c sg W ls = true
    · have hpass : ChecksPass iR iM eR eM c sg := by
        refine ⟨hp', fun L' W'' isAcc' ls' hL' hW'' hacc' hls' => ?_⟩
        rw [hL] at hL'; obtain rfl := TcpLayerArrive.ok_inj hL'
        rw [hW] at hW''; obtain rfl := TcpLayerArrive.ok_inj hW''
        rw [hacc] at hacc'; obtain rfl := TcpLayerArrive.ok_inj hacc'
        rw [hls] at hls'; obtain rfl := TcpLayerArrive.ok_inj hls'
        exact hgo
      have hpass_spec : arv.segment.header.flags.rst = true ∨ rxInWin c arv.segment = true ∨
          (rxRcvWnd c = 0 ∧ arv.segment.header.flags.syn = false ∧
            (arv.segment.header.seq = rxRcvNxt c ∨
              (arv.segment.header.flags.ack = true ∧
                arv.segment.header.seq = rxRcvNxt c + 1))) := by
        rcases hgo with hg | hg
        · exact Or.inr (Or.inl (by rw [← hacc_eq]; exact hg))
        · obtain ⟨hw0, hsy, hsq⟩ := hzw_iff.mp hg
          refine Or.inr (Or.inr ⟨hw0, hsy, ?_⟩)
          rcases hsq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h2, h1⟩
      by_cases hsyn : (Flags.ofNat sg.flags.val).syn = true
      · -- A SYN in the window: RFC 5961 section 4.2's challenge ACK.
        have hss : arv.segment.header.flags.syn = true := by rw [hfl]; exact hsyn
        obtain ⟨hrep, hsy1⟩ :=
          aogw_syn_handled iR iM eR eM c sg bytes sack sack_len ce reply c' h hr' hpass
            (fun _ checks =>
              TcpEffect.OpenReads.synEnds_of_syn ((TcpLayerTopDataGeneralOpenBranch.checks_syn checks).trans hsyn) (Or.inl hns)) (fun _ _ retry =>
                hns (TcpEffect.retry_passive_syn_guard iR iM eR eM retry).state)
        obtain ⟨c2, hsy2, sent, ch, hc2, _, _, hle, hchallenge⟩ :=
          TcpLayerTopCloseArriveSyncSpec.arrive_open_syn_sync_spec iR iM eR eM c sg hns env.next_lim
        rw [hsy1] at hsy2
        obtain rfl := TcpLayerArrive.ok_inj hsy2
        rw [hc2]
        let invAt : U64 := if TcpEffect.invalidAckWithinPace c then c.incarnation.recv_cold.invalid_ack_at else c.now
        obtain ⟨hrow, hece, hreply⟩ := challenge_row env.cold env.challenge_le sent ch invAt hle
        let challenge : conn.Conn B E :=
          { c with incarnation := { c.incarnation with
            ack_owed := if sent then true else c.ack_owed,
            challenge := ch,
            recv_cold := { c.incarnation.recv_cold with invalid_ack_at := invAt } } }
        let bit := challenge.incarnation.ack_owed
        let act := if bit then RxAction.replyAck else .dropSilent
        have hact_or : act = .dropSilent ∨ act = .replyAck := by dsimp [act]; split <;> simp
        refine Outcome.nonProc act false (!bit) hrep hact_or
          ?_ hrow hece hreply ?_ ?_
        · refine hunproc act false (!bit) (ite_ne_process _) (by simp) ?_
          refine actionOk_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec (ite_ne_process _) ?_
          exact synced_syn rb key a p _ _ env.phase hrs hss (challengeOk_of rb key bit)
        · intro held
          have noAck : challenge.incarnation.ack_owed = false := by simpa [bit] using held
          exact ⟨by simp [act, bit, noAck], rfl, challenge, hchallenge, noAck⟩
        · intro rb' k'
          have hpass_zw : (openRxWithThrottle c t bts arv act false rs.queued none (!bit)).d.inWindow = true ∨
              zeroWindowAllowed (openRxWithThrottle c t bts arv act false rs.queued none (!bit)) = true := by
            rcases hpass_spec with hr0 | hiw | ⟨hw0, hsy0, _⟩
            · rw [hrs] at hr0; cases hr0
            · exact Or.inl hiw
            · rw [hss] at hsy0; cases hsy0
          have hel := invalidAckPaceEligible_syn_challenge (deviceMtu := deviceMtu) rb' k' a p
            (openRxWithThrottle c t bts arv act false rs.queued none (!bit))
            (Or.inl env.phase) env.time_wait hact_or hrs hv1 hv2 hpass_zw hss
            (by simp [relistens, env.phase])
          rw [hel, Bool.true_and]
          have hci : (if bit then { challenge with owes := true } else challenge).incarnation.recv_cold.invalid_ack_at =
              invAt := by cases bit <;> rfl
          rw [hci]
          dsimp only [invAt]
          cases TcpEffect.invalidAckWithinPace c <;> rfl
      · have hsyn' : (Flags.ofNat sg.flags.val).syn = false := Bool.eq_false_iff.mpr hsyn
        have hss : arv.segment.header.flags.syn = false := by rw [hfl]; exact hsyn'
        have hpost : PostSyn iR iM eR eM c sg c :=
              TcpLayerTopDataGeneralOpenBranch.post_syn_of_no_syn iR iM eR eM c sg hsyn'
        by_cases hack : (Flags.ofNat sg.flags.val).ack = true
        · exact classify_checked_ack rb key net lwB lwE env t bts arv hseg ht hrecv hdisc
            h hr' hunsent hpass hpost hack hrs hss hv1 hv2 hpass_spec hnow
        · -- No <ACK>: the native check returns before processing ECN.
          have hack' : (Flags.ofNat sg.flags.val).ack = false := Bool.eq_false_iff.mpr hack
          have has : arv.segment.header.flags.ack = false := by rw [hfl]; exact hack'
          obtain ⟨hrep, hcc⟩ :=
            aogw_no_ack iR iM eR eM c sg bytes sack sack_len ce reply c' c h hr' hpass hpost hack'
          subst c'
          refine Outcome.nonProc .dropSilent false false hrep (Or.inl rfl) ?_
            (NonProcRow.owing env.cold env.challenge_le c.ack_owed c.owes id id) (by simp)
            (fun hh => by cases hh) (by simp) ?_
          · refine hunproc .dropSilent false false (by decide) (fun hh => by cases hh) ?_
            refine actionOk_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec nofun ?_
            exact synced_no_ack rb key a p _ _ hrs hss has rfl
          · intro rb' k'
            have hpass_zw : (openRxWithThrottle c t bts arv .dropSilent false rs.queued none false).d.inWindow = true ∨
                zeroWindowAllowed (openRxWithThrottle c t bts arv .dropSilent false rs.queued none false) = true := by
              rcases hgo with hg | hg
              · exact Or.inl (by change rxInWin c arv.segment = true; rw [← hacc_eq]; exact hg)
              · right; unfold zeroWindowAllowed
                obtain ⟨hw0, hsy0, hsq0⟩ := hzw_iff.mp hg
                rcases hsq0 with ⟨h1, ha1 | hu1⟩ | ⟨h1, ha1⟩
                · rw [has] at ha1; cases ha1
                · simp [openRxWithThrottle, openRx, Rx.seg, hw0, hsy0, h1, hu1]
                · rw [has] at ha1; cases ha1
            have hel := invalidAckPaceEligible_no_ack (deviceMtu := deviceMtu) rb' k' a p
              (openRxWithThrottle c t bts arv .dropSilent false rs.queued none false) nofun
              env.time_wait hrs hv1 hv2 hpass_zw hss has
            rw [hel]; simp
    · -- Not acceptable, no zero-window allowance: an ACK is owed unless paced.
      have hgo' : isAcc = false ∧ zeroWindowAllow c sg W ls = false := by
        constructor
        · cases hh : isAcc
          · rfl
          · exact absurd (Or.inl hh) hgo
        · cases hh : zeroWindowAllow c sg W ls
          · rfl
          · exact absurd (Or.inr hh) hgo
      obtain ⟨hrep, crossed, hcrossed, htwa⟩ := hout_case hp' hgo'.1 hgo'.2
      have hchal_ns : (TcpEffect.oowAckRow c pl).state ≠ .SynReceived := by
        rw [TcpEffect.oowAckRow_frame]; exact hns
      have hchal_ntw : (TcpEffect.oowAckRow c pl).state ≠ .TimeWait := by
        rw [TcpEffect.oowAckRow_frame]; exact hntw
      have hchal_B2 : (TcpEffect.oowAckRow c pl).recv.next.val < 2 ^ 62 := by
        rw [TcpEffect.oowAckRow_frame]; exact hB2
      change (if sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) then
        arrive.Conn.crossing_syn_ack_arrived iR iM eR eM (TcpEffect.oowAckRow c pl) sg
        else ok (TcpEffect.oowAckRow c pl)) = ok crossed at hcrossed
      simp only [TcpLayerArrive.crossing_arrived_inactive iR iM eR eM
        (TcpEffect.oowAckRow c pl) sg (Or.inl hchal_ns), ite_self] at hcrossed
      obtain rfl := (TcpLayerArrive.ok_inj hcrossed).symm
      obtain ⟨-, htw2⟩ := TcpLayerArrive.time_wait_again_eq iR iM eR eM
        (TcpEffect.oowAckRow c pl) c' sg.flags sg.seq sg.text hchal_B2 htwa
      have hcc : c' = TcpEffect.oowAckRow c pl := htw2 (fun hh => hchal_ntw hh.1)
      rw [hcc]
      have hinw : rxInWin c arv.segment = false := by rw [← hacc_eq]; exact hgo'.1
      have hv : rxVerd c arv.segment = .outsideWindow := by
        simp [rxVerd, hrej, hinw]
      have hzw_f : ∀ act ceHon q samp throttled,
          zeroWindowAllowed (openRxWithThrottle c t bts arv act ceHon q samp throttled) = false := by
        intro act ceHon q samp throttled
        cases hzwB : zeroWindowAllowed (openRxWithThrottle c t bts arv act ceHon q samp throttled)
        · rfl
        · unfold zeroWindowAllowed at hzwB
          simp only [openRxWithThrottle, openRx, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
            Bool.or_eq_true] at hzwB
          obtain ⟨⟨hw0, hsy0⟩, hsq0⟩ := hzwB
          have h1 : zeroWindowAllow c sg W ls = true := by
            apply hzw_iff.mpr
            refine ⟨hw0, hsy0, ?_⟩
            rcases hsq0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩
          rw [hgo'.2] at h1; cases h1
      let act : RxAction := if oowPaceable && TcpEffect.invalidAckWithinPace c then .dropSilent else .replyAck
      have hact_or : act = .dropSilent ∨ act = .replyAck := by dsimp [act]; split <;> simp
      obtain ⟨hnp, hece, hreply, hinv⟩ := oow_nonProc_row env.cold env.challenge_le pl oowPaceable hpl_iff
      refine Outcome.nonProc act false false hrep hact_or ?_ hnp hece hreply (by simp) ?_
      · refine hunproc act false false (by dsimp [act]; split <;> decide) (fun hh => by cases hh) ?_
        refine actionOk_outside rb key a p _ env.phase env.time_wait (by show rxVerd c arv.segment ≠ _; rw [hv]; decide)
          (by show rxVerd c arv.segment ≠ _; rw [hv]; decide) hrs hinw ?_ ?_
        · rintro ⟨hw0, hsy, hsq, hu⟩
          have : zeroWindowAllow c sg W ls = true := hzw_iff.mpr ⟨hw0, hsy, Or.inl ⟨hsq, Or.inr hu⟩⟩
          rw [hgo'.2] at this; cases this
        · have hwp := hpaced rb key
          simp [act, oowReplyActionOf, oowPaceableOf, oowPaceable, openRxWithThrottle, openRx,
            env.phase, env.time_wait, hwp,
          passiveSynRetry_of_synchronized a p _ env.phase]
      · intro rb' k'
        have hel := invalidAckPaceEligible_oow (deviceMtu := deviceMtu) rb' k' a p
          (openRxWithThrottle c t bts arv act false rs.queued none false)
          (Or.inl env.phase) env.time_wait hact_or hrs hv2 hinw (hzw_f ..)
          (passiveSynRetry_of_synchronized a p _ env.phase)
        have hoow_eq : oowPaceableOf a p (openRxWithThrottle c t bts arv act false rs.queued none false) =
            oowPaceable := by
          dsimp only [oowPaceableOf, oowPaceable, openRxWithThrottle, openRx]
          rw [env.phase, env.time_wait]; simp
        rw [hel, hoow_eq]
        exact hinv

theorem classify_general_with (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    {sg : arrive.Seg} {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {reply : arrive.Reply}
    (t : Nat) (bts : Bytes) (arv : Arrival) (hseg : SegRel sg arv.segment) (ht : t = c.now.val)
    (hrecv : Received net bts (.accept arv.segment))
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hnow : c.now.val < seq.FAR.val) :
    Outcome deviceMtu iR iM eR eM rb key net c c' a p rs t bts arv sg sack sack_len reply := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by have := env.next_lim; rw [seq.LIMIT_val] at this; exact this
  have hns : c.state ≠ .SynReceived := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro hh <;> cases hh
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl hns)
  have hntw : c.state ≠ .TimeWait := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro hh <;> cases hh
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  -- The decision's verdict and window fields.
  have hd_nxt : ∀ act ceHon q samp, (openRx c t bts arv act ceHon q samp).d.rcvNxt = rxRcvNxt c :=
    fun _ _ _ _ => rfl
  have hd_wnd : ∀ act ceHon q samp, (openRx c t bts arv act ceHon q samp).d.rcvWnd = rxRcvWnd c :=
    fun _ _ _ _ => rfl
  have heff : ∀ act ceHon q samp,
      effectiveRcvWnd a p (openRx c t bts arv act ceHon q samp) = rxRcvWnd c :=
    fun act ceHon q samp => env.eff_wnd _ (hd_nxt act ceHon q samp) (hd_wnd act ceHon q samp)
  have hunproc := fun act ceHon throttled (hne : act ≠ .process)
      (hce1 : ceHon = true → arv.ce = true ∧ arv.segment.header.flags.rst = false) hact =>
    recvOk_unprocessed rb key net env t bts arv hrecv ht hdisc act ceHon throttled hne hce1 hact
  by_cases hr : (Flags.ofNat sg.flags.val).rst = true
  · -- An <RST>.
    have hrs : arv.segment.header.flags.rst = true := by rw [hfl]; exact hr
    obtain ⟨hrep, hreset⟩ := aogw_rst iR iM eR eM c sg bytes sack sack_len ce reply c' h hr
    have hrej : rxPawsRej c arv.segment = false := by simp [rxPawsRej, hrs]
    have hv1 : rxVerd c arv.segment ≠ .rejectSendAck := by
      unfold rxVerd; rw [hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
    have hv2 : rxVerd c arv.segment ≠ .dropMissingTs := rxVerd_ne_dropMissingTs c arv.segment
    obtain ⟨a1, a2, a3⟩ := TcpLayerArrive.arrive_reset_eq iR iM eR eM c c' sg.seq env.next_lo hB2
      env.wnd_le hreset
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseqeq : arv.segment.header.seq = rxRcvNxt c ↔ sg.seq.val = c.recv.next.val % 4294967296 := by
      rw [hseg.seq, rxRcvNxt, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hsq]
    have hsub : (UInt32.ofNat sg.seq.val - UInt32.ofNat c.recv.next.val) =
        arv.segment.header.seq - rxRcvNxt c := by rw [hseg.seq]; rfl
    by_cases hq : arv.segment.header.seq = rxRcvNxt c
    · refine Outcome.reset hrep ?_ hq hrs
      refine hunproc .reset false false (by decide) (fun hh => by cases hh) ?_
      exact actionOk_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs) nofun
        (synced_rst_at rb key a p _ _ env.phase hrs hq rfl)
    · have hq' : sg.seq.val ≠ c.recv.next.val % 4294967296 := fun e => hq (hseqeq.mpr e)
      by_cases hw : rstInCurrentWindow 0 (rxRcvWnd c)
          ((arv.segment.header.seq - rxRcvNxt c).toNat : Int)
      · obtain ⟨c1, howe, hc'⟩ := a2 hq' (by rw [hsub]; exact hw)
        obtain ⟨c1', howe', sent, ch, hc1, _, _, hle⟩ :=
          TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec iR iM eR eM c
        rw [howe] at howe'
        obtain rfl := TcpLayerArrive.ok_inj howe'
        subst hc1
        let invAt : U64 := if TcpEffect.invalidAckWithinPace c then c.incarnation.recv_cold.invalid_ack_at else c.now
        obtain ⟨hrow, hece, hreply⟩ := challenge_row env.cold env.challenge_le sent ch invAt hle
        rw [← hc'] at hrow hece hreply
        let challenge : conn.Conn B E :=
          { c with incarnation := { c.incarnation with
            ack_owed := if sent then true else c.ack_owed,
            challenge := ch,
            recv_cold := { c.incarnation.recv_cold with invalid_ack_at := invAt } } }
        let bit := challenge.incarnation.ack_owed
        let act := if bit then RxAction.replyAck else .dropSilent
        have hact_or : act = .dropSilent ∨ act = .replyAck := by dsimp [act]; split <;> simp
        refine Outcome.nonProc act false (!bit) hrep hact_or
          ?_ hrow hece hreply ?_ ?_
        · refine hunproc act false (!bit) (ite_ne_process _) (by simp) ?_
          refine actionOk_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs) (ite_ne_process _) ?_
          refine synced_rst_challenge rb key a p _ _ hrs hq ?_ (challengeOk_of rb key bit)
          change rstInCurrentWindow 0 (effectiveRcvWnd a p (openRx c t bts arv act false rs.queued none))
            ((arv.segment.header.seq - rxRcvNxt c).toNat : Int)
          rw [heff]
          exact hw
        · intro held
          have noAck : challenge.incarnation.ack_owed = false := by simpa [bit] using held
          exact ⟨by simp [act, bit, noAck], rfl, challenge, howe, noAck⟩
        · intro rb' k'
          have hel := invalidAckPaceEligible_rst_challenge (deviceMtu := deviceMtu) rb' k' a p
            (openRxWithThrottle c t bts arv act false rs.queued none (!bit))
            (Or.inl env.phase) hact_or hrs hq (by
              change rstInCurrentWindow 0 (effectiveRcvWnd a p (openRx c t bts arv act false rs.queued none))
                ((arv.segment.header.seq - rxRcvNxt c).toNat : Int)
              rw [heff]; exact hw)
          rw [hel, Bool.true_and, hc']
          have hci : (if bit then { challenge with owes := true } else challenge).incarnation.recv_cold.invalid_ack_at =
              invAt := by cases bit <;> rfl
          rw [hci]
          dsimp only [invAt]
          cases TcpEffect.invalidAckWithinPace c <;> rfl
      · have hcc : c' = c := a3 hq' (by rw [hsub]; exact hw)
        rw [hcc]
        refine Outcome.nonProc .dropSilent false false hrep (Or.inl rfl) ?_
          (NonProcRow.owing env.cold env.challenge_le c.ack_owed c.owes id id) (by simp)
          (fun hh => by cases hh) (by simp) ?_
        · refine hunproc .dropSilent false false (by decide) (fun hh => by cases hh) ?_
          refine actionOk_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs) nofun ?_
          refine synced_rst_drop rb key a p _ _ hrs hq ?_ rfl
          rw [openRxWithThrottle_false _ _ _ _ _ _ _ _ (by decide), heff]; exact hw
        · intro rb' k'
          have hel := invalidAckPaceEligible_rst_drop (deviceMtu := deviceMtu) rb' k' a p
            (openRxWithThrottle c t bts arv .dropSilent false rs.queued none false) nofun hrs
            (by rw [openRxWithThrottle_false _ _ _ _ _ _ _ _ (by decide), heff]; exact hw)
          rw [hel]; simp
  · -- Not an <RST>.
    have hr' : (Flags.ofNat sg.flags.val).rst = false := Bool.eq_false_iff.mpr hr
    exact classify_checked rb key net lwB lwE env t bts arv hseg ht hrecv hdisc hce h hr' hnow

/-- The ACK check on an established row proceeds to receive processing
when the selected ACK advances within the sent sequence range. -/
theorem established_advancing_ack_go
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64}
    (env : OpenEnv deviceMtu lwB lwE c a p rs) (established : c.state = .Established)
    (lift : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val) :
    ∃ afterAck, arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sackLen = ok (.Go, afterAck) ∧
      afterAck.state = .Established ∧ afterAck.send.una = ack ∧ afterAck.recv = c.recv := by
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega
  obtain ⟨selected, step, afterAck, run, read, _, inside⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (env.iss_le_una.trans_lt (env.una_le_max.trans_lt env.max_lim))
      env.iss_le_una env.una_le_max env.max_lim.le (env.una_le_max.trans_lt env.max_lim)
      env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded flight
  rw [lift] at read
  obtain rfl := TcpLayerArrive.ok_inj read
  have inRangeFacts := inside (TcpEffect.AckInside.of_una_le advancing.le sent)
  have una := inRangeFacts.una_after
  have recv := inRangeFacts.recv_kept
  have after := inRangeFacts.fin_transition
  have goAndState : step = .Go ∧ afterAck.state = c.state := by
    by_cases finished : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) = true
    · have other := (after.2 finished).2.2.2
      obtain ⟨go, state, _⟩ := other (by rw [established]; intro h; cases h)
        (by rw [established]; intro h; cases h) (by rw [established]; intro h; cases h)
      exact ⟨go, state⟩
    · obtain ⟨go, state, _⟩ := after.1 (Bool.eq_false_iff.mpr finished)
      exact ⟨go, state⟩
  exact ⟨afterAck, goAndState.1 ▸ run, goAndState.2.trans established,
    una.trans (ite_eq_left advancing), recv⟩

#print axioms established_advancing_ack_go

/-- The option-aware receive on an established row with a backed FIN
reaches general receive and selects an advancing ACK continuation. The
selected CE value agrees with the arrival whenever ECN is active. -/
theorem arrive_open_options_advancing_ack_with_backed_fin
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c final : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {bytes : Slice U8}
    {ce twOffers : Bool} {reply : arrive.Reply} {ack : U64}
    (env : OpenEnv deviceMtu lwB lwE c a p rs) (established : c.state = .Established)
    (backed : ∃ held ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val)
    (lift : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (run : arrive.Conn.arrive_open_with iR iM eR eM c decoded sg bytes ce twOffers =
      ok (reply, final)) :
    ∃ sacks sackLen marked afterAck,
      arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sacks sackLen marked = ok (reply, final) ∧
      arrive.Conn.arrive_ack_with iR iM eR eM c sg sacks sackLen = ok (.Go, afterAck) ∧
      afterAck.state = .Established ∧ afterAck.send.una = ack ∧ afterAck.recv = c.recv ∧
      (marked = true → ce = true) ∧ (ce = true → c.agreed.ecn = .On → marked = true) := by
  have notWaiting : c.state ≠ .TimeWait := by rw [established]; intro h; cases h
  have notSynReceived : c.state ≠ .SynReceived := by
    rw [established]
    exact conn.State.noConfusion
  rw [TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec _ _ _ _ c decoded sg bytes ce twOffers
    notWaiting (.inl notSynReceived)] at run
  have selected : ∃ sacks sackLen marked,
      arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sacks sackLen marked = ok (reply, final) ∧
      (marked = true → ce = true) ∧ (ce = true → c.agreed.ecn = .On → marked = true) := by
    split_ifs at run with selected
    · exact ⟨decoded.options.sack, decoded.options.sack_len, ce, run, id, fun marked _ => marked⟩
    · have general := TcpLayerTopDataGeneralPredictedFall.arrive_open_with_backed_fin
        iR iM eR eM c final reply sg bytes lwE backed run
      refine ⟨Array.repeat 4#usize { left := 0#u32, right := 0#u32 }, 0#u8, false, general, ?_, ?_⟩
      · intro impossible
        cases impossible
      · intro marked enabled
        change c.incarnation.agreed.ecn = .On at enabled
        simp [marked, enabled] at selected
  obtain ⟨sacks, sackLen, marked, general, ceForward, ceBack⟩ := selected
  obtain ⟨afterAck, ackRun, state, una, recv⟩ :=
    established_advancing_ack_go lwB lwE (sack := sacks) (sackLen := sackLen)
      env established lift advancing sent
  exact ⟨sacks, sackLen, marked, afterAck, general, ackRun, state, una, recv, ceForward, ceBack⟩

#print axioms arrive_open_options_advancing_ack_with_backed_fin

#print axioms classify_general_with

end TcpLayerTopDataGeneralClassifyRun
