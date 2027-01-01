import TcpLayer.Lemmas.Data.General.Rx.PacedLog
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Action
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Ack
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.SendBounds
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.ArriveReset
import TcpLayer.Effect.Arrive.ReturnsToListen

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralClassify (NonProcRow NonProcRow.owing challenge_row challenge_silent_ack challengeOk_of
  segHasLen_eq oow_nonProc_row badAck_nonProc_row paced_length_zero_iff)
open TcpLayerTopHandshakeSynRecvClassifyAck TcpLayerTopHandshakeSynRecvClassifyRfc
open TcpLayerTopHandshakeSynRecvClassifyEnv TcpLayerTopHandshakeSynRecvHeard
open TcpLayerEcnRefused (refusesEcn refusesEcn_of_no_retry refusesEcn_of_rst refusesEcn_of_ack refusesEcn_of_no_syn)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvClassify

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The receive-side bounds of a SYN-RECEIVED row (`OpenRowWf`). -/
private theorem recv_bounds {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : SynRecvEnv deviceMtu lwB lwE c a p rs) :
    4294967296 ≤ c.recv.next.val ∧ c.recv.next.val < 2 ^ 62 ∧
      c.recv.edge.val - c.recv.next.val ≤ 1073741824 := by
  have h1 : seq.CYCLE.val ≤ c.recv.irs.val := env.recv_cycle
  have h2 : c.recv.irs.val ≤ c.recv.next.val := env.recv_irs_nxt
  have h3 : c.recv.next.val < seq.LIMIT.val := env.recv_nxt_lim
  have h4 : c.recv.edge.val - c.recv.next.val ≤ 1073741824 := env.recv_win
  rw [seq.CYCLE_val] at h1
  rw [seq.LIMIT_val] at h3
  exact ⟨by omega, h3, h4⟩

/-! ## The ACK stage -/

/-- Past the first checks and the SYN check (`PostSyn` with the row itself):
the segment has no SYN, or a SYN before the window on a passively opened row.
The ACK check (RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE;
RFC 5961 section 5.2) decides. -/
theorem classify_ack_stage (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : SynRecvEnv deviceMtu lwB lwE c a p rs)
    {sg : arrive.Seg} {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {reply : arrive.Reply}
    (t : Nat) (bts : Bytes) (arv : Arrival) (hseg : SegRel sg arv.segment) (ht : t = c.now.val)
    (hrecv : Received net bts (.accept arv.segment))
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr' : (Flags.ofNat sg.flags.val).rst = false)
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck) (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hpass_spec : arv.segment.header.flags.rst = true ∨ rxInWin c arv.segment = true ∨
      (rxRcvWnd c = 0 ∧ arv.segment.header.flags.syn = false ∧
        (arv.segment.header.seq = rxRcvNxt c ∨
          (arv.segment.header.flags.ack = true ∧ arv.segment.header.seq = rxRcvNxt c + 1))))
    (hpost : PostSyn iR iM eR eM c sg c)
    (past : PastSynCheck a p (openRx c t bts arv .process false rs.queued none))
    (length : arv.segment.header.flags.syn = true →
      (arv.segment.data.isEmpty && !arv.segment.header.flags.fin) = false)
    (hnow : c.now.val < seq.FAR.val) :
    Outcome deviceMtu iR iM eR eM rb key net c c' a p rs t bts arv sg sack sack_len reply := by
  have hrs : arv.segment.header.flags.rst = false := by rw [hseg.flags]; exact hr'
  obtain ⟨_, hB2, _⟩ := recv_bounds env
  have pastX : ∀ act ceHon q samp thr,
      PastSynCheck a p (openRxWithThrottle c t bts arv act ceHon q samp thr) :=
    fun _ _ _ _ _ => past
  -- No decision on this arrival is a crossing SYN,ACK: it has no SYN, or the connection is
  -- from a passive OPEN, which has sent no initial SYN.
  have crossNo : ∀ x : Rx, x.arrival = arv → crossingSynAck p x = false :=
    past.elim (fun noSyn => cross_of_seg p arv (Or.inl noSyn)) fun old x _ =>
      TcpLayerTopRowReads.crossingSynAck_false_of_no_initialSyn x
        (env.listener_initial (env.relistens_row.symm.trans old.1))
  have hunproc := fun act ceHon (hne : act ≠ .process)
      (hce1 : ceHon = true → arv.ce = true ∧ arv.segment.header.flags.rst = false) hact =>
    recvOk_unprocessed_sr rb key net env t bts arv hrecv ht hdisc act ceHon false hne hce1
      (crossNo _ rfl) hact
  by_cases hack : (Flags.ofNat sg.flags.val).ack = true
  · -- The ACK check.
    have has : arv.segment.header.flags.ack = true := by rw [hseg.flags]; exact hack
    obtain ⟨step, c2, hstep, hng, hg⟩ :=
      aogw_ack iR iM eR eM c sg bytes sack sack_len ce reply c' c h hr' hunsent hpass hpost hack
    obtain ⟨hU, hun, hspan, hU2, hmw, hsh⟩ := send_bounds env
    obtain ⟨ack, hack_l, hout, hrst, hproc⟩ :=
      arrive_ack_with_syn_recv_spec iR iM eR eM c sg sack sack_len env.state hU2 hB2 hsh
    obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
    rw [hack_l] at hack''
    have hacke : ack = ack' := TcpLayerArrive.ok_inj hack''
    rw [← hacke] at hackv
    have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
    have haa : ackAction true true (sndState a p).una (sndState a p).nxt
        (ackReach (tcpLocalConfigOf rb deviceMtu key) a p) arv.segment.header.ack =
        (if c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val then
          (if c.send.una.val < ack.val then .process else .replyRst)
         else .replyAck) := by
      rw [TcpLayerTopDataGeneralClassify.ackReach_of_synReceived rb key a p env.phase env.syn_unacked, env.snd_una,
        env.snd_nxt, env.snd_max_wnd, hseg.ack, hackv]
      exact ackAction_sr _ _ _ _ hU hun hspan hmw hw
    by_cases hrange : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack.val ∧
        ack.val ≤ c.incarnation.send.max.val
    · by_cases hpast : c.incarnation.send.una.val < ack.val
      · -- Past SND.UNA: ESTABLISHED (or FIN-WAIT-1), the segment goes on.
        obtain ⟨w, mw, wl1, cm, hwv, hmwv, hwl1, hdef, hcms, heq⟩ := hproc hrange.1 hrange.2 hpast
        refine Outcome.process ⟨hv1, hv2⟩ ⟨hrs, has⟩ (fun ceHon q samp => ?_)
          ⟨ack, w, mw, wl1, cm, step, c2, hack_l, hpast, hrange.2, hrange.1, hwv, hmwv, hwl1, hdef, hcms,
            by rw [← heq]; exact hstep, hng, fun hs => (hg hs).1⟩
          (fun r checks => ⟨checks_accepted checks hpass, (hpost.1 r checks).1⟩) crossNo
        refine actionOk_sr_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec
          (TcpLayerPacedLog.throttled_process env.invalid_ack_sync hnow ht rb key) ?_
        refine sr_ack rb key a p _ _ env.phase hrs (pastX _ _ _ _ _) has ?_ (by simp [openRx])
        show RxAction.process = ackAction true true (sndState a p).una (sndState a p).nxt
          (ackReach (tcpLocalConfigOf rb deviceMtu key) a p) arv.segment.header.ack
        rw [haa, ite_eq_left_of_eq_true _ _ (eq_true hrange),
          ite_eq_left_of_eq_true _ _ (eq_true hpast)]
      · -- At or below SND.UNA: the reset <SEQ=SEG.ACK><CTL=RST>.
        have hrst_eq := hrst (TcpEffect.AckInside.of_synReceived env.state hrange.1 hrange.2)
          (Nat.le_of_not_gt hpast)
        rw [hrst_eq] at hstep
        obtain ⟨e1, e2⟩ := ok_pair_inj hstep
        obtain ⟨hrep, hcc⟩ := hng (by rw [← e1]; intro hh; cases hh)
        refine Outcome.replyRst (by rw [hrep, ← e1]; rfl) ?_ hrst_eq (by rw [hcc, ← e2]) has hrs
          ⟨ack, hack_l, hrange.1, Nat.le_of_not_gt hpast⟩ (crossNo _ rfl)
        refine hunproc .replyRst false (by decide) (fun hh => by cases hh) ?_
        refine actionOk_sr_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec (by simp [openRxWithThrottle, openRx]) ?_
        refine sr_ack rb key a p _ _ env.phase hrs (pastX _ _ _ _ _) has ?_ (by simp [openRxWithThrottle, openRx])
        show RxAction.replyRst = ackAction true true (sndState a p).una (sndState a p).nxt
          (ackReach (tcpLocalConfigOf rb deviceMtu key) a p) arv.segment.header.ack
        rw [haa, ite_eq_left_of_eq_true _ _ (eq_true hrange),
          ite_eq_right_of_eq_false _ _ (eq_false hpast)]
    · -- RFC 5961 section 5.2: an ACK outside the window is answered with an ACK
      -- unless zero-length and paced.
      have hout_eq := hout (TcpEffect.not_inside_of_window_out (by omega))
      rw [hout_eq] at hstep
      obtain ⟨e1, e2⟩ := ok_pair_inj hstep
      obtain ⟨hrep, hcc⟩ := hng (by rw [← e1]; intro hh; cases hh)
      have hpaced : ∀ (rb' : Usize) (k' : Std.Array U8 32#usize),
          TcpEffect.invalidAckWithinPace c = invalidAckPaced (tcpLocalConfigOf rb' deviceMtu k') a p t :=
        fun rb' k' => TcpLayerTopInv.invalidAckWithinPace_eq_paced_raw env.invalid_ack_sync hnow rb' k' ht
      have hhasLen : TcpEffect.segHasLen sg = !(arv.segment.data.isEmpty && !arv.segment.header.flags.fin) := by
        rw [segHasLen_eq hseg.flags hseg.text.symm]
        cases syn : arv.segment.header.flags.syn with
        | false => simp
        | true => rw [length syn]; simp
      let paceable : Bool := arv.segment.data.isEmpty && !arv.segment.header.flags.fin
      let act : RxAction := if paceable && TcpEffect.invalidAckWithinPace c then .dropSilent else .replyAck
      have hact_or : act = .dropSilent ∨ act = .replyAck := by dsimp [act]; split <;> simp
      have hbad : ackAction true true (sndState a p).una (sndState a p).nxt
          (ackReach (tcpLocalConfigOf rb deviceMtu key) a p) arv.segment.header.ack = .replyAck := by
        rw [haa, ite_eq_right_of_eq_false _ _ (eq_false hrange)]
      have hcc' : c' = { TcpEffect.dropBadAckRow c sg with
          owes := (TcpEffect.dropBadAckRow c sg).ack_owed || c.owes } := by
        rw [hcc, ← e2]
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
      refine Outcome.nonProc act false false (by rw [hrep, ← e1]; rfl) hact_or
        (fun _ => (pastX _ _ _ _ _).no_retry) (refusesEcn_of_no_retry (pastX _ _ _ _ _).no_retry).symm ?_
        hnp (hece.trans (Bool.or_false _)) hreply (by
          intro silent flag
          by_cases paced : paceable && TcpEffect.invalidAckWithinPace c
          · obtain ⟨short, interval⟩ := Bool.and_eq_true _ _ |>.mp paced
            have zero : TcpEffect.segHasLen sg = false := hhasLen.trans (show (!paceable) = false by simp [short])
            simpa [TcpEffect.dropBadAckRow, zero, interval] using flag
          · simp [act, paced] at silent) (by simp) (crossNo _ rfl) ?_
      · refine hunproc act false (by dsimp [act]; split <;> decide) (fun hh => by cases hh) ?_
        refine actionOk_sr_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec
          (by dsimp only [openRxWithThrottle, openRx, act]; split <;> decide) ?_
        refine sr_ack_bad rb key a p _ _ env.phase env.our_syns hrs (pastX _ _ _ _ _) has hbad ?_
        have hwp := hpaced rb key
        simp [act, paceable, openRxWithThrottle, openRx, hwp, Bool.and_assoc]
      · intro rb' k'
        have hel : invalidAckPaceEligible (tcpLocalConfigOf rb' deviceMtu k') a p
            (openRxWithThrottle c t bts arv act false rs.queued none false) = paceable := by
          rcases past with noSyn | old
          · exact invalidAckPaceEligible_bad_ack (deviceMtu := deviceMtu) rb' k' a p _
              (Or.inr env.phase) env.time_wait hact_or hrs hv1 hv2 hpass_zw noSyn has env.our_syns
              (by rw [ackCheckUna_of_synReceived _ a p env.phase, env.phase]; exact hbad)
          · cases syn : arv.segment.header.flags.syn with
            | false =>
              exact invalidAckPaceEligible_bad_ack (deviceMtu := deviceMtu) rb' k' a p _
                (Or.inr env.phase) env.time_wait hact_or hrs hv1 hv2 hpass_zw syn has env.our_syns
                (by rw [ackCheckUna_of_synReceived _ a p env.phase, env.phase]; exact hbad)
            | true =>
              exact (invalidAckPaceEligible_old_syn (deviceMtu := deviceMtu) rb' k' a p _
                (by rcases hact_or with e | e <;> simp [openRxWithThrottle, openRx, e])
                env.time_wait hrs hv1 hv2 hpass_zw syn old.1
                (pastX act false rs.queued none false).no_retry).trans (length syn).symm
        rw [hel]
        exact hinv
  · have hack' : (Flags.ofNat sg.flags.val).ack = false := Bool.eq_false_iff.mpr hack
    have has : arv.segment.header.flags.ack = false := by rw [hseg.flags]; exact hack'
    obtain ⟨hrep, hrow⟩ :=
      aogw_no_ack iR iM eR eM c sg bytes sack sack_len ce reply c' c h hr' hpass hpost hack'
    rw [hrow]
    refine Outcome.nonProc .dropSilent false false hrep (Or.inl rfl) (fun wrong => nomatch wrong)
      (refusesEcn_of_no_retry (pastX _ _ _ _ _).no_retry).symm ?_
      (NonProcRow.owing env.cold env.challenge_le c.ack_owed c.owes id id) rfl
      (fun h => by cases h) (fun _ => id) (by simp) (crossNo _ rfl) ?_
    · refine hunproc .dropSilent false (by decide) (fun h => by cases h) ?_
      exact actionOk_sr_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec (by simp [openRxWithThrottle, openRx])
        (sr_no_ack rb key a p _ _ hrs (pastX _ _ _ _ _) has rfl)
    · intro rb' k'
      have hpass_zw : (openRxWithThrottle c t bts arv .dropSilent false rs.queued none false).d.inWindow = true ∨
          zeroWindowAllowed (openRxWithThrottle c t bts arv .dropSilent false rs.queued none false) = true := by
        obtain ⟨hB, hB2', hW'⟩ := recv_bounds env
        obtain ⟨L, hL, hLv⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerArrive.segment_length_spec sg
          (by have := hseg.text_le; omega))
        obtain ⟨W, hW, hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
        obtain ⟨isAcc, hacc, _⟩ := TcpLayerAcceptable.ok_of_spec
          (TcpLayerAcceptable.acceptable_spec c.recv.next W sg.seq L hB hB2' (by rw [hWv]; exact hW')
            (by have := hseg.text_le; rw [hLv]; split <;> split <;> omega))
        obtain ⟨ls, hls, _⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hB2')
        rcases hpass.2 L W isAcc ls hL hW hacc hls with ha0 | hzw0
        · left; show rxInWin c arv.segment = true
          rw [← acceptable_eq c hseg hB hB2' hW' L W isAcc hL hWv hacc]; exact ha0
        · right
          obtain ⟨hw0, hsy0, hsq0⟩ := (zeroWindowAllow_iff c hseg hB hB2' W ls hWv hls).mp hzw0
          unfold zeroWindowAllowed
          rcases hsq0 with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ <;> simp [openRxWithThrottle, openRx, Rx.seg, hw0, hsy0, h1, h2]
      have hel : invalidAckPaceEligible (tcpLocalConfigOf rb' deviceMtu k') a p
          (openRxWithThrottle c t bts arv .dropSilent false rs.queued none false) = false := by
        cases syn : arv.segment.header.flags.syn with
        | false =>
          exact invalidAckPaceEligible_no_ack (deviceMtu := deviceMtu) rb' k' a p _
            (by simp [openRxWithThrottle, openRx]) env.time_wait hrs hv1 hv2 hpass_zw syn has
        | true =>
          have old := past.resolve_left (by rw [show (openRx c t bts arv .process false rs.queued
            none).seg.header.flags.syn = true from syn]; decide)
          exact invalidAckPaceEligible_old_syn (deviceMtu := deviceMtu) rb' k' a p _
            (by simp [openRxWithThrottle, openRx]) env.time_wait hrs hv1 hv2 hpass_zw syn old.1
            (pastX .dropSilent false rs.queued none false).no_retry
      rw [hel]; simp

theorem classify_synReceived (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : SynRecvEnv deviceMtu lwB lwE c a p rs)
    {sg : arrive.Seg} {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {reply : arrive.Reply}
    (t : Nat) (bts : Bytes) (arv : Arrival) (hseg : SegRel sg arv.segment) (ht : t = c.now.val)
    (hrecv : Received net bts (.accept arv.segment))
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hsent : c.send.iss.val < c.send.max.val)
    (hnc : ∀ x : Rx, x.arrival = arv → x.d.verdict = rxVerd c arv.segment → x.d.action = .replyAck →
      c'.ack_owed = true → crossingSynAck p x = true →
      c.send_cold.crossing = .Awaited ∧ seq.wire c.recv.irs = ok sg.seq ∧
      (∃ ack, seq.lift_seq c.send.iss sg.ack = ok ack ∧ c.send.iss < ack ∧ ack ≤ c.send.max))
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hnow : c.now.val < seq.FAR.val) :
    (Outcome deviceMtu iR iM eR eM rb key net c c' a p rs t bts arv sg sack sack_len reply ∧
      ¬ CrossingTimestampOutcome c c' sg arv reply) ∨ CrossingTimestampOutcome c c' sg arv reply := by
  classical
  by_cases crossing : CrossingTimestampOutcome c c' sg arv reply
  · exact Or.inr crossing
  refine Or.inl ⟨?_, crossing⟩
  obtain ⟨hB, hB2, hW⟩ := recv_bounds env
  have hst := env.state
  have hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false :=
    TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inr (fun e =>
      Nat.ne_of_gt hsent (congrArg UScalar.val e)))
  have hntw : c.state ≠ .TimeWait := by rw [hst]; intro hh; cases hh
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have heff : ∀ act ceHon q samp,
      effectiveRcvWnd a p (openRx c t bts arv act ceHon q samp) = rxRcvWnd c :=
    fun _ _ _ _ => env.eff_wnd _ rfl rfl
  have hunproc := fun act ceHon (hne : act ≠ .process)
      (hce1 : ceHon = true → arv.ce = true ∧ arv.segment.header.flags.rst = false) hcr hact =>
    recvOk_unprocessed_sr rb key net env t bts arv hrecv ht hdisc act ceHon false hne hce1 hcr hact
  by_cases hr : (Flags.ofNat sg.flags.val).rst = true
  · -- An <RST>.
    have hrs : arv.segment.header.flags.rst = true := by rw [hfl]; exact hr
    have crossRst := cross_of_seg p arv (Or.inr hrs)
    obtain ⟨hrep, hreset⟩ := aogw_rst iR iM eR eM c sg bytes sack sack_len ce reply c' h hr
    have hrej : rxPawsRej c arv.segment = false := by simp [rxPawsRej, hrs]
    have hv1 : rxVerd c arv.segment ≠ .rejectSendAck := by
      unfold rxVerd; rw [hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
    have hv2 : rxVerd c arv.segment ≠ .dropMissingTs := rxVerd_ne_dropMissingTs c arv.segment
    obtain ⟨_, a2, a3⟩ := TcpLayerArrive.arrive_reset_eq iR iM eR eM c c' sg.seq hB hB2 hW hreset
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseqeq : arv.segment.header.seq = rxRcvNxt c ↔ sg.seq.val = c.recv.next.val % 4294967296 := by
      rw [hseg.seq, rxRcvNxt, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hsq]
    have hsub : (UInt32.ofNat sg.seq.val - UInt32.ofNat c.recv.next.val) =
        arv.segment.header.seq - rxRcvNxt c := by rw [hseg.seq]; rfl
    by_cases hq : arv.segment.header.seq = rxRcvNxt c
    · -- At RCV.NXT: `reset` (RFC 9293 section 3.10.7.4, second check).
      have hq' : sg.seq.val = c.recv.next.val % 4294967296 := hseqeq.mp hq
      obtain ⟨pos, hpos, hposv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hB2)
      have hpn : pos = c.recv.next := by
        apply UScalar.eq_of_val_eq
        rw [hposv]
        exact (TcpLayerAcceptable.at_next _ _ hB hsq).mpr hq'
      have hc1 : arrive.Conn.reset iR iM eR eM c = ok c' := by
        match (TcpEffect.arrive_reset_effect iR iM eR eM c sg.seq c').mp hreset with
        | .reset _ reset_ok => exact reset_ok
        | .challenge_not_owed lift_ok not_next .. =>
          rw [hpos] at lift_ok; exact absurd ((Result.ok_injective lift_ok).symm.trans hpn) not_next
        | .challenge_owed lift_ok not_next .. =>
          rw [hpos] at lift_ok; exact absurd ((Result.ok_injective lift_ok).symm.trans hpn) not_next
        | .out_of_window lift_ok not_next .. =>
          rw [hpos] at lift_ok; exact absurd ((Result.ok_injective lift_ok).symm.trans hpn) not_next
      obtain ⟨hcold, hpas_c, hact_c⟩ := reset_syn_recv_spec iR iM eR eM c c' hst hc1
      have hactOk : ∀ act, act = (if relistens a p then RxAction.toListen else RxAction.reset) →
          ActionOk net (tcpLocalConfigOf rb deviceMtu key) a p (openRx c t bts arv act false rs.queued none) :=
        fun act hact => actionOk_sr_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs)
          (by
            intro processed
            have processed : act = .process := processed
            rw [processed] at hact
            split at hact <;> cases hact)
          (sr_rst_at rb key a p _ _ hrs hq hact)
      cases hback : TcpLayerReturnsToListen.returnsToListen c with
      | true =>
        -- Opened passively, the user has not called CLOSE: back to LISTEN.
        have hrel : relistens a p = true := env.relistens_row.trans hback
        have hop := ((TcpLayerReturnsToListen.returnsToListen_iff c).mp hback).1
        obtain ⟨m, rs', hc1', hm, hr1, hr2⟩ := hpas_c hback
        refine Outcome.toListenPassive hrep ?_ hop
          ⟨rs', hr1, hr2,
            fun (hh : arv.segment.header.flags.rst = false) => (by rw [hrs] at hh; cases hh),
            fun (_ : arv.segment.header.flags.rst = true) => ⟨m, hc1', hm, hcold⟩⟩
          (crossRst _ rfl)
        refine hunproc .toListen false (by decide) (fun hh => by cases hh) (crossRst _ rfl) (hactOk _ ?_)
        simp [hrel, openRx]
      | false =>
        -- Opened actively, or closed by the user: the connection is reset.
        have hrel : relistens a p = false := env.relistens_row.trans hback
        obtain ⟨m, rs', hc1', hm, hr1, hr2⟩ := hact_c hback
        refine Outcome.reset hrep ?_ hq hrs hback
          ⟨hc1, hcold, m, rs', hc1', hm, hr1, hr2⟩ (crossRst _ rfl)
        refine hunproc .reset false (by decide) (fun hh => by cases hh) (crossRst _ rfl) (hactOk _ ?_)
        simp [hrel, openRx]
    · have hq' : sg.seq.val ≠ c.recv.next.val % 4294967296 := fun e => hq (hseqeq.mpr e)
      by_cases hw : rstInCurrentWindow 0 (rxRcvWnd c)
          ((arv.segment.header.seq - rxRcvNxt c).toNat : Int)
      · -- In the window, off RCV.NXT: the challenge ACK (RFC 5961 section 3.2).
        obtain ⟨c1, howe, hc'⟩ := a2 hq' (by rw [hsub]; exact hw)
        obtain ⟨c1', howe', sent, ch, hc1, hlim, hint, hle⟩ :=
          TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec iR iM eR eM c
        rw [howe] at howe'
        have e1 : c1 = c1' := TcpLayerArrive.ok_inj howe'
        rw [hc', e1]
        let invAt : U64 := if TcpEffect.invalidAckWithinPace c then c.incarnation.recv_cold.invalid_ack_at else c.now
        obtain ⟨hrow, hece, hreply⟩ := challenge_row env.cold env.challenge_le sent ch invAt hle
        rw [← hc1] at hrow hece hreply
        let bit := c1'.incarnation.ack_owed
        let act := if bit then RxAction.replyAck else .dropSilent
        have hact_or : act = .dropSilent ∨ act = .replyAck := by dsimp [act]; split <;> simp
        refine Outcome.nonProc act (!bit) false hrep hact_or
          (fun _ => by simp [passiveSynRetry, openRxWithThrottle, openRx, Rx.seg, hrs])
          (refusesEcn_of_rst hrs).symm ?_ hrow (hece.trans (Bool.or_false _)) hreply (fun silent flag => Bool.noConfusion ((challenge_silent_ack c1' silent).symm.trans flag)) ?_ (crossRst _ rfl) ?_
        · refine recvOk_unprocessed_sr rb key net env t bts arv hrecv ht hdisc act false (!bit)
            (ite_ne_process _) (by simp) (crossRst _ rfl) ?_
          refine actionOk_sr_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs)
            (by dsimp only [openRxWithThrottle, openRx, act]; split <;> decide) ?_
          refine synced_rst_challenge rb key a p _ _ hrs hq ?_ (challengeOk_of rb key bit)
          have window := heff act false rs.queued none
          change rstInCurrentWindow 0 (effectiveRcvWnd a p (openRx c t bts arv act false rs.queued none))
            ((arv.segment.header.seq - rxRcvNxt c).toNat : Int)
          rw [window]
          exact hw
        · intro held
          have noAck : c1'.incarnation.ack_owed = false := by simpa [bit] using held
          exact ⟨by simp [act, bit, noAck], c1', by rw [← e1]; exact howe, noAck⟩
        · intro rb' k'
          have hel := invalidAckPaceEligible_rst_challenge (deviceMtu := deviceMtu) rb' k' a p
            (openRxWithThrottle c t bts arv act false rs.queued none (!bit))
            (Or.inr env.phase) hact_or hrs hq (by
              change rstInCurrentWindow 0 (effectiveRcvWnd a p (openRx c t bts arv act false rs.queued none))
                ((arv.segment.header.seq - rxRcvNxt c).toNat : Int)
              rw [heff]; exact hw)
          rw [hel, Bool.true_and]
          have hci : (if c1'.incarnation.ack_owed then { c1' with owes := true } else c1').incarnation.recv_cold.invalid_ack_at =
              c1'.incarnation.recv_cold.invalid_ack_at := by cases c1'.incarnation.ack_owed <;> rfl
          rw [hci, hc1]
          dsimp only
          cases TcpEffect.invalidAckWithinPace c <;> rfl
      · -- Outside the window: dropped.
        have hcc : c' = c := a3 hq' (by rw [hsub]; exact hw)
        rw [hcc]
        refine Outcome.nonProc .dropSilent false false hrep (Or.inl rfl) (fun wrong => nomatch wrong)
          (refusesEcn_of_rst hrs).symm ?_
          (NonProcRow.owing env.cold env.challenge_le c.ack_owed c.owes id id) rfl
          (fun hh => by cases hh) (fun _ => id) (by simp) (crossRst _ rfl) ?_
        · refine hunproc .dropSilent false (by decide) (fun hh => by cases hh) (crossRst _ rfl) ?_
          refine actionOk_sr_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs) (by simp [openRxWithThrottle, openRx]) ?_
          refine synced_rst_drop rb key a p _ _ hrs hq ?_ rfl
          rw [openRxWithThrottle_false _ _ _ _ _ _ _ _ (by decide), heff]; exact hw
        · intro rb' k'
          have hel := invalidAckPaceEligible_rst_drop (deviceMtu := deviceMtu) rb' k' a p
            (openRxWithThrottle c t bts arv .dropSilent false rs.queued none false)
            (by simp [openRxWithThrottle, openRx]) hrs (by rw [openRxWithThrottle_false _ _ _ _ _ _ _ _ (by decide), heff]; exact hw)
          rw [hel]; simp
  · -- Not an <RST>.
    have hr' : (Flags.ofNat sg.flags.val).rst = false := Bool.eq_false_iff.mpr hr
    have hrs : arv.segment.header.flags.rst = false := by rw [hfl]; exact hr'
    obtain ⟨reads, checks, result⟩ :=
      aogw_checks_or_retry iR iM eR eM c sg bytes sack sack_len ce reply c' h hr' hunsent
    let L := reads.length
    let W := reads.window
    let ls := reads.lifted
    let isAcc := reads.acceptable
    have hL : arrive.segment_length sg = ok L := checks.segmentLength
    have hW' : conn.Conn.receive_window iR iM eR eM c = ok W := checks.receiveWindow
    have hacc : arrive.acceptable c.recv.next W sg.seq L = ok isAcc := checks.acceptable
    have hls : seq.lift_seq c.recv.next sg.seq = ok ls := checks.liftSeq
    obtain ⟨W', hW'', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW'] at hW''
    have hWe : W = W' := TcpLayerArrive.ok_inj hW''
    rw [← hWe] at hWv
    have hacc_eq : isAcc = rxInWin c arv.segment :=
      acceptable_eq c hseg hB hB2 hW L W isAcc hL hWv hacc
    have hzw_iff := zeroWindowAllow_iff c hseg hB hB2 W ls hWv hls
    have hprej := pawsRejects_eq c hseg
    have hpaced : ∀ (rb' : Usize) (k' : Std.Array U8 32#usize),
        TcpEffect.invalidAckWithinPace c = invalidAckPaced (tcpLocalConfigOf rb' deviceMtu k') a p t :=
      fun rb' k' => TcpLayerTopInv.invalidAckWithinPace_eq_paced_raw env.invalid_ack_sync hnow rb' k' ht
    have hLs := (segLen_eq hseg L hL).1
    let pl : U64 := if arv.segment.header.flags.syn then 0#u64 else L
    let oowPaceable : Bool := arv.segment.header.flags.syn ||
      (arv.segment.data.isEmpty && !arv.segment.header.flags.syn && !arv.segment.header.flags.fin)
    have hpl_iff : (pl.val = 0) ↔ oowPaceable = true := paced_length_zero_iff hLs
    have hpl_eq : (if (Flags.ofNat sg.flags.val).syn && TcpEffect.synPaced c.incarnation.state
        then 0#u64 else L) = pl := by
      have paces : TcpEffect.synPaced c.incarnation.state = true := by rw [show c.incarnation.state = _ from hst]; rfl
      rw [paces, Bool.and_true, ← hfl]
    obtain ⟨peer, recorded, peerSeq⟩ := env.peer_irs
    rcases result with handled | ordinary
    · have retryInput := TcpEffect.retry_passive_syn_guard iR iM eR eM handled
      have sent := TcpLayerArrive.ok_inj (checks.synAckUnsent.symm.trans hunsent)
      rw [sent] at handled
      obtain ⟨_, ecn, frame⟩ := TcpEffect.retry_passive_syn_sent iR iM eR eM handled
      obtain ⟨mask, rfl, kept⟩ := heard_of_repeated env.cold ecn
      have hrep := TcpEffect.retry_passive_syn_sent_reply iR iM eR eM handled
      have miss := (checks_paws_hit checks hunsent).symm.trans retryInput.clear
      have verdict : rxVerd c arv.segment = .outsideWindow ∨ rxVerd c arv.segment = .accept := by
        cases inside : rxInWin c arv.segment <;> simp [rxVerd, ← hprej, miss, inside]
      have listener := TcpLayerArrive.ok_inj
        ((TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM c).symm.trans retryInput.listener)
      obtain ⟨listens, original⟩ := env.retry_listener.mp listener
      obtain ⟨_, noAck⟩ := passive_retry_flags sg.flags retryInput.flags
      let act : RxAction := if TcpEffect.invalidAckWithinPace c then .dropSilent else .replyAck
      let x := openRxWithThrottle c t bts arv act false rs.queued none false
      have retry : passiveSynRetry a p x = true := passiveSynRetry_of_native a p x sg hseg hB hB2
        (retryInput.atIrs ▸ checks.liftSeq) recorded peerSeq listens original verdict retryInput.flags hrs
      have noCross : crossingSynAck p x = false := by
        apply Bool.eq_false_iff.mpr
        intro crossed
        have ack : arv.segment.header.flags.ack = true := (synAck_of_crossingSynAck crossed).2
        rw [hfl, noAck] at ack
        cases ack
      have record : RecvOk net (tcpLocalConfigOf rb deviceMtu key) a p x := by
        refine hunproc act false (by simp [act]; split <;> decide) (by simp) noCross ?_
        refine actionOk_sr_passive_retry rb key a p x env.phase env.time_wait retry ?_
        rw [oowReplyActionOf_passive_retry rb key a p x retry, env.our_syns]
        change act = _
        simp [act, x, openRxWithThrottle, openRx, hpaced rb key]
      cases pace : TcpEffect.invalidAckWithinPace c with
      | false =>
        simp only [pace, Bool.false_eq_true, ↓reduceIte] at frame hrep
        exact Outcome.retrySynAck _ mask hrep (by simpa [x, act, pace, openRxWithThrottle_false] using record)
          (by simpa [x, act, pace, openRxWithThrottle_false] using retry)
          (by simpa [x, act, pace, openRxWithThrottle_false] using refusal_of_retry hseg retry) kept (env.listener_sent_syn_ack listener) pace
          (by simpa [x, act, pace, openRxWithThrottle_false] using noCross) frame
      | true =>
        simp only [pace, ↓reduceIte] at frame hrep
        rw [frame]
        refine Outcome.nonProc .dropSilent false _ hrep (Or.inl rfl) (fun wrong => nomatch wrong)
          (by simpa [x, act, pace] using refusal_of_retry hseg retry)
          (by simpa [x, act, pace] using record) (kept.nonProc env.challenge_le) rfl
          (fun wrong => nomatch wrong) (fun _ => id) (by simp) (by simpa [x, act, pace] using noCross) ?_
        intro rb' key'
        simp [pace, heardRow, TcpEffect.ecnOffIf]
    · obtain ⟨declined, hpaws_case, hout_case⟩ := ordinary
      have noRetry : ∀ r, TcpEffect.OpenChecks iR iM eR eM c sg r →
          arrive.Conn.retry_passive_syn iR iM eR eM c sg r.lifted r.pawsHit r.unsent ≠
            ok (some reply, c') := fun r checks' retry => by
        rw [TcpLayerArrive.ok_inj (checks'.liftSeq.symm.trans hls),
          TcpLayerArrive.ok_inj (checks'.synAckUnsent.symm.trans checks.synAckUnsent),
          (checks_paws_hit checks' hunsent).trans (checks_paws_hit checks hunsent).symm] at retry
        cases TcpLayerArrive.ok_inj (declined.symm.trans retry)
      by_cases hp : pawsRejects c sg = true
      · -- PAWS R1.
        obtain ⟨hrep, hcc⟩ := hpaws_case hp
        rw [hpl_eq] at hcc
        rw [hcc]
        have hrej : rxPawsRej c arv.segment = true := by rw [← hprej]; exact hp
        have hv : rxVerd c arv.segment = .rejectSendAck := by simp [rxVerd, hrej]
        let act : RxAction := if oowPaceable && TcpEffect.invalidAckWithinPace c then .dropSilent else .replyAck
        have hact_or : act = .dropSilent ∨ act = .replyAck := by dsimp [act]; split <;> simp
        have crossP := cross_of_reject p c t bts arv act false rs.queued none false hv
        obtain ⟨hnp, hece, hreply, hinv⟩ := oow_nonProc_row env.cold env.challenge_le pl oowPaceable hpl_iff
        have noRetry : passiveSynRetry a p
            (openRxWithThrottle c t bts arv act false rs.queued none false) = false := by
          simp [passiveSynRetry, openRxWithThrottle, openRx, hv,
            show (PawsVerdict.rejectSendAck == PawsVerdict.outsideWindow) = false from rfl,
            show (PawsVerdict.rejectSendAck == PawsVerdict.accept) = false from rfl]
        refine Outcome.nonProc act false false hrep hact_or
          (fun _ => noRetry) (refusesEcn_of_no_retry noRetry).symm ?_
          hnp (hece.trans (Bool.or_false _)) hreply (TcpLayerTopDataGeneralClassify.oow_silent_ack pl oowPaceable hpl_iff) (by simp) crossP ?_
        · refine hunproc act false (by dsimp [act]; split <;> decide) (fun hh => by cases hh) crossP ?_
          refine actionOk_sr_reject rb key a p _ env.phase env.time_wait hv ?_
          have hwp := hpaced rb key
          simp [act, oowReplyActionOf, passiveSynRetry, hv, oowPaceableOf, oowPaceable,
            openRxWithThrottle, openRx, env.phase, env.time_wait, hwp,
            show (PawsVerdict.rejectSendAck == PawsVerdict.outsideWindow) = false from rfl,
            show (PawsVerdict.rejectSendAck == PawsVerdict.accept) = false from rfl]
        · intro rb' k'
          have hel := invalidAckPaceEligible_paws (deviceMtu := deviceMtu) rb' k' a p
            (openRxWithThrottle c t bts arv act false rs.queued none false)
            (Or.inr env.phase) env.time_wait hact_or hrs hv
          have hoow_eq : oowPaceableOf a p (openRxWithThrottle c t bts arv act false rs.queued none false) =
              oowPaceable := by
            dsimp only [oowPaceableOf, oowPaceable, openRxWithThrottle, openRx]
            rw [env.time_wait]; simp
          rw [hel, hoow_eq]
          exact hinv
      · have hp' : pawsRejects c sg = false := Bool.eq_false_iff.mpr hp
        rw [checks_paws_hit checks hunsent, hp'] at declined
        have hrej : rxPawsRej c arv.segment = false := by rw [← hprej]; exact hp'
        have hv1 : rxVerd c arv.segment ≠ .rejectSendAck := by
          unfold rxVerd; rw [hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
        have hv2 : rxVerd c arv.segment ≠ .dropMissingTs := rxVerd_ne_dropMissingTs c arv.segment
        by_cases hgo : isAcc = true ∨ zeroWindowAllow c sg W ls = true
        · have hpass : ChecksPass iR iM eR eM c sg := by
            refine ⟨hp', fun L' W'' isAcc' ls' hL' hW''' hacc' hls' => ?_⟩
            rw [hL] at hL'; obtain rfl := TcpLayerArrive.ok_inj hL'
            rw [hW'] at hW'''; obtain rfl := TcpLayerArrive.ok_inj hW'''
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
          have hstage := fun (hpost : PostSyn iR iM eR eM c sg c) past length =>
            classify_ack_stage rb key net lwB lwE env t bts arv hseg ht hrecv hdisc h hr'
              hunsent hpass hv1 hv2 hpass_spec hpost past length hnow
          by_cases hsyn : (Flags.ofNat sg.flags.val).syn = true
          · -- The SYN check (RFC 9293 section 3.10.7.4, fourth check).
            have hss : arv.segment.header.flags.syn = true := by rw [hfl]; exact hsyn
            have hin : rxInWin c arv.segment = true := by
              rcases hgo with hg | hg
              · rw [← hacc_eq]; exact hg
              · obtain ⟨-, hsy, -⟩ := hzw_iff.mp hg
                rw [hss] at hsy; cases hsy
            have readSyn {r : TcpEffect.OpenReads} (checks' : TcpEffect.OpenChecks iR iM eR eM c sg r) :
                r.syn = true := (checks_syn checks').trans hsyn
            by_cases old : ls.val < c.recv.next.val ∧ TcpLayerReturnsToListen.returnsToListen c = true
            · -- Before the window on a connection that goes back: trimmed, the rest goes on.
              have hrel : relistens a p = true := env.relistens_row.trans old.2
              refine hstage ⟨fun r checks' => ⟨(TcpEffect.OpenReads.synEnds_false_iff (readSyn checks')).mpr
                ⟨by rw [TcpLayerArrive.ok_inj (checks'.liftSeq.symm.trans hls)]; exact old.1, hst, old.2⟩, ?_⟩, rfl⟩
                (Or.inr ⟨hrel, passiveSynRetry_of_declined _ hseg env.state hB hB2 env.recv_irs_nxt
                  env.irs_near hls recorded peerSeq env.retry_listener.mpr declined, ?_⟩)
                (fun _ => old_syn_has_text c hseg hB hB2 hW hin ls hls old.1)
              · rw [TcpLayerArrive.ok_inj (checks'.liftSeq.symm.trans hls),
                  TcpLayerArrive.ok_inj (checks'.synAckUnsent.symm.trans checks.synAckUnsent),
                  checks_paws_hit checks' hunsent, hp']
                exact declined
              · rw [synInWindow_open env]
                exact Bool.eq_false_iff.mpr fun inside =>
                  absurd ((syn_pos_iff c hseg hB hB2 hW hss hin ls hls).mpr inside) (by omega)
            have ends : ∀ r, TcpEffect.OpenChecks iR iM eR eM c sg r → r.synEnds c = true := by
              intro r checks'
              apply Bool.of_not_eq_false
              intro goesOn
              obtain ⟨below, -, back⟩ := (TcpEffect.OpenReads.synEnds_false_iff (readSyn checks')).mp goesOn
              rw [TcpLayerArrive.ok_inj (checks'.liftSeq.symm.trans hls)] at below
              exact old ⟨below, back⟩
            obtain ⟨hrep, hsy1⟩ :=
              aogw_syn_handled iR iM eR eM c sg bytes sack sack_len ce reply c' h hr' hpass ends noRetry
            obtain ⟨hpascase, hactcase⟩ := arrive_open_syn_syn_recv_spec iR iM eR eM c sg hst
            have hlistenOk : relistens a p = true → c.recv.next.val ≤ ls.val →
                RecvOk net (tcpLocalConfigOf rb deviceMtu key) a p
                  (openRx c t bts arv .toListen false rs.queued none) := fun hrel ahead =>
              hunproc .toListen false (by decide) (fun hh => by cases hh)
                (cross_of_act p c t bts arv .toListen false rs.queued none false (by decide) (by decide))
                (actionOk_sr_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec (by simp [openRxWithThrottle, openRx])
                  (sr_syn_listen rb key a p _ _ hrel
                    (passiveSynRetry_of_declined (openRx c t bts arv .toListen false rs.queued none) hseg
                      env.state hB hB2 env.recv_irs_nxt env.irs_near hls recorded peerSeq
                      env.retry_listener.mpr declined) hrs hss
                    ((synInWindow_open env t bts arv .toListen false rs.queued none).trans
                      ((syn_pos_iff c hseg hB hB2 hW hss hin ls hls).mp ahead)) rfl))
            cases hback : TcpLayerReturnsToListen.returnsToListen c with
            | true =>
              -- Opened passively, the user has not called CLOSE: back to LISTEN.
              have hrel : relistens a p = true := env.relistens_row.trans hback
              have hop := ((TcpLayerReturnsToListen.returnsToListen_iff c).mp hback).1
              obtain ⟨rs', hsy2, hr1, hr2⟩ := hpascase hback
              rw [hsy1] at hsy2
              have e2 := TcpLayerArrive.ok_inj hsy2
              rw [e2]
              exact Outcome.toListenPassive hrep
                (hlistenOk hrel (Nat.le_of_not_lt fun below => old ⟨below, hback⟩)) hop
                ⟨rs', hr1, hr2, fun (_ : arv.segment.header.flags.rst = false) => rfl,
                  fun (hh : arv.segment.header.flags.rst = true) => by rw [hrs] at hh; cases hh⟩
                (cross_of_act p c t bts arv .toListen false rs.queued none false (by decide) (by decide))
            | false =>
              -- Opened actively, or closed by the user: the crossing mark, then the
              -- challenge ACK (RFC 5961 section 4.2).
              have hrel : relistens a p = false := env.relistens_row.trans hback
              obtain ⟨_, _, _, unaBound, _, _⟩ := send_bounds env
              have hI : c.incarnation.send.iss.val < 2 ^ 62 := by
                rw [← env.una_iss]; exact unaBound
              obtain ⟨cc, hcc1, hmark⟩ := arrive_open_syn_active_run iR iM eR eM c sg hst hback hI
              obtain ⟨c1', howe', sent, ch, hc1, hlim, hint, hle, hsentAv, -, -⟩ :=
                TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec iR iM eR eM c
              rw [hcc1] at howe'
              have e3 : cc = c1' := TcpLayerArrive.ok_inj howe'
              rw [e3] at hmark
              let invAt : U64 := if TcpEffect.invalidAckWithinPace c then c.incarnation.recv_cold.invalid_ack_at else c.now
              rcases hmark with hsy2 | ⟨owedAck, hackf, haw, hpeer, ⟨ack, hlift, hlo, hhi⟩, hsy2⟩
              · rw [hsy1] at hsy2
                have e2 := TcpLayerArrive.ok_inj hsy2
                rw [e2]
                obtain ⟨hrow, hece, hreply⟩ := challenge_row env.cold env.challenge_le sent ch invAt hle
                rw [← hc1] at hrow hece hreply
                let bit := c1'.incarnation.ack_owed
                let act := if bit then RxAction.replyAck else .dropSilent
                have hact_or : act = .dropSilent ∨ act = .replyAck := by dsimp [act]; split <;> simp
                -- An ACK answers the SYN only when one is owed after it: then the
                -- caller's `hnc`.
                have crossS : crossingSynAck p
                    (openRxWithThrottle c t bts arv act false rs.queued none (!bit)) = false := by
                  cases hb : c1'.incarnation.ack_owed with
                  | false =>
                    exact cross_of_act p c t bts arv act false rs.queued none (!bit)
                      (by simp [act, bit, hb]) (by simp [act, bit, hb])
                  | true =>
                    -- A crossing SYN,ACK meets the native tests with an ACK owed:
                    -- `arrive_open_syn` would have marked it.
                    cases hcs : crossingSynAck p
                        (openRxWithThrottle c t bts arv act false rs.queued none (!bit)) with
                    | false => rfl
                    | true =>
                      exfalso
                      obtain ⟨aw, peer, ⟨ack, lifted, lo, hi⟩⟩ :=
                        hnc _ rfl rfl (by simp [openRxWithThrottle, openRx, act, bit, hb])
                          (by rw [e2, ite_eq_left_of_eq_true _ _ (eq_true hb)]; exact hb) hcs
                      have hackf : (Flags.ofNat sg.flags.val).ack = true := by
                        rw [← hfl]; exact (synAck_of_crossingSynAck hcs).2
                      have st1 : c1'.incarnation.state = .SynReceived := by rw [hc1]; exact hst
                      have aw1 : c1'.incarnation.send_cold.crossing = .Awaited := by rw [hc1]; exact aw
                      have peer1 : seq.wire c1'.incarnation.recv.irs = ok sg.seq := by
                        rw [hc1]; exact peer
                      have lifted1 : seq.lift_seq c1'.incarnation.send.iss sg.ack = ok ack := by
                        rw [hc1]; exact lifted
                      have cover1 : c1'.incarnation.send.iss < ack ∧ ack ≤ c1'.incarnation.send.max := by
                        rw [hc1]; exact ⟨lo, hi⟩
                      have marked := TcpLayerArrive.crossing_arrived_result iR iM eR eM c1' sg ack st1 aw1
                        peer1 lifted1 cover1
                      have hform := (hactcase hback _).mpr
                        (.acked (by rw [← e3]; exact hcc1) hb
                          ((TcpLayerArrive.has_ack sg.flags).trans (congrArg ok hackf)) marked)
                      have e5 := TcpLayerArrive.ok_inj (hsy1.symm.trans hform)
                      rw [e2, ite_eq_left_of_eq_true _ _ (eq_true hb)] at e5
                      have hcr : conn.Crossing.Awaited = conn.Crossing.Arrived :=
                        aw1.symm.trans (congrArg (fun r : conn.Conn B E => r.incarnation.send_cold.crossing) e5)
                      cases hcr
                have noRetry : passiveSynRetry a p
                    (openRxWithThrottle c t bts arv act false rs.queued none (!bit)) = false := by
                  simp [passiveSynRetry, hrel]
                refine Outcome.nonProc act (!bit) false hrep hact_or (fun _ => noRetry)
                  (refusesEcn_of_no_retry noRetry).symm ?_ hrow (hece.trans (Bool.or_false _)) hreply (fun silent flag => Bool.noConfusion ((challenge_silent_ack c1' silent).symm.trans flag)) ?_ crossS ?_
                · refine recvOk_unprocessed_sr rb key net env t bts arv hrecv ht hdisc act false
                    (!bit) (ite_ne_process _) (by simp) crossS ?_
                  refine actionOk_sr_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec
                    (by dsimp only [openRxWithThrottle, openRx, act]; split <;> decide) ?_
                  exact sr_syn_challenge rb key a p _ _ hrel hrs hss (challengeOk_of rb key bit)
                · intro held
                  have noAck : c1'.incarnation.ack_owed = false := by simpa [bit] using held
                  exact ⟨by simp [act, bit, noAck], c1', by rw [← e3]; exact hcc1, noAck⟩
                · intro rb' k'
                  have hel := invalidAckPaceEligible_syn_challenge (deviceMtu := deviceMtu) rb' k' a p
                    (openRxWithThrottle c t bts arv act false rs.queued none (!bit))
                    (Or.inr env.phase) env.time_wait hact_or hrs hv1 hv2 (Or.inl hin) hss
                    hrel
                  rw [hel, Bool.true_and]
                  have hci : (if c1'.incarnation.ack_owed then { c1' with owes := true } else c1').incarnation.recv_cold.invalid_ack_at =
                      invAt := by cases hbit : c1'.incarnation.ack_owed <;> (change c1'.incarnation.recv_cold.invalid_ack_at = _; rw [hc1])
                  rw [hci]
                  dsimp only [invAt]
                  cases TcpEffect.invalidAckWithinPace c <;> rfl
              · -- The crossing SYN,ACK, marked: not an ordinary outcome. It is answered by
                -- the challenge ACK or by an ACK already owed.
                rw [hsy1] at hsy2
                have e2 := TcpLayerArrive.ok_inj hsy2
                have hb : (if sent then true else c.incarnation.ack_owed) = true := by
                  have h := owedAck
                  rw [hc1] at h
                  exact h
                have answer : TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c = true ∨
                    c.incarnation.ack_owed = true := by
                  rw [hsentAv] at hb
                  cases havail : TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c
                  · right
                    simpa [havail] using hb
                  · left
                    rfl
                obtain ⟨hrow, -, -⟩ := challenge_row (c := crossingMarked c)
                  env.cold env.challenge_le sent ch invAt hle
                let X : conn.Conn B E := { crossingMarked c with
                  incarnation.ack_owed := if sent then true else (crossingMarked c).ack_owed,
                  incarnation.challenge := ch,
                  incarnation.recv_cold.invalid_ack_at := invAt }
                have hif : X.incarnation.ack_owed = true := hb
                have hc' : c' = { X with owes := true } := by
                  rw [e2, hc1]
                  rfl
                have hite : (if X.incarnation.ack_owed then { X with owes := true } else X) =
                    { X with owes := true } := ite_eq_left_of_eq_true _ _ (eq_true hif)
                refine (crossing ⟨hrep, crossing_mask_of_flags sg.flags hsyn hackf, hst, haw, hpeer,
                  ⟨ack, hlift, hlo, hhi⟩, Or.inr ⟨hin, answer⟩, ?_, ?_, hrs, ⟨hv1, hv2⟩, ?_⟩).elim
                · rw [hc', ← hite]
                  exact hrow
                · rw [hc']
                  exact ⟨rfl, hif⟩
                · rw [hc']
                  change invAt = _
                  dsimp only [invAt]
                  cases TcpEffect.invalidAckWithinPace c <;> rfl
          · have hsyn' : (Flags.ofNat sg.flags.val).syn = false := Bool.eq_false_iff.mpr hsyn
            have noSyn : arv.segment.header.flags.syn = false := by rw [hfl]; exact hsyn'
            exact hstage (post_syn_of_no_syn iR iM eR eM c sg hsyn') (Or.inl noSyn)
              fun syn => absurd (noSyn.symm.trans syn) (by decide)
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
          rw [hpl_eq] at hcrossed
          let challenge : conn.Conn B E := TcpEffect.oowAckRow c pl
          have hchFrame := TcpEffect.oowAckRow_frame c pl
          change challenge = _ at hchFrame
          have hinw : rxInWin c arv.segment = false := by rw [← hacc_eq]; exact hgo'.1
          have hv : rxVerd c arv.segment = .outsideWindow := by
            simp [rxVerd, hrej, hinw]
          -- A SYN is answered, and may cross, exactly when the pace lets its ACK go.
          have answeredSyn (syn : arv.segment.header.flags.syn = true) :
              (TcpEffect.invalidAckPacedRow c pl).1 = TcpEffect.invalidAckWithinPace c ∧
                (TcpEffect.invalidAckWithinPace c = false → challenge = { c with
                  owes := true, incarnation.ack_owed := true,
                  incarnation.recv_cold.invalid_ack_at := c.now }) := by
            have zero : pl = 0#u64 := by dsimp only [pl]; rw [syn]; rfl
            dsimp only [challenge, TcpEffect.oowAckRow]
            rw [zero]
            cases pace : TcpEffect.invalidAckWithinPace c
            · rw [TcpEffect.invalidAckPacedRow_zero_unpaced c pace]; exact ⟨rfl, fun _ => rfl⟩
            · rw [TcpEffect.invalidAckPacedRow_zero_paced c pace]; exact ⟨rfl, nofun⟩
          by_cases quiet : crossed = challenge
          · rw [quiet] at htwa
            obtain ⟨-, htw2⟩ := TcpLayerArrive.time_wait_again_eq iR iM eR eM
              challenge c' sg.flags sg.seq sg.text (by rw [hchFrame]; exact hB2) htwa
            have hcc : c' = challenge :=
              htw2 (fun hh => by apply hntw; have h1 := hh.1; change challenge.incarnation.state = _ at h1; rw [hchFrame] at h1; exact h1)
            let act : RxAction := if oowPaceable && TcpEffect.invalidAckWithinPace c then .dropSilent else .replyAck
            let x := openRxWithThrottle c t bts arv act false rs.queued none false
            have noRetry := passiveSynRetry_of_declined x hseg env.state hB hB2 env.recv_irs_nxt
              env.irs_near hls recorded peerSeq env.retry_listener.mpr declined
            have hact_or : act = .dropSilent ∨ act = .replyAck := by dsimp [act]; split <;> simp
            -- A crossing SYN,ACK meets the native tests: `crossing_syn_ack_arrived` would
            -- have marked it.
            have crossO : crossingSynAck p
                (openRxWithThrottle c t bts arv act false rs.queued none false) = false := by
              cases hcs : crossingSynAck p
                  (openRxWithThrottle c t bts arv act false rs.queued none false) with
              | false => rfl
              | true =>
                exfalso
                obtain ⟨hsyn1, hack1⟩ := synAck_of_crossingSynAck hcs
                have hsyn1' : arv.segment.header.flags.syn = true := hsyn1
                have unpaced : TcpEffect.invalidAckWithinPace c = false := by
                  cases pace : TcpEffect.invalidAckWithinPace c
                  · rfl
                  · have silent : act = .dropSilent := by simp [act, oowPaceable, hsyn1', pace]
                    rw [cross_of_act p c t bts arv act false rs.queued none false
                      (by rw [silent]; decide) (by rw [silent]; decide)] at hcs
                    cases hcs
                have hact_r : act = .replyAck := by simp [act, unpaced]
                have hch_ack : challenge.incarnation.ack_owed = true := by
                  rw [(answeredSyn hsyn1').2 unpaced]
                obtain ⟨aw, peer, ⟨ack, lifted, lo, hi⟩⟩ :=
                  hnc _ rfl rfl (by simp [openRxWithThrottle, openRx, hact_r])
                    (by rw [hcc]; exact hch_ack) hcs
                have mask : sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) :=
                  crossing_mask_of_flags sg.flags (by rw [← hfl]; exact hsyn1) (by rw [← hfl]; exact hack1)
                rw [ite_eq_left ⟨(answeredSyn hsyn1').1.trans unpaced, mask⟩] at hcrossed
                have marked := (TcpLayerArrive.crossing_arrived_result iR iM eR eM challenge sg ack
                  (by rw [hchFrame]; exact hst) (by rw [hchFrame]; exact aw)
                  (by rw [hchFrame]; exact peer) (by rw [hchFrame]; exact lifted)
                  (by rw [hchFrame]; exact ⟨lo, hi⟩)).symm.trans hcrossed
                have hcr : conn.Crossing.Arrived = conn.Crossing.Awaited :=
                  (congrArg (fun r : conn.Conn B E => r.incarnation.send_cold.crossing)
                    ((TcpLayerArrive.ok_inj marked).trans quiet)).trans (by rw [hchFrame]; exact aw)
                cases hcr
            rw [hcc]
            obtain ⟨hnp, hece, hreply, hinv⟩ := oow_nonProc_row env.cold env.challenge_le pl oowPaceable hpl_iff
            refine Outcome.nonProc act false false hrep hact_or (fun _ => noRetry)
              (refusesEcn_of_no_retry noRetry).symm ?_ hnp (hece.trans (Bool.or_false _)) hreply (TcpLayerTopDataGeneralClassify.oow_silent_ack pl oowPaceable hpl_iff) (by simp) crossO ?_
            · refine hunproc act false (by dsimp [act]; split <;> decide) (fun hh => by cases hh) crossO ?_
              refine actionOk_sr_outside rb key a p _ env.phase env.time_wait
                (by show rxVerd c arv.segment ≠ _; rw [hv]; decide)
                (by show rxVerd c arv.segment ≠ _; rw [hv]; decide) hrs hinw ?_ ?_
              · rintro ⟨hw0, hsy, hsq, hu⟩
                have : zeroWindowAllow c sg W ls = true := hzw_iff.mpr ⟨hw0, hsy, Or.inl ⟨hsq, Or.inr hu⟩⟩
                rw [hgo'.2] at this; cases this
              · have hwp := hpaced rb key
                change act = oowReplyActionOf deviceMtu rb key a p x
                simp only [oowReplyActionOf, noRetry, Bool.false_and, Bool.false_or]
                simp [x, act, oowPaceableOf, oowPaceable, openRxWithThrottle, openRx,
                  env.phase, env.time_wait, hwp]
            · intro rb' k'
              have hzw_f : zeroWindowAllowed (openRxWithThrottle c t bts arv act false rs.queued none false) = false := by
                cases hzwB : zeroWindowAllowed (openRxWithThrottle c t bts arv act false rs.queued none false)
                · rfl
                · unfold zeroWindowAllowed at hzwB
                  simp only [openRxWithThrottle, openRx, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
                    Bool.or_eq_true] at hzwB
                  obtain ⟨⟨hw0, hsy⟩, hsq⟩ := hzwB
                  have : zeroWindowAllow c sg W ls = true := by
                    apply hzw_iff.mpr
                    refine ⟨hw0, hsy, ?_⟩
                    rcases hsq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · exact Or.inl ⟨h1, h2⟩
                    · exact Or.inr ⟨h1, h2⟩
                  rw [hgo'.2] at this; cases this
              have hel := invalidAckPaceEligible_oow (deviceMtu := deviceMtu) rb' k' a p
                (openRxWithThrottle c t bts arv act false rs.queued none false)
                (Or.inr env.phase) env.time_wait hact_or hrs
                (by show rxVerd c arv.segment ≠ _; rw [hv]; decide) hinw hzw_f noRetry
              have hoow_eq : oowPaceableOf a p (openRxWithThrottle c t bts arv act false rs.queued none false) =
                  oowPaceable := by
                dsimp only [oowPaceableOf, oowPaceable, openRxWithThrottle, openRx]
                rw [env.time_wait]; simp
              rw [hel, hoow_eq]
              exact hinv
          · obtain ⟨answered, mask⟩ : (TcpEffect.invalidAckPacedRow c pl).1 = false ∧
                sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) := by
              by_contra missing
              rw [ite_eq_right missing] at hcrossed
              exact quiet (TcpLayerArrive.ok_inj hcrossed).symm
            rw [ite_eq_left ⟨answered, mask⟩] at hcrossed
            have hsyn1 : arv.segment.header.flags.syn = true := by
              rw [hfl]
              have hb : (sg.flags &&& (arrive.SYN ||| arrive.ACK)).val.testBit 1 = true := by
                rw [mask]; simp [UScalar.val_or, arrive.SYN_eq, arrive.ACK_eq]; decide
              rw [UScalar.val_and, Nat.testBit_and] at hb
              exact (Bool.and_eq_true _ _).mp hb |>.1
            have unpaced := (answeredSyn hsyn1).1.symm.trans answered
            have hch_eq := (answeredSyn hsyn1).2 unpaced
            obtain ⟨_, _, _, unaBound, _, _⟩ := send_bounds env
            have bound : challenge.incarnation.send.iss.val < 2 ^ 62 := by
              rw [hch_eq]; change c.send.iss.val < 2 ^ 62
              rw [← env.una_iss]
              exact unaBound
            obtain ⟨observed, run, guard⟩ :=
              TcpLayerArrive.crossing_arrived_run iR iM eR eM challenge sg bound
            have observedEq : observed = crossed := TcpLayerArrive.ok_inj (run.symm.trans hcrossed)
            subst observed
            rcases guard with unchanged | ⟨state, awaited, peer, ack, liftedAck, low, high, shape⟩
            · exact (quiet unchanged).elim
            have recvBound : crossed.recv.next.val < 2 ^ 62 := by rw [shape, hch_eq]; exact hB2
            obtain ⟨_, unchanged⟩ := TcpLayerArrive.time_wait_again_eq iR iM eR eM
              crossed c' sg.flags sg.seq sg.text recvBound htwa
            have final : c' = crossed := unchanged (fun rejected => by
              apply hntw
              simpa only [shape, hch_eq] using rejected.1)
            refine (crossing ⟨hrep, mask, hst, by rw [hch_eq] at awaited; exact awaited,
              by rw [hch_eq] at peer; exact peer,
              ⟨ack, by rw [hch_eq] at liftedAck; exact liftedAck,
                by rw [hch_eq] at low; exact low, by rw [hch_eq] at high; exact high⟩,
              Or.inl ⟨hv, unpaced⟩, ?_, ?_, hrs, ⟨by rw [hv]; decide, by rw [hv]; decide⟩, ?_⟩).elim
            · rw [final, shape, hch_eq]
              exact NonProcRow.owingInvAt (c := crossingMarked c) env.cold env.challenge_le true true c.now
                (fun _ => rfl) (fun _ => rfl)
            · rw [final, shape, hch_eq]
              exact ⟨rfl, rfl⟩
            · rw [final, shape, hch_eq, unpaced]
              rfl

#print axioms classify_synReceived

end TcpLayerTopHandshakeSynRecvClassify
