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
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Action
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Ack
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Run
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.ArriveReset
import TcpLayer.Effect.Arrive.ReturnsToListen

/-! # Reading a SYN-RECEIVED arrival before this end's SYN,ACK has gone (`TcpLayerTopHandshakeSynRecvUnsentClassify`)

`classify_unsent`: a run of `arrive_open_general_with` on a SYN-RECEIVED row
whose SYN,ACK has not gone (`UnsentEnv`) ends in one of the `UnsentOutcome`s,
each with the receiver's decision on the row read with Timestamps off
(`TcpLayerTopHandshakeSynRecvUnsentRfc.offRow`) and its `RecvOk`
(RFC 9293 section 3.10.7.4 with SND.UNA = SND.NXT = 0, RFC 5961 sections 3,
4 and 5; RFC 7323 is not in force before the SYN,ACK):

* `nonProc`: dropped, no reply or an ACK owed: an <RST> off RCV.NXT
  (challenge ACK in the window, silent drop outside it), not acceptable, a
  SYN on an actively opened row (challenge ACK), no <ACK>, an <ACK> with
  SEG.ACK != 0 (outside SND.UNA - MAX.SND.WND =< SEG.ACK =< SND.NXT = 0);
* `reset`: an <RST> at RCV.NXT on an actively opened row;
* `toListenPassive`: an <RST> at RCV.NXT or an acceptable
  SYN on a passively opened row, or one reopened from TIME-WAIT;
* `replyRst0`: an acceptable <ACK> with SEG.ACK = 0 (= SND.UNA = SND.NXT):
  `<SEQ=0><CTL=RST>`, the row as it was.

The native branches are `TcpLayerTopHandshakeSynRecvUnsentRun.unsent_run`'s.
No branch processes the segment, and a crossing mark needs
ISS < SEG.ACK =< SND.MAX = ISS, so none is made.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralClassify (NonProcRow NonProcRow.owing challenge_row challengeOk_of
  oow_nonProc_row paced_length_zero_iff)
open TcpLayerTopHandshakeSynRecvClassifyAck TcpLayerTopHandshakeSynRecvClassifyRfc
open TcpLayerTopHandshakeSynRecvClassifyEnv (refusedRow syn_pos_iff)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerTopHandshakeSynRecvHeard
open TcpLayerEcnRefused
open TcpLayerTopHandshakeSynRecvUnsentRfc TcpLayerTopHandshakeSynRecvUnsentEnv
open TcpLayerTopHandshakeSynRecvUnsentRun (UnsentRun unsent_run ack_before_syn_ack_eq)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopHandshakeSynRecvUnsentClassify

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- How a run of `arrive_open_general_with` on a SYN-RECEIVED row whose
SYN,ACK has not gone ended, with its reply and the decision on the row read
with Timestamps off. -/
inductive UnsentOutcome (deviceMtu : Aeneas.Std.U32) (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (c c' : conn.Conn B E) (a : Agreed) (p : List Event) (rs : ReceiveState)
    (t : Nat) (bts : Bytes) (arv : Arrival) (sg : arrive.Seg) (reply : arrive.Reply) : Prop where
  /-- Dropped, with no reply or with an ACK owed; the row changes only in what
  it owes, and has ECN off when the segment is the opening SYN again without it (`off`). -/
  | nonProc (act : RxAction) (throttled off : Bool)
      (hnone : reply = .None)
      (hact : act = .dropSilent ∨ act = .replyAck)
      (refusal : off = refusesEcn p
        (openRxWithThrottle (offRow c) t bts arv act false rs.queued none throttled))
      (hrecv : RecvOk net (tcpLocalConfigOf rb deviceMtu key) a p
        (openRxWithThrottle (offRow c) t bts arv act false rs.queued none throttled))
      (hrow : NonProcRow (TcpEffect.ecnOffIf off c) c')
      (hece : c'.ecn.ece_owed = (TcpEffect.ecnOffIf off c).ecn.ece_owed)
      (hreply : act = .replyAck → c'.owes = true ∧ c'.ack_owed = true)
      (hthrottle : throttled = true → act = .dropSilent ∧
        ∃ challenged, conn.Conn.owe_challenge_ack iR iM eR eM c = ok challenged ∧
          challenged.incarnation.ack_owed = false)
      (hinv_at : ∀ (rb' : Usize) (key' : Std.Array U8 32#usize),
        c'.incarnation.recv_cold.invalid_ack_at =
          if invalidAckPaceEligible (tcpLocalConfigOf rb' deviceMtu key') a p
              (openRxWithThrottle (offRow c) t bts arv act false rs.queued none throttled) &&
              !TcpEffect.invalidAckWithinPace c then
            c.now
          else c.incarnation.recv_cold.invalid_ack_at)
  /-- An <RST> at RCV.NXT on a row that does not go back to LISTEN (opened
  actively, or the user has called CLOSE): the connection is reset. -/
  | reset
      (hnone : reply = .None)
      (hrecv : RecvOk net (tcpLocalConfigOf rb deviceMtu key) a p
        (openRx (offRow c) t bts arv .reset false rs.queued none))
      (hstays : TcpLayerReturnsToListen.returnsToListen c = false)
      (hrow : arrive.Conn.reset iR iM eR eM c = ok c' ∧ ColdMaskSound c' ∧
        ∃ (m : U8) (rs' : conn.ReopenState), c' = refusedRow c m rs' ∧
          (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧
          rs'.from_tw = false ∧ rs'.prev_max = seq.CYCLE)
  /-- An <RST> at RCV.NXT or an acceptable SYN on a passively opened row the
  user has not closed (`returns_to_listen`): back to LISTEN. -/
  | toListenPassive
      (hnone : reply = .None)
      (hrecv : RecvOk net (tcpLocalConfigOf rb deviceMtu key) a p
        (openRx (offRow c) t bts arv .toListen false rs.queued none))
      (hpassive : c.opened = .Passive)
      (hrow : ∃ rs' : conn.ReopenState,
        rs'.from_tw = false ∧ rs'.prev_max = seq.CYCLE ∧
        (arv.segment.header.flags.rst = false →
          c' = TcpLayerTopHandshakeSynRecvClassifyEnv.passiveListenRow c rs') ∧
        (arv.segment.header.flags.rst = true →
          ∃ m : U8, c' = TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow c m rs' ∧
            (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧ ColdMaskSound c'))
  /-- An acceptable <ACK> with SEG.ACK = 0: `<SEQ=0><CTL=RST>` answered, the
  row as it was. -/
  | replyRst0
      (hreply : reply = .Reset 0#u32)
      (hrecv : RecvOk net (tcpLocalConfigOf rb deviceMtu key) a p
        (openRx (offRow c) t bts arv .replyRst false rs.queued none))
      (hrow : c' = c)
      (hack : arv.segment.header.flags.ack = true)
      (hrst0 : arv.segment.header.flags.rst = false)
      (hack0 : sg.ack = 0#u32)

private theorem ite_ne_process (b : Bool) :
    (if b = true then RxAction.replyAck else RxAction.dropSilent) ≠ .process := by
  cases b <;> decide

/-- SEG.ACK on the wire is 0 exactly when the native one is. -/
theorem ack_zero_iff (w : U32) : UInt32.ofNat w.val = 0 ↔ w = 0#u32 := by
  have hw : w.val < 4294967296 := by have := w.hBounds; simpa using this
  constructor
  · intro h
    have h' : UInt32.ofNat w.val = UInt32.ofNat 0 := h
    rw [TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hw] at h'
    apply UScalar.eq_of_val_eq
    have z : (0#u32).val = 0 := rfl
    rw [z]
    omega
  · rintro rfl
    rfl

/-- A SYN that passed the first check is acceptable: the zero-window allowance takes no SYN. -/
private theorem synAcceptable {c : conn.Conn B E} {sg : arrive.Seg} {s : Segment} {W ls : U64}
    {isAcc : Bool} {rest : Prop} (hacc : isAcc = rxInWin c s)
    (hzw : zeroWindowAllow c sg W ls = true ↔ rxRcvWnd c = 0 ∧ s.header.flags.syn = false ∧ rest)
    (hgo : isAcc = true ∨ zeroWindowAllow c sg W ls = true)
    (syn : s.header.flags.syn = true) : rxInWin c s = true := by
  rcases hgo with acc | zero
  · rw [← hacc]; exact acc
  · rw [(hzw.mp zero).2.1] at syn; cases syn

theorem classify_unsent (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {c c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : UnsentEnv deviceMtu c a p rs) (room : rxRcvWnd c ≤ rb.val)
    {sg : arrive.Seg} {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {reply : arrive.Reply}
    (t : Nat) (bts : Bytes) (arv : Arrival) (hseg : SegRel sg arv.segment) (ht : t = c.now.val)
    (hrecv : Received net bts (.accept arv.segment))
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hnow : c.now.val < seq.FAR.val) :
    UnsentOutcome deviceMtu iR iM eR eM rb key net c c' a p rs t bts arv sg reply := by
  classical
  obtain ⟨hB, hB2, hW⟩ := env.recv_bounds
  have hst := env.state
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have heff : ∀ act q samp throttled,
      effectiveRcvWnd a p (openRxWithThrottle (offRow c) t bts arv act false q samp throttled) =
        rxRcvWnd c :=
    fun _ _ _ _ => env.eff_wnd _ rfl rfl
  have hv1 : rxVerd (offRow c) arv.segment ≠ .rejectSendAck := rxVerd_off_ne_reject c arv.segment
  have hv2 : rxVerd (offRow c) arv.segment ≠ .dropMissingTs := rxVerd_off_ne_missing c arv.segment
  have hunproc := fun act throttled (hne : act ≠ .process) hact =>
    recvOk_unsent (deviceMtu := deviceMtu) net rb key a p c t bts arv act false throttled rs hrecv env.phase env.syns env.paws
      env.lr_le ht env.rcv env.rcv_next env.windows (env.offered.within (Nat.le_min.mpr ⟨room, env.wnd_bound.trans (by decide)⟩)) hdisc hne (fun hh => by cases hh) hact
  have hrun := unsent_run iR iM eR eM c sg bytes sack sack_len ce reply c' hst env.max_iss env.una_iss
    env.iss_lt hB2 h
  have inWindow : ∀ act throttled,
      synInWindow a p (openRxWithThrottle (offRow c) t bts arv act false rs.queued none throttled) =
        inRange32 (rxRcvNxt c) (rxRcvWnd c) arv.segment.header.seq :=
    fun _ _ => synInWindow_eq a p _ env.windows
  -- A SYN that goes on is before the window of a row that goes back, and is not the opening SYN.
  have pastSyn : ∀ ls : U64, seq.lift_seq c.recv.next sg.seq = ok ls →
      (arv.segment.header.flags.syn = true → rxInWin c arv.segment = true) →
      ((Flags.ofNat sg.flags.val).syn = false ∨
        ls.val < c.recv.next.val ∧ TcpLayerReturnsToListen.returnsToListen c = true) →
      (∀ act throttled, passiveSynRetry a p
        (openRxWithThrottle (offRow c) t bts arv act false rs.queued none throttled) = false) →
      ∀ act throttled, PastSynCheck a p
        (openRxWithThrottle (offRow c) t bts arv act false rs.queued none throttled) := by
    intro ls hls hin goesOn noRetry act throttled
    cases syn : arv.segment.header.flags.syn with
    | false => exact .inl syn
    | true =>
      have old := goesOn.resolve_left (by rw [← hfl, syn]; decide)
      refine .inr ⟨env.relistens_row.trans old.2, noRetry act throttled, (inWindow act throttled).trans ?_⟩
      exact Bool.eq_false_iff.mpr fun inside =>
        absurd ((syn_pos_iff c hseg hB hB2 hW syn (hin syn) ls hls).mpr inside) (by omega)
  cases hrun with
  | rst hr hrep hreset =>
    -- An <RST> (RFC 9293 section 3.10.7.4, second check; RFC 5961 section 3.2).
    have hrs : arv.segment.header.flags.rst = true := by rw [hfl]; exact hr
    obtain ⟨_, a2, a3⟩ := TcpLayerArrive.arrive_reset_eq iR iM eR eM c c' sg.seq hB hB2 hW hreset
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseqeq : arv.segment.header.seq = rxRcvNxt c ↔ sg.seq.val = c.recv.next.val % 4294967296 := by
      rw [hseg.seq, rxRcvNxt, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hsq]
    have hsub : (UInt32.ofNat sg.seq.val - UInt32.ofNat c.recv.next.val) =
        arv.segment.header.seq - rxRcvNxt c := by rw [hseg.seq]; rfl
    by_cases hq : arv.segment.header.seq = rxRcvNxt c
    · -- At RCV.NXT.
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
          ActionOk net (tcpLocalConfigOf rb deviceMtu key) a p (openRx (offRow c) t bts arv act false rs.queued none) :=
        fun act hact => actionOk_sr_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs)
          (by
            intro processed
            have processed : act = .process := processed
            rw [processed] at hact
            split at hact <;> cases hact)
          (sr_rst_at rb key a p _ _ hrs hq hact)
      cases hback : TcpLayerReturnsToListen.returnsToListen c with
      | true =>
        have hrel : relistens a p = true := env.relistens_row.trans hback
        have hop := ((TcpLayerReturnsToListen.returnsToListen_iff c).mp hback).1
        obtain ⟨m, rs', hc1', hm, hr1, hr2⟩ := hpas_c hback
        refine UnsentOutcome.toListenPassive hrep ?_ hop
          ⟨rs', hr1, hr2,
            fun (hh : arv.segment.header.flags.rst = false) => (by rw [hrs] at hh; cases hh),
            fun (_ : arv.segment.header.flags.rst = true) => ⟨m, hc1', hm, hcold⟩⟩
        refine hunproc .toListen false (by decide) (hactOk _ ?_)
        simp [hrel, openRx]
      | false =>
        have hrel : relistens a p = false := env.relistens_row.trans hback
        obtain ⟨m, rs', hc1', hm, hr1, hr2⟩ := hact_c hback
        refine UnsentOutcome.reset hrep ?_ hback ⟨hc1, hcold, m, rs', hc1', hm, hr1, hr2⟩
        refine hunproc .reset false (by decide) (hactOk _ ?_)
        simp [hrel, openRx]
    · have hq' : sg.seq.val ≠ c.recv.next.val % 4294967296 := fun e => hq (hseqeq.mpr e)
      by_cases hw : rstInCurrentWindow 0 (rxRcvWnd c)
          ((arv.segment.header.seq - rxRcvNxt c).toNat : Int)
      · -- In the window, off RCV.NXT: the challenge ACK.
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
        refine UnsentOutcome.nonProc act (!bit) false hrep hact_or (refusesEcn_of_rst hrs).symm
          ?_ hrow (hece.trans (Bool.or_false _)) hreply ?_ ?_
        · refine hunproc act (!bit) (ite_ne_process _) ?_
          refine actionOk_sr_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs)
            (by dsimp only [openRxWithThrottle, openRx, act]; split <;> decide) ?_
          refine synced_rst_challenge rb key a p _ _ hrs hq ?_ (challengeOk_of rb key bit)
          rw [heff]
          exact hw
        · intro held
          have noAck : c1'.incarnation.ack_owed = false := by simpa [bit] using held
          exact ⟨by simp [act, bit, noAck], c1', by rw [← e1]; exact howe, noAck⟩
        · intro rb' k'
          have hel := invalidAckPaceEligible_rst_challenge (deviceMtu := deviceMtu) rb' k' a p
            (openRxWithThrottle (offRow c) t bts arv act false rs.queued none (!bit))
            (Or.inr env.phase) hact_or hrs hq (by rw [heff]; exact hw)
          rw [hel, Bool.true_and]
          have hci : (if c1'.incarnation.ack_owed then { c1' with owes := true } else c1').incarnation.recv_cold.invalid_ack_at =
              c1'.incarnation.recv_cold.invalid_ack_at := by cases c1'.incarnation.ack_owed <;> rfl
          rw [hci, hc1]
          dsimp only
          cases TcpEffect.invalidAckWithinPace c <;> rfl
      · -- Outside the window: dropped.
        have hcc : c' = c := a3 hq' (by rw [hsub]; exact hw)
        rw [hcc]
        refine UnsentOutcome.nonProc .dropSilent false false hrep (Or.inl rfl)
          (refusesEcn_of_rst hrs).symm ?_
          (NonProcRow.owing env.cold env.challenge_le c.ack_owed c.owes id id) rfl
          (fun hh => by cases hh) (fun hh => by cases hh) ?_
        · refine hunproc .dropSilent false (by decide) ?_
          refine actionOk_sr_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs) (by simp [openRxWithThrottle, openRx]) ?_
          refine synced_rst_drop rb key a p _ _ hrs hq ?_ rfl
          rw [heff]; exact hw
        · intro rb' k'
          have hel := invalidAckPaceEligible_rst_drop (deviceMtu := deviceMtu) rb' k' a p
            (openRxWithThrottle (offRow c) t bts arv .dropSilent false rs.queued none false)
            (by simp [openRxWithThrottle, openRx]) hrs (by rw [heff]; exact hw)
          rw [hel]; simp
  | passiveRetry reads checks retry replyNone =>
    obtain ⟨mask, rfl, kept⟩ :=
      heard_of_repeated env.cold (TcpEffect.retry_passive_syn_unsent iR iM eR eM retry)
    have retryInput := TcpEffect.retry_passive_syn_guard iR iM eR eM retry
    let x := openRxWithThrottle (offRow c) t bts arv .dropSilent false rs.queued none false
    have verdict : x.d.verdict = .outsideWindow ∨ x.d.verdict = .accept := by
      change rxVerd (offRow c) arv.segment = _ ∨ rxVerd (offRow c) arv.segment = _
      cases inside : rxInWin c arv.segment <;> simp [rxVerd_off, inside]
    have returns := TcpLayerArrive.ok_inj
      ((TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM c).symm.trans retryInput.listener)
    obtain ⟨listens, original⟩ := env.retry_listener.mp returns
    obtain ⟨peer, recorded, peerSeq⟩ := env.peer_irs
    have lifted : seq.lift_seq c.recv.next sg.seq = ok c.recv.irs := by
      rw [← retryInput.atIrs]
      exact checks.liftSeq
    have rstOff : x.seg.header.flags.rst = false := by
      change arv.segment.header.flags.rst = false
      rw [hfl]
      exact checks_rst checks
    have reader : passiveSynRetry a p x = true :=
      passiveSynRetry_of_native a p x sg hseg hB hB2 lifted recorded peerSeq listens
        original verdict retryInput.flags rstOff
    refine UnsentOutcome.nonProc .dropSilent false _ replyNone (Or.inl rfl)
      (refusal_of_retry hseg reader) ?_ (kept.nonProc env.challenge_le) rfl
      (fun same => nomatch same) (fun same => nomatch same) ?_
    · apply hunproc .dropSilent false (by decide)
      refine actionOk_sr_passive_retry rb key a p x env.phase env.time_wait reader ?_
      change .dropSilent = oowReplyActionOf deviceMtu rb key a p x
      rw [oowReplyActionOf_passive_retry rb key a p x reader]
      simp [env.syns]
    · intro rb' key'
      rw [show invalidAckPaceEligible (tcpLocalConfigOf rb' deviceMtu key') a p x = false from by
        rw [invalidAckPaceEligible_passive_retry (deviceMtu := deviceMtu) rb' key' a p x env.phase (Or.inl rfl) reader]
        simp [env.syns]]
      rfl
  | outside L W isAcc ls hr hL hW' hacc hls hna hnz declined hrep hrow =>
    -- Not acceptable, no zero-window allowance: an ACK is owed unless paced.
    have hrs : arv.segment.header.flags.rst = false := by rw [hfl]; exact hr
    obtain ⟨W', hW'', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW'] at hW''
    have hWe : W = W' := TcpLayerArrive.ok_inj hW''
    rw [← hWe] at hWv
    have hacc_eq : isAcc = rxInWin c arv.segment :=
      acceptable_eq c hseg hB hB2 hW L W isAcc hL hWv hacc
    have hzw_iff := zeroWindowAllow_iff c hseg hB hB2 W ls hWv hls
    have hinw : rxInWin c arv.segment = false := by rw [← hacc_eq]; exact hna
    have hpaced : ∀ (rb' : Usize) (k' : Std.Array U8 32#usize),
        TcpEffect.invalidAckWithinPace c = invalidAckPaced (tcpLocalConfigOf rb' deviceMtu k') a p t :=
      fun rb' k' => TcpLayerTopInv.invalidAckWithinPace_eq_paced_raw env.invalid_ack_sync hnow rb' k' ht
    have hLs := (segLen_eq hseg L hL).1
    rw [← hfl] at hrow
    let pl : U64 := if arv.segment.header.flags.syn then 0#u64 else L
    let oowPaceable : Bool := arv.segment.header.flags.syn ||
      (arv.segment.data.isEmpty && !arv.segment.header.flags.syn && !arv.segment.header.flags.fin)
    have hpl_iff : (pl.val = 0) ↔ oowPaceable = true := paced_length_zero_iff hLs
    let act : RxAction := if oowPaceable && TcpEffect.invalidAckWithinPace c then .dropSilent else .replyAck
    have hact_or : act = .dropSilent ∨ act = .replyAck := by dsimp [act]; split <;> simp
    let x := openRxWithThrottle (offRow c) t bts arv act false rs.queued none false
    obtain ⟨peer, recorded, peerSeq⟩ := env.peer_irs
    have noRetry := passiveSynRetry_of_declined x hseg env.state hB hB2 env.recv_irs_nxt
      env.irs_near hls recorded peerSeq env.retry_listener.mpr declined
    obtain ⟨hnp, hece, hreply, hinv⟩ := oow_nonProc_row env.cold env.challenge_le pl oowPaceable hpl_iff
    rw [hrow]
    refine UnsentOutcome.nonProc act false false hrep hact_or (refusesEcn_of_no_retry noRetry).symm ?_
      hnp (hece.trans (Bool.or_false _)) hreply (fun hh => by cases hh) ?_
    · refine hunproc act false (by dsimp [act]; split <;> decide) ?_
      refine actionOk_sr_outside rb key a p _ env.phase env.time_wait hv1 hv2 hrs
        hinw ?_ ?_
      · rintro ⟨hw0, hsy, hsq, hu⟩
        have : zeroWindowAllow c sg W ls = true := hzw_iff.mpr ⟨hw0, hsy, Or.inl ⟨hsq, Or.inr hu⟩⟩
        rw [hnz] at this; cases this
      · have hwp := hpaced rb key
        change act = oowReplyActionOf deviceMtu rb key a p x
        simp only [oowReplyActionOf, noRetry, Bool.false_and, Bool.false_or]
        simp [x, act, oowPaceableOf, oowPaceable, openRxWithThrottle, openRx,
          env.phase, env.time_wait, hwp]
    · intro rb' k'
      have hzw_f : zeroWindowAllowed (openRxWithThrottle (offRow c) t bts arv act false rs.queued none false) = false := by
        cases hzwB : zeroWindowAllowed (openRxWithThrottle (offRow c) t bts arv act false rs.queued none false)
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
          rw [hnz] at this; cases this
      have hel := invalidAckPaceEligible_oow (deviceMtu := deviceMtu) rb' k' a p
        (openRxWithThrottle (offRow c) t bts arv act false rs.queued none false)
        (Or.inr env.phase) env.time_wait hact_or hrs hv2 hinw hzw_f noRetry
      have hoow_eq : oowPaceableOf a p (openRxWithThrottle (offRow c) t bts arv act false rs.queued none false) =
          oowPaceable := by
        dsimp only [oowPaceableOf, oowPaceable, openRxWithThrottle, openRx]
        rw [env.time_wait]; simp
      rw [hel, hoow_eq]
      exact hinv
  | syn L W isAcc ls hr hL hW' hacc hls hgo hsyn ends declined hrep hrow =>
    -- The SYN check (RFC 9293 section 3.10.7.4, fourth check).
    have hrs : arv.segment.header.flags.rst = false := by rw [hfl]; exact hr
    have hss : arv.segment.header.flags.syn = true := by rw [hfl]; exact hsyn
    obtain ⟨W', hW'', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW'] at hW''
    have hWe : W = W' := TcpLayerArrive.ok_inj hW''
    rw [← hWe] at hWv
    have hacc_eq : isAcc = rxInWin c arv.segment :=
      acceptable_eq c hseg hB hB2 hW L W isAcc hL hWv hacc
    have hzw_iff := zeroWindowAllow_iff c hseg hB hB2 W ls hWv hls
    have hin : rxInWin c arv.segment = true := by
      rcases hgo with hg | hg
      · rw [← hacc_eq]; exact hg
      · obtain ⟨-, hsy, -⟩ := hzw_iff.mp hg
        rw [hss] at hsy; cases hsy
    have hpass : arv.segment.header.flags.rst = true ∨ rxInWin (offRow c) arv.segment = true ∨
        (rxRcvWnd (offRow c) = 0 ∧ arv.segment.header.flags.syn = false ∧
          (arv.segment.header.seq = rxRcvNxt (offRow c) ∨
            (arv.segment.header.flags.ack = true ∧ arv.segment.header.seq = rxRcvNxt (offRow c) + 1))) :=
      Or.inr (Or.inl hin)
    obtain ⟨hpascase, -⟩ := arrive_open_syn_syn_recv_spec iR iM eR eM c sg hst
    cases hback : TcpLayerReturnsToListen.returnsToListen c with
    | true =>
      have hrel : relistens a p = true := env.relistens_row.trans hback
      have hop := ((TcpLayerReturnsToListen.returnsToListen_iff c).mp hback).1
      obtain ⟨rs', hsy2, hr1, hr2⟩ := hpascase hback
      rw [hrow] at hsy2
      have e2 := TcpLayerArrive.ok_inj hsy2
      rw [e2]
      refine UnsentOutcome.toListenPassive hrep ?_ hop
        ⟨rs', hr1, hr2, fun (_ : arv.segment.header.flags.rst = false) => rfl,
          fun (hh : arv.segment.header.flags.rst = true) => by rw [hrs] at hh; cases hh⟩
      obtain ⟨peer, recorded, peerSeq⟩ := env.peer_irs
      have noRetry := passiveSynRetry_of_declined
        (openRxWithThrottle (offRow c) t bts arv .toListen false rs.queued none false) hseg env.state
        hB hB2 env.recv_irs_nxt env.irs_near hls recorded peerSeq env.retry_listener.mpr declined
      exact hunproc .toListen false (by decide)
        (actionOk_sr_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 hpass (by simp [openRxWithThrottle, openRx])
          (sr_syn_listen rb key a p _ _ hrel noRetry hrs hss
            ((inWindow .toListen false).trans ((syn_pos_iff c hseg hB hB2 hW hss hin ls hls).mp
              (Nat.le_of_not_lt fun below => ends ⟨below, hback⟩))) rfl))
    | false =>
      -- The challenge ACK (RFC 5961 section 4.2); no crossing mark, SND.MAX = ISS.
      have hrel : relistens a p = false := env.relistens_row.trans hback
      obtain ⟨cc, hcc1, hmark⟩ := arrive_open_syn_active_run iR iM eR eM c sg hst hback env.iss_lt
      have hsy2 : arrive.Conn.arrive_open_syn iR iM eR eM c sg =
          ok (if cc.incarnation.ack_owed then { cc with owes := true } else cc) := by
        rcases hmark with same | ⟨_, _, _, _, ⟨ack, _, hlo, hhi⟩, _⟩
        · exact same
        · exfalso
          have hl : c.incarnation.send.iss.val < ack.val := hlo
          have hh : ack.val ≤ c.incarnation.send.max.val := hhi
          have hm : c.incarnation.send.max = c.incarnation.send.iss := env.max_iss
          rw [hm] at hh
          omega
      rw [hrow] at hsy2
      have e2 := TcpLayerArrive.ok_inj hsy2
      obtain ⟨c1', howe', sent, ch, hc1, hlim, hint, hle⟩ :=
        TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec iR iM eR eM c
      rw [hcc1] at howe'
      have e3 : cc = c1' := TcpLayerArrive.ok_inj howe'
      rw [e3] at e2
      rw [e2]
      let invAt : U64 := if TcpEffect.invalidAckWithinPace c then c.incarnation.recv_cold.invalid_ack_at else c.now
      obtain ⟨hrow', hece, hreply⟩ := challenge_row env.cold env.challenge_le sent ch invAt hle
      rw [← hc1] at hrow' hece hreply
      let bit := c1'.incarnation.ack_owed
      let act := if bit then RxAction.replyAck else .dropSilent
      have hact_or : act = .dropSilent ∨ act = .replyAck := by dsimp [act]; split <;> simp
      have noRetry : passiveSynRetry a p
          (openRxWithThrottle (offRow c) t bts arv act false rs.queued none (!bit)) = false := by
        simp [passiveSynRetry, hrel]
      refine UnsentOutcome.nonProc act (!bit) false hrep hact_or (refusesEcn_of_no_retry noRetry).symm
        ?_ hrow' (hece.trans (Bool.or_false _)) hreply ?_ ?_
      · refine hunproc act (!bit) (ite_ne_process _) ?_
        refine actionOk_sr_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 hpass
          (by dsimp only [openRxWithThrottle, openRx, act]; split <;> decide) ?_
        exact sr_syn_challenge rb key a p _ _ hrel hrs hss (challengeOk_of rb key bit)
      · intro held
        have noAck : c1'.incarnation.ack_owed = false := by simpa [bit] using held
        exact ⟨by simp [act, bit, noAck], c1', by rw [← e3]; exact hcc1, noAck⟩
      · intro rb' k'
        have hel := invalidAckPaceEligible_syn_challenge (deviceMtu := deviceMtu) rb' k' a p
          (openRxWithThrottle (offRow c) t bts arv act false rs.queued none (!bit))
          (Or.inr env.phase) env.time_wait hact_or hrs hv1 hv2 (Or.inl hin) hss
          hrel
        rw [hel, Bool.true_and]
        have hci : (if c1'.incarnation.ack_owed then { c1' with owes := true } else c1').incarnation.recv_cold.invalid_ack_at =
            invAt := by
          cases hbit : c1'.incarnation.ack_owed <;> (change c1'.incarnation.recv_cold.invalid_ack_at = _; rw [hc1])
        rw [hci]
        dsimp only [invAt]
        cases TcpEffect.invalidAckWithinPace c <;> rfl
  | noAck L W isAcc ls hr hL hW' hacc hls hgo goesOn hack declined hrep hrow =>
    -- No <ACK>: dropped (fifth check).
    have hrs : arv.segment.header.flags.rst = false := by rw [hfl]; exact hr
    have hak : arv.segment.header.flags.ack = false := by rw [hfl]; exact hack
    obtain ⟨W', hW'', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW'] at hW''
    have hWe : W = W' := TcpLayerArrive.ok_inj hW''
    rw [← hWe] at hWv
    have hacc_eq : isAcc = rxInWin c arv.segment :=
      acceptable_eq c hseg hB hB2 hW L W isAcc hL hWv hacc
    have hzw_iff := zeroWindowAllow_iff c hseg hB hB2 W ls hWv hls
    have hpass : arv.segment.header.flags.rst = true ∨ rxInWin (offRow c) arv.segment = true ∨
        (rxRcvWnd (offRow c) = 0 ∧ arv.segment.header.flags.syn = false ∧
          (arv.segment.header.seq = rxRcvNxt (offRow c) ∨
            (arv.segment.header.flags.ack = true ∧ arv.segment.header.seq = rxRcvNxt (offRow c) + 1))) := by
      rcases hgo with hg | hg
      · exact Or.inr (Or.inl (by rw [rxInWin_off, ← hacc_eq]; exact hg))
      · obtain ⟨hw0, hsy, hsq⟩ := hzw_iff.mp hg
        refine Or.inr (Or.inr ⟨hw0, hsy, ?_⟩)
        rcases hsq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h2, h1⟩
    obtain ⟨peer, recorded, peerSeq⟩ := env.peer_irs
    have past := pastSyn ls hls (synAcceptable hacc_eq hzw_iff hgo) goesOn fun act throttled =>
      passiveSynRetry_of_declined (openRxWithThrottle (offRow c) t bts arv act false rs.queued none throttled)
        hseg env.state hB hB2 env.recv_irs_nxt env.irs_near hls recorded peerSeq
        env.retry_listener.mpr declined
    rw [hrow]
    refine UnsentOutcome.nonProc .dropSilent false false hrep (Or.inl rfl)
      (refusesEcn_of_no_retry (past _ _).no_retry).symm ?_
      (NonProcRow.owing env.cold env.challenge_le c.ack_owed c.owes id id) rfl
      (fun hh => by cases hh) (fun hh => by cases hh) ?_
    · refine hunproc .dropSilent false (by decide) ?_
      exact actionOk_sr_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 hpass (by simp [openRxWithThrottle, openRx])
        (sr_no_ack rb key a p _ _ hrs (past _ _) hak rfl)
    · intro rb' k'
      have hpass_zw : (openRxWithThrottle (offRow c) t bts arv .dropSilent false rs.queued none false).d.inWindow = true ∨
          zeroWindowAllowed (openRxWithThrottle (offRow c) t bts arv .dropSilent false rs.queued none false) = true := by
        rcases hgo with hg | hg
        · exact Or.inl (by change rxInWin c arv.segment = true; rw [← hacc_eq]; exact hg)
        · right; unfold zeroWindowAllowed
          obtain ⟨hw0, hsy0, hsq0⟩ := hzw_iff.mp hg
          rcases hsq0 with ⟨h1, ha1 | hu1⟩ | ⟨h1, ha1⟩
          · rw [hak] at ha1; cases ha1
          · simp [openRxWithThrottle, openRx, Rx.seg, hw0, hsy0, h1, hu1]
          · rw [hak] at ha1; cases ha1
      have hel : invalidAckPaceEligible (tcpLocalConfigOf rb' deviceMtu k') a p
          (openRxWithThrottle (offRow c) t bts arv .dropSilent false rs.queued none false) = false := by
        cases syn : arv.segment.header.flags.syn with
        | false =>
          exact invalidAckPaceEligible_no_ack (deviceMtu := deviceMtu) rb' k' a p _
            (by simp [openRxWithThrottle, openRx]) env.time_wait hrs hv1 hv2 hpass_zw syn hak
        | true =>
          have old := goesOn.resolve_left (by rw [← hfl, syn]; decide)
          exact invalidAckPaceEligible_old_syn (deviceMtu := deviceMtu) rb' k' a p _
            (by simp [openRxWithThrottle, openRx]) env.time_wait hrs hv1 hv2 hpass_zw syn
            (env.relistens_row.trans old.2) (past _ _).no_retry
      rw [hel]; simp
  | ack L W isAcc ls hr hL hW' hacc hls hgo goesOn hack hrun =>
    -- An <ACK>: the fifth check against SND.UNA = SND.NXT = 0.
    have hrs : arv.segment.header.flags.rst = false := by rw [hfl]; exact hr
    have hak : arv.segment.header.flags.ack = true := by rw [hfl]; exact hack
    obtain ⟨W', hW'', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW'] at hW''
    have hWe : W = W' := TcpLayerArrive.ok_inj hW''
    rw [← hWe] at hWv
    have hacc_eq : isAcc = rxInWin c arv.segment :=
      acceptable_eq c hseg hB hB2 hW L W isAcc hL hWv hacc
    have hzw_iff := zeroWindowAllow_iff c hseg hB hB2 W ls hWv hls
    have hpass : arv.segment.header.flags.rst = true ∨ rxInWin (offRow c) arv.segment = true ∨
        (rxRcvWnd (offRow c) = 0 ∧ arv.segment.header.flags.syn = false ∧
          (arv.segment.header.seq = rxRcvNxt (offRow c) ∨
            (arv.segment.header.flags.ack = true ∧ arv.segment.header.seq = rxRcvNxt (offRow c) + 1))) := by
      rcases hgo with hg | hg
      · exact Or.inr (Or.inl (by rw [rxInWin_off, ← hacc_eq]; exact hg))
      · obtain ⟨hw0, hsy, hsq⟩ := hzw_iff.mp hg
        refine Or.inr (Or.inr ⟨hw0, hsy, ?_⟩)
        rcases hsq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h2, h1⟩
    have past := pastSyn ls hls (synAcceptable hacc_eq hzw_iff hgo) goesOn fun act throttled => by
      simp [passiveSynRetry, openRxWithThrottle, openRx, Rx.seg, hak]
    have hspec := fun act =>
      syncedActionOk_unsent_ack (deviceMtu := deviceMtu) rb key a p (openRx (offRow c) t bts arv act false rs.queued none) act
        env.phase env.syns hrs (past act false) hak
    have hackw : arv.segment.header.ack = 0 ↔ sg.ack = 0#u32 := by
      rw [hseg.ack]; exact ack_zero_iff sg.ack
    rw [ack_before_syn_ack_eq] at hrun
    by_cases h0 : sg.ack = 0#u32
    · simp only [h0, eq_self_iff_true, ↓reduceIte] at hrun
      obtain ⟨hrep, hrow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun)
      have hx0 : arv.segment.header.ack = 0 := hackw.mpr h0
      refine UnsentOutcome.replyRst0 hrep.symm ?_ hrow.symm hak hrs h0
      refine hunproc .replyRst false (by decide) ?_
      refine actionOk_sr_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 hpass (by simp [openRxWithThrottle, openRx]) ?_
      refine (hspec .replyRst).mpr ?_
      show RxAction.replyRst = if arv.segment.header.ack = 0 then .replyRst else .replyAck
      simp [hx0]
    · simp only [h0, ↓reduceIte] at hrun
      obtain ⟨hrep, hrow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun)
      have hx0 : ¬ arv.segment.header.ack = 0 := fun e => h0 (hackw.mp e)
      rw [← hrow]
      refine UnsentOutcome.nonProc .replyAck false false hrep.symm (Or.inr rfl)
        (refusesEcn_of_ack hak).symm ?_
        (NonProcRow.owing env.cold env.challenge_le true true (fun _ => rfl) (fun _ => rfl))
        rfl (fun _ => ⟨rfl, rfl⟩) (fun hh => by cases hh) ?_
      · refine hunproc .replyAck false (by decide) ?_
        refine actionOk_sr_synced_unprocessed rb key a p _ env.phase env.time_wait hv1 hv2 hpass (by simp [openRxWithThrottle, openRx]) ?_
        refine (hspec .replyAck).mpr ?_
        show RxAction.replyAck = if arv.segment.header.ack = 0 then .replyRst else .replyAck
        simp [hx0]
      · intro rb' k'
        have hpass_zw : (openRxWithThrottle (offRow c) t bts arv .replyAck false rs.queued none false).d.inWindow = true ∨
            zeroWindowAllowed (openRxWithThrottle (offRow c) t bts arv .replyAck false rs.queued none false) = true := by
          rcases hpass with hr0 | hiw | ⟨hw0, hsy0, hsq0⟩
          · rw [hrs] at hr0; cases hr0
          · exact Or.inl hiw
          · right; unfold zeroWindowAllowed
            rcases hsq0 with h1 | ⟨_, h1⟩ <;> simp [openRxWithThrottle, openRx, Rx.seg, hw0, hsy0, h1, hak]
        have hel : invalidAckPaceEligible (tcpLocalConfigOf rb' deviceMtu k') a p
            (openRxWithThrottle (offRow c) t bts arv .replyAck false rs.queued none false) = false := by
          cases syn : arv.segment.header.flags.syn with
          | false =>
            exact invalidAckPaceEligible_unsent_ack (deviceMtu := deviceMtu) rb' k' a p _
              (by simp [openRxWithThrottle, openRx]) env.time_wait hrs hv1 hv2 hpass_zw syn hak env.syns
          | true =>
            have old := goesOn.resolve_left (by rw [← hfl, syn]; decide)
            exact invalidAckPaceEligible_old_syn (deviceMtu := deviceMtu) rb' k' a p _
              (by simp [openRxWithThrottle, openRx]) env.time_wait hrs hv1 hv2 hpass_zw syn
              (env.relistens_row.trans old.2) (past _ _).no_retry
        rw [hel]; simp

#print axioms ack_zero_iff
#print axioms classify_unsent

end TcpLayerTopHandshakeSynRecvUnsentClassify
