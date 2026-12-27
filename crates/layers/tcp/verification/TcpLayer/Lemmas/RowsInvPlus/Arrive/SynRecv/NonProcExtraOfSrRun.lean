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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Ack
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.KeepsAwaited.GeneralKeepsAwaited
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.RowRecordsSynRecvNonProc
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.ArriveReset

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx rstTx)
open TcpLayerTopHandshakeSynRecvRstObs (QuietRst quietRst_rstTx rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynRecv

open TcpLayerArrive (ok_inj bind_ok_inv)

section NonProcNativeExtra

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- Extract `NonProcExtra` directly from a sent `SYN-RECEIVED` `Outcome.nonProc`
and the native `arrive_open_general_with` run. -/
theorem nonProcExtra_of_sr_run {M : Type}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {rb : Usize} {key : Std.Array U8 32#usize} {net : Network}
    {c c' : conn.Conn B E} {a : Agreed} {tr : List (Entry M)} {rs : ReceiveState}
    {t : Nat} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {act : RxAction} {ceHon throttled : Bool} (m : RecvMore)
    (env : SynRecvEnv deviceMtu lwB lwE c a (proj tr) rs)
    (sendRing : RingWf lwB c.send_buffer)
    (hflightWf : PlanningFlightWf lwE c) (board : TcpLayerSackInv.SackBoardInv lwE c)
    (cong : CongestionWf c.congestion c.cc.cubic)
    (rttConfig : (RttProofs.config c.rtt_config).Valid) (rtt : (RttProofs.tcp c.rtt).Bounded)
    (hseg : SegRel sg arv.segment) (ht : t = c.now.val)
    (hsent : c.send.iss.val < c.send.max.val)
    (hwin0 : c.incarnation.challenge.window_ms.val ≤ c.now.val)
    (hcnt0 : ∀ (rb0 : Usize) (k0 : Std.Array U8 32#usize),
      c.incarnation.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb0 deviceMtu k0) a tr
          c.incarnation.challenge.window_ms.val)
    (hgen : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (.None, c'))
    (hact : act = .dropSilent ∨ act = .replyAck)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hrecv : act = .dropSilent → RecvOk net (tcpLocalConfigOf rb deviceMtu key) a (proj tr)
      (openRxWithThrottle c t bts arv act ceHon rs.queued none throttled))
    (hstate' : c'.state = c.state)
    (hwithheld : throttled = true → act = .dropSilent ∧ ceHon = false ∧
      ∃ challenged, conn.Conn.owe_challenge_ack iR iM eR eM c = ok challenged ∧
        challenged.incarnation.ack_owed = false) :
    NonProcExtra deviceMtu c c' a tr
      (openRxWithThrottle c t bts arv act ceHon rs.queued none throttled) m := by
  let x := openRxWithThrottle c t bts arv act ceHon rs.queued none throttled
  have hst := env.state
  have hB : 4294967296 ≤ c.recv.next.val := by
    have h1 := env.recv_cycle; have h2 := env.recv_irs_nxt
    have hc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    omega
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have h3 := env.recv_nxt_lim; have hl : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
    omega
  have hW : c.recv.edge.val - c.recv.next.val ≤ 1073741824 := env.recv_win
  have hU2 : c.send.una.val < 2 ^ 62 := by
    have h1 := env.send_una_nxt; have h2 := env.send_nxt_max; have h3 := env.send_max_lim
    have hl : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
    omega
  have hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false :=
    TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inr (fun e =>
      Nat.ne_of_gt hsent (congrArg UScalar.val e)))
  have hntw : c.state ≠ .TimeWait := by rw [hst]; nofun
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hact_of_avail : TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c = true →
      x.seg.header.flags.rst = true → x.seg.header.seq ≠ rxRcvNxt c →
      rstInCurrentWindow 0 (rxRcvWnd c) ((x.seg.header.seq - rxRcvNxt c).toNat : Int) →
      act = .replyAck := by
    intro havail hrs hneq hrw
    have hthrF : throttled = false := by
      cases hth : throttled with
      | false => rfl
      | true =>
        obtain ⟨_, _, chd, hchd, hnoAck⟩ := hwithheld hth
        obtain ⟨res, hrd, _, _, hfr, _, _, _, hsentAv, _, _⟩ :=
          TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec iR iM eR eM c
        obtain rfl := ok_inj (hchd.symm.trans hrd)
        rw [hfr, hsentAv, havail] at hnoAck
        simp at hnoAck
    rcases hact with rfl | rfl
    · exfalso
      have heff_w : effectiveRcvWnd a (proj tr) x = rxRcvWnd c := env.eff_wnd _ rfl rfl
      have hv1 : x.d.verdict ≠ .rejectSendAck := by
        show rxVerd c arv.segment ≠ .rejectSendAck
        have hr : arv.segment.header.flags.rst = true := hrs
        simp [rxVerd, rxPawsRej, hr]
        split <;> nofun
      have hv2 : x.d.verdict ≠ .dropMissingTs := rxVerd_ne_dropMissingTs c arv.segment
      have haok := syncedAction_of_admitted (hrecv rfl) hdisc env.phase env.time_wait hv1 hv2 (.inl hrs)
      have hn : x.d.rcvNxt = rxRcvNxt c := rfl
      have ht0 : x.d.throttled = false := hthrF
      have ha0 : x.d.action = .dropSilent := rfl
      change SyncedActionOk (tcpLocalConfigOf rb deviceMtu key) a (proj tr) x x.d.action at haok
      have outside : rxRcvWnd c ≤ (x.seg.header.seq - rxRcvNxt c).toNat := by
        simpa [SyncedActionOk, hrs, hn, hneq, heff_w, tcpLocalConfigOf, ChallengeOk, ht0, ha0] using haok
      have inside := hrw.2
      omega
    · rfl
  by_cases hr : (Flags.ofNat sg.flags.val).rst = true
  · have hrs : arv.segment.header.flags.rst = true := by rw [hfl]; exact hr
    obtain ⟨_, hreset⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_rst iR iM eR eM c sg bytes
      sack sack_len ce .None c' hgen hr
    obtain ⟨_, a2, a3⟩ := TcpLayerArrive.arrive_reset_eq iR iM eR eM c c' sg.seq hB hB2 hW hreset
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseqeq : arv.segment.header.seq = rxRcvNxt c ↔ sg.seq.val = c.recv.next.val % 4294967296 := by
      rw [hseg.seq, rxRcvNxt, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hsq]
    have hsub : (UInt32.ofNat sg.seq.val - UInt32.ofNat c.recv.next.val) =
        arv.segment.header.seq - rxRcvNxt c := by rw [hseg.seq]; rfl
    by_cases hq : arv.segment.header.seq = rxRcvNxt c
    · exfalso
      have hq' : sg.seq.val = c.recv.next.val % 4294967296 := hseqeq.mp hq
      obtain ⟨pos, hpos, hposv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hB2)
      have hpn : pos = c.recv.next := UScalar.eq_of_val_eq (by
        rw [hposv]; exact (TcpLayerAcceptable.at_next _ _ hB hsq).mpr hq')
      have hc1 : arrive.Conn.reset iR iM eR eM c = ok c' := by
        match (TcpEffect.arrive_reset_effect iR iM eR eM c sg.seq c').mp hreset with
        | .reset _ reset_ok => exact reset_ok
        | .challenge_not_owed lift_ok not_next .. =>
          rw [hpos] at lift_ok; exact absurd ((ok_inj lift_ok).symm.trans hpn) not_next
        | .challenge_owed lift_ok not_next .. =>
          rw [hpos] at lift_ok; exact absurd ((ok_inj lift_ok).symm.trans hpn) not_next
        | .out_of_window lift_ok not_next .. =>
          rw [hpos] at lift_ok; exact absurd ((ok_inj lift_ok).symm.trans hpn) not_next
      obtain ⟨_, hpas_c, hact_c⟩ :=
        TcpLayerTopHandshakeSynRecvClassifyAck.reset_syn_recv_spec iR iM eR eM c c' hst hc1
      have hst' : c'.state = .SynReceived := hstate'.trans hst
      cases hop : TcpLayerReturnsToListen.returnsToListen c with
      | true =>
        obtain ⟨mask, rs, hc1', _, _, _⟩ := hpas_c hop
        rw [hc1'] at hst'
        by_cases hqueued : UScalar.cast .U64 c.send_buffer.len > 0#u64 <;>
          simp [passiveResetRow, hqueued, listenRow] at hst'
      | false =>
        obtain ⟨_, _, hc1', _, _, _⟩ := hact_c hop
        rw [hc1'] at hst'; cases hst'
    · have hq' : sg.seq.val ≠ c.recv.next.val % 4294967296 := fun e => hq (hseqeq.mpr e)
      by_cases hw : rstInCurrentWindow 0 (rxRcvWnd c)
          ((arv.segment.header.seq - rxRcvNxt c).toNat : Int)
      · obtain ⟨c1, howe, rfl⟩ := a2 hq' (by rw [hsub]; exact hw)
        have hv1 : x.d.verdict ≠ .rejectSendAck := by
          show rxVerd c arv.segment ≠ .rejectSendAck
          simp [rxVerd, rxPawsRej, hrs]
          split <;> nofun
        have hv2 : x.d.verdict ≠ .dropMissingTs := rxVerd_ne_dropMissingTs c arv.segment
        exact nonProcExtra_of_challenge_owe howe ht hwin0 hcnt0 (fun hav rb0 k0 =>
          challengeAnswered_sr_rst rb0 k0 env.phase
            (hact_of_avail hav hrs hq hw) hv1 hv2 hrs)
      · obtain rfl := a3 hq' (by rw [hsub]; exact hw)
        exact ⟨rfl, Or.inl rfl⟩
  · have hr' : (Flags.ofNat sg.flags.val).rst = false := Bool.eq_false_iff.mpr hr
    have hrs : arv.segment.header.flags.rst = false := by rw [hfl]; exact hr'
    obtain ⟨reads, checks, retry | ordinary⟩ :=
      TcpLayerTopDataGeneralOpenBranch.aogw_checks_or_retry iR iM eR eM c sg bytes sack sack_len ce
        .None c' hgen hr' hunsent
    · have sent := ok_inj (checks.synAckUnsent.symm.trans hunsent)
      have handled := retry
      rw [sent] at handled
      rw [TcpEffect.retry_passive_syn_sent iR iM eR eM handled]
      cases TcpEffect.invalidAckWithinPace c <;> exact ⟨rfl, Or.inl rfl⟩
    · have noRetry : ∀ r, TcpEffect.OpenChecks iR iM eR eM c sg r →
          arrive.Conn.retry_passive_syn iR iM eR eM c sg r.lifted r.pawsHit r.unsent ≠
            ok (some .None, c') := fun r checks' retry => by
        rw [ok_inj (checks'.liftSeq.symm.trans checks.liftSeq),
          ok_inj (checks'.synAckUnsent.symm.trans checks.synAckUnsent),
          (TcpLayerTopDataGeneralOpenBranch.checks_paws_hit checks' hunsent).trans
            (TcpLayerTopDataGeneralOpenBranch.checks_paws_hit checks hunsent).symm] at retry
        cases ok_inj (ordinary.1.symm.trans retry)
      obtain ⟨unsent, L, paws, W, isAcc, ls, syn, ack, urg⟩ := reads
      have hL : arrive.segment_length sg = ok L := checks.segmentLength
      have hW' : conn.Conn.receive_window iR iM eR eM c = ok W := checks.receiveWindow
      have hacc : arrive.acceptable c.recv.next W sg.seq L = ok isAcc := checks.acceptable
      have hls : seq.lift_seq c.recv.next sg.seq = ok ls := checks.liftSeq
      obtain ⟨declined, hpaws_case, hout_case⟩ := ordinary
      obtain ⟨W', hW'', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
      obtain rfl := ok_inj (hW'.symm.trans hW'')
      have hacc_eq : isAcc = rxInWin c arv.segment :=
        TcpLayerTopDataGeneralRxBridge.acceptable_eq c hseg hB hB2 hW L W isAcc hL hWv hacc
      have hzw_iff := TcpLayerTopDataGeneralRxBridge.zeroWindowAllow_iff c hseg hB hB2 W ls hWv hls
      have hprej := TcpLayerTopDataGeneralRxBridge.pawsRejects_eq c hseg
      by_cases hp : TcpLayerTopDataGeneralOpenBranch.pawsRejects c sg = true
      · obtain ⟨_, rfl⟩ := hpaws_case hp
        exact ⟨by dsimp only [conn.Conn.ecn]; rw [TcpEffect.oowAckRow_frame],
          Or.inl (by dsimp only [conn.Conn.challenge]; rw [TcpEffect.oowAckRow_frame])⟩
      · have hp' : TcpLayerTopDataGeneralOpenBranch.pawsRejects c sg = false := Bool.eq_false_iff.mpr hp
        have hrej : rxPawsRej c arv.segment = false := by rw [← hprej]; exact hp'
        have hv1 : x.d.verdict ≠ .rejectSendAck := by
          show rxVerd c arv.segment ≠ .rejectSendAck
          unfold rxVerd; rw [hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> nofun
        have hv2 : x.d.verdict ≠ .dropMissingTs := rxVerd_ne_dropMissingTs c arv.segment
        by_cases hgo : isAcc = true ∨ TcpLayerTopDataGeneralOpenBranch.zeroWindowAllow c sg W ls = true
        · have hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg := by
            refine ⟨hp', fun L' W'' isAcc' ls' hL' hW''' hacc' hls' => ?_⟩
            obtain rfl := ok_inj (hL.symm.trans hL')
            obtain rfl := ok_inj (hW'.symm.trans hW''')
            obtain rfl := ok_inj (hacc.symm.trans hacc')
            obtain rfl := ok_inj (hls.symm.trans hls')
            exact hgo
          by_cases ends : (Flags.ofNat sg.flags.val).syn = true ∧
              ¬(ls.val < c.recv.next.val ∧ TcpLayerReturnsToListen.returnsToListen c = true)
          · obtain ⟨hsyn, notOld⟩ := ends
            have hss : arv.segment.header.flags.syn = true := by rw [hfl]; exact hsyn
            have hin : rxInWin c arv.segment = true := by
              rcases hgo with hg | hg
              · rw [← hacc_eq]; exact hg
              · obtain ⟨-, hsy0, -⟩ := hzw_iff.mp hg; rw [hss] at hsy0; cases hsy0
            obtain ⟨_, hsy1⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_syn_handled iR iM eR eM c sg
              bytes sack sack_len ce .None c' hgen hr' hpass
              (fun r checks' => Bool.of_not_eq_false fun goesOn => by
                obtain ⟨below, -, back⟩ := (TcpEffect.OpenReads.synEnds_false_iff
                  ((TcpLayerTopDataGeneralOpenBranch.checks_syn checks').trans hsyn)).mp goesOn
                rw [ok_inj (checks'.liftSeq.symm.trans hls)] at below
                exact notOld ⟨below, back⟩) noRetry
            obtain ⟨hpascase, _⟩ :=
              TcpLayerTopHandshakeSynRecvClassifyAck.arrive_open_syn_syn_recv_spec iR iM eR eM c sg hst
            have hst' : c'.state = .SynReceived := hstate'.trans hst
            cases hop : TcpLayerReturnsToListen.returnsToListen c with
            | true =>
              exfalso
              obtain ⟨_, hsy2, _, _⟩ := hpascase hop
              obtain rfl := ok_inj (hsy1.symm.trans hsy2)
              cases hst'
            | false =>
              have stays : relistens a (proj tr) = false := by
                exact env.relistens_row.trans hop
              have hI : c.incarnation.send.iss.val < 2 ^ 62 := by rw [← env.una_iss]; exact hU2
              obtain ⟨cc, hcc1, hmark⟩ :=
                TcpLayerTopHandshakeSynRecvClassifyAck.arrive_open_syn_active_run iR iM eR eM c sg hst hop hI
              have hrec : TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c = true →
                  ∀ (rb0 : Usize) (k0 : Std.Array U8 32#usize),
                    challengeAnswered (tcpLocalConfigOf rb0 deviceMtu k0) a (proj tr) x = true := by
                intro hav rb0 k0
                have hact_eq : act = .replyAck := by
                  have hthrF : throttled = false := by
                    cases hth : throttled with
                    | false => rfl
                    | true =>
                      obtain ⟨_, _, chd, hchd, hnoAck⟩ := hwithheld hth
                      obtain ⟨res, hrd, _, _, hfr, _, _, _, hsentAv, _, _⟩ :=
                        TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec iR iM eR eM c
                      obtain rfl := ok_inj (hchd.symm.trans hrd)
                      rw [hfr, hsentAv, hav] at hnoAck; simp at hnoAck
                  rcases hact with rfl | rfl
                  · exfalso
                    have hx : x.seg.header.flags.syn = true := hss
                    have hrst : x.seg.header.flags.rst = false := hrs
                    have hin' : x.d.inWindow = true := hin
                    have haok := syncedAction_of_admitted (hrecv rfl) hdisc env.phase env.time_wait
                      hv1 hv2 (.inr hin')
                    have ht0 : x.d.throttled = false := hthrF
                    have ha0 : x.d.action = .dropSilent := rfl
                    change SyncedActionOk (tcpLocalConfigOf rb deviceMtu key) a (proj tr) x x.d.action at haok
                    simp [SyncedActionOk, hrst, hx, stays, tcpLocalConfigOf, ChallengeOk, ht0, ha0] at haok
                  · rfl
                exact challengeAnswered_sr_syn rb0 k0 env.phase stays hact_eq hv1 hv2 hrs hss
              rcases hmark with hsy2 | ⟨owedAck, -, -, -, -, hsy2⟩
              · obtain rfl := ok_inj (hsy1.symm.trans hsy2)
                exact nonProcExtra_of_challenge_owe hcc1 ht hwin0 hcnt0 hrec
              · -- the run marked the crossing SYN,ACK: it owed the challenge ACK and set the
                -- marker, which the extra facts do not read
                obtain rfl := ok_inj (hsy1.symm.trans hsy2)
                have E := nonProcExtra_of_challenge_owe (m := m) hcc1 ht hwin0 hcnt0 hrec
                have hak : cc.incarnation.ack_owed = true := owedAck
                simp only [hak, ↓reduceIte] at E
                exact E
          · have hpost : TcpLayerTopDataGeneralOpenBranch.PostSyn iR iM eR eM c sg c := by
              cases syn : (Flags.ofNat sg.flags.val).syn with
              | false => exact TcpLayerTopDataGeneralOpenBranch.post_syn_of_no_syn iR iM eR eM c sg syn
              | true =>
                have old := Classical.not_not.mp fun notOld => ends ⟨syn, notOld⟩
                refine ⟨fun r checks' => ⟨(TcpEffect.OpenReads.synEnds_false_iff
                  ((TcpLayerTopDataGeneralOpenBranch.checks_syn checks').trans syn)).mpr
                  ⟨by rw [ok_inj (checks'.liftSeq.symm.trans hls)]; exact old.1, hst, old.2⟩, ?_⟩, rfl⟩
                rw [ok_inj (checks'.liftSeq.symm.trans hls),
                  ok_inj (checks'.synAckUnsent.symm.trans checks.synAckUnsent),
                  (TcpLayerTopDataGeneralOpenBranch.checks_paws_hit checks' hunsent).trans
                    (TcpLayerTopDataGeneralOpenBranch.checks_paws_hit checks hunsent).symm]
                exact declined
            by_cases hack : (Flags.ofNat sg.flags.val).ack = true
            · obtain ⟨step, c2, hstep, hng, hgo_txt⟩ :=
                TcpLayerTopDataGeneralOpenBranch.aogw_ack_with_text iR iM eR eM c sg bytes sack sack_len ce
                  .None c' c hgen hr' hunsent hpass hpost hack
              have hsh : c.agreed.send_shift.val ≤ 14 := env.send_shift
              obtain ⟨ack, _, hout, hrst_a, hproc⟩ :=
                TcpLayerTopHandshakeSynRecvClassifyAck.arrive_ack_with_syn_recv_spec
                  iR iM eR eM c sg sack sack_len hst hU2 hB2 hsh
              by_cases hrange : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack.val ∧
                  ack.val ≤ c.incarnation.send.max.val
              · by_cases hpast : c.incarnation.send.una.val < ack.val
                · exfalso
                  obtain ⟨w, mw, wl1, cm, _, _, _, _, hmask, heq⟩ := hproc hrange.1 hrange.2 hpast
                  rw [heq] at hstep
                  let opened := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow c w mw wl1 ack cm
                  have hOpened := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
                  have hOpenedState : opened.state ≠ .SynReceived := by
                    rcases hOpened with he | hf
                    · rw [he]; exact conn.State.noConfusion
                    · rw [hf]; exact conn.State.noConfusion
                  have hState := (TcpLayerTopHandshakeSynRecvKeepsAwaited.accept_ack_keeps
                    iR iM eR eM opened c2 sg sack sack_len ack step hstep).2 hOpenedState
                  have hst' : c'.state = .SynReceived :=
                    hstate'.trans hst
                  by_cases hg0 : step = .Go
                  · have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
                      change c.send.max.val - c.send.una.val < _
                      apply env.send_span.trans_lt
                      simp only [UScalarTy.numBits]
                      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
                    obtain ⟨step', next, run, receipt⟩ :=
                      TcpLayerTopCloseArriveAckSyncSpec.accept_ack_after_syn_spec iR iM eR eM lwB lwE
                        opened sg sack sack_len ack hpast hrange.2 hOpened hmask sendRing (hflightWf.frame rfl rfl rfl rfl rfl) board
                        env.send_cycle env.send_iss_una env.send_max_lim env.recv_nxt_lim hsh cong rttConfig rtt flight
                    have same := Prod.mk.inj (ok_inj (run.symm.trans hstep))
                    have hRecvBound : c2.recv.next.val < seq.LIMIT.val := by
                      rw [← same.2, (receipt (same.1.trans hg0)).2.1]
                      exact env.recv_nxt_lim
                    obtain ⟨_, _, textInput, textOutput, hText, _, _, _, hEntered, hOutState, _⟩ := hgo_txt hg0
                    have hInputState : textInput.state ≠ .SynReceived := by
                      rw [(hEntered hRecvBound).2.2.2.2.1]
                      exact hState
                    have hTextState := (TcpLayerTopHandshakeSynRecvKeepsAwaited.arrive_text_keeps
                      iR iM eR eM textInput textOutput sg bytes hInputState hText).2 hInputState
                    exact hTextState (hOutState.symm.trans hst')
                  · obtain ⟨_, hstop⟩ := hng hg0
                    rw [hstop] at hst'
                    exact hState hst'
                · exfalso
                  have hrst_eq := hrst_a (TcpEffect.AckInside.of_window_unacked env.una_iss hrange.1 hrange.2)
                    (Nat.le_of_not_gt hpast)
                  rw [hrst_eq] at hstep
                  obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hstep)
                  obtain ⟨hrep_eq, _⟩ := hng nofun
                  simp [TcpLayerTopDataGeneralOpenBranch.stepReply] at hrep_eq
              · have hout_eq := hout (TcpEffect.not_inside_of_window_out (by omega))
                rw [hout_eq] at hstep
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hstep)
                obtain ⟨_, rfl⟩ := hng nofun
                exact ⟨by dsimp only [conn.Conn.ecn]; rw [TcpEffect.dropBadAckRow_frame],
                  Or.inl (by dsimp only [conn.Conn.challenge]; rw [TcpEffect.dropBadAckRow_frame])⟩
            · have hack' : (Flags.ofNat sg.flags.val).ack = false := Bool.eq_false_iff.mpr hack
              obtain ⟨_, rfl⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_no_ack iR iM eR eM c sg bytes
                sack sack_len ce .None c' c hgen hr' hpass hpost hack'
              exact ⟨rfl, Or.inl rfl⟩
        · have hgo' : isAcc = false ∧ TcpLayerTopDataGeneralOpenBranch.zeroWindowAllow c sg W ls = false :=
            ⟨Bool.eq_false_iff.mpr (fun h0 => hgo (Or.inl h0)),
             Bool.eq_false_iff.mpr (fun h0 => hgo (Or.inr h0))⟩
          obtain ⟨_, crossed, hcrossed, htwa⟩ := hout_case hp' hgo'.1 hgo'.2
          let challenge : conn.Conn B E := TcpEffect.oowAckRow c
            (if ((Flags.ofNat sg.flags.val).syn && TcpEffect.isSyncedNonTw c.incarnation.state) = true then 0#u64 else L)
          have hch_frame := TcpEffect.oowAckRow_frame c
            (if ((Flags.ofNat sg.flags.val).syn && TcpEffect.isSyncedNonTw c.incarnation.state) = true then 0#u64 else L)
          change challenge = _ at hch_frame
          by_cases quiet : crossed = challenge
          · rw [quiet] at htwa
            have hB2_ch : challenge.recv.next.val < 2 ^ 62 := by
              change challenge.incarnation.recv.next.val < 2 ^ 62; rw [hch_frame]; exact hB2
            obtain ⟨-, htw2⟩ := TcpLayerArrive.time_wait_again_eq iR iM eR eM challenge c'
              sg.flags sg.seq sg.text hB2_ch htwa
            rw [htw2 (fun hh => hntw (by have h1 := hh.1; rw [hch_frame] at h1; exact h1))]
            exact ⟨by change challenge.incarnation.ecn.ece_owed = _; rw [hch_frame],
              Or.inl (by change challenge.incarnation.challenge = _; rw [hch_frame])⟩
          · have mask : sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) := by
              by_contra missing; simp only [missing, ↓reduceIte] at hcrossed
              exact quiet (ok_inj hcrossed).symm
            simp only [mask, ↓reduceIte] at hcrossed
            have bound : challenge.incarnation.send.iss.val < 2 ^ 62 := by
              rw [hch_frame]; change c.send.iss.val < 2 ^ 62; rw [← env.una_iss]; exact hU2
            obtain ⟨observed, run, guard⟩ :=
              TcpLayerArrive.crossing_arrived_run iR iM eR eM challenge sg bound
            obtain rfl := ok_inj (run.symm.trans hcrossed)
            rcases guard with unchanged | ⟨_, _, _, _, _, _, _, shape⟩
            · exact (quiet unchanged).elim
            have recvBound : observed.recv.next.val < 2 ^ 62 := by
              rw [shape]; change challenge.incarnation.recv.next.val < 2 ^ 62; rw [hch_frame]; exact hB2
            obtain ⟨_, unchanged⟩ := TcpLayerArrive.time_wait_again_eq iR iM eR eM
              observed c' sg.flags sg.seq sg.text recvBound htwa
            rw [unchanged (fun rejected => hntw (by
              have hst := rejected.1
              rw [shape] at hst
              change challenge.incarnation.state = _ at hst
              rw [hch_frame] at hst; exact hst)), shape]
            exact ⟨by change challenge.incarnation.ecn.ece_owed = _; rw [hch_frame],
              Or.inl (by change challenge.incarnation.challenge = _; rw [hch_frame])⟩

end NonProcNativeExtra

#print axioms nonProcExtra_of_sr_run
end TcpLayerTopRowsInvPlusArriveSynRecv
