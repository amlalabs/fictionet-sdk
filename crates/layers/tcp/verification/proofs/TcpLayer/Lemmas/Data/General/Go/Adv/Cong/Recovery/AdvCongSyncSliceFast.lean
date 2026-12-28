import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncOfAckViewCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvFastCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvPrevLossFull
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvanceUnaInnerFast
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.SameAckCongSyncSliceThird
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.Base
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvCongCc

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerTopDataGeneralGoAdvCong

section FastInner

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)

open TcpLayerTopDataGeneralGoReactCong (RoundKeep ep_round_ack_round ingest_sack_blocks_round)

/-- The native advancing ACK either preserves an active epoch with its window
or returns the CUBIC new-ACK call that produced that epoch. -/
theorem adv_active_epoch (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (recvLimit : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    (issued : c.send.iss.val < c.send.una.val)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (advances : c.send.una.val < ack.val) (within : ack.val ≤ c.send.max.val)
    (cold : ColdMaskSound c)
    (old : c.cc.cubic.epoch_active = true →
      c.settings.algorithm = .Cubic ∧ c.congestion.recovery ≠ .Fast)
    (sum : c.congestion.recovery = .Fast → ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64)
    (active : c2.cc.cubic.epoch_active = true) :
    c.congestion.recovery ≠ .Fast ∧ c2.congestion.recovery ≠ .Fast ∧
      ((TcpLayerCubic.EpochKept c.cc.cubic c2.cc.cubic ∧
          c2.congestion.cwnd = c.congestion.cwnd) ∨
        ∃ acked, c.settings.algorithm = .Cubic ∧ acked.val ≤ ack.val - c.send.una.val ∧
          CubicCall c.congestion c.cc.cubic acked c2.congestion c2.cc.cubic) := by
  have nonFast : c.congestion.recovery ≠ .Fast := by
    intro fast
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, epoch, -⟩ :=
      adv_ack_fast_cases lwE hsacked hlim hwfc notSynReceived notTimeWait
        issued go lifted advances within fast cold (sum fast)
    exact (old (epoch active)).2 fast
  refine ⟨nonFast, ?_⟩
  have oldAlgorithm : c.cc.cubic.epoch_active = true → c.settings.algorithm = .Cubic :=
    fun epoch => (old epoch).1
  by_cases echo : c.agreed.ecn = .On ∧ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, epoch, -⟩ :=
      adv_ack_congestion_cases_ece lwE (Nat.le_of_lt issued) hsacked hlim hwfc notSynReceived notTimeWait recvLimit shift
        go lifted advances within nonFast echo.1 echo.2
    obtain ⟨⟨_, kept⟩, window, quiet⟩ := epoch oldAlgorithm active
    exact ⟨quiet, Or.inl ⟨.of_pause kept, window⟩⟩
  · have noEcho : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = false := by
      cases enabled : c.agreed.ecn
      · exact Or.inl rfl
      · cases ece : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece
        · exact Or.inr rfl
        · exact (echo ⟨enabled, ece⟩).elim
    obtain ⟨bytes, pass, r, cg, before, after, step, beforeCong, _, _, _, _, _, _, tail, _, tailCc,
      call, reno, noEntry, -⟩ :=
      TcpEffect.ackCongestion_of_past_iss (ack := ack) issued ▸ adv_ack_congestion_cases_cc lwE (Nat.le_of_lt issued) hsacked hlim hwfc.1 notSynReceived notTimeWait recvLimit shift
        go lifted advances within nonFast noEcho cold
    obtain ⟨sameCong, -, -, sameCc⟩ := noEntry oldAlgorithm active
    have finalCongestion := (tail.1.trans sameCong).trans beforeCong
    have finalCc : c2.cc = before.cc := tailCc.trans sameCc
    have quiet : c2.congestion.recovery ≠ .Fast := by
      have normal : cg.recovery = .None := by
        rcases step with regular | ⟨_, cubic⟩
        · have recovery := congrArg congestion.Congestion.recovery (open_ack_step regular).1
          exact recovery
        · have recovery := congrArg congestion.Congestion.recovery cubic.1
          exact recovery
      rw [finalCongestion, normal]
      exact nofun
    have algorithm : c.settings.algorithm = .Cubic := by
      cases alg : c.settings.algorithm
      · rw [finalCc, reno alg] at active
        have cubic := oldAlgorithm active
        rw [alg] at cubic
        cases cubic
      · rfl
    obtain ⟨count, ack', rtt', now', app', run⟩ := call algorithm
    rw [← finalCongestion, ← finalCc] at run
    by_cases hss : c.congestion.cwnd.val ≤ c.congestion.ssthresh.val
    · have hnfHy : (TcpEffect.hyAcked c.congestion ack c.send.max pass r).recovery ≠ .Fast := by
        rw [hyAcked_recovery]; exact nonFast
      have hssHy : (TcpEffect.hyAcked c.congestion ack c.send.max pass r).cwnd.val ≤
          (TcpEffect.hyAcked c.congestion ack c.send.max pass r).ssthresh.val := by
        rw [hyAcked_cwnd]
        rcases (TcpEffect.hyAcked_frame c.congestion ack c.send.max pass r).2 with same | ⟨lowered, _⟩
        · rw [same]; exact hss
        · rw [lowered]
      obtain ⟨h0, happ, hslow, -, -, -⟩ :=
        TcpLayerCubic.cubic_new_ack_other_arms _ _ _ _ _ _ _ _ _ run hnfHy
      by_cases hz : bytes.val = 0
      · obtain ⟨hcw, hcb⟩ := h0 hz
        rw [hyAcked_cwnd] at hcw
        exact ⟨quiet, Or.inl ⟨.of_eq hcb, hcw⟩⟩
      · have hpos : 0 < bytes.val := Nat.pos_of_ne_zero hz
        cases app' with
        | true =>
          obtain ⟨hcw, kept⟩ := happ hpos rfl
          rw [hyAcked_cwnd] at hcw
          exact ⟨quiet, Or.inl ⟨kept, hcw⟩⟩
        | false =>
          rw [(hslow hpos hssHy).2 rfl] at active; cases active
    · have hoff := hyAcked_of_le c.congestion ack c.send.max pass r (by omega)
      rw [hoff] at run
      exact ⟨quiet, Or.inr ⟨bytes, algorithm, count, ack', rtt', now', app', run⟩⟩

end FastInner

section FastCongSlice

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)
open TcpLayerTopDataGeneralGoHost (ackView go_slice_ack_view_with_retransmit)
open TcpLayerSackInv (RunsInv)
open TcpLayerTopDataHostBurst TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The advancing ACK in fast recovery, using fields kept by its receive tail:
`cong_sync` of the processed row after a partial ACK (`adv_cong_sync_partial`)
or a full one (`adv_cong_sync_full`). `quiet`: the ACK check enters no fast
recovery from the SACK scoreboard after a full ACK. -/
theorem adv_cong_sync_of_ack_view_fast (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    {t : Nat} {optRtt optUrg : Option Nat}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hseg : SegRel sg x.seg) (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hft : HasFourTuple c.state)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (vsend : c'.send = c2.send) (vcong : c'.congestion = c2.congestion) (vends : c'.ends = c2.ends)
    (cold : c'.send_cold = c2.send_cold)
    (vagr : c'.agreed = c2.agreed)
    (vhas : c'.has_rx_ack_window = c2.has_rx_ack_window)
    (vlast : c'.last_rx_ack_window = c2.last_rx_ack_window)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hf : c.congestion.recovery = .Fast)
    (quiet : c2.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val)
    (hsaved : c.send_cold.loss_flight.val ≤ 1073741821) :
    Fld.cong_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))) := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  -- the ACK check's row
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have rangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out outside (by intro h; cases h)
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    rangeInside.window_range
  have inRangeFacts := inside rangeInside
  have una2 := inRangeFacts.una_after
  have max2 := inRangeFacts.max_kept
  have ends2 := inRangeFacts.ends_kept
  have agr2 := inRangeFacts.agreed_kept
  have has2 := inRangeFacts.has_rx_ack_window
  have last2 := inRangeFacts.last_rx_ack_window
  have una2' : c2.send.una = ack := by rw [una2]; simp [hadv]
  have hua : c'.send.una = ack := by rw [vsend, una2']
  have hmx : c'.send.max = c.send.max := by rw [vsend, max2]
  -- the congestion state
  have hLv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hsum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
    have := env.max_lim
    have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
    omega
  obtain ⟨part, full, round⟩ := adv_fast_congestion (iR := iR) (iM := iM) lwE env.sacked hlim
    env.cong notSynReceived notTimeWait hiu hgo hlift hadv range.2 hf env.cold hsum quiet
  -- the log
  have hnew : acksNew inc.agreed inc.proto x = true := by
    unfold acksNew
    rw [env.snd_una, huna']
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := env.flight_le
    constructor <;> omega
  have hlastw : c'.last_rx_ack_window.val = x.seg.header.window.toNat := by
    rw [vlast, last2, hseg.window, UInt16.toNat_ofNat']
    have hb : sg.window.val < 65536 := sg.window.hBounds
    exact (Nat.mod_eq_of_lt hb).symm
  have hwin : c'.has_rx_ack_window = true := by rw [vhas, has2]
  have hfl : c.send.max.val - c.send.una.val < 2147483648 := by have := env.flight_le; omega
  have huna'' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val := by rw [hua]; exact huna'
  by_cases hp : ack.val ≤ c.congestion.recover.val
  · have pa := PartialAck.view_right (part hp) vcong cold
    have k := pa.2.2.2.2.2.2.1
    have hround : c'.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨
        c'.send_cold.ep_seg_sent = 0#u64 := by
      rw [show c'.send_cold.ep_seg_sent = c2.send_cold.ep_seg_sent from
        congrArg (·.ep_seg_sent) cold]
      exact round hp
    refine adv_cong_sync_partial hm hft hestL hact hack hnew hf pa hround
      (by rw [hua]; exact hadv) (by rw [hua]; exact hp) huna'' hmx (by rw [vagr, agr2])
      (by rw [vends, ends2]) ?_ hwin hlastw hfl
    exact adv_prev_loss_partial hm hft hestL hf hnew (by rw [hua]; exact hadv)
      (by rw [hua]; exact hp) huna'' hfl k.2.2.2.2.1 k.2.2.2.2.2
  · have hgt : c.congestion.recover.val < ack.val := by omega
    have fa : FullAck c c' c'.send.una := by
      rw [hua]; exact FullAck.view_right (full hgt) vcong cold
    refine adv_cong_sync_full hm hft hestL hact hack hnew hf fa (by rw [hua]; exact hgt)
      huna'' (by rw [hua]; exact range.2) hmx (by rw [vagr, agr2]) (by rw [vends, ends2]) ?_
      hwin hlastw hfl
    exact adv_prev_loss_full hm hft hestL hf hsaved hnew env.snd_nxt fa
      (by rw [hua]; exact hgt) (by rw [hua]; exact range.2) huna'' env.flight_le

#print axioms adv_cong_sync_of_ack_view_fast

/-- `cong_sync` of the processed row on the ESTABLISHED, accepted, pre-FIN
slice whose ACK advances SND.UNA to `ack` while the row is in fast recovery,
for either controller and either ECN agreement, ECN-Echo taken or not: a
partial ACK keeps fast recovery, a full one ends it (RFC 6582 section 3.2
step 3, RFC 6675 section 5). Named inputs: `quiet` (no SACK entry into fast
recovery after a full ACK), `hsaved` (the saved loss flight's bound, which
`adv_cong_sync_slice_any` reads from the log with `saved_flight_from_log`). -/
theorem adv_cong_sync_slice_fast (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hf : c.congestion.recovery = .Fast)
    (quiet : c2.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val)
    (hsaved : c.send_cold.loss_flight.val ≤ 1073741821) :
    Fld.cong_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))) := by
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  obtain ⟨cold, agreed, hasAckWindow, lastAckWindow⟩ :=
    TcpLayerTopDataGeneralGoSameAckCong.go_slice_cold_kept lwB lwE env hm hwf hruns hroom hle
      hedge hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -, vends, -⟩ := view
  exact adv_cong_sync_of_ack_view_fast lwB lwE env hm hseg hack hgo hest.hasFourTuple
    (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h) (by rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h) vsend vcong vends cold
    agreed hasAckWindow lastAckWindow hiu hact hlift hadv huna' hf quiet hsaved

#print axioms adv_cong_sync_slice_fast

end FastCongSlice
end TcpLayerTopDataGeneralGoAdvCongCc
