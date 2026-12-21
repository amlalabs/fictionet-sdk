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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.AgreedSame.Base
import TcpLayer.Lemmas.AgreedSame.Event.Trace
import TcpLayer.Lemmas.AgreedSame.Rtt.Fns
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Fields.FSndSync
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Log
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Fields.CrossingOurFinSeqNone
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.ClosuresKeptOne
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataArriveRfcCore
open TcpLayerTopAgreedSameBase (Same)
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc crossingInc_entries crossingInc_proto)
open TcpLayerTopHandshakeSynSentCrossingFields (crossingInc_agreed crossingInc_start)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopHandshakeSynRecvCrossingRowLog

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvCrossingRowFields

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {eff : U64} {k : Took} {rs : ReceiveState}

theorem f_agreed_sync (L : CrossingLogFacts inc a' x rs) (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (F : RowFacts lwB row x eff k)
    (ha_mss : a'.sendMss = inc.agreed.sendMss) (ha_r : a'.rcvShift = k.rsh.val)
    (ha_s : a'.sndShift = k.ss.val)
    (ha_ts : a'.tsOk = (match k.st with | .On => true | .Off => false))
    (ha_paws : a'.pawsEnabled = true) (hest : established inc.agreed inc.proto = false) :
    Fld.agreed_sync.holds deviceMtu lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  intro hft hne
  obtain ⟨a1, -, -, -, -, -⟩ := hm.agreed_sync hft hne
  refine ⟨?_, ha_r, ha_s, ha_ts, ha_paws, fun h => ?_⟩
  · have hnet : (finalRow row eff k).ends.network = row.ends.network := rfl
    have hsm' : (finalRow row eff k).agreed.send_mss = k.sm := rfl
    have hst' : (finalRow row eff k).agreed.stamps = k.st := rfl
    rw [hnet, hsm', hst', ha_mss]
    obtain ⟨hs, -, -, -, hsm, -⟩ := F.ts_keep
    rw [hs, hsm]
    exact a1
  · rw [L.established', hest] at h
    cases h

/-- `ts_sync`: the crossed SYN,ACK leaves Timestamps as the peer's SYN
decided them (RFC 7323 section 3.2); on, the timestamp state stays (the
SYN,ACK is not processed, so it records no TS.Recent, RFC 7323 section 4.3). -/
theorem f_ts_sync (L : CrossingLogFacts inc a' x rs) (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (F : RowFacts lwB row x eff k)
    (ha_paws : a'.pawsEnabled = true)
    (hts_now : tsOkNow inc.agreed inc.proto = TcpLayerTopDataGeneralRx.rxTsOn { row with now := eff })
    (hts_some : TcpLayerTopDataGeneralRx.rxTsOn { row with now := eff } = true →
      (tsState inc.agreed inc.proto).isSome = true)
    (hts_sync : TcpLayerTopDataGeneralRx.rxTsOn { row with now := eff } = true →
      ∀ tc, tsState inc.agreed inc.proto = some tc →
        TcpLayerTopDataGeneralRx.TsSync { row with now := eff } tc)
    (hinv : x.d.invalidate = TcpLayerTopDataGeneralRx.rxInv { row with now := eff } x.seg) :
    Fld.ts_sync.holds deviceMtu lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  intro hft hon
  have hnow := F.now
  -- On before it: the SYN,ACK is not processed.
  obtain ⟨hs, hts, hat, -, -, -⟩ := F.ts_keep
  have hon0 : row.agreed.stamps = .On := by rw [← hs]; exact hon
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hm.ts_sync hft hon0
  have hon1 : TcpLayerTopDataGeneralRx.rxTsOn { row with now := eff } = true := by
    show (match row.agreed.stamps with | .On => true | .Off => false) = true
    rw [hon0]
  have hsame_ts : tsState a' inc.proto = tsState inc.agreed inc.proto :=
    (TcpLayerTopAgreedSameBase.tsState_agreed_same _ _ _ L.same).symm
  refine ⟨fun _ => TcpLayerTopDataArriveRfcCore.tsState_isSome_snoc_nonProcess _ _ _ L.ne
      (by rw [hsame_ts]; exact p1 (by rw [F.state]; intro h; cases h)),
    p2, by show row.send_cold.ts_bytes_at.val ≤ eff.val; omega,
    fun t0 => by simp only [bytesSent_snoc_rx]; exact p4 t0,
    by simp only [bytesSent_snoc_rx]; exact p5,
    fun t0 ht0 => by simp only [bytesSent_snoc_rx]; exact p6 t0 ht0, ?_⟩
  intro tc htc
  obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (p1 (by rw [F.state]; intro h; cases h))
  obtain ⟨-, -, -, -, q5, q6⟩ := p7 tc0 htc0
  have hT' := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay a' inc.proto { row with now := eff }
    (finalRow row eff k) x L.peer ha_paws
    (by rw [← TcpLayerTopAgreedSameRttFns.tsOkNow_same' _ _ L.same]; exact hts_now)
    (fun h => by rw [hsame_ts]; exact hts_some h)
    (fun h tc1 htc1 => by rw [hsame_ts] at htc1; exact hts_sync h tc1 htc1)
    hinv L.ne hts rfl hat (Nat.le_refl _) hon1 tc htc
  exact ⟨hT'.1, hT'.2.1, hT'.2.2.1, hT'.2.2.2, q5, q6⟩

/-- The match of the row the crossing SYN,ACK leaves, against the record's
last log read under `a'`. -/
theorem finalRow_rowMatchesInc (L : CrossingLogFacts inc a' x rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (F : RowFacts lwB row x eff k)
    (hnoCong : ∀ j, congestionNow ((entries inc.log).take j) = none)
    (ha_mss : a'.sendMss = inc.agreed.sendMss) (ha_r : a'.rcvShift = k.rsh.val)
    (ha_s : a'.sndShift = k.ss.val)
    (ha_ts : a'.tsOk = (match k.st with | .On => true | .Off => false))
    (ha_paws : a'.pawsEnabled = true) (hest : established inc.agreed inc.proto = false)
    (hpass : passiveOpen inc.proto = false)
    (hrn : x.d.rcvNxt = UInt32.ofNat row.recv.next.val)
    (hts_now : tsOkNow inc.agreed inc.proto = TcpLayerTopDataGeneralRx.rxTsOn { row with now := eff })
    (hts_some : TcpLayerTopDataGeneralRx.rxTsOn { row with now := eff } = true →
      (tsState inc.agreed inc.proto).isSome = true)
    (hts_sync : TcpLayerTopDataGeneralRx.rxTsOn { row with now := eff } = true →
      ∀ tc, tsState inc.agreed inc.proto = some tc →
        TcpLayerTopDataGeneralRx.TsSync { row with now := eff } tc)
    (hinv : x.d.invalidate = TcpLayerTopDataGeneralRx.rxInv { row with now := eff } x.seg)
    (hwin : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (hspan : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hce : x.d.ceHonored = false)
    (hmay : ecnMayMark (inc.proto ++ [.received x]) = true → ecnMayMark inc.proto = true)
    (hquiet : row.ecn.ece_owed = false ∧ ectEver inc.proto = false) :
    RowMatchesInc deviceMtu lwB lwE (l ++ [procEv nm inc.pair x m]) nm (finalRow row eff k)
      (crossingInc inc a' x m) := by
  refine rowMatchesInc_step hm crossingChanged (finalRow_parts row eff k F.now) ⟨rfl, rfl⟩
    crossingKept (crossingKept_keptTo L) [] (fun _ h => absurd h List.not_mem_nil) false
    (fun h => absurd h Bool.false_ne_true) ?_
  intro f hf
  have hmem : f ∈ crossingNeeds := by
    rw [crossingNeeds, List.mem_filter]
    refine ⟨Fld.mem_all f, ?_⟩
    have h1 : (finalRow row eff k).state = .SynReceived := F.state
    rw [F.state, h1] at hf
    exact hf
  rw [crossingNeeds_eq] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact f_no_owed_rst L hm
  · exact f_syn_recv_passive hm F.state (isNonProcessReply_ne_process L.nonProc)
  · exact f_syn_recv_reopen_log hm F.state (isNonProcessReply_ne_process L.nonProc)
  · exact f_syn_recv_listen_carried hm F.state hpass
  · exact f_agreed_scaling_sync L hm F
  · exact f_agreed_sack_sync (eff := eff) (k := k) L hm
  · exact hm.repair_sack_sync
  · exact f_snd_sync L hm
  · exact f_unsent_syn_no_syns F
  · exact f_agreed_sync L hm F ha_mss ha_r ha_s ha_ts ha_paws hest
  · exact f_our_syns_ws L hm
  · exact f_ts_sync L hm F ha_paws hts_now hts_some hts_sync hinv
  · exact f_cong_sync L hest
  · intro _ _ active
    change row.cc.cubic.epoch_active = true at active
    have old := hm.cubic_sync (by rw [F.state]; trivial)
      (by rw [F.state]; exact nofun) active
    have opened := old.1
    rw [hest] at opened
    cases opened
  · exact f_ecn_sync L hm F hce hmay hquiet
  · exact f_owed_sync L hm hrn hwin
  · exact f_receive_mss_ok hm
  · exact f_device_mss_sync hm F
  · exact f_smss_le_send_mss hm F
  · exact f_syn_ack_peer_sync L hm
  · exact f_ecn_setup_syn_ack L hm F
  · exact f_ack_allowance_sync L hm
  · exact f_ack_owed_read L
  · exact f_retrans_sync L hm (Nat.le_of_eq (by rw [F.una])) hspan
  · have hk : (finalRow row eff k).retrans.probe_at = row.retrans.probe_at :=
      finalRow_parts row eff k F.now .probeAt (by decide)
    have hfar := TcpLayerTopFrame.probeAt_presync_far hm.probe_at_sync
      (Or.inr (show row.state = .SynReceived from F.state))
    exact TcpLayerTopFrame.probeAt_far (hk.trans hfar) (fun _ _ => by
      rw [crossingInc_agreed, crossingInc_proto]
      have hsa0 : (sndState a' inc.proto).synAcked = false := by
        have hph := hm.phase_eq
        rw [rowPhase, F.state] at hph
        have hps : (peerSyn inc.proto).isSome = true := by
          unfold phase at hph
          cases hp : (peerSyn inc.proto).isSome with
          | true => rfl
          | false =>
            simp only [hest, hp, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hph
            split at hph <;> cases hph
        have hsa1 : (sndState inc.agreed inc.proto).synAcked = false := by
          unfold established at hest
          rw [hps, Bool.true_and] at hest
          exact hest
        rw [← TcpLayerTopAgreedSameBase.sndState_agreed_same inc.agreed a' inc.proto L.same]
        exact hsa1
      exact TcpLayerTopInv.probeLatched_snoc_received_of_false _ _ _
        (TcpLayerTopInv.probeLatched_eq_false_of_not_synAcked _ _ hsa0))
  · exact f_last_send_rto L hest
  · exact f_karn_sync L hm F
  · exact f_crossing_offers L hm F hest
  · intro _ hcr
    exact (hcr rfl).elim
  · exact f_syn_unacked_syn_acks L
  · exact TcpLayerTopInv.syn_ack_ts_stamps_of_same hm
      ((show (finalRow row eff k).state = .SynReceived from F.state).trans F.state.symm)
      F.ts_keep.1
      (by rw [crossingInc_proto, TcpLayerTopCloseArriveOpenFinRfc.ourSyns_snoc_received])
  · exact TcpLayerTopInv.syn_ack_ts_offer_of_append hm
      ((show (finalRow row eff k).state = .SynReceived from F.state).trans F.state.symm)
      F.ts_keep.1 rfl rfl
      (by rw [crossingInc_proto, TcpLayerTopCloseArriveOpenFinRfc.ourSyns_snoc_received])
      (by
        rw [crossingInc_proto]
        exact TcpLayerTopInv.peerInitialSyn_snoc_of (fun y hy => by
          cases hy
          simp [isNonProcessReply_ne_process L.nonProc]))
      ⟨_, crossingInc_entries inc a' x m⟩
  · exact f_unacked_rx_le L hm
  · -- no congestion state before the crossing (never established); the crossing reply is no
    -- processed arrival, so TIME-WAIT status carries over it
    show StreamClosed deviceMtu _ _ (entries (crossingInc inc a' x m).log)
    rw [crossingInc_entries]
    exact StreamClosed.noCong_snoc hnoCong (TcpLayerTopStreamClosed.twLive_append _ _ _ (by
      intro e he r hr
      rw [List.mem_singleton] at he
      subst he
      simp only [Entry.event?, Option.some.injEq, Event.received.injEq] at hr
      subst hr
      exact isNonProcessReply_ne_process L.nonProc))
      (by rw [TcpLayerTopStreamClosed.established_agreed _ inc.agreed]; exact hest)
  · intro _ rb' k'
    have hft : HasFourTuple row.state := by rw [F.state]; trivial
    have hph0 : phase inc.agreed inc.proto = .synReceived := by
      rw [hm.phase_eq]; unfold rowPhase; rw [F.state]
    have hph' : phase a' inc.proto = .synReceived := by
      rw [← TcpLayerTopAgreedSameEventCommon.phase_agreed inc.agreed a' L.same]; exact hph0
    have htw' : timeWait a' inc.proto = false := by
      rw [← TcpLayerTopAgreedSameEventCommon.timeWait_agreed inc.agreed a' L.same]
      have h := (hm.state_sync hft).1; rw [F.state] at h; exact h
    have hsyn : x.seg.header.flags.syn = true := by
      have hsa := L.synAck
      unfold Segment.isSynAck at hsa
      simp only [Bool.and_eq_true] at hsa
      exact hsa.1
    have hvr : (x.d.verdict == .rejectSendAck) = false := by
      cases hv : x.d.verdict <;> simp_all [F.checks.1]
    have hvm : (x.d.verdict == .dropMissingTs) = false := by
      cases hv : x.d.verdict <;> simp_all [F.checks.2.1]
    have hact_f : (x.d.action == .process || x.d.action == .reopen || x.d.action == .replyRst) = false := by
      rw [L.act]; rfl
    have eligible (rb : Usize) (key : Std.Array U8 32#usize) :
        invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu key) a' inc.proto x = x.d.inWindow := by
      have hzw : zeroWindowAllowed x = false := by unfold zeroWindowAllowed; simp [hsyn]
      have hrst := F.checks.2.2
      have h5961 : (tcpLocalConfigOf rb deviceMtu key).rfc5961Syn = true := rfl
      unfold invalidAckPaceEligible
      cases hinw : x.d.inWindow <;>
        simp [hph', htw', hact_f, hrst, hvr, hvm, hzw, hsyn, passiveSynRetry, relistens, hpass, h5961, hinw, L.act]
    rw [crossingInc_proto]
    change match invalidAckAt (tcpLocalConfigOf rb' deviceMtu k') a' (inc.proto ++ [.received x]) with
      | none => (finalRow row eff k).incarnation.recv_cold.invalid_ack_at = seq.FAR
      | some t => (finalRow row eff k).incarnation.recv_cold.invalid_ack_at.val = t
    exact TcpLayerTopInv.invalidAckSync_snoc_received_proto (row := { row with now := eff })
      (row' := finalRow row eff k) (inc := { inc with agreed := a' })
      (fun four rb key => by
        change match invalidAckAt (tcpLocalConfigOf rb deviceMtu key) a' inc.proto with
          | none => row.incarnation.recv_cold.invalid_ack_at = seq.FAR
          | some t => row.incarnation.recv_cold.invalid_ack_at.val = t
        rw [← TcpLayerTopAgreedSameEventTrace.invalidAckAt_agreed (tcpLocalConfigOf rb deviceMtu key) inc.agreed a' L.same]
        exact hm.invalid_ack_sync four rb key)
      hft F.eff_lt_far F.xt
      (fun rb key => by
        change (finalRow row eff k).incarnation.recv_cold.invalid_ack_at =
          if invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu key) a' inc.proto x &&
              !TcpEffect.invalidAckWithinPace ({ row with now := eff } : conn.Conn Bf Rn) then eff
          else row.incarnation.recv_cold.invalid_ack_at
        rw [eligible rb key]
        exact F.inv_at_eq)
      rb' k'

end

#print axioms f_agreed_sync
#print axioms f_ts_sync
#print axioms finalRow_rowMatchesInc

end TcpLayerTopHandshakeSynRecvCrossingRowFields
