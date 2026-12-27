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
import TcpLayer.Lemmas.Row.Recovery.Base.HoldAgreed
import TcpLayer.Lemmas.Row.Recovery.Base.TimerAgreed
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.AgreedSame.Base
import TcpLayer.Lemmas.AgreedSame.Cong.Fns
import TcpLayer.Lemmas.AgreedSame.Cong.Rules
import TcpLayer.Lemmas.AgreedSame.Rtt.Fns
import TcpLayer.Lemmas.AgreedSame.User.Common
import TcpLayer.Lemmas.AgreedSame.User.Timers
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Fields.FSndSync
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx.OfTimeWait
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.R1.Agreed
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RetransOriginSyncSame
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.RowRecordsSynRecvNonProc
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # The carried SYN-RECEIVED arrival on a row awaiting the crossing SYN,ACK (route 15)

Pieces of `TcpLayerTopRowsInvPlusArriveSynRecvJoin.synRecv_sent_crossing_carried`: the
records of the row `crossing_syn_ack` leaves.

* `timerResentPosition_same`, `rowRecovery_agreed_same`: the loss-recovery record of a row
  read under another `Agreed` that reads the log alike (`Same`).
* `rowRecovery_crossing`: `RowRecovery` across the crossing SYN,ACK: the agreed options
  change (`Same`), the log gains the non-processed arrival (`rowRecovery_synRecv_nonProc`),
  and the row the crossing leaves (`finalRow`) differs from the owing row only in parts the
  record does not read, its Karn marker read only while Timestamps stay off.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowRecovery
open TcpLayerTopAgreedSameBase (Same)
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc crossingInc_entries crossingInc_proto)
open TcpLayerTopHandshakeSynRecvCrossingRowFields (Took finalRow RowFacts)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynRecvSentCrossing

variable {Bf Rn : Type}

/-! ## The loss-recovery record under a `Same` agreed -/

/-- The timer-resent record reads the log alike under two `Agreed`s that read it alike. -/
theorem timerResentPosition_same (a a' : Agreed) {tr : List (Entry Msg)} (h : Same a a' (proj tr))
    (y : UInt32) : timerResentPosition a tr y = timerResentPosition a' tr y := by
  unfold timerResentPosition
  apply TcpLayerTopAgreedSameRttFns.foldl_congr_mem
  intro pe hpe acc
  have hq := TcpLayerTopAgreedSameRttFns.same_pe1 h hpe
  rcases pe with ⟨pre, e⟩
  cases e <;> simp only [TcpLayerTopAgreedSameBase.zeroWindowRegime_agreed_same a a' hq,
    TcpLayerTopAgreedSameRttFns.earliestOutstanding_same a a' hq,
    TcpLayerTopAgreedSameRttFns.retransmits_same a a' hq,
    TcpLayerTopAgreedSameRttFns.acksNew_same a a' hq,
    TcpLayerTopAgreedSameRttFns.sndState_snoc_same a a' hq]

/-- `SeenAck` read under a `Same` agreed. -/
theorem seenAck_agreed_same {a a' : Agreed} {tr : List (Entry Msg)} (h : Same a a' (proj tr))
    (s : TcpLayerTopRowRecovery.SeenAck a tr) : TcpLayerTopRowRecovery.SeenAck a' tr := by
  unfold TcpLayerTopRowRecovery.SeenAck at s ⊢
  rw [List.any_eq_true] at s ⊢
  obtain ⟨j, hj, hv⟩ := s
  refine ⟨j, hj, ?_⟩
  have hj' := TcpLayerTopAgreedSameUserCommon.same_take h j
  cases hx : tr[j]? with
  | none => rw [hx] at hv; exact hv
  | some e =>
    rw [hx] at hv
    cases e with
    | received y m =>
      dsimp only at hv ⊢
      rw [← TcpLayerTopAgreedSameCongFns.acksNew_eqA _ _ hj',
        ← TcpLayerTopAgreedSameCongFns.lossEpisode_eqA _ _ hj',
        ← TcpLayerTopAgreedSameCongRules.lossEpisodeStart_eqA _ _ hj',
        ← TcpLayerTopAgreedSameCongRules.lossEpisodeStart_eqA _ _ h]
      exact hv
    | _ => exact hv

/-- **The record under a `Same` agreed.** Every reading of the log the loss-recovery
record makes is the same under `a'`. -/
theorem rowRecovery_agreed_same {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    (old : RowRecovery row inc) (hS : Same inc.agreed a' inc.proto)
    (notFast : row.congestion.recovery ≠ .Fast)
    (hnest : established inc.agreed inc.proto = false) :
    RowRecovery row { inc with agreed := a' } := by
  have hS' : Same inc.agreed a' (proj (entries inc.log)) := hS
  have e_nr : newRenoRecoveryEnd a' (entries inc.log) = newRenoRecoveryEnd inc.agreed (entries inc.log) :=
    (TcpLayerTopAgreedSameRttFns.newRenoRecoveryEnd_same (h := hS')).symm
  have e_est : established a' inc.proto = established inc.agreed inc.proto :=
    (TcpLayerTopAgreedSameUserCommon.established_same _ _ hS).symm
  have e_le : lossEpisode a' (entries inc.log) = lossEpisode inc.agreed (entries inc.log) :=
    (TcpLayerTopAgreedSameUserTimers.lossEpisode_same _ _ hS').symm
  have e_dup : dupAcks a' (entries inc.log) = dupAcks inc.agreed (entries inc.log) :=
    (TcpLayerTopAgreedSameRttFns.dupAcks_same (h := hS')).symm
  have e_sackDup : sackDupAcks a' (entries inc.log) = sackDupAcks inc.agreed (entries inc.log) :=
    (TcpLayerTopAgreedSameRttFns.sackDupAcks_same (h := hS')).symm
  have e_lim : limitedSent a' (entries inc.log) = limitedSent inc.agreed (entries inc.log) :=
    (TcpLayerTopAgreedSameCongFns.limitedSent_eqA _ _ hS').symm
  have e_pos : earliestRtoPosition a' (entries inc.log) =
      earliestRtoPosition inc.agreed (entries inc.log) :=
    (TcpLayerTopAgreedSameUserTimers.earliestRtoPosition_same _ _ hS').symm
  have e_def : deferredRtoOrigin a' (entries inc.log) =
      deferredRtoOrigin inc.agreed (entries inc.log) :=
    (TcpLayerTopAgreedSameUserTimers.deferredRtoOrigin_same _ _ hS').symm
  have e_stall : ∀ y, ordinaryRtoStallSince a' (entries inc.log) y =
      ordinaryRtoStallSince inc.agreed (entries inc.log) y := by
    intro y
    simp only [ordinaryRtoStallSince, e_def,
      TcpLayerTopAgreedSameUserTimers.stalledSince_same _ _ hS' y]
  have e_to : ∀ y, retransmissionTimeouts a' (entries inc.log) y =
      retransmissionTimeouts inc.agreed (entries inc.log) y := fun y =>
    (TcpLayerTopAgreedSameUserTimers.retransmissionTimeouts_same _ _ hS' y).symm
  have e_rp : rtoRecoveryPoint a' (entries inc.log) = rtoRecoveryPoint inc.agreed (entries inc.log) :=
    (TcpLayerTopAgreedSameCongFns.rtoRecoveryPoint_eqA _ _ hS').symm
  have e_once : ∀ i s, sentOnce a' (entries inc.log) i s = sentOnce inc.agreed (entries inc.log) i s :=
    fun i s => (TcpLayerTopAgreedSameUserTimers.sentOnce_same _ _ hS' i s).symm
  have e_stream : ∀ i g, streamSend a' (proj ((entries inc.log).take i)) g =
      streamSend inc.agreed (proj ((entries inc.log).take i)) g := fun i g =>
    (TcpLayerTopAgreedSameUserCommon.streamSend_same _ _
      (TcpLayerTopAgreedSameRttFns.same_take hS' i) g).symm
  have e_retr : ∀ k g y, retransmits a' (proj ((entries inc.log).take k)) g y =
      retransmits inc.agreed (proj ((entries inc.log).take k)) g y := fun k g y =>
    (TcpLayerTopAgreedSameRttFns.retransmits_same _ _
      (TcpLayerTopAgreedSameRttFns.same_take hS' k) g y).symm
  have e_rto : rtoAfter tcpEndpointConfig.rto a' (entries inc.log) =
      rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) :=
    (TcpLayerTopAgreedSameRttFns.rtoAfter_same (p := tcpEndpointConfig.rto) (h := hS')).symm
  have e_snd : sndState a' inc.proto = sndState inc.agreed inc.proto :=
    (TcpLayerTopAgreedSameBase.sndState_agreed_same _ _ _ hS).symm
  have e_trp : ∀ y, timerResentPosition a' (entries inc.log) y =
      timerResentPosition inc.agreed (entries inc.log) y := fun y =>
    (timerResentPosition_same _ _ hS' y).symm
  have hl : ({ inc with agreed := a' } : Inc Msg).log = inc.log := rfl
  have hp : ({ inc with agreed := a' } : Inc Msg).proto = inc.proto := rfl
  refine
    { r1 := old.r1.agreed_same hS
      iw_count := TcpLayerTopRowIwCount.IwCount.of_not_est (e_est.trans hnest)
      lt_credit := TcpLayerTopRowIwCount.LtCredit.of_not_est (e_est.trans hnest)
      newreno_sync := by simpa only [hl, hp, e_nr] using old.newreno_sync
      limited_sync := by simpa only [hl, hp, e_est, e_le, e_dup, e_lim] using old.limited_sync
      retrans_origin_sync := by simpa only [hl, hp, e_pos, e_stall, e_to] using old.retrans_origin_sync
      rto_sync := by simpa only [hl, hp, e_rp] using old.rto_sync
      handoff_sync := by simpa only [hl, hp, e_def, e_pos, e_to] using old.handoff_sync
      syn_resent_timeout := old.syn_resent_timeout
      karn_unsampled := by
        have o := old.karn_unsampled; unfold KarnUnsampled KarnEv at o ⊢
        simpa only [hl, hp, e_once, e_stream, e_retr] using o
      rto_est_sync := by have o := old.rto_est_sync; unfold RtoEst at o ⊢; simpa only [hl, hp, e_rto] using o
      last_send_sync := old.last_send_sync
      deferred_origin := fun four => ?_
      timer_start := old.timer_start.agreed_same hS'
      hold_start := old.hold_start.agreed_same hS'
      una_since_far := old.una_since_far
      rxt_high := fun hf hep z lo hi hz => by
        change (lossEpisode a' (entries inc.log)).1.isSome = true at hep
        change episodeRetransmitted a' (entries inc.log) (UInt32.ofNat z) = true at hz
        rw [e_le] at hep
        rw [← TcpLayerTopAgreedSameRttFns.episodeRetransmitted_same _ _ hS'] at hz
        exact old.rxt_high hf hep z lo hi hz
      lost_owed := old.lost_owed
      flight_cover := by have o := old.flight_cover; unfold FlightCover at o ⊢; simpa only [hl, hp, e_stream] using o
      resent_sync := by
        have o := old.resent_sync; unfold ResentSync ResentRange at o ⊢
        simpa only [hl, hp, e_snd, e_trp] using o
      fast_gate := old.fast_gate.of_same id Iff.rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ _ he => ⟨by
          change established a' inc.proto = true at he
          rw [e_est] at he; exact he, fun s => seenAck_agreed_same hS' s⟩)
      spec_round := fun _ _ _ fast => (notFast fast).elim
      go_back := by
        have e_eo : ∀ i, earliestOutstanding a' (proj ((entries inc.log).take i)) =
            earliestOutstanding inc.agreed (proj ((entries inc.log).take i)) := fun i =>
          (TcpLayerTopAgreedSameUserCommon.earliestOutstanding_same _ _
            (TcpLayerTopAgreedSameRttFns.same_take hS' i)).symm
        have o := old.go_back; unfold GoBackCover at o ⊢
        simpa only [hl, hp, e_stream, e_eo] using o
      go_back_pending := by
        have e_eo : ∀ i, earliestOutstanding a' (proj ((entries inc.log).take i)) =
            earliestOutstanding inc.agreed (proj ((entries inc.log).take i)) := fun i =>
          (TcpLayerTopAgreedSameUserCommon.earliestOutstanding_same _ _
            (TcpLayerTopAgreedSameRttFns.same_take hS' i)).symm
        have e_sk : ∀ i, sndState a' (proj ((entries inc.log).take i)) =
            sndState inc.agreed (proj ((entries inc.log).take i)) := fun i =>
          (TcpLayerTopAgreedSameBase.sndState_agreed_same _ _ _
            (TcpLayerTopAgreedSameRttFns.same_take hS' i)).symm
        have e_ow : owedReplies a' inc.proto = owedReplies inc.agreed inc.proto :=
          (TcpLayerTopAgreedSameUserCommon.owedReplies_same _ _ hS).symm
        have o := old.go_back_pending; unfold GoBackPending at o ⊢
        simpa only [hl, hp, e_stream, e_eo, e_sk, e_ow] using o
      dup_idle := by
        have o := old.dup_idle; unfold DupIdle NoDups at o ⊢
        simpa only [hl, hp, e_dup, e_sackDup] using o
      recover_cover := by
        have e_eo : ∀ i, earliestOutstanding a' (proj ((entries inc.log).take i)) =
            earliestOutstanding inc.agreed (proj ((entries inc.log).take i)) := fun i =>
          (TcpLayerTopAgreedSameUserCommon.earliestOutstanding_same _ _
            (TcpLayerTopAgreedSameRttFns.same_take hS' i)).symm
        have o := old.recover_cover; unfold TcpLayerTopRowRecovery.RecoverCover at o ⊢
        simpa only [hl, hp, e_stream, e_eo] using o }
  have d := old.deferred_origin four
  refine d.of_origin rfl rfl rfl rfl rfl rfl (fun pre hpre o ho => ?_) e_def
  have hp := TcpLayerTopAgreedSameRttFns.same_proj_prefix hpre hS'
  change deferredRtoOrigin a' pre = some o at ho
  change o.syn = !(sndState a' (proj pre)).synAcked
  rw [← TcpLayerTopAgreedSameUserTimers.deferredRtoOrigin_same _ _ hp] at ho
  rw [← TcpLayerTopAgreedSameBase.sndState_agreed_same _ _ _ hp]
  exact d.syn_prefix_sync pre hpre o ho

/-! ## Across the crossing SYN,ACK -/

/-- **`RowRecovery` across the crossing SYN,ACK.** The arrival is answered, not
processed; the agreed options it completes read the log alike (`Same`); the row it
leaves keeps every part the record reads, its Timestamps and Karn marker included
(`RowFacts.ts_keep`). -/
theorem rowRecovery_crossing
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed} {x : Rx} {m : RecvMore}
    {eff : U64} {k : Took}
    (old : RowRecovery row inc) (hS : Same inc.agreed a' inc.proto)
    (hne : x.d.action ≠ .process) (hreply : x.d.action = .replyAck) (RF : RowFacts lwB row x eff k)
    (notFast : row.congestion.recovery ≠ .Fast)
    (hnest : established inc.agreed inc.proto = false) :
    RowRecovery (finalRow row eff k) (crossingInc inc a' x m) := by
  have r2 := TcpLayerTopRowsInvPlusArriveSynRecv.rowRecovery_synRecv_nonProc (inc' := crossingInc inc a' x m)
    eff true true k.ch k.ece k.mask k.invAt (rowRecovery_agreed_same old hS notFast hnest) hne (.inr (.inl hreply)) rfl
    (crossingInc_entries inc a' x m) RF.limited
    ((TcpLayerTopAgreedSameUserCommon.established_same _ _ hS).symm.trans hnest)
  refine RowRecovery.append_quiet
    (iwRow := fun _ => TcpLayerTopRowIwCount.IwCount.of_not_est (by
      change established a' (proj (entries (crossingInc inc a' x m).log)) = false
      rw [crossingInc_entries, TcpLayerTopRowRecovery.proj_snoc_received,
        TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne]
      exact (TcpLayerTopAgreedSameUserCommon.established_same _ _ hS).symm.trans hnest))
    (ltRow := fun _ => TcpLayerTopRowIwCount.LtCredit.of_not_est (by
      change established a' (proj (entries (crossingInc inc a' x m).log)) = false
      rw [crossingInc_entries, TcpLayerTopRowRecovery.proj_snoc_received,
        TcpLayerTopHandshakeSynSentDropSpec.established_snoc_np hne]
      exact (TcpLayerTopAgreedSameUserCommon.established_same _ _ hS).symm.trans hnest)) (es := []) r2 id rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp) (by simp) id rfl ?_ id id
    (fun d => d.of_origin rfl rfl rfl rfl rfl rfl d.syn_prefix_sync rfl) id id rfl
    (fun g => g.of_same id Iff.rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ _ he => ⟨he, id⟩))
  intro h hf hoff i s n his hck hss hso hlen hne
  obtain ⟨hst, -, -, hk, -, -⟩ := RF.ts_keep
  obtain ⟨a, b⟩ := h hf (by change k.st = .Off at hoff; rw [hst] at hoff; exact hoff)
    i s n his hck hss hso hlen hne
  exact ⟨by change k.kact = true; rw [hk]; exact a, b⟩

/-- **The path and SACK records across the crossing SYN,ACK.** The row keeps its learned
path, its network, its scoreboard, its SMSS and its Timestamps (`RowFacts.ts_keep`); the log gains a
non-processed arrival, which keeps the path limit and the SACK history, and the agreed
options read the history alike (`Same`). -/
theorem pathSack_crossing
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed} {x : Rx} {m : RecvMore}
    {eff : U64} {k : Took}
    (path : TcpLayerTopRowPath.RowPathCong deviceMtu row inc) (sack : TcpLayerTopRowSack.RowSackCong lwE row inc)
    (hS : Same inc.agreed a' inc.proto) (hne : x.d.action ≠ .process) (RF : RowFacts lwB row x eff k)
    (notFast : row.congestion.recovery ≠ .Fast) :
    TcpLayerTopRowPath.RowPathCong deviceMtu (finalRow row eff k) (crossingInc inc a' x m) ∧
      TcpLayerTopRowSack.RowSackCong lwE (finalRow row eff k) (crossingInc inc a' x m) := by
  refine ⟨path.of_mss (csend := fun four live => by
      change k.cmss = k.sm
      obtain ⟨-, -, -, -, hsm, hcm⟩ := RF.ts_keep
      rw [hcm, hsm]
      exact path.cong_send four live) (csendTw := fun tw => by rw [show (finalRow row eff k).state = row.state from rfl, RF.state] at tw; cases tw) (opening := fun syn => by rw [show (finalRow row eff k).state = row.state from rfl, RF.state] at syn; cases syn) (fun f t => ⟨f, t⟩) rfl rfl ?_ ?_ ?_, sack.of_same_hist id rfl ?_ rfl
    (Nat.le_refl _) rfl
    (fun four hf hmax => (sack.first_owed four hf hmax).elim
      (fun fast => absurd fast.1 notFast) Or.inr)
    (fun four => by
      change TcpLayerTopRowSack.SackDups row.send_cold.sack_dups row.congestion.recovery
        row.sacked.dropped row.send.una row.send.max
        (sackDupAcks a' (entries (crossingInc inc a' x m).log))
      rw [crossingInc_entries, TcpLayerTopRowSackDup.sackDupAcks_snoc_received_not_process _ _ _ _ hne,
        ← TcpLayerTopAgreedSameRttFns.sackDupAcks_same (h := hS)]
      exact sack.sack_dups four)
    (Nat.le_refl _)⟩
  · intro four live far
    have old := path.mss_path four live far
    change k.cmss.val + TcpLayerTopRowPath.rowOptions (finalRow row eff k) ≤ row.send_cold.path_mss.val
    unfold TcpLayerTopRowPath.rowOptions at old ⊢
    change k.cmss.val + (match k.st with | .On => 12 | .Off => 0) ≤ row.send_cold.path_mss.val
    obtain ⟨hst, -, -, -, -, hcm⟩ := RF.ts_keep
    rw [hst, hcm]
    exact old
  · intro cfg
    rw [crossingInc_proto]
    exact TcpLayerTopRowPath.pathLimit_append_quiet cfg inc.proto [.received x]
      (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact ⟨nofun, nofun⟩)
  · intro four far
    have old := path.send_path four far
    change k.sm.val + TcpLayerTopRowPath.rowOptions (finalRow row eff k) ≤ row.send_cold.path_mss.val
    unfold TcpLayerTopRowPath.rowOptions at old ⊢
    change k.sm.val + (match k.st with | .On => 12 | .Off => 0) ≤ row.send_cold.path_mss.val
    obtain ⟨hst, -, -, -, hsm, -⟩ := RF.ts_keep
    rw [hst, hsm]
    exact old
  · intro _
    have hS' : Same inc.agreed a' (proj (entries inc.log)) := hS
    change sackedBlocksSinceRto a' (entries (crossingInc inc a' x m).log) = _
    rw [crossingInc_entries, TcpLayerTopRowSack.sackedBlocks_append a' _ _
      (fun e he t => by rw [List.mem_singleton] at he; subst he; exact nofun)
      (fun e he x' m' hx => by
        rw [List.mem_singleton] at he; subst he; cases hx; exact hne)]
    exact (TcpLayerTopAgreedSameRttFns.sackedBlocksSinceRto_same (h := hS')).symm

end TcpLayerTopRowsInvPlusArriveSynRecvSentCrossing
