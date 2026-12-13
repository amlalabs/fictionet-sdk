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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Window
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Congestion.Flight
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.EndLimitedCredit

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckCong

open TcpLayerArrive (ok_inj)

section ThirdField

open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopFrame (Fld)

variable {M : Type}

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `RowMatchesInc.cong_sync` of the processed row when the arrival is the
third duplicate ACK and starts fast retransmit, for the record's new log
`inc.log ++ .received x m :: (ur ++ lossSuffix)`: the optional urgent report
`ur` of the receive (`hur`), then the loss of SND.UNA, the congestion record
of the row's values, and `cwndReduced` when `reduced`. The urgent report moves
no congestion observer, no send state and no outstanding segment. The old row
is outside fast recovery and the log has no post-RTO recovery point. The row
facts are what a loss entry on a same ACK leaves (`duplicate`'s fast
retransmit, or the SACK entry): fast recovery with
`recover` at SND.MAX - 1, the duplicate count in step with the log after the arrival
(`cong_sync`'s two count clauses; three after a fast retransmit), the loss flight SND.MAX -
SND.UNA, no segment of the episode sent yet and its round at SND.UNA, the
previous loss window kept. One premise remains about the new episode:
`hbudget`, the segment budget `init_recovery_budget` sets against the log's
outstanding segments. No earlier send is in the new episode: no episode runs
at the duplicate ACK itself. -/
theorem same_ack_cong_sync_third
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {t : Nat} {reduced : Bool}
    {ur : List (Entry Msg)}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true) (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnew : acksNew inc.agreed inc.proto x = false)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnoRto : rtoRecoveryPoint inc.agreed (entries inc.log) = none)
    (huna : c'.send.una = c.send.una) (hmax : c'.send.max = c.send.max)
    (hagreed : c'.agreed = c.agreed) (hends : c'.ends = c.ends)
    (hmss : c'.congestion.mss = c.congestion.mss)
    (hrecovery : c'.congestion.recovery = .Fast)
    (hrecover : c'.congestion.recover.val = c.send.max.val - 1)
    (hdup : (c'.congestion.duplicate_acks.val ≥ 3 ↔
        dupAcks inc.agreed (entries inc.log ++ [Entry.received x m]) ≥ 3) ∧
      (c'.congestion.duplicate_acks.val < 3 → c'.congestion.duplicate_acks.val =
        dupAcks inc.agreed (entries inc.log ++ [Entry.received x m])))
    (hround : c'.congestion.round_end = c.congestion.round_end ∨
      c'.congestion.round_end = c.send.max)
    (hlf : c'.send_cold.loss_flight.val = c.send.max.val - c.send.una.val)
    (hsent : c'.send_cold.ep_seg_sent.val = 0)
    (hpls : c'.send_cold.prev_loss_start = c.send_cold.prev_loss_start)
    (hple : c'.send_cold.prev_loss_end = c.send_cold.prev_loss_end)
    (hwin : c'.has_rx_ack_window = true)
    (hlast : c'.last_rx_ack_window.val = x.seg.header.window.toNat)
    (hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed (entries inc.log ++ [Entry.received x m]) / 2) 1)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hur : ur = [] ∨ ∃ tu n, ur = [Entry.report tu (.urgent n)]) :
    Fld.cong_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m ::
        (ur ++ TcpLayerTopDataGeneralGoReact.lossSuffix c c' t reduced))) := by
  dsimp only [Fld.holds]
  intro _ _
  -- the optional urgent report: no congestion observer, no event, no send
  have hurU : ∀ e ∈ ur, ∃ t n, e = Entry.report t (.urgent n) := by
    rcases hur with rfl | ⟨tu, n, rfl⟩
    · intro e he; cases he
    · intro e he; rw [List.mem_singleton] at he; exact ⟨tu, n, he⟩
  have hurC : ∀ e ∈ ur, CongCwnd e := fun e he => Or.inr (Or.inr (hurU e he))
  have hurP : proj ur = [] := by
    rcases hur with rfl | ⟨tu, n, rfl⟩ <;> rfl
  have houtU : outstandingSegments inc.agreed (entries inc.log ++ [Entry.received x m] ++ ur) =
      outstandingSegments inc.agreed (entries inc.log ++ [Entry.received x m]) := by
    rcases hur with rfl | ⟨tu, n, rfl⟩
    · rw [List.append_nil]
    · exact outstandingSegments_snoc_report _ _ _ _
  set rx : Entry Msg := Entry.received x m with hrxd
  set ld : Entry Msg := Entry.lossDetected t (UInt32.ofNat c.send.una.val) with hldd
  set cv : CongestionVars :=
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  set q : List (Entry Msg) :=
    Entry.congestion t cv :: TcpLayerTopDataProcBurst.optCwnd reduced t
  have hsuffix : TcpLayerTopDataGeneralGoReact.lossSuffix c c' t reduced = ld :: q := by
    unfold TcpLayerTopDataGeneralGoReact.lossSuffix
    rw [TcpLayerTopDataProcBurst.optEntry_some]
    rfl
  rw [hsuffix]
  have hqC : ∀ e ∈ q, CongCwnd e :=
    congCwnd_of_quiet_rs (Or.inr ⟨t, reduced, rfl⟩)
  have hqR : ∀ e ∈ q, e.isReaction = true := fun e he => congCwnd_isReaction (hqC e he)
  have hent : entries (procInc inc (rx :: (ur ++ ld :: q))).log =
      entries inc.log ++ rx :: (ur ++ ld :: q) :=
    procInc_entries _ _
  have hproto : (procInc inc (rx :: (ur ++ ld :: q))).proto =
      inc.proto ++ [.received x] ++ proj q := by
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc, TcpProtoSpec.SendStream.proj_append, hurP,
      List.nil_append]
    rfl
  have hagr : (procInc inc (rx :: (ur ++ ld :: q))).agreed = inc.agreed := rfl
  rw [hent, hproto, hagr]
  have hproj : proj (entries inc.log) = inc.proto := rfl
  -- the log up to the loss detection: the arrival and the optional urgent report
  set P : List (Entry Msg) := entries inc.log ++ [rx] ++ ur with hPd
  have hsplit : entries inc.log ++ rx :: (ur ++ ld :: q) = (P ++ [ld]) ++ q := by
    rw [hPd]; simp
  -- the previous row's field
  have hold : Fld.cong_sync.holds deviceMtu lwB lwE l nm c inc := hm.cong_sync
  dsimp only [Fld.holds] at hold
  obtain ⟨-, o2, o3, -, -, o6, -, -, -, -, -, o12⟩ := hold hft hestL
  have hnoEp : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases h : (lossEpisode inc.agreed (entries inc.log)).1 with
    | none => rfl
    | some _ => exact absurd (o6.mpr (Or.inr (by rw [h]; rfl))) hnf
  -- the log observers
  have hdupP : dupAcks inc.agreed P = dupAcks inc.agreed (entries inc.log ++ [rx]) := by
    rw [hPd, dupAcks_append_congCwnd _ _ _ hurC]
  have hdupE : dupAcks inc.agreed (entries inc.log ++ rx :: (ur ++ ld :: q)) =
      dupAcks inc.agreed (entries inc.log ++ [rx]) := by
    rw [hsplit, dupAcks_append_congCwnd _ _ _ hqC, dupAcks_snoc_lossDetected, hdupP]
  have hloss1 : lossEpisode inc.agreed (entries inc.log ++ [rx]) =
      lossEpisode inc.agreed (entries inc.log) :=
    lossEpisode_snoc_received_old _ _ _ _ (by rw [hproj]; exact hnew)
  have hlossP : lossEpisode inc.agreed P = lossEpisode inc.agreed (entries inc.log) := by
    rw [hPd, lossEpisode_append_congCwnd _ _ _ hurC, hloss1]
  have hprojP : proj P = proj (entries inc.log ++ [rx]) := by
    rw [hPd, TcpProtoSpec.SendStream.proj_append, hurP, List.append_nil]
  have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
    rw [(hm.snd_sync hft (by have := env.una_le_max; have := env.iss_le_una; omega)).1]; rfl
  have hst1 := TcpLayerTopCloseArriveOpenFinRfc.sndState_snoc_received_process_ack
    inc.agreed inc.proto x hact hack hiss
  have hnxt1 : (sndState inc.agreed (proj P)).nxt = UInt32.ofNat c.send.max.val := by
    rw [hprojP, TcpLayerTopDataRfcRx.proj_snoc_received, hproj, hst1]; exact env.snd_nxt
  have hiss1 : (sndState inc.agreed (proj P)).iss.isSome = true := by
    rw [hprojP, TcpLayerTopDataRfcRx.proj_snoc_received, hproj, hst1]; exact hiss
  have huna1 : (sndState inc.agreed (proj P)).una = UInt32.ofNat c.send.una.val := by
    rw [hprojP, TcpLayerTopDataRfcRx.proj_snoc_received, hproj,
      TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x
        (TcpLayerTopDataGeneralGo.not_lt32_of_eq (hak.trans env.snd_una.symm))]
    exact env.snd_una
  have hl2 : lossEpisode inc.agreed (P ++ [ld]) =
      (some { recover := (sndState inc.agreed (proj P)).nxt,
              segments := outstandingSegments inc.agreed P,
              flight := if (sndState inc.agreed (proj P)).iss.isSome then
                ((sndState inc.agreed (proj P)).nxt -
                  (sndState inc.agreed (proj P)).una).toNat else 0 },
        (lossEpisode inc.agreed (entries inc.log)).2) := by
    rw [lossEpisode_snoc_lossDetected _ _ _ _ (by rw [hlossP]; exact hnoEp), hlossP]
  have hlossE : lossEpisode inc.agreed (entries inc.log ++ rx :: (ur ++ ld :: q)) =
      lossEpisode inc.agreed (P ++ [ld]) := by
    rw [hsplit, lossEpisode_append_congCwnd _ _ _ hqC]
  have hrtoE : rtoRecoveryPoint inc.agreed (entries inc.log ++ rx :: (ur ++ ld :: q)) =
      rtoRecoveryPoint inc.agreed (entries inc.log) := by
    rw [hsplit, rtoRecoveryPoint_append_congCwnd _ _ _ hqC, rtoRecoveryPoint_snoc_lossDetected,
      hPd, rtoRecoveryPoint_append_congCwnd _ _ _ hurC,
      rtoRecoveryPoint_snoc_received_old _ _ _ _ (by rw [hproj]; exact hnew)]
  have hsplit2 : entries inc.log ++ rx :: (ur ++ ld :: q) =
      ((P ++ [ld]) ++ [Entry.congestion t cv]) ++
        TcpLayerTopDataProcBurst.optCwnd reduced t := by
    rw [hPd]; simp [q]
  have hcn : congestionNow (entries inc.log ++ rx :: (ur ++ ld :: q)) = some cv := by
    rw [hsplit2]
    cases reduced
    · rw [TcpLayerTopDataProcBurst.optCwnd_false, List.append_nil,
        TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion]
    · rw [TcpLayerTopDataProcBurst.optCwnd_true,
        TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
          (fun _ _ h => by cases h)
          (fun _ _ h => by cases h),
        TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion]
  have hrxs : (rxs (inc.proto ++ [.received x] ++ proj q)).filter
      (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) ++
        [x] := by
    rw [TcpLayerTopDataGeneralGoAckObs.rxs_cwnd _ _
        (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj (fun e he => by
          rcases hqC e he with h | h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inl h))),
      TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
    simp [hact, hack]
  have hmax1 : 1 ≤ c.send.max.val := by
    have h1 := env.iss_lo
    have hc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    have := env.iss_le_una; have := env.una_le_max
    omega
  have hqS : ∀ e ∈ ur ++ ld :: q, ∀ s n, e ≠ .sent s n := by
    intro e he s n h
    rcases List.mem_append.mp he with he | he
    · obtain ⟨_, _, he'⟩ := hurU e he
      rw [he'] at h; cases h
    rcases List.mem_cons.mp he with he | he
    · rw [he, hldd] at h; cases h
    · rcases hqC e he with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
  refine ⟨⟨cv, hcn, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hagreed, hmss]; exact o2
  · rw [hagreed, hmss, hends]; exact o3
  · rw [hdupE]; exact hdup.1
  · rw [hdupE]; exact hdup.2
  · rw [hrecovery, hlossE, hl2]; simp
  · rw [hlossE, hl2]; intro _; rfl
  · -- the new loss episode
    rw [hlossE, hl2]
    intro ep hep
    obtain rfl := Option.some.inj hep
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (sndState inc.agreed (proj P)).nxt = _
      rw [hnxt1, hrecover]
      congr 1
      omega
    · show (if _ then _ else _) = _
      rw [ite_eq_left_of_eq_true _ _ (eq_true hiss1), hnxt1, huna1, hlf]
      exact TcpLayerTopDataProcPos.ofNat32_sub_toNat env.una_le_max
        (by have := env.flight_le; omega)
    · rw [huna, hrecover]; have := env.una_le_max; omega
    · rw [hrecover, hmax]; omega
    · show _ ≤ max (outstandingSegments inc.agreed P / 2) 1
      rw [show outstandingSegments inc.agreed P =
        outstandingSegments inc.agreed (entries inc.log ++ [rx]) from houtU]
      exact hbudget
    · intro hpos; omega
    · -- an earlier send is in no running episode at the duplicate ACK itself
      intro i s n _ hget _ _ hcont _ _
      exfalso
      obtain ⟨hi', -⟩ := sent_index_before hqS (fun _ _ h => by rw [hrxd] at h; cases h) hget
      have hk : (lossEpisode inc.agreed ((entries inc.log ++ rx :: (ur ++ ld :: q)).take
          ((entries inc.log).length + 1))).1.isSome = true :=
        hcont _ (by omega) (by simp [hent])
      have htake : (entries inc.log ++ rx :: (ur ++ ld :: q)).take
          ((entries inc.log).length + 1) = entries inc.log ++ [rx] := by
        simp [List.take_append]
      rw [htake, hloss1, hnoEp] at hk
      cases hk
  · -- no post-RTO recovery point (`hnoRto`)
    rw [hrtoE, hnoRto]
    exact ⟨fun h => absurd rfl h, fun _ h => by cases h⟩
  · rw [hwin, hrxs]; simp
  · intro r hr
    rw [hrxs] at hr
    simp at hr
    subst hr; exact hlast
  · -- the congestion history
    obtain ⟨prev, avoid, -⟩ := o12
    refine ⟨?_, ?_, ?_⟩
    · unfold rowPreviousLoss at prev ⊢
      rw [hent, hagr, hlossE, hl2]
      dsimp only
      rw [hpls, hple, huna]
      rw [hnoEp] at prev
      revert prev
      cases (lossEpisode inc.agreed (entries inc.log)).2 with
      | none => exact id
      | some w =>
        rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
        exact ⟨a1, a2, a3, a4, fun _ => a5 rfl, a6, a7, a8⟩
    · unfold rowAvoidanceHistory at avoid ⊢
      rw [hent, hagr]
      dsimp only at avoid ⊢
      intro i s n hi hget hss y hy1 hy2 hocc hstay
      obtain ⟨hi', hget'⟩ := sent_index_before hqS (fun _ _ h => by rw [hrxd] at h; cases h) hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hi')] at hss
      rw [huna] at hy1
      rw [hmax] at hy2
      have hlen : (entries inc.log ++ rx :: (ur ++ ld :: q)).length =
          (entries inc.log).length + ((ur ++ ld :: q).length + 1) := by
        simp only [List.length_append, List.length_cons]
      rw [hlen]
      refine avoid_step hy2 (hround.imp (congrArg UScalar.val) (congrArg UScalar.val)) ?_ ?_
        (avoid i s n hi' hget' hss y hy1 hy2 hocc (stay_of_prefix (by simp) hstay))
      · refine sum_range_add _ _ _ _ _ _ (fun k hk => by simp only [decide_eq_decide]; omega)
          (fun k hk => ?_) (fun k hk1 hk2 => ?_)
        · rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]
        · rcases index_split hk1 with rfl | ⟨j, rfl⟩
          · rw [get_at_arrival]
          · rw [get_after_arrival, take_after_arrival]
            rcases Nat.lt_or_ge j ur.length with hju | hju
            · -- the urgent report adds no growth
              rw [List.getElem?_append_left hju, List.getElem?_eq_getElem hju]
              obtain ⟨tu, nu, heu⟩ := hurU _ (List.getElem_mem hju)
              rw [heu]
            · obtain ⟨j2, rfl⟩ : ∃ j2, j = ur.length + j2 := ⟨j - ur.length, by omega⟩
              rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
              cases j2 with
              | zero => rfl
              | succ j2 =>
                rw [List.getElem?_cons_succ]
                have htk : (ur ++ ld :: q).take (ur.length + (j2 + 1)) =
                    ur ++ ld :: q.take j2 := by
                  rw [List.take_append, List.take_of_length_le (by omega),
                    show ur.length + (j2 + 1) - ur.length = j2 + 1 by omega, List.take_succ_cons]
                rw [htk]
                have hcg : caGrowth inc.agreed (entries inc.log ++ rx :: (ur ++ ld :: q.take j2)) =
                    false := by
                  rw [show entries inc.log ++ rx :: (ur ++ ld :: q.take j2) =
                    (entries inc.log ++ rx :: ur) ++ ld :: q.take j2 by simp]
                  exact caGrowth_after_loss _ _ _ _ _ (fun e he => hqR e (List.mem_of_mem_take he))
                cases hj : q[j2]? with
                | none => cases congestionNow _ <;> rfl
                | some e =>
                  rcases hqC e (List.mem_of_getElem? hj) with ⟨t', cv', rfl⟩ | ⟨t', rfl⟩ |
                      ⟨t', n', rfl⟩
                  · cases congestionNow _ <;> simp [hcg]
                  · cases congestionNow _ <;> rfl
                  · cases congestionNow _ <;> rfl
      · unfold maxSmssInRange
        rw [hlen]
        exact foldl_max_range_add _ _ _ _ _ _ (fun k hk => by simp only [decide_eq_decide]; omega)
          (fun k hk => by rw [List.getElem?_append_left hk])
    · -- the repair history: the loss detection ends the premise of every earlier repair
      refine rowRepairHistory_of_kill ((entries inc.log).length + 1 + ur.length) ld ?_
        (Or.inl ⟨_, _, hldd⟩) ?_
      · rw [hent, get_after_arrival, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero]
      · intro i x' m' hi hget
        rw [hent] at hget
        obtain ⟨j, rfl⟩ : ∃ j, i = (entries inc.log).length + 1 + (ur.length + 1 + j) :=
          ⟨i - (entries inc.log).length - 1 - ur.length - 1, by omega⟩
        rw [get_after_arrival, List.getElem?_append_right (by omega),
          show ur.length + 1 + j - ur.length = j + 1 by omega, List.getElem?_cons_succ] at hget
        rcases hqC _ (List.mem_of_getElem? hget) with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

#print axioms same_ack_cong_sync_third

end ThirdField

section AckFirst

open TcpLayerArrive (bind_ok_inv)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `duplicate` when it starts fast retransmit (`DupFirstGuard` at SND.UNA on
the last window heard): three duplicate ACKs, `round_end` kept, the new
episode's budget initialised with no segment of its round sent, and the
previous loss window kept. Read from the translated `duplicate`. -/
theorem duplicate_first_cold {c d : conn.Conn B E} {window : U16} {ece newSack : Bool}
    (hmss : c.congestion.mss.val ≤ 65535)
    (hhas : c.has_rx_ack_window = true) (hlast : c.last_rx_ack_window = window)
    (hguard : TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una)
    (h : arrive.Conn.duplicate iR iM eR eM c window ece newSack = ok d) :
    d.congestion.duplicate_acks.val = 3 ∧ d.congestion.round_end = c.congestion.round_end ∧
      d.send_cold.ep_seg_sent.val = 0 ∧
      d.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
      d.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧
      d.congestion.recovery = .Fast ∧
      (1 < d.send_cold.ep_seg_budget.val →
        0 < c.send_cold.largest_flight_segment.val ∧
        d.send_cold.ep_seg_budget.val ≤ max ((((c.send.max.val - c.send.una.val) -
          (TcpLayerTopCloseArriveCcSpec.recoverySynLen c c.send.una c.send.max +
            TcpLayerTopCloseArriveCcSpec.recoveryFinLen c c.send.una c.send.max) +
          c.send_cold.largest_flight_segment.val - 1) /
            c.send_cold.largest_flight_segment.val) / 2) 1) ∧
      (d.cc.cubic.epoch_active = false ∨ (c.settings.algorithm = .Reno ∧ d.cc.cubic = c.cc.cubic)) := by
  have notFast : c.incarnation.congestion.recovery ≠ .Fast := hguard.1
  have recoveryCase :
      (match c.incarnation.congestion.recovery with
       | .None => ok (congestion.Recovery.None, false)
       | .Fast => ok (congestion.Recovery.Fast, true)
       | .Timeout => ok (congestion.Recovery.Timeout, false)) =
        ok (c.incarnation.congestion.recovery, false) := by
    cases hc : c.incarnation.congestion.recovery
    · rfl
    · exact (notFast hc).elim
    · rfl
  unfold arrive.Conn.duplicate at h
  have h := (congrArg (fun x => Std.bind x _) recoveryCase).symm.trans h
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
  have unchanged :
      { c with incarnation.congestion.recovery := c.incarnation.congestion.recovery } = c := rfl
  have skips : ((¬ c.incarnation.has_rx_ack_window) ||
      (c.incarnation.last_rx_ack_window != window)) = false := by
    change c.incarnation.has_rx_ack_window = true at hhas
    change c.incarnation.last_rx_ack_window = window at hlast
    simp [hhas, hlast]
  change (if ((¬ c.incarnation.has_rx_ack_window) ||
      (c.incarnation.last_rx_ack_window != window)) = true then _ else _) = _ at h
  simp only [skips, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨flight, hflight, h⟩ := bind_ok_inv h
  have hflv : flight.val = c.send.max.val - c.send.una.val := by
    rw [TcpEffect.Congestion.flight_eq] at hflight
    obtain ⟨r0, hr0, hr0v⟩ := TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec c.send.max c.send.una
    rw [← ok_inj (hr0.symm.trans hflight)]
    exact hr0v
  obtain ⟨⟨r, wasFast⟩, hr, h⟩ := bind_ok_inv h
  obtain ⟨hrec, hwas⟩ := Prod.mk.inj (ok_inj (recoveryCase.symm.trans hr))
  subst hrec hwas
  obtain ⟨⟨sc, lossFlight⟩, hsc, h⟩ := bind_ok_inv h
  have hscv : sc = c.incarnation.send_cold := by
    split at hsc
    · obtain ⟨_, _, hsc⟩ := bind_ok_inv hsc
      exact (Prod.mk.inj (ok_inj hsc)).1.symm
    · exact (Prod.mk.inj (ok_inj hsc)).1.symm
  subst hscv
  -- the algorithm's step: the third duplicate ACK
  obtain ⟨⟨cA, ccA, res⟩, hA, h⟩ := bind_ok_inv h
  have hcg : ({ c.congestion with recovery := c.congestion.recovery } : congestion.Congestion) =
      c.congestion := rfl
  have hstep : cA.duplicate_acks.val = 3 ∧ cA.round_end = c.congestion.round_end ∧
      res = conn.Resend.First ∧ cA.recovery = .Fast := by
    cases halg : c.settings.algorithm <;> rw [halg] at hA
    · obtain ⟨⟨c2, r1⟩, h2, hA⟩ := bind_ok_inv hA
      have h2' : congestion.duplicate_ack c.congestion lossFlight c.send.una c.send.max =
          ok (c2, r1) := h2
      have e := ok_inj hA
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, -, e4⟩ := e
      obtain ⟨c2', r1', hrun, -, -, -, -, -, hfirst, hfa, _⟩ :=
        TcpLayerTopCloseArriveCcSpec.duplicate_ack_total_spec c.congestion lossFlight
          c.send.una c.send.max hmss
      have hround := duplicate_ack_round h2'
      rw [hrun] at h2'
      obtain ⟨h2a, h2b⟩ := Prod.mk.inj (ok_inj h2')
      have hF : r1' = conn.Resend.First := hfirst.mpr hguard
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← e1, ← h2a]; exact (hfa hF).2.1
      · rw [← e1, hround]
      · rw [← e4, ← h2b]; exact hF
      · rw [← e1, ← h2a]; exact (hfa hF).1
    · obtain ⟨⟨c2, cb, r1⟩, h2, hA⟩ := bind_ok_inv hA
      have h2' : congestion.cubic_duplicate_ack c.congestion c.cc.cubic lossFlight c.send.una
          c.send.max = ok (c2, cb, r1) := h2
      have e := ok_inj hA
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, -, e4⟩ := e
      obtain ⟨c2', cb', r1', hrun, -, -, -, -, -, hfirst, hfa, _⟩ :=
        TcpLayerTopCloseArriveCcSpec.cubic_duplicate_ack_total_spec c.congestion c.cc.cubic
          lossFlight c.send.una c.send.max hmss
      have hround := cubic_duplicate_ack_round h2'
      rw [hrun] at h2'
      have e' := ok_inj h2'
      simp only [Prod.mk.injEq] at e'
      obtain ⟨h2a, -, h2c⟩ := e'
      have hF : r1' = conn.Resend.First := hfirst.mpr hguard
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← e1, ← h2a]; exact (hfa hF).2.1
      · rw [← e1, hround]
      · rw [← e4, ← h2c]; exact hF
      · rw [← e1, ← h2a]; exact (hfa hF).1
  obtain ⟨hdA, hrA, hres, hfA⟩ := hstep
  have epochStep : ccA.cubic.epoch_active = false ∨
      (c.settings.algorithm = .Reno ∧ ccA.cubic = c.cc.cubic) := by
    cases algorithm : c.settings.algorithm <;> rw [algorithm] at hA
    · obtain ⟨⟨_, _⟩, _, hA⟩ := bind_ok_inv hA
      have eq := ok_inj hA
      simp only [Prod.mk.injEq] at eq
      exact Or.inr ⟨rfl, congrArg conn.Cc.cubic eq.2.1.symm⟩
    · obtain ⟨⟨_, _, _⟩, step, hA⟩ := bind_ok_inv hA
      have eq := ok_inj hA
      simp only [Prod.mk.injEq] at eq
      obtain ⟨updatedEq, ccEq, _⟩ := eq
      rw [← ccEq]
      rcases TcpLayerTopDataGeneralGoReactCong.cubic_duplicate_ack_epoch step notFast with stopped | kept
      · exact Or.inl stopped
      · exact (notFast (kept.2.2.symm.trans (by rw [updatedEq]; exact hfA))).elim
  subst hres
  -- the ECN-Echo minimum
  obtain ⟨cE, hE, h⟩ := bind_ok_inv h
  have hEf : cE.duplicate_acks = cA.duplicate_acks ∧ cE.round_end = cA.round_end ∧
      cE.recovery = cA.recovery := by
    split at hE
    · obtain ⟨_, _, hE⟩ := bind_ok_inv hE
      obtain ⟨_, _, hE⟩ := bind_ok_inv hE
      rw [← ok_inj hE]; exact ⟨rfl, rfl, rfl⟩
    · rw [← ok_inj hE]; exact ⟨rfl, rfl, rfl⟩
  -- Limited Transmit's credit
  obtain ⟨self2, grantRun, h⟩ := bind_ok_inv h
  have h2 : self2.congestion = cE ∧
      self2.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
      self2.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧ self2.cc = ccA := by
    split at grantRun
    · rewrite [conn.Conn.end_limited_credit_eq] at grantRun
      rw [← ok_inj grantRun]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨⟨_, _⟩, _, grantRun⟩ := bind_ok_inv grantRun
      obtain ⟨_, _, grantRun⟩ := bind_ok_inv grantRun
      obtain ⟨⟨_, _⟩, _, grantRun⟩ := bind_ok_inv grantRun
      simp only [uncurry_apply_pair] at grantRun
      rw [← ok_inj grantRun]
      exact ⟨rfl, rfl, rfl, rfl⟩
  have h2k : self2.incarnation.send = c.incarnation.send ∧
      self2.send_cold.largest_flight_segment = c.send_cold.largest_flight_segment := by
    split at grantRun
    · rewrite [conn.Conn.end_limited_credit_eq] at grantRun
      rw [← ok_inj grantRun]
      exact ⟨rfl, rfl⟩
    · obtain ⟨⟨_, _⟩, _, grantRun⟩ := bind_ok_inv grantRun
      obtain ⟨_, _, grantRun⟩ := bind_ok_inv grantRun
      obtain ⟨⟨_, _⟩, _, grantRun⟩ := bind_ok_inv grantRun
      simp only [uncurry_apply_pair] at grantRun
      rw [← ok_inj grantRun]
      exact ⟨rfl, rfl⟩
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  obtain rfl : b = true := (ok_inj hb).symm
  simp only [↓reduceIte, Bool.false_eq_true] at h
  -- the fast retransmit: budget, successive-loss cap, ECN-Echo cap, CWR
  obtain ⟨self3, hs3, h⟩ := bind_ok_inv h
  have h3 : self3.congestion.duplicate_acks.val = 3 ∧
      self3.congestion.round_end = c.congestion.round_end ∧
      self3.send_cold.ep_seg_sent.val = 0 ∧
      self3.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
      self3.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧
      self3.congestion.recovery = .Fast ∧
      (1 < self3.send_cold.ep_seg_budget.val →
        0 < c.send_cold.largest_flight_segment.val ∧
        self3.send_cold.ep_seg_budget.val ≤ max ((((c.send.max.val - c.send.una.val) -
          (TcpLayerTopCloseArriveCcSpec.recoverySynLen c c.send.una c.send.max +
            TcpLayerTopCloseArriveCcSpec.recoveryFinLen c c.send.una c.send.max) +
          c.send_cold.largest_flight_segment.val - 1) /
            c.send_cold.largest_flight_segment.val) / 2) 1) ∧
      (self3.cc.cubic.epoch_active = false ∨ (c.settings.algorithm = .Reno ∧ self3.cc.cubic = c.cc.cubic)) := by
    obtain ⟨s0, hs0, hs3⟩ := bind_ok_inv hs3
    have e0 : s0.congestion = self2.congestion ∧
        s0.send_cold.prev_loss_start = self2.send_cold.prev_loss_start ∧
        s0.send_cold.prev_loss_end = self2.send_cold.prev_loss_end ∧ s0.cc = self2.cc := by
      rewrite [conn.Conn.clear_limited_transmit_eq] at hs0
      simp only [lift, bind_ok] at hs0
      split at hs0 <;> rw [← ok_inj hs0] <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have e0k : s0.incarnation.send = self2.incarnation.send ∧
        s0.send_cold.largest_flight_segment = self2.send_cold.largest_flight_segment := by
      rewrite [conn.Conn.clear_limited_transmit_eq] at hs0
      simp only [lift, bind_ok] at hs0
      split at hs0 <;> rw [← ok_inj hs0] <;> exact ⟨rfl, rfl⟩
    obtain ⟨s4, hs4, hs3⟩ := bind_ok_inv hs3
    obtain ⟨b1, b3, b4, b5, bcc⟩ := init_recovery_budget_cold hs4
    have b8 := init_recovery_budget_le hs4
    obtain ⟨s5, hs5, hs3⟩ := bind_ok_inv hs3
    obtain ⟨k1, k2, k3, k4, kcc⟩ := cap_successive_loss_keep hs5
    obtain ⟨s6, hs6, hs3⟩ := bind_ok_inv hs3
    have e6 : s6.congestion.duplicate_acks = s5.congestion.duplicate_acks ∧
        s6.congestion.round_end = s5.congestion.round_end ∧ s6.send_cold = s5.send_cold ∧
        s6.congestion.recovery = s5.congestion.recovery ∧ s6.cc = s5.cc := by
      split at hs6
      · iterate 3 (obtain ⟨_, _, hs6⟩ := bind_ok_inv hs6)
        rw [← ok_inj hs6]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · rw [← ok_inj hs6]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨⟨_, _⟩, -, hs3⟩ := bind_ok_inv hs3
    obtain ⟨⟨_, _⟩, -, hs3⟩ := bind_ok_inv hs3
    obtain ⟨m1, m2, mcc⟩ := refresh_cold_mask_cold (iR := iR) (iM := iM) (eR := eR) (eM := eM) hs3
    have c5 : s4.congestion = self2.congestion := b5.trans e0.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [m2]; change s6.congestion.duplicate_acks.val = 3
      rw [e6.1, k1, c5, h2.1, hEf.1]; exact hdA
    · rw [m2]; change s6.congestion.round_end = _
      rw [e6.2.1, k2, c5, h2.1, hEf.2.1, hrA]
    · rw [m1]; change s6.send_cold.ep_seg_sent.val = 0
      rw [e6.2.2.1, k3]; exact b1
    · rw [m1]; change s6.send_cold.prev_loss_start = _
      rw [e6.2.2.1, k3, b3]; exact e0.2.1.trans h2.2.1
    · rw [m1]; change s6.send_cold.prev_loss_end = _
      rw [e6.2.2.1, k3, b4]; exact e0.2.2.1.trans h2.2.2.1
    · rw [m2]; change s6.congestion.recovery = _
      rw [e6.2.2.2.1, k4, c5, h2.1, hEf.2.2]; exact hfA
    · intro hgt
      rw [m1] at hgt ⊢
      change 1 < s6.send_cold.ep_seg_budget.val at hgt
      change 0 < _ ∧ s6.send_cold.ep_seg_budget.val ≤ _
      rw [e6.2.2.1, k3] at hgt ⊢
      have hs0send : s0.incarnation.send = c.incarnation.send := e0k.1.trans h2k.1
      have hs0L : s0.incarnation.send_cold.largest_flight_segment =
          c.incarnation.send_cold.largest_flight_segment := e0k.2.trans h2k.2
      obtain ⟨hpos, hle⟩ := b8 hgt
      simp only [TcpLayerTopCloseArriveCcSpec.recoverySynLen,
        TcpLayerTopCloseArriveCcSpec.recoveryFinLen] at hle
      try dsimp only at hpos
      rw [hs0send, hs0L, hflv] at hle
      rw [hs0L] at hpos
      refine ⟨hpos, ?_⟩
      simp only [TcpLayerTopCloseArriveCcSpec.recoverySynLen,
        TcpLayerTopCloseArriveCcSpec.recoveryFinLen]
      exact hle
    · rw [mcc]
      change s6.cc.cubic.epoch_active = false ∨
        (c.settings.algorithm = .Reno ∧ s6.cc.cubic = c.cc.cubic)
      rw [e6.2.2.2.2, kcc, bcc, e0.2.2.2, h2.2.2.2]
      exact epochStep
  obtain ⟨⟨r1, b1⟩, hb1, h⟩ := bind_ok_inv h
  obtain ⟨⟨r2, b2⟩, hb2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hrec1 : r1 = self3.congestion.recovery := by
    cases hc : self3.congestion.recovery <;> simp only [hc] at hb1 <;>
      exact (Prod.mk.inj (ok_inj hb1)).1.symm
  have hrep1 : r2 = self3.congestion.repair := by
    cases hc : self3.congestion.repair <;> simp only [hc] at hb2 <;>
      exact (Prod.mk.inj (ok_inj hb2)).1.symm
  have same : ({ self3 with incarnation.congestion :=
      { self3.congestion with recovery := r1, repair := r2 } } : conn.Conn B E) = self3 := by
    rw [hrec1, hrep1]
  rw [same] at h
  split at h
  · obtain ⟨hcg2, -, cc, hfr, -⟩ := TcpLayerTopDataGeneralGoReactCong.sack_recovery_congestion h
    have hsent := sack_recovery_sent h
    obtain ⟨-, -, -, f4, f5, -, f7, -⟩ := hfr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcg2]; exact h3.1
    · rw [hcg2]; exact h3.2.1
    · rw [hsent]; exact h3.2.2.1
    · rw [f4]; exact h3.2.2.2.1
    · rw [f5]; exact h3.2.2.2.2.1
    · rw [hcg2]; exact h3.2.2.2.2.2.1
    · intro hgt
      rw [f7] at hgt ⊢
      exact h3.2.2.2.2.2.2.1 hgt
    · rw [cc]
      exact h3.2.2.2.2.2.2.2
  · rw [← ok_inj h]
    exact h3

theorem duplicate_epoch {c d : conn.Conn B E} {window : U16} {ece newSack : Bool}
    (mss : c.congestion.mss.val ≤ 65535)
    (run : arrive.Conn.duplicate iR iM eR eM c window ece newSack = ok d) :
    d.cc.cubic.epoch_active = false ∨
      (d.cc.cubic = c.cc.cubic ∧ (c.settings.algorithm = .Cubic →
        d.congestion.recovery = c.congestion.recovery ∧
        (c.congestion.recovery ≠ .Fast → d.congestion.cwnd = c.congestion.cwnd))) := by
  have quiet := TcpLayerTopDataGeneralGoReactCong.duplicate_quiet mss run
  by_cases moved : c.has_rx_ack_window = false ∨ c.last_rx_ack_window ≠ window
  · obtain ⟨keep, congestion, _, cc, _⟩ := quiet.1 moved
    exact Or.inr ⟨congrArg conn.Cc.cubic cc,
      fun _ => ⟨by rw [congestion],
        fun notFast => congrArg (fun x : conn.Conn B E => x.congestion.cwnd) (keep notFast)⟩⟩
  have heard : c.has_rx_ack_window = true := by
    cases read : c.has_rx_ack_window
    · exact (moved (Or.inl read)).elim
    · rfl
  have last : c.last_rx_ack_window = window :=
    Classical.byContradiction fun different => moved (Or.inr different)
  by_cases first : TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una
  · obtain ⟨_, _, _, _, _, _, _, stopped⟩ := duplicate_first_cold mss heard last first run
    rcases stopped with stopped | ⟨reno, cc⟩
    · exact Or.inl stopped
    · exact Or.inr ⟨cc, fun cubic => by rw [reno] at cubic; cases cubic⟩
  · obtain ⟨congestion, cc, _⟩ := quiet.2 heard last first
    exact Or.inr ⟨congrArg conn.Cc.cubic cc,
      fun _ => ⟨by rw [congestion.1], congestion.2.2.2.1⟩⟩

#print axioms duplicate_first_cold

end AckFirst
end TcpLayerTopDataGeneralGoSameAckCong
