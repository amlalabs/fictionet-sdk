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
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckCong

open TcpLayerArrive (ok_inj)

section QuietField

open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopFrame (Fld)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `RowMatchesInc.cong_sync` of the processed row for the record's new log
`inc.log ++ .received x m :: (ur ++ rq)`, on an arrival that acknowledges
nothing new and starts no loss episode: `ur` is the optional urgent report,
`rq` is empty when cwnd and ssthresh are kept, and otherwise one congestion
record of the row's values (and `cwndReduced`).
The row facts are what the ACK check and the receive tail leave (SND.UNA,
SND.MAX, the agreement, the ends, the SMSS, the recover point and the
recovery state kept, the duplicate count up by one on a duplicate ACK,
`round_end` kept or set to SND.MAX, the cold send state kept, and the window
of this segment heard). `hlatch`: a record after three duplicate ACKs is
taken by `inRecovery` as the start of fast recovery, so the row must already
be in fast recovery then. -/
theorem same_ack_cong_sync_quiet
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {ur rq : List (Entry Msg)}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnew : acksNew inc.agreed inc.proto x = false)
    (huna : c'.send.una = c.send.una) (hmax : c'.send.max = c.send.max)
    (hagreed : c'.agreed = c.agreed) (hends : c'.ends = c.ends)
    (hmss : c'.congestion.mss = c.congestion.mss)
    (hrecover : c'.congestion.recover = c.congestion.recover)
    (hrecovery : c'.congestion.recovery = c.congestion.recovery)
    (hdup : c'.congestion.duplicate_acks.val =
      if isDuplicateAck inc.agreed inc.proto x then
        min (2 ^ 64 - 1) (c.congestion.duplicate_acks.val + 1)
      else c.congestion.duplicate_acks.val)
    (hround : c'.congestion.round_end = c.congestion.round_end ∨
      c'.congestion.round_end = c.send.max)
    (hcold : c'.send_cold.loss_flight = c.send_cold.loss_flight ∧
      c'.send_cold.ep_seg_budget = c.send_cold.ep_seg_budget ∧

      c'.send_cold.ep_last_seq = c.send_cold.ep_last_seq ∧
      (c'.send_cold.ep_min_until, c'.send_cold.ep_round_until) =
    (c.send_cold.ep_min_until, c.send_cold.ep_round_until) ∧
      c'.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
      c'.send_cold.prev_loss_end = c.send_cold.prev_loss_end)
    (roundSent : c'.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨
      (c'.send_cold.ep_seg_sent = 0#u64 ∧
        (sackAgreed inc.proto = true ∨ c.send.una = c.send.max)))
    (hwin : c'.has_rx_ack_window = true)
    (hlast : c'.last_rx_ack_window.val = x.seg.header.window.toNat)
    (hur : ur = [] ∨ ∃ tu n, ur = [Entry.report tu (.urgent n)])
    (hrq : (rq = [] ∧ c'.congestion.cwnd = c.congestion.cwnd ∧
        c'.congestion.ssthresh = c.congestion.ssthresh) ∨
      ∃ t reduced, rq = Entry.congestion t
        ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ ::
        TcpLayerTopDataProcBurst.optCwnd reduced t)
    (hlatch : rq ≠ [] → fastRetransmitRecord inc.agreed (entries inc.log ++ [Entry.received x m]) = true →
      c.congestion.recovery = .Fast)
    (hqcw : c.congestion.recovery ≠ .Fast →
      c'.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
      c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val)
    (hnotw : c.state ≠ .TimeWait) :
    Fld.cong_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: (ur ++ rq))) := by
  dsimp only [Fld.holds]
  intro _ _
  have hurU : ∀ e ∈ ur, ∃ t n, e = Entry.report t (.urgent n) := by
    rcases hur with rfl | ⟨tu, n, rfl⟩
    · intro e he; cases he
    · intro e he; rw [List.mem_singleton] at he; exact ⟨tu, n, he⟩
  have hrqC : ∀ e ∈ rq, CongCwnd e :=
    congCwnd_of_quiet_rs (hrq.imp (fun h => h.1) id)
  -- the reaction after the receive: the optional urgent report, then `rq`
  generalize hrsdef : ur ++ rq = rs
  have hrsC : ∀ e ∈ rs, CongCwnd e := by
    rw [← hrsdef]
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact Or.inr (Or.inr (hurU e he))
    · exact hrqC e he
  have hrsR : ∀ e ∈ rs, e.isReaction = true := fun e he => congCwnd_isReaction (hrsC e he)
  have hent : entries (procInc inc (Entry.received x m :: rs)).log =
      entries inc.log ++ Entry.received x m :: rs := procInc_entries _ _
  have hproto : (procInc inc (Entry.received x m :: rs)).proto =
      inc.proto ++ [.received x] ++ proj rs :=
    TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m rs
  have hagr : (procInc inc (Entry.received x m :: rs)).agreed = inc.agreed := rfl
  rw [hent, hproto, hagr]
  have hsplit : entries inc.log ++ Entry.received x m :: rs =
      (entries inc.log ++ [Entry.received x m]) ++ rs := by simp
  have hproj : proj (entries inc.log) = inc.proto := rfl
  -- the log observers
  have hdupE : dupAcks inc.agreed (entries inc.log ++ Entry.received x m :: rs) =
      if isDuplicateAck inc.agreed inc.proto x then dupAcks inc.agreed (entries inc.log) + 1
      else dupAcks inc.agreed (entries inc.log) := by
    rw [hsplit, dupAcks_append_congCwnd _ _ _ hrsC, TcpLayerTopDataProcSnd.dupAcks_snoc_rx,
      hproj, hnew]
    rfl
  have hlossE : lossEpisode inc.agreed (entries inc.log ++ Entry.received x m :: rs) =
      lossEpisode inc.agreed (entries inc.log) := by
    rw [hsplit, lossEpisode_append_congCwnd _ _ _ hrsC,
      lossEpisode_snoc_received_old _ _ _ _ (by rw [hproj]; exact hnew)]
  have hrtoE : rtoRecoveryPoint inc.agreed (entries inc.log ++ Entry.received x m :: rs) =
      rtoRecoveryPoint inc.agreed (entries inc.log) := by
    rw [hsplit, rtoRecoveryPoint_append_congCwnd _ _ _ hrsC,
      rtoRecoveryPoint_snoc_received_old _ _ _ _ (by rw [hproj]; exact hnew)]
  have hrx : inRecovery inc.agreed (entries inc.log ++ [Entry.received x m]) =
      inRecovery inc.agreed (entries inc.log) := by
    rw [TcpLayerTopDataProcSnd.inRecovery_snoc_rx, hproj, hnew]; rfl
  -- the urgent report moves neither the recovery state nor the last fast retransmit
  have hurRec : inRecovery inc.agreed ((entries inc.log ++ [Entry.received x m]) ++ ur) =
      inRecovery inc.agreed (entries inc.log ++ [Entry.received x m]) := by
    rcases hur with rfl | ⟨tu, n, rfl⟩
    · rw [List.append_nil]
    · exact TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_nonCong_reaction _ _ _
        (Or.inr (Or.inl ⟨tu, _, rfl⟩))
  have hurFrr : fastRetransmitRecord inc.agreed ((entries inc.log ++ [Entry.received x m]) ++ ur) =
      fastRetransmitRecord inc.agreed (entries inc.log ++ [Entry.received x m]) := by
    rcases hur with rfl | ⟨tu, n, rfl⟩
    · rw [List.append_nil]
    · exact fastRetransmitRecord_snoc_reaction _ _ _ rfl
  obtain ⟨hrec1, hrec2⟩ := inRecovery_append_congCwnd inc.agreed
    ((entries inc.log ++ [Entry.received x m]) ++ ur) rq hrqC
  have hfull : ((entries inc.log ++ [Entry.received x m]) ++ ur) ++ rq =
      entries inc.log ++ Entry.received x m :: rs := by rw [← hrsdef]; simp
  rw [hurRec, hrx, hfull] at hrec1
  rw [hurRec, hurFrr, hrx, hfull] at hrec2
  have hrxs : (rxs (inc.proto ++ [.received x] ++ proj rs)).filter
      (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) ++
        [x] := by
    rw [TcpLayerTopDataGeneralGoAckObs.rxs_cwnd _ _
        (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj (fun e he => by
          rcases hrsC e he with h | h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inl h))),
      TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
    simp [hact, hack]
  -- the previous row's field
  have hold : Fld.cong_sync.holds deviceMtu lwB lwE l nm c inc := hm.cong_sync
  dsimp only [Fld.holds] at hold
  obtain ⟨⟨pc, hpc, hpcw, hpss, hpsm⟩, o2, o3, o4, o5, o6, o7, o8, o9, -, -, o12⟩ :=
    hold hft hestL
  obtain ⟨hlf, hbud, hlastSeq, -, hpls, hple⟩ := hcold
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the congestion record in force
    rw [← hrsdef]
    rcases hrq with ⟨rfl, hcw, hss⟩ | ⟨t, reduced, rfl⟩
    · refine ⟨pc, ?_, ?_, ?_, ?_⟩
      · rcases hur with rfl | ⟨tu, n, rfl⟩
        · rw [show entries inc.log ++ Entry.received x m :: ([] ++ []) =
            entries inc.log ++ [Entry.received x m] from rfl,
            TcpLayerTopDataProcSnd.congestionNow_snoc_rx]
          exact hpc
        · rw [show entries inc.log ++ Entry.received x m :: ([Entry.report tu (.urgent n)] ++ []) =
            (entries inc.log ++ [Entry.received x m]) ++ [Entry.report tu (.urgent n)] by simp,
            TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
              (fun _ _ h => by cases h) (fun _ _ h => by cases h),
            TcpLayerTopDataProcSnd.congestionNow_snoc_rx]
          exact hpc
      · rw [hcw]; exact hpcw
      · rw [hss]; exact hpss
      · rw [hmss]; exact hpsm
    · refine ⟨⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩,
        ?_, rfl, rfl, rfl⟩
      rw [show entries inc.log ++ Entry.received x m :: (ur ++ Entry.congestion t
          ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ ::
          TcpLayerTopDataProcBurst.optCwnd reduced t) =
        ((entries inc.log ++ Entry.received x m :: ur) ++ [Entry.congestion t
          ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩]) ++
          TcpLayerTopDataProcBurst.optCwnd reduced t by simp]
      cases reduced
      · rw [TcpLayerTopDataProcBurst.optCwnd_false, List.append_nil,
          TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion]
      · rw [TcpLayerTopDataProcBurst.optCwnd_true,
          TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
            (fun _ _ h => by cases h)
            (fun _ _ h => by cases h),
          TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion]
  · rw [hagreed, hmss]; exact o2
  · rw [hagreed, hmss, hends]; exact o3
  · rw [hdupE, hdup]
    cases isDuplicateAck inc.agreed inc.proto x <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      omega
  · rw [hdupE, hdup]
    cases isDuplicateAck inc.agreed inc.proto x <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      omega
  · -- fast recovery
    rw [hrecovery, hlossE]
    constructor
    · intro hf
      rcases o6.mp hf with h | h
      · exact Or.inl (hrec1 h)
      · exact Or.inr h
    · rintro (h | h)
      · rcases hrec2 h with h | ⟨h3, hne⟩
        · exact o6.mpr (Or.inl h)
        · exact hlatch hne h3
      · exact o6.mpr (Or.inr h)
  · rw [hlossE]
    intro h
    rcases hrec2 h with h | ⟨h3, hne⟩
    · exact o7 h
    · rcases o6.mp (hlatch hne h3) with h' | h'
      · exact o7 h'
      · exact h'
  · -- the loss episode
    rw [hlossE]
    intro ep hep
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := o8 ep hep
    rw [hrecover, hlf, huna, hmax, hbud, hlastSeq]
    have hes : ∀ e ∈ Entry.received x m :: rs, ∀ s n, e ≠ Entry.sent s n := by
      intro e he s n
      rcases List.mem_cons.mp he with rfl | he
      · intro h; cases h
      · rcases hrsC e he with ⟨t, cv, rfl⟩ | ⟨t, rfl⟩ | ⟨t, n, rfl⟩ <;> (intro h; cases h)
    refine ⟨e1, e2, e3, e4, e5, ?_⟩
    rcases roundSent with kept | ⟨ended, sack⟩
    · rw [kept]
      exact round_part_append hes e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)
    · rcases sack with sack | noFlight
      · exact round_part_at_arrival (fun e mem => hes e (List.mem_cons_of_mem _ mem))
          hact hack (Or.inl sack) e6 rfl (Or.inr (congrArg UScalar.val ended))
      · rw [ended, noFlight]
        refine ⟨?_, ?_⟩
        · intro positive
          have impossible : ¬ (0#u64).val > 0 := by decide
          exact False.elim (impossible positive)
        · intro _ _ _ _ _ _ _ _ outstanding _
          obtain ⟨_, lo, hi, _⟩ := outstanding
          exact False.elim (Nat.not_lt_of_ge lo hi)
  · rw [hrtoE, huna, hrecover, hmax]; exact o9
  · rw [hwin, hrxs]; simp
  · intro r hr
    rw [hrxs] at hr
    simp at hr
    subst hr; exact hlast
  · -- the congestion history
    obtain ⟨prev, avoid, rep⟩ := o12
    refine ⟨?_, ?_, ?_⟩
    · unfold rowPreviousLoss at prev ⊢
      rw [hent, hagr, hlossE, hpls, hple, huna]
      exact prev
    · unfold rowAvoidanceHistory at avoid ⊢
      rw [hent, hagr]
      dsimp only at avoid ⊢
      intro i s n hi hget hss y hy1 hy2 hocc hstay
      obtain ⟨hi', hget'⟩ := sent_index_old hrsC (fun _ _ h => by cases h) hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hi')] at hss
      rw [huna] at hy1
      rw [hmax] at hy2
      have hlen : (entries inc.log ++ Entry.received x m :: rs).length =
          (entries inc.log).length + (rs.length + 1) := by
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
            have hcg : caGrowth inc.agreed (entries inc.log ++ Entry.received x m :: rs.take j) =
                false :=
              caGrowth_after_old _ _ _ _ _ (by rw [hproj]; exact hnew)
                (fun e he => hrsR e (List.mem_of_mem_take he))
            cases hj : rs[j]? with
            | none => cases congestionNow _ <;> rfl
            | some e =>
              rcases hrsC e (List.mem_of_getElem? hj) with ⟨t, cv, rfl⟩ | ⟨t, rfl⟩ | ⟨t, n, rfl⟩
              · cases congestionNow _ <;> simp [hcg]
              · cases congestionNow _ <;> rfl
              · cases congestionNow _ <;> rfl
      · unfold maxSmssInRange
        rw [hlen]
        exact foldl_max_range_add _ _ _ _ _ _ (fun k hk => by simp only [decide_eq_decide]; omega)
          (fun k hk => by rw [List.getElem?_append_left hk])
    · -- the repair history: a duplicate ACK makes no repair and grows cwnd only in fast
      -- recovery, where a loss detection follows every repair
      have hnoRep : ∀ j x' m', (Entry.received x m :: rs)[j]? = some (.received x' m') →
          repairs inc.agreed ((entries inc.log ++ Entry.received x m :: rs).take
            ((entries inc.log).length + j)) x' = false := by
        intro j x' m' hj
        match j with
        | 0 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Entry.received.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          rw [Nat.add_zero, List.take_left' rfl]
          unfold repairs
          split
          · rw [hproj, hnew, Bool.and_false]
          · rfl
        | j + 1 =>
          rw [List.getElem?_cons_succ] at hj
          rcases hrsC _ (List.mem_of_getElem? hj) with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
      have htake1 : (entries inc.log ++ Entry.received x m :: rs).take ((entries inc.log).length + 1) =
          entries inc.log ++ [Entry.received x m] := by
        rw [show entries inc.log ++ Entry.received x m :: rs =
          (entries inc.log ++ [Entry.received x m]) ++ rs by simp, List.take_left' (by simp)]
      have hnow1 : congestionNow ((entries inc.log ++ Entry.received x m :: rs).take
          ((entries inc.log).length + 1)) = some pc := by
        rw [htake1, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
          (fun _ _ h => by cases h)
          (fun _ _ h => by cases h)]
        exact hpc
      have hround' : c'.congestion.round_end.val = c.congestion.round_end.val ∨
          c'.congestion.round_end.val = c.send.max.val :=
        hround.imp (fun h => by rw [h]) (fun h => by rw [h])
      rcases hrq with ⟨hrq0, hcw, hss⟩ | ⟨t, reduced, hrq1⟩
      · refine rowRepairHistory_append (Entry.received x m :: rs) rep hent hagr
          (le_of_eq (by rw [hss])) (le_of_eq (by rw [hcw])) hround' (by rw [huna]) (by rw [hmax])
          (fun _ => hnotw) hnoRep ?_
        intro j t' cv' pc' hj
        match j with
        | 0 => simp at hj
        | j + 1 =>
          rw [List.getElem?_cons_succ] at hj
          have hmem := List.mem_of_getElem? hj
          rw [← hrsdef, hrq0, List.append_nil] at hmem
          obtain ⟨_, _, h⟩ := hurU _ hmem
          cases h
      · subst hrq1
        subst hrsdef
        by_cases hF : c.congestion.recovery = .Fast
        · have hep : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
            rcases o6.mp hF with h | h
            · exact o7 h
            · exact h
          exact rowRepairHistory_in_episode _ hent hagr hep hnoRep
        · obtain ⟨hcwle, hssle⟩ := hqcw hF
          rcases hur with rfl | ⟨tu, n, rfl⟩
          · by_cases hlt : c'.congestion.cwnd.val < c.congestion.cwnd.val
            · exact rowRepairHistory_of_cut _ hent hagr _ rfl rfl 1 t _ pc rfl hnow1
                (by show c'.congestion.cwnd.val < pc.cwnd; rw [hpcw]; exact hlt) hnoRep
            · refine rowRepairHistory_append _ rep hent hagr hssle (by omega) hround' (by rw [huna])
                (by rw [hmax]) (fun _ => hnotw) hnoRep ?_
              intro j t' cv' pc' hj hpc'
              match j with
              | 0 => simp at hj
              | 1 =>
                simp only [List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.some.injEq, Entry.congestion.injEq] at hj
                obtain ⟨-, rfl⟩ := hj
                rw [hnow1] at hpc'
                cases hpc'
                show c'.congestion.cwnd.val ≤ pc.cwnd
                rw [hpcw]; omega
              | j + 2 =>
                simp only [List.nil_append, List.getElem?_cons_succ] at hj
                have hmem := List.mem_of_getElem? hj
                cases reduced <;> simp [TcpLayerTopDataProcBurst.optCwnd] at hmem
          · -- with the urgent report the congestion record is the third entry after the log
            have hnow2 : congestionNow ((entries inc.log ++ Entry.received x m ::
                ([Entry.report tu (.urgent n)] ++ Entry.congestion t
                  ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ ::
                  TcpLayerTopDataProcBurst.optCwnd reduced t)).take
                ((entries inc.log).length + 2)) = some pc := by
              rw [show entries inc.log ++ Entry.received x m ::
                  ([Entry.report tu (.urgent n)] ++ Entry.congestion t
                    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ ::
                    TcpLayerTopDataProcBurst.optCwnd reduced t) =
                  ((entries inc.log ++ [Entry.received x m]) ++ [Entry.report tu (.urgent n)]) ++
                    Entry.congestion t
                      ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ ::
                      TcpLayerTopDataProcBurst.optCwnd reduced t by simp,
                List.take_left' (by simp),
                TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
                  (fun _ _ h => by cases h) (fun _ _ h => by cases h),
                TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
                  (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
              exact hpc
            by_cases hlt : c'.congestion.cwnd.val < c.congestion.cwnd.val
            · exact rowRepairHistory_of_cut _ hent hagr _ rfl rfl 2 t _ pc rfl hnow2
                (by show c'.congestion.cwnd.val < pc.cwnd; rw [hpcw]; exact hlt) hnoRep
            · refine rowRepairHistory_append _ rep hent hagr hssle (by omega) hround' (by rw [huna])
                (by rw [hmax]) (fun _ => hnotw) hnoRep ?_
              intro j t' cv' pc' hj hpc'
              match j with
              | 0 => simp at hj
              | 1 => simp at hj
              | 2 =>
                simp only [List.singleton_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.some.injEq, Entry.congestion.injEq] at hj
                obtain ⟨-, rfl⟩ := hj
                rw [hnow2] at hpc'
                cases hpc'
                show c'.congestion.cwnd.val ≤ pc.cwnd
                rw [hpcw]; omega
              | j + 3 =>
                simp only [List.singleton_append, List.getElem?_cons_succ] at hj
                have hmem := List.mem_of_getElem? hj
                cases reduced <;> simp [TcpLayerTopDataProcBurst.optCwnd] at hmem

#print axioms same_ack_cong_sync_quiet

end QuietField
end TcpLayerTopDataGeneralGoSameAckCong
