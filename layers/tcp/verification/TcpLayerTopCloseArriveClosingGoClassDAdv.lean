import TcpLayerTopCloseArriveClosingGoClasses
import TcpLayerTopEceCutReaction
import TcpLayerTopCloseArrivePeerFinResidualCongSync

/-! # Class D on an advancing ACK (`TcpLayerTopCloseArriveClosingGoClassDAdv`)

An advancing ACK (SND.UNA < SEG.ACK) on a CLOSE-WAIT, CLOSING or LAST-ACK row, both rows
outside fast recovery, with the ECN-Echo cut (`eceCut`, RFC 3168 section 6.1.2): `handle_ece`
lowers cwnd and ssthresh, and `advance_una_cold` with ECN-Echo keeps cwnd (no growth on the
ACK), so the receive records a congestion state at most the old one, then `cwndReduced`.

* the lowering analogs of `adv_open_record`, `adv_avoid_old`, `adv_record_ca`,
  `repair_old_open`, `record_repair_open` and `adv_reaction_ok_open`: a record that does not
  raise cwnd adds nothing to the growth budgets.
* `TcpLayerTopCloseArriveClosingGoClassDAdv.classD_adv_out`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvCong

open TcpLayerArrive (ok_inj bind_ok_inv)

section Record

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataProcBurst (optEntry)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The entries a receive makes before its record (an RTT sample, an urgent report) move no
CUBIC avoidance bound: no receive, congestion record or timer expiry. -/
theorem headEs_ca_quiet (t : Nat) (optRtt optUrg : Option Nat) :
    ∀ e ∈ (headEs t optRtt optUrg : List (Entry Msg)),
      (∀ x m, e ≠ .received x m) ∧ (∀ k c, e ≠ .congestion k c) ∧ (∀ t, e ≠ .timerExpired t) := by
  intro e he
  simp only [headEs, List.mem_append] at he
  rcases he with he | he
  · cases optRtt <;> simp [optEntry] at he
    subst he
    simp
  · cases optUrg <;> simp [optEntry] at he
    subst he
    simp

/-- `adv_open_record` for a record that lowers: cwnd and ssthresh at most the row's, SMSS kept
(the ECN-Echo cut on an advancing ACK). The CUBIC bound is the receive's own avoidance bound,
at least the old cwnd (`cubicCaBounds_ack_ge`). -/
theorem adv_lower_record {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    (lcfg : LocalConfig) (net : Network)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {nw : congestion.Congestion}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hlow : nw.cwnd.val ≤ c.congestion.cwnd.val) (hss_le : nw.ssthresh.val ≤ c.congestion.ssthresh.val)
    (hms : nw.mss = c.congestion.mss)
    (hcap : c.congestion.mss.val ≤ smssCap lcfg net inc.agreed
      (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg)) :
    let cv : CongestionVars := ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩
    let tr3 := entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg
    CongestionRecordOk lcfg net inc.agreed tr3 cv ∧
      (∀ pc, congestionNow tr3 = some pc → cv.cwnd ≤ pc.cwnd + cv.smss) ∧
      inRecovery inc.agreed (entries inc.log) = false ∧
      (lossEpisode inc.agreed (entries inc.log)).1 = none := by
  intro cv tr3
  obtain ⟨⟨pc, hpc, hpcw, hpss, hpsm⟩, o2, o3, -, -, o6, -⟩ := hm.cong_sync hft hestL
  have hnot : ¬ (inRecovery inc.agreed (entries inc.log) = true ∨
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) := fun h => hnf (o6.mpr h)
  have hrec : inRecovery inc.agreed (entries inc.log) = false := by
    cases h : inRecovery inc.agreed (entries inc.log)
    · rfl
    · exact absurd (Or.inl h) hnot
  have hep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases h : (lossEpisode inc.agreed (entries inc.log)).1
    · rfl
    · exact absurd (Or.inr (by rw [h]; rfl)) hnot
  have hnow : congestionNow tr3 = some pc := by
    show congestionNow (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg) = _
    rw [congestionNow_head]; exact hpc
  have hcw : cv.cwnd ≤ pc.cwnd + cv.smss := by
    show nw.cwnd.val ≤ pc.cwnd + nw.mss.val
    rw [hpcw]; omega
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hrec, hep⟩
  · rw [hnow]
    exact TcpLayerTopDataProcTail.congestionStepOk_of_open_ack (headEs_react _ _ _)
      (headEs_noCong _ _ _) hnew hep hrec
      (by show nw.ssthresh.val ≤ pc.ssthresh; rw [hpss]; exact hss_le)
      (Or.inl hcw) (fun hcub hlt => by
        have hb := (TcpLayerTopCubicSync.cubicCaBounds_ack_ge inc.agreed (entries inc.log)
          (headEs x.t optRtt optUrg) x m pc 0 hpc hcub hnew hrec hep hlt (headEs_ca_quiet x.t optRtt optUrg)
          (Nat.zero_le _)).1
        show nw.cwnd.val ≤ _
        have := Nat.le_max_right (cubicCaBounds inc.agreed (entries inc.log)).1 pc.cwnd
        omega)
  · change nw.mss.val ≤ _
    rwa [hms]
  · intro prior seen
    rw [hnow] at seen
    obtain rfl := Option.some.inj seen
    left
    change nw.mss.val ≤ pc.smss
    rw [hms, hpsm]
  · intro pc' hpc'
    rw [hnow] at hpc'
    obtain rfl := Option.some.inj hpc'
    exact hcw

#print axioms adv_lower_record

end Record

section CongSync

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataProcBurst (optEntry)
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep sum_range_add foldl_max_range_add
  get_at_arrival get_after_arrival take_after_arrival index_split)

/-- `adv_avoid_old` for a record that does not raise cwnd: its term is zero, so the old
history's bound holds with the row's `round_end`. -/
theorem adv_avoid_old_lower {Bf Rn : Type} (c : conn.Conn Bf Rn) (inc : Inc Msg)
    (nw : congestion.Congestion) (x : Rx) (m : RecvMore) (t : Nat) (optRtt optUrg : Option Nat)
    (pc : CongestionVars) (hpc : congestionNow (entries inc.log) = some pc)
    (hpcw : pc.cwnd = c.congestion.cwnd.val)
    (hlow : nw.cwnd.val ≤ c.congestion.cwnd.val)
    (avoid : rowAvoidanceHistory c inc)
    {i : Nat} {s : Tx} {n : SendMore} {y : Nat}
    (hi : i < (entries inc.log).length) (hget : (entries inc.log)[i]? = some (.sent s n))
    (hss : streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true)
    (hy1 : c.send.una.val ≤ y) (hy2 : y < c.send.max.val)
    (hocc : occupies s.seg (UInt32.ofNat y) = true) :
    let tr4 := (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) ++
      [Entry.congestion t ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩]
    let caSum := (((List.range tr4.length).filter (fun k => i < k ∧ k ≤ tr4.length - 1)).map
      fun k => match tr4[k]?, congestionNow (tr4.take k) with
        | some (.congestion _ c), some pc =>
          if cubicOn (tr4.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
             caGrowth inc.agreed (tr4.take k) = true
          then c.cwnd - pc.cwnd else 0
        | _, _ => 0).sum
    (c.congestion.round_end.val ≤ y → caSum = 0) ∧
      (y < c.congestion.round_end.val → caSum ≤ maxSmssInRange tr4 i (tr4.length - 1)) := by
  dsimp only
  unfold rowAvoidanceHistory at avoid
  dsimp only at avoid
  set cv : CongestionVars := ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ with hcv
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs t optRtt optUrg with hhs
  have old := avoid i s n hi hget hss y hy1 hy2 hocc
  have hlen0 : (tr ++ Entry.received x m :: hs).length = tr.length + 1 + hs.length := by
    simp only [List.length_append, List.length_cons]; omega
  -- the record's term
  have hnow0 : congestionNow (tr ++ Entry.received x m :: hs) = some pc := by
    rw [hhs, congestionNow_head]; exact hpc
  have hcub0 : cubicOn (tr ++ Entry.received x m :: hs) = cubicOn tr := by
    dsimp only [cubicOn, Settings.read]
    rw [lastCall_append_noUser]
    intro e he t' c0 h
    subst h
    rcases List.mem_cons.mp he with h | h
    · cases h
    · rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ h).1 with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  refine avoid_tail tr.length (tr ++ Entry.received x m :: hs).length _ i y
    c.congestion.round_end.val c.congestion.round_end.val _ _ _ _ (by simp; omega) hi
    (by rw [hlen0]; omega) (fun k hk => ?_) (fun k hk1 hk2 => ?_) old
    (maxSmss_append_le tr (Entry.received x m :: hs ++ [Entry.congestion t cv]) i |>.trans
      (by rw [List.append_assoc])) ?_
  · rw [List.append_assoc, List.getElem?_append_left hk,
      List.take_append_of_le_length (Nat.le_of_lt hk)]
    rfl
  · rw [List.getElem?_append_left hk2]
    rcases index_split hk1 with rfl | ⟨j, rfl⟩
    · rw [get_at_arrival]
    · rw [get_after_arrival]
      rw [hlen0] at hk2
      have hj : j < hs.length := by omega
      obtain ⟨e, he⟩ : ∃ e, hs[j]? = some e := ⟨hs[j], List.getElem?_eq_getElem hj⟩
      rw [he]
      rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ (List.mem_of_getElem? he)).1 with
        ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h⟩
      · rfl
      · rfl
      · exact absurd h ((headEs_quiet3 (M := Msg) t optRtt optUrg _
          (List.mem_of_getElem? he)).2 _ _)
  · -- the record's term at index `(tr ++ .received x m :: hs).length`
    have hgetL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv])[
        (tr ++ Entry.received x m :: hs).length]? = some (Entry.congestion t cv) := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have htakeL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take
        (tr ++ Entry.received x m :: hs).length = tr ++ Entry.received x m :: hs :=
      List.take_left' rfl
    simp only [hgetL, htakeL, hnow0, hcub0]
    left
    refine ⟨trivial, ?_⟩
    split_ifs
    · show nw.cwnd.val - pc.cwnd = 0
      rw [hpcw]; omega
    · rfl

#print axioms adv_avoid_old_lower

end CongSync

section ReactionOk

open TcpProtoSpec
open TcpLayerTopDataProcBurst (optEntry ReceiveRttWitness)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `adv_record_ca` for a record that does not raise cwnd (`adv_avoid_old_lower`). -/
theorem adv_record_ca_lower {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {nw : congestion.Congestion}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hlow : nw.cwnd.val ≤ c.congestion.cwnd.val)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296) :
    RecordCaClause inc.agreed (entries inc.log) x m optRtt optUrg
      ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ := by
  unfold RecordCaClause
  set cv : CongestionVars := ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ with hcv
  intro tr3 i j s n x0 m0 hij hj hgi hgj hre hss hy
  set tr := entries inc.log with htr
  have htr3 : tr3 = tr ++ Entry.received x m :: headEs x.t optRtt optUrg := rfl
  -- the receive whose burst ends at the record is this ACK
  have hjL : j = tr.length := by
    rcases Nat.lt_trichotomy j tr.length with h | h | h
    · have := reactionEnd_le_last tr (headEs x.t optRtt optUrg) x m j h
      rw [← htr3, hre] at this
      rw [htr3, List.length_append, List.length_cons] at this
      omega
    · exact h
    · exfalso
      rw [htr3] at hgj
      obtain ⟨k, rfl⟩ : ∃ k, j = tr.length + 1 + k := ⟨j - tr.length - 1, by omega⟩
      rw [TcpLayerTopDataGeneralGoSameAckCong.get_after_arrival] at hgj
      rcases (headEs_quiet3 (M := Msg) x.t optRtt optUrg _ (List.mem_of_getElem? hgj)).1 with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  subst hjL
  have hi : i < tr.length := hij
  have htakeJ : tr3.take tr.length = tr := by rw [htr3]; exact List.take_left' rfl
  have hget : tr[i]? = some (.sent s n) := by
    rw [htr3, List.getElem?_append_left hi] at hgi; exact hgi
  have htakeI : tr3.take i = tr.take i := by
    rw [htr3, List.take_append_of_le_length (Nat.le_of_lt hi)]
  rw [htakeI] at hss
  obtain ⟨y, hocc, hout, -⟩ := hy
  rw [htakeJ] at hout
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨⟨pc, hpc, hpcw, -, -⟩, -, -, -, -, -, -, -, -, -, -, -, avoid, -⟩ :=
    hm.cong_sync hft hestL
  have hA := adv_avoid_old_lower c inc nw x m x.t optRtt optUrg pc hpc hpcw hlow avoid hi hget hss
    h1 h2 hocc
  dsimp only at hA
  have hS := le_of_round_cases hA
  rw [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hS
  rw [htr3]
  refine Nat.le_trans (sum_map_le _ _ _ fun k _ => ?_) hS
  generalize congestionNow (((tr ++ Entry.received x m :: headEs x.t optRtt optUrg) ++
    [Entry.congestion x.t cv]).take k) = q
  generalize ((tr ++ Entry.received x m :: headEs x.t optRtt optUrg) ++
    [Entry.congestion x.t cv])[k]? = o
  rcases o with _ | e
  · exact Nat.le_refl _
  · cases e <;> try exact Nat.le_refl _
    rcases q with _ | pc
    · exact Nat.le_refl _
    · dsimp only
      split_ifs with hp hq
      · exact Nat.le_refl _
      · exact absurd ⟨hp.1, Nat.le_of_lt hp.2.1, hp.2.2⟩ hq
      · exact Nat.zero_le _
      · exact Nat.zero_le _

#print axioms adv_record_ca_lower

end ReactionOk

end TcpLayerTopDataGeneralGoAdvCong

namespace TcpLayerTopDataGeneralGoReactInputs

open TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)
open TcpLayerTopDataGeneralGo
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk)
open TcpLayerTopDataGeneralGoAdvCong (OpenAck headEs AdvReactionRest adv_reaction_ok_open)

section Repair

open TcpLayerTopDataGeneralGoAdvCong
open TcpLayerTopDataGeneralGoSameAckCong (get_at_arrival get_after_arrival index_split)

/-- `repair_old_open` for a record that does not raise cwnd: its term is zero. -/
theorem repair_old_lower {Bf Rn : Type} (c : conn.Conn Bf Rn) (inc : Inc Msg)
    (nw : congestion.Congestion) (x : Rx) (m : RecvMore) (t : Nat) (optRtt optUrg : Option Nat)
    (pc : CongestionVars) (hpc : congestionNow (entries inc.log) = some pc)
    (hpcw : pc.cwnd = c.congestion.cwnd.val)
    (hlow : nw.cwnd.val ≤ c.congestion.cwnd.val)
    (rep : rowRepairHistory c inc)
    {ir : Nat} {x0 : Rx} {m0 : RecvMore}
    (hir : ir < (entries inc.log).length)
    (hgetr : (entries inc.log)[ir]? = some (.received x0 m0))
    (hrep : repairs inc.agreed ((entries inc.log).take ir) x0 = true)
    (hprem : ∀ k, ir < k → k < (entries inc.log).length → ∀ e', (entries inc.log)[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd (entries inc.log) ir ≤ k →
           ∀ pc', congestionNow ((entries inc.log).take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True))
    {i : Nat} {s : Tx} {n : SendMore} {y : Nat} (hii : ir < i)
    (hi : i < (entries inc.log).length) (hget : (entries inc.log)[i]? = some (.sent s n))
    (hss : streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true)
    (hy1 : c.send.una.val ≤ y) (hy2 : y < c.send.max.val)
    (hocc : occupies s.seg (UInt32.ofNat y) = true) :
    let tr4 := (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) ++
      [Entry.congestion t ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩]
    let gSum := (((List.range tr4.length).filter (fun k => i < k ∧ k ≤ tr4.length - 1)).map
      fun k => match tr4[k]?, congestionNow (tr4.take k) with
        | some (.congestion _ c), some pc =>
          if cubicOn (tr4.take k) = false then c.cwnd - pc.cwnd else 0
        | _, _ => 0).sum
    (c.congestion.round_end.val ≤ y → gSum = 0) ∧
      (y < c.congestion.round_end.val → gSum ≤ maxSmssInRange tr4 i (tr4.length - 1)) := by
  dsimp only
  unfold rowRepairHistory at rep
  dsimp only at rep
  set cv : CongestionVars := ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ with hcv
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs t optRtt optUrg with hhs
  obtain ⟨-, hsum⟩ := rep ir x0 m0 hir hgetr hrep hprem
  have old := hsum i s n hii hi hget hss y hy1 hy2 hocc
  have hlen0 : (tr ++ Entry.received x m :: hs).length = tr.length + 1 + hs.length := by
    simp only [List.length_append, List.length_cons]; omega
  have hnow0 : congestionNow (tr ++ Entry.received x m :: hs) = some pc := by
    rw [hhs, congestionNow_head]; exact hpc
  have hcub0 : cubicOn (tr ++ Entry.received x m :: hs) = cubicOn tr := by
    dsimp only [cubicOn, Settings.read]
    rw [lastCall_append_noUser]
    intro e he t' c0 h
    subst h
    rcases List.mem_cons.mp he with h | h
    · cases h
    · rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ h).1 with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  refine avoid_tail tr.length (tr ++ Entry.received x m :: hs).length _ i y
    c.congestion.round_end.val c.congestion.round_end.val _ _ _ _ (by simp; omega) hi
    (by rw [hlen0]; omega) (fun k hk => ?_) (fun k hk1 hk2 => ?_) old
    (maxSmss_append_le tr (Entry.received x m :: hs ++ [Entry.congestion t cv]) i |>.trans
      (by rw [List.append_assoc])) ?_
  · rw [List.append_assoc, List.getElem?_append_left hk,
      List.take_append_of_le_length (Nat.le_of_lt hk)]
    rfl
  · rw [List.getElem?_append_left hk2]
    rcases index_split hk1 with rfl | ⟨j, rfl⟩
    · rw [get_at_arrival]
    · rw [get_after_arrival]
      rw [hlen0] at hk2
      have hj : j < hs.length := by omega
      obtain ⟨e, he⟩ : ∃ e, hs[j]? = some e := ⟨hs[j], List.getElem?_eq_getElem hj⟩
      rw [he]
      rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ (List.mem_of_getElem? he)).1 with
        ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h⟩
      · rfl
      · rfl
      · exact absurd h ((headEs_quiet3 (M := Msg) t optRtt optUrg _
          (List.mem_of_getElem? he)).2 _ _)
  · have hgetL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv])[
        (tr ++ Entry.received x m :: hs).length]? = some (Entry.congestion t cv) := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have htakeL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take
        (tr ++ Entry.received x m :: hs).length = tr ++ Entry.received x m :: hs :=
      List.take_left' rfl
    simp only [hgetL, htakeL, hnow0, hcub0]
    left
    refine ⟨trivial, ?_⟩
    split_ifs
    · show nw.cwnd.val - pc.cwnd = 0
      rw [hpcw]; omega
    · rfl

#print axioms repair_old_lower

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `record_repair_open` for a record that does not raise cwnd (`repair_old_lower`). -/
theorem record_repair_lower {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {nw : congestion.Congestion}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hlow : nw.cwnd.val ≤ c.congestion.cwnd.val)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296) :
    RecordRepairClause inc.agreed (entries inc.log) x m optRtt optUrg
      ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ := by
  unfold RecordRepairClause
  set cv : CongestionVars := ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ with hcv
  intro tr3 i j s n x0 m0 hi hgi hrep i' hii' hi'j hj hgi' hss x' m' hgj hre hy hprem
  set tr := entries inc.log with htr
  have htr3 : tr3 = tr ++ Entry.received x m :: headEs x.t optRtt optUrg := rfl
  -- the receive whose burst ends at the record is this ACK
  have hjL : j = tr.length := by
    rcases Nat.lt_trichotomy j tr.length with h | h | h
    · have := reactionEnd_le_last tr (headEs x.t optRtt optUrg) x m j h
      rw [← htr3, hre] at this
      rw [htr3, List.length_append, List.length_cons] at this
      omega
    · exact h
    · exfalso
      rw [htr3] at hgj
      obtain ⟨k, rfl⟩ : ∃ k, j = tr.length + 1 + k := ⟨j - tr.length - 1, by omega⟩
      rw [get_after_arrival] at hgj
      rcases (headEs_quiet3 (M := Msg) x.t optRtt optUrg _ (List.mem_of_getElem? hgj)).1 with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  subst hjL
  have hi'L : i' < tr.length := hi'j
  have hiL : i < tr.length := by omega
  have htakeJ : tr3.take tr.length = tr := by rw [htr3]; exact List.take_left' rfl
  have hget' : tr[i']? = some (.sent s n) := by
    rw [htr3, List.getElem?_append_left hi'L] at hgi'; exact hgi'
  have hgetr : tr[i]? = some (.received x0 m0) := by
    rw [htr3, List.getElem?_append_left hiL] at hgi; exact hgi
  have hrep' : repairs inc.agreed (tr.take i) x0 = true := by
    rw [htr3, List.take_append_of_le_length (Nat.le_of_lt hiL)] at hrep; exact hrep
  have hss' : streamSend inc.agreed (proj (tr.take i')) s.seg = true := by
    rw [htr3, List.take_append_of_le_length (Nat.le_of_lt hi'L)] at hss; exact hss
  have hprem' : ∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr i ≤ k →
           ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True) := by
    intro k hk1 hk2 e' he
    have h := hprem k hk1 (by rw [htr3, List.length_append]; simp; omega) e'
      (by rw [htr3, List.getElem?_append_left hk2]; exact he)
    cases e' <;> try exact h
    intro hre' pc' hpc'
    exact h (by rw [htr3, repairHist_reactionEnd_append _ _ _ (by omega)]; exact hre') pc'
      (by rw [htr3, List.take_append_of_le_length (by omega)]; exact hpc')
  obtain ⟨y, hocc, hout, -⟩ := hy
  rw [htakeJ] at hout
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨⟨pc, hpc, hpcw, -, -⟩, -, -, -, -, -, -, -, -, -, -, -, -, rep⟩ :=
    hm.cong_sync hft hestL
  have hA := repair_old_lower c inc nw x m x.t optRtt optUrg pc hpc hpcw hlow rep hiL
    hgetr hrep' hprem' hii' hi'L hget' hss' h1 h2 hocc
  dsimp only at hA
  have hS := le_of_round_cases hA
  rw [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hS
  rw [htr3]
  refine Nat.le_trans (sum_map_le _ _ _ fun k _ => ?_) hS
  generalize congestionNow (((tr ++ Entry.received x m :: headEs x.t optRtt optUrg) ++
    [Entry.congestion x.t cv]).take k) = q
  generalize ((tr ++ Entry.received x m :: headEs x.t optRtt optUrg) ++
    [Entry.congestion x.t cv])[k]? = o
  rcases o with _ | e
  · exact Nat.le_refl _
  · cases e <;> try exact Nat.le_refl _
    rcases q with _ | pc <;> exact Nat.le_refl _

#print axioms record_repair_lower

/-- **`AdvReactionOk` for an advancing ACK outside fast recovery whose congestion record does not
raise cwnd** (cwnd and ssthresh at most the row's, SMSS kept), with no window cut: the
acknowledged segments' budgets (`adv_ca_acked`, `adv_repair_acked`), the record's step and
budgets (`adv_lower_record`, `adv_record_ca_lower`, `record_repair_lower`), no repair. -/
theorem adv_reaction_ok_lower {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    (lcfg : LocalConfig) (net : Network)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {nw : congestion.Congestion}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hlow : nw.cwnd.val ≤ c.congestion.cwnd.val)
    (hss_le : nw.ssthresh.val ≤ c.congestion.ssthresh.val) (hms : nw.mss = c.congestion.mss)
    (hcap : c.congestion.mss.val ≤ smssCap lcfg net inc.agreed
      (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg))
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296)
    (hrtt : ∀ r, optRtt = some r → ReceiveRttWitness inc.agreed (entries inc.log) x r)
    (honce : ∀ i s n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      sentOnce inc.agreed (entries inc.log) i s →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received x m]) i (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, optRtt = some r) :
    AdvReactionOk lcfg net inc.agreed (entries inc.log) x m optRtt optUrg
      (some ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩) false := by
  obtain ⟨record, hl4, -, hep⟩ := TcpLayerTopDataGeneralGoAdvCong.adv_lower_record (m := m)
    (optRtt := optRtt) (optUrg := optUrg) lcfg net hm hft hestL hnf hnew hlow hss_le hms hcap
  refine ⟨TcpLayerTopDataGeneralGoAdvCong.adv_ca_acked hm hft hestL hU hN hle hspan,
    TcpLayerTopDataGeneralGoAdvCong.adv_repair_acked hm hft hestL hU hN hle hspan, hrtt,
    fun cv hc => ?_, fun h => absurd h (by simp), fun h => ?_, honce⟩
  · obtain rfl := (Option.some.inj hc).symm
    exact ⟨record, TcpLayerTopDataGeneralGoAdvCong.adv_record_ca_lower (x := x) (m := m)
        (optRtt := optRtt) (optUrg := optUrg) hm hft hestL hlow hU hN hle hspan,
      fun _ _ _ _ _ _ _ _ _ pc hpc => hl4 pc hpc,
      record_repair_lower (optRtt := optRtt) (optUrg := optUrg) hm hft hestL hlow hU hN hle hspan⟩
  · unfold repairs at h
    rw [hep] at h
    cases h

#print axioms adv_reaction_ok_lower

end Repair

end TcpLayerTopDataGeneralGoReactInputs

namespace TcpLayerTopCloseArriveClosingGoClassDAdv

open TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopFrame (Fld)
open TcpLayerTopCloseArriveClosingGoClasses

section Classes

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
  {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
  {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
  {ack : U64} {tv : U32}

set_option hygiene false in
local notation "CTX" => Ctx mem laws config key s s' cs l h now at_ c c2 c' init inc rs net bts arv
  m sg bytes netR decoded sack sack_len ce ack tv

set_option hygiene false in
local notation "OUT" => Out mem laws config key s' l at_ c c' inc net bts arv m sg ack tv

set_option hygiene false in
local notation "X" => xOf c bts arv sg ack tv

set_option hygiene false in
local notation "NM" => slotRecordId at_ c

/-- **Not LAST-ACK with our FIN acknowledged after an advancing ACK** on the Go path: a LAST-ACK
row whose ACK covers our FIN closes, which `Go` excludes (`close_go_keep_any`: TIME-WAIT is
entered only from CLOSING), so SND.UNA after the arrival (the lifted ACK, `adv_tail`) stays at
or below our FIN (`fin_sent_iff`, `state_flags_snoc_process_open_nofin`). -/
theorem adv_lastAck_ofa (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hadv : c.send.una.val < ack.val) :
    lastAck inc.agreed (inc.proto ++ [.received X]) = true →
      ourFinAcked inc.agreed (inc.proto ++ [.received X]) = false := by
  intro hla
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnss : c.state ≠ .SynSent := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hrfin := ctx_recv_fin H
  obtain ⟨rs1, hrs1, -, hrfd, -, hpf, -⟩ := H.match0.rcv_sync hft hnss
  rw [H.env.rcv] at hrs1
  obtain rfl := Option.some.inj hrs1
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
  have hmem : inc ∈ cs (slotRecordId at_ c) := List.mem_of_getLast? hlast
  obtain ⟨_, -, -, htr⟩ := (H.reads.1 (slotRecordId at_ c) H.match0.in_names).2.2.2.2.2.2.2.2 inc
    hmem
  have hq0 : rs.queued = [] :=
    TcpLayerTopCloseArriveTwSpec.receiveState_queued_empty_of_finDone
      htr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 H.env.rcv (hrfd.trans hrfin)
  obtain ⟨-, -, hpf', -⟩ :=
    TcpLayerTopDataProcRfc.receive_snoc_process_after_fin inc.agreed inc.proto X rs H.env.rcv
      (hrfd.trans hrfin) (hpf.trans hrfin) (by rw [hq0]; rfl)
  obtain ⟨hfa1, hla1, -, -⟩ :=
    TcpLayerTopDataProcSnd.state_flags_snoc_process_open_nofin inc.agreed inc.proto X H.syn hpf'
  obtain ⟨-, -, la0, -⟩ := H.match0.state_sync hft
  rw [hla1, la0] at hla
  have hLA : c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] at hla
    · simp at hla
    · simp at hla
    · exact h0
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any (bufLaw laws) (runsLaw laws)
    H.env H.st hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match H.match0 hrfin)
    hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  obtain ⟨-, hunaq, hack_le, -, -, -, -, -, -, hc'una⟩ := adv_tail H hiu hadv
  have hntw' : c'.state ≠ .TimeWait := fun h0 => by
    have := k.to_tw h0
    rw [hLA] at this; cases this
  rw [hfa1]
  cases hcf : c.send.fin with
  | Sent at' =>
    rw [(H.match0.fin_sent_iff hft).1 at' hcf]
    dsimp only
    rw [hunaq]
    have hnl : ¬ at'.val < c'.send.una.val := fun h0 => hntw' ((k.fin_acked at' hcf).mp h0)
    rw [hc'una] at hnl
    obtain ⟨hlo, hhi⟩ := TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot
      H.cs_nm H.match0 (Or.inr (Or.inl hLA)) at' hcf
    have hfl := H.env.flight_le
    rw [TcpLayerTopCloseArriveClosingGoMatch.lt32_ofNat_iff (by omega) (by omega)]
    simp [hnl]
  | None =>
    rw [(H.match0.fin_sent_iff hft).2 (Or.inl hcf)]
  | Queued =>
    rw [(H.match0.fin_sent_iff hft).2 (Or.inr hcf)]

/-- **`classD_adv_out`**: the ECN-Echo cut on an advancing ACK, both rows outside fast
recovery. The record is the row's lowered congestion state (`adv_ece_congestion`:
`handle_ece`'s `EceAckFrame`, then no growth), with `cwndReduced` justified by the ECN-Echo
receive (`adv_reaction_ece_cut` over `adv_reaction_ok_lower`); `cong_sync` is the ECN-Echo
view (`adv_cong_sync_of_ack_view_ece`) with `cwndReduced` after it
(`cong_sync_snoc_cwndReduced`); `ecn_sync` is `adv_ecn_cut`. -/
theorem classD_adv_out (H : CTX) (hD : ClassD c c2 sg ack) (hadv : c.send.una.val < ack.val) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr := by
  obtain ⟨hiu, hnf, hnf2, hcut⟩ := hD
  have hRows := H.rows
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
  have hmem : inc ∈ cs (slotRecordId at_ c) := List.mem_of_getLast? hlast
  have hrec : TcpLayerTopRowsInvPlus.RowRecords (runsLaw laws) c inc := H.recs
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnsr : c.state ≠ .SynReceived := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hntw : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hnss : c.state ≠ .SynSent := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have issMax := Nat.lt_of_lt_of_le hiu H.env.una_le_max
  have hss0 := H.match0.snd_sync hft issMax
  have hestL : established inc.agreed inc.proto = true := by
    unfold established
    rw [H.env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  obtain ⟨hkeep, hunaq, hack_le, hends, hhas, hlastw, hsend, hagr, hcold, -⟩ := adv_tail H hiu hadv
  have hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack := fun h0 => hnf2 h0.1
  have hon : c.agreed.ecn = .On := TcpLayerTopEceCutReaction.eceCut_ecn_on hcut
  have hece : arv.segment.header.flags.ece = true := TcpLayerTopEceCutReaction.eceCut_ece hseg hcut
  have hece' : (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = true := by rw [← hseg.flags]; exact hece
  -- the ACK check's congestion state: the cut, no growth
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim
  obtain ⟨cg, hfr, -, -, hc2, -⟩ := TcpLayerTopDataGeneralGoAdvCongCc.adv_ece_congestion
    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (runsLaw laws) H.env.sacked hlim H.env.cong hnsr hntw H.env.next_lim H.env.send_shift H.go
    H.lift hadv hack_le hnf hon hece' hnf2
  obtain ⟨fmss, -, -, -, fcw, fss, -⟩ := hfr
  have hlow : c'.congestion.cwnd.val ≤ c.congestion.cwnd.val := by rw [hkeep, hc2]; exact fcw
  have hss_le : c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val := by
    rw [hkeep, hc2]; exact fss
  have hms : c'.congestion.mss = c.congestion.mss := by rw [hkeep, hc2]; exact fmss
  -- the log: new data acknowledged, the RTT witness, the SMSS cap, `honce`
  have hnew : acksNew inc.agreed inc.proto X = true := by
    unfold acksNew
    rw [H.env.snd_una, hunaq, ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := H.env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := H.env.flight_le
    constructor <;> omega
  obtain ⟨-, hrtt⟩ := TcpLayerTopDataGeneralGoRttInputs.open_rtt_inputs (config := config)
    (key := key) hRows H.slot H.match0 H.env hseg H.rst H.syn H.ackf H.net_eq H.dst H.src H.go
    H.lift H.tsval
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) H.rel H.reads hRows H.slot
    (H.st.imp_left fun hcw => by rw [hcw]; trivial) H.cs_nm H.match0 hrec H.net_eq H.syn
  have hcap := hrb.smss_cap hestL H.ret (arv.ce && rxInWin c arv.segment && ecnOn c)
    (sampOf c sg.stamps ack tv) (rttOf c sg.stamps ack tv) none []
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := H.rel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [H.rel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [H.now_eq]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads H.reads htimeH H.match0.in_names inc
      hmem
  obtain ⟨net', hnet', -, htr⟩ := (H.reads.1 _ H.match0.in_names).2.2.2.2.2.2.2.2 inc hmem
  have hsynx : (X).seg.header.flags.syn = false := H.syn
  have hsyn' : (X).seg.isSyn = false := by simpa [Segment.isSyn] using hsynx
  have tsAfter : tsOkNow inc.agreed (inc.proto ++ [.received X]) = tsOkNow inc.agreed inc.proto := by
    unfold tsOkNow handshakeSeen
    rw [TcpLayerTopCloseArriveTwRfc.peerSyn_snoc_tw (Or.inl hsyn'),
      TcpLayerTopCloseArriveTwRfc.peerSyns_snoc_tw (Or.inl hsyn')
        (TcpLayerTopCloseArriveClosingGo.crossingSynAck_false_of_no_syn _ _ hsynx),
      TcpLayerTopDataRfcRx.ourSyns_snoc_received]
  have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx (x := X) H.reads
    H.match0.in_names hmem ⟨H.dst, H.src⟩
  unfold ConnectionPortsOk at hports
  dsimp only at hports
  have honce := TcpLayerTopDataGeneralGoRttInputs.honce_open (x := X) (m := m) H.match0 hrec.1 hft
    htr H.env.ts_now tsAfter H.env.snd_una H.env.snd_nxt H.env.una_le_max
    (by have := H.env.flight_le; omega) hadv hack_le hunaq htime hseg rfl
    (TcpLayerTopDataGeneralGoRttInputs.ts_offset_of_pair hRows H.slot hft (H.match0.pair_eq hft)
      hnet' H.dst H.src)
    (fun y hy => hports y (by rw [List.filterMap_append]; exact List.mem_append_left _ hy) _
      (by
        rw [List.filterMap_append]
        exact List.mem_append_right _
          (List.mem_filterMap.mpr ⟨.received X, List.mem_singleton_self _, rfl⟩)))
    H.tsval
  have hspan : c.send.max.val - c.send.una.val < 4294967296 := by have := H.env.flight_le; omega
  have initial := TcpLayerTopDataGeneralGoReactInputs.adv_reaction_ok_lower
    (tcpLocalConfigOf config.receive_bytes key) net (x := X) (m := m) (optUrg := none) (nw := c'.congestion)
    H.match0 hft hestL hnf hnew hlow hss_le hms hcap hss0.2.1 hss0.2.2.1 H.env.una_le_max hspan
    (fun r hr => hrtt bts (arv.ce && rxInWin c arv.segment && ecnOn c) [] r hr) honce
  -- the cut's facts
  obtain ⟨_, -, -, htrU⟩ := (H.reads.1 (slotRecordId at_ c) H.match0.in_names).2.2.2.2.2.2.2.2 inc
    hmem
  have hsent := TcpLayerTopReducedWindowCut.sentNew_le_of_trace htrU H.match0 hft issMax
    H.env.una_le_max H.env.flight_le
  obtain ⟨hceX, hmay, hred⟩ := TcpLayerTopEceCutReaction.eceCut_facts H.match0 hrec.2.1 hft hnss
    (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv hnsr) rfl rfl rfl hsent hseg hcut
  have hreact0 := TcpLayerTopEceCutReaction.adv_reaction_ece_cut (c := c) (sg := sg) initial
    (fun _ => ⟨TcpLayerTopEceCutReaction.canReduce_of_row H.match0 rfl (adv_lastAck_ofa H hiu hadv),
      hceX, hmay, hred⟩)
  rw [decide_eq_true hcut] at hreact0
  -- `cong_sync`: the ECN-Echo view, then `cwndReduced`
  have hcong0 := TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_of_ack_view_ece (bufLaw laws)
    (runsLaw laws) (l' := logOf l NM inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) true [])
    (nm' := NM) (m := m) (t := (X).t) (optRtt := rttOf c sg.stamps ack tv) (optUrg := none)
    H.env H.match0 hseg H.ackf H.go hft hnsr hntw hsend hkeep hends hcold hagr
    hhas hlastw hiu rfl H.lift hadv hunaq hnf hon hece hnf2
  have hcong : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) true []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) true []) := by
    have heq : incOf inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) true [] =
        procInc inc ((Entry.received X m ::
          (TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf c sg.stamps ack tv) none ++
            [Entry.congestion (X).t (congOf c')])) ++ [Entry.wire (.cwndReduced (X).t)]) := by
      simp [incOf, burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs,
        TcpLayerTopDataProcBurst.optEntry, TcpLayerTopDataProcBurst.optCwnd]
    rw [heq]
    exact TcpLayerTopCloseArrivePeerFinResidual.cong_sync_snoc_cwndReduced hcong0
  refine ⟨_, _, _, _, out_of_parts H hiu (close_go_retransmit_armed H) (some (congOf c')) true []
    (fun _ h0 => nomatch h0) (fun _ h0 => nomatch h0)
    (fun _ => TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inr rfl))
    (TcpLayerTopDataGeneralGoReact.reactionStep_nil config.receive_bytes key net inc.agreed
      inc.start.isReopened _) (no_third H hiu hnf2 _ _) hreact0 hcong ?_⟩
  intro hrto
  have h0 := adv_ecn_cut H hiu hadv hno_ent (fun _ => hmay)
    (by rw [decide_eq_true hcut]; exact hrto)
  rw [decide_eq_true hcut] at h0
  exact h0

#print axioms classD_adv_out

end Classes

end TcpLayerTopCloseArriveClosingGoClassDAdv
