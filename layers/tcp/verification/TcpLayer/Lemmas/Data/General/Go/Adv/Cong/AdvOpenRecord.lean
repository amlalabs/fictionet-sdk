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
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Scoreboard

import TcpLayer.Lemmas.Congestion.HyStartOnly
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvCong

open TcpLayerArrive (ok_inj bind_ok_inv)

section Inner

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)

/-- `advance_una_inner` without ECN-Echo, outside fast recovery, with Reno and
no previous loss window: on either path (cold mask's `COLD_RX` set or not),
the congestion state `congestion.open_ack` gives for the octets acknowledged,
SND.UNA before the ACK and SND.MAX, and the cold send state's loss fields
kept. -/
theorem advance_una_inner_open {x d : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)}
    (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps false = ok d)
    (hreno : x.settings.algorithm = .Reno) (hnf : x.congestion.recovery ≠ .Fast)
    (hprev : x.send_cold.prev_loss_end = 0#u64) :
    ∃ bytes r cg, congestion.open_ack (TcpEffect.hyAcked x.congestion ack x.send.max r) bytes
        x.send.una x.send.max = ok cg ∧
      d.congestion = cg ∧ ColdKeep x d ∧ d.ecn = x.ecn := by
  unfold arrive.Conn.advance_una_inner at h
  obtain ⟨⟨f, fa⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨acked, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have hy1 : CcKeep x y ∧ y.settings = x.settings ∧ y.send.max = x.send.max := by
    split at hy
    · unfold arrive.Conn.left_handshake_edge at hy
      simp only [lift, bind_ok] at hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      obtain ⟨_, _, hy⟩ := bind_ok_inv hy
      rw [← ok_inj hy]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    · rw [← ok_inj hy]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have h1 : ∃ r cg, congestion.open_ack (TcpEffect.hyAcked x.congestion ack x.send.max r) acked
        x.send.una x.send.max = ok cg ∧
      x1.congestion = cg ∧ ColdKeep x x1 ∧ x1.ecn = x.ecn := by
    split at hx1
    · obtain ⟨r, cg, hcg, hc, hk, he⟩ := advance_una_cold_open hx1 (by rw [hy1.2.1]; exact hreno)
        (by rw [hy1.1.1]; exact hnf) (by rw [hy1.1.2.1]; exact hprev)
      rw [hy1.1.1, hy1.2.2] at hcg
      exact ⟨r, cg, hcg, hc, ColdKeep.trans (ColdKeep.of_eq hy1.1.2.1) hk, he.trans hy1.1.2.2.1⟩
    · obtain ⟨x2, hx2, hx1⟩ := bind_ok_inv hx1
      obtain ⟨⟨sampled, sampledCong⟩, sampledCold, sampledEcn, -, -, sampledSend⟩ :=
        sample_from_ack_cc hx2
      have cong : x2.congestion = TcpEffect.hyAcked x.congestion ack x.send.max sampled := by
        rw [sampledCong, hy1.1.1, hy1.2.2]
      obtain ⟨⟨r1, b⟩, hr, hx1⟩ := bind_ok_inv hx1
      have hrec2 : x2.congestion.recovery = x.congestion.recovery :=
        (congrArg congestion.Congestion.recovery cong).trans
          (by rw [TcpLayerCongestionHyStartOnly.hyAcked x.congestion ack x.send.max sampled])
      have hb : b = false ∧ r1 = x2.congestion.recovery := by
        revert hr
        cases hk : x2.congestion.recovery <;> intro hr
        · exact ⟨(Prod.mk.inj (ok_inj hr)).2.symm, (Prod.mk.inj (ok_inj hr)).1.symm⟩
        · rw [hrec2] at hk; exact absurd hk hnf
        · exact ⟨(Prod.mk.inj (ok_inj hr)).2.symm, (Prod.mk.inj (ok_inj hr)).1.symm⟩
      obtain ⟨rfl, rfl⟩ := hb
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hx1
      obtain ⟨cg, hcg, hx1⟩ := bind_ok_inv hx1
      rw [← ok_inj hx1]
      refine ⟨sampled, cg, ?_, rfl, ColdKeep.of_eq ?_, sampledEcn.trans hy1.1.2.2.1⟩
      · change congestion.open_ack x2.congestion acked x.send.una x2.send.max = ok cg at hcg
        rw [cong, sampledSend, hy1.2.2] at hcg
        exact hcg
      · show x2.send_cold = x.send_cold
        rw [sampledCold, hy1.1.2.1]
  obtain ⟨sampled, cg, hcg, hc1, hk1, he1⟩ := h1
  refine ⟨acked, sampled, cg, hcg, ?_⟩
  let frame := fun row : conn.Conn B E =>
    row.congestion = x1.congestion ∧ ColdKeep x1 row ∧ row.ecn = x1.ecn
  have retime {before after : conn.Conn B E} {at_ : U64}
      (run : conn.Conn.set_retransmit iR iM eR eM before at_ = ok after)
      (prior : frame before) : frame after := by
    have timer := set_retransmit_cc run
    exact ⟨timer.1.trans prior.1, prior.2.1.trans (ColdKeep.of_eq timer.2.1),
      timer.2.2.1.trans prior.2.2⟩
  have hfin : frame d := by
    split at h
    · split at h
      · obtain ⟨after, timer, done⟩ := bind_ok_inv h
        rw [← ok_inj done]
        exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      · split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨after, timer, done⟩ := bind_ok_inv h
            rw [← ok_inj done]
            exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
          · rw [← ok_inj h]
            exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
        · obtain ⟨after, timer, done⟩ := bind_ok_inv h
          rw [← ok_inj done]
          exact retime (after := after) timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨after, timer, done⟩ := bind_ok_inv h
      have timed : frame after := by
        split at timer
        · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
        · split at timer
          · split at timer
            · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
            · split at timer
              · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
              · rw [← ok_inj timer]
                exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
          · exact retime timer ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      obtain ⟨_, _, done⟩ := bind_ok_inv done
      split at done <;> (rw [← ok_inj done]; exact timed)
  exact ⟨hfin.1.trans hc1, hk1.trans hfin.2.1, hfin.2.2.trans he1⟩

#print axioms advance_una_inner_open

/-- The finish-state transition preserves the congestion, send history,
ECN state and scoreboard produced by ACK processing. -/
theorem after_ack_cc {x d : conn.Conn B E} {step : arrive.Step}
    (run : arrive.Conn.after_ack iR iM eR eM x = ok (step, d)) :
    CcKeep x d ∧ d.sacked = x.sacked := by
  obtain ⟨nextStep, out, eqRun, noFin, fin⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM x
  rw [run] at eqRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj eqRun)
  by_cases acked : (match x.send.fin with | .Sent at' => x.send.una.val > at'.val | _ => false)
  · obtain ⟨finWait, closing, lastAck, other⟩ := fin acked
    by_cases isFinWait : x.state = .FinWait1
    · obtain ⟨_, off, on⟩ := finWait isFinWait
      cases idle : x.incarnation.idle with
      | Off => rw [off idle]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      | On =>
        obtain ⟨_, _, rfl, _, _⟩ := on idle
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · by_cases isClosing : x.state = .Closing
      · obtain ⟨_, _, rfl, _⟩ := closing isClosing
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      · by_cases isLastAck : x.state = .LastAck
        · rw [(lastAck isLastAck).2]
          exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
        · rw [(other isFinWait isClosing isLastAck).2]
          exact ⟨CcKeep.refl x, rfl⟩
  · rw [(noFin acked).2]
    exact ⟨CcKeep.refl x, rfl⟩

#print axioms after_ack_cc

theorem after_ack_cubic {x d : conn.Conn B E} {step : arrive.Step}
    (run : arrive.Conn.after_ack iR iM eR eM x = ok (step, d)) : d.cc = x.cc := by
  obtain ⟨nextStep, out, eqRun, noFin, fin⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM x
  rw [run] at eqRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj eqRun)
  by_cases acked : (match x.send.fin with | .Sent at' => x.send.una.val > at'.val | _ => false)
  · obtain ⟨finWait, closing, lastAck, other⟩ := fin acked
    by_cases isFinWait : x.state = .FinWait1
    · obtain ⟨_, off, on⟩ := finWait isFinWait
      cases idle : x.incarnation.idle with
      | Off => rw [off idle]
      | On =>
        obtain ⟨_, _, rfl, _, _⟩ := on idle
        rfl
    · by_cases isClosing : x.state = .Closing
      · obtain ⟨_, _, rfl, _⟩ := closing isClosing
        rfl
      · by_cases isLastAck : x.state = .LastAck
        · rw [(lastAck isLastAck).2]
        · rw [(other isFinWait isClosing isLastAck).2]
  · rw [(noFin acked).2]

#print axioms after_ack_cubic

end Inner

section Record

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataProcBurst (optEntry)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The congestion record `cv` of the state `nw` that `congestion.open_ack`
leaves of the row's state, after the processed advancing ACK `x` and the
receive's RTT sample and urgent report: `CongestionStepOk` (RFC 5681 section
3.1: outside fast recovery and a loss episode, cwnd grows by at most SMSS and
ssthresh is kept), its SMSS within the send MSS, and cwnd at most the previous
record's plus SMSS (the bound a record after a repaired loss needs). Also:
the old log is neither in fast recovery nor in a loss episode. -/
theorem adv_open_record {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    (lcfg : LocalConfig) (net : Network)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {nw : congestion.Congestion}
    {una next : Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hcubic_off : cubicOn (entries inc.log) = false)
    (hopen : AdvShape c.congestion nw una next)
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
  obtain ⟨hms, hss, hgrow, -⟩ := hopen
  have hnow : congestionNow tr3 = some pc := by
    show congestionNow (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg) = _
    rw [congestionNow_head]; exact hpc
  have hcw : cv.cwnd ≤ pc.cwnd + cv.smss := by
    show nw.cwnd.val ≤ pc.cwnd + nw.mss.val
    rw [hpcw, hms]; exact hgrow
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hrec, hep⟩
  · rw [hnow]
    exact TcpLayerTopDataProcTail.congestionStepOk_of_open_ack (headEs_react _ _ _)
      (headEs_noCong _ _ _) hnew hep hrec
      (by show nw.ssthresh.val ≤ pc.ssthresh; rw [hpss]; exact hss)
      (Or.inl hcw) (by simp [hcubic_off])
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

#print axioms adv_open_record

end Record

section CongSync

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataProcBurst (optEntry)
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep sum_range_add foldl_max_range_add
  get_at_arrival get_after_arrival take_after_arrival index_split)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `rowRepairHistory` across an advancing ACK outside a loss episode: the ACK
is no repair (no episode runs), the entries before its congestion record grow
nothing, and the record grows cwnd only in congestion avoidance (ssthresh at
most cwnd after the repair): either `round_end` is kept and cwnd with it, or
`round_end` moved to SND.MAX past SND.UNA, where the old sum was zero, and the
growth is at most SMSS. -/
theorem adv_repair_open {Bf Rn : Type} (c c' : conn.Conn Bf Rn) (inc : Inc Msg)
    (x : Rx) (m : RecvMore) (t : Nat) (optRtt optUrg : Option Nat)
    (pc : CongestionVars) (hpc : congestionNow (entries inc.log) = some pc)
    (hpcw : pc.cwnd = c.congestion.cwnd.val)
    (hopen : OpenAck c.congestion c'.congestion c.send.una.val c.send.max.val)
    (rep : rowRepairHistory c inc)
    (hep : (lossEpisode inc.agreed (entries inc.log)).1 = none)
    (huna : c.send.una.val ≤ c'.send.una.val) (hmax : c'.send.max = c.send.max)
    (hnotw : c.state ≠ .TimeWait) :
    rowRepairHistory c' (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
      [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
        c'.congestion.mss.val⟩]))) := by
  unfold rowRepairHistory at rep ⊢
  dsimp only at rep ⊢
  set cv : CongestionVars := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
    c'.congestion.mss.val⟩ with hcv
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs t optRtt optUrg with hhs
  have hent : entries (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).log =
      (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] := by
    rw [procInc_entries, htr]; simp
  have hagr : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).agreed =
      inc.agreed := rfl
  rw [hent, hagr]
  obtain ⟨heq, hss', hcwge, hgrow, hround⟩ := hopen
  have hms' : c'.congestion.mss = c.congestion.mss := by rw [heq]
  have hlen0 : (tr ++ Entry.received x m :: hs).length = tr.length + 1 + hs.length := by
    simp only [List.length_append, List.length_cons]; omega
  have htail : (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] =
      tr ++ (Entry.received x m :: (hs ++ [Entry.congestion t cv])) := by simp
  intro i x0 m0 hi hget hrep hprem
  -- the repair is one of the old log's receives
  have hiL : i < tr.length := by
    by_contra hge
    rcases index_split (Nat.le_of_not_lt hge) with rfl | ⟨j, rfl⟩
    · rw [htail, get_at_arrival] at hget
      obtain ⟨rfl, rfl⟩ := Entry.received.inj (Option.some.inj hget)
      rw [htail, List.take_left' rfl] at hrep
      unfold repairs at hrep
      rw [hep] at hrep
      cases hrep
    · rw [htail, get_after_arrival] at hget
      rcases List.mem_append.mp (List.mem_of_getElem? hget) with h | h
      · rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ h).1 with
          ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      · rw [List.mem_singleton] at h; cases h
  have hget' : tr[i]? = some (.received x0 m0) := by
    rw [htail, List.getElem?_append_left hiL] at hget; exact hget
  have hrep' : repairs inc.agreed (tr.take i) x0 = true := by
    rw [htail, List.take_append_of_le_length (Nat.le_of_lt hiL)] at hrep; exact hrep
  have hprem' : ∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr i ≤ k →
           ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True) := by
    intro k hk1 hk2 e' he
    have h := hprem k hk1 (by rw [htail, List.length_append]; omega) e'
      (by rw [htail, List.getElem?_append_left hk2]; exact he)
    cases e' <;> try exact h
    intro hre' pc' hpc'
    exact h (by rw [htail, repairHist_reactionEnd_append _ _ _ (by omega)]; exact hre') pc'
      (by rw [htail, List.take_append_of_le_length (by omega)]; exact hpc')
  obtain ⟨hssOld, hsum⟩ := rep i x0 m0 hiL hget' hrep' hprem'
  have hssC := hssOld hnotw
  -- the new congestion record keeps cwnd from falling (the history's premise at it)
  have hgrow' : c.congestion.cwnd.val ≤ c'.congestion.cwnd.val := by
    have hgetN : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv])[tr.length + 1 + hs.length]? =
        some (Entry.congestion t cv) := by
      rw [List.getElem?_append_right (by omega), hlen0]; simp
    have h := hprem (tr.length + 1 + hs.length) (by omega)
      (by simp only [List.length_append, List.length_cons, List.length_singleton]; omega) _ hgetN
    dsimp only at h
    have hre : reactionEnd ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]) i ≤
        tr.length + 1 + hs.length := by
      rw [htail]
      have := reactionEnd_le_last tr (hs ++ [Entry.congestion t cv]) x m i hiL
      omega
    have htk : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take
        (tr.length + 1 + hs.length) = tr ++ Entry.received x m :: hs := List.take_left' hlen0
    have hpc' := h hre pc (by rw [htk, hhs, congestionNow_head]; exact hpc)
    rw [hpcw] at hpc'
    exact hpc'
  refine ⟨fun _ => by omega, ?_⟩
  intro i' s n hii' hi' hget2 hstream y hy1 hy2 hocc hstay
  -- the send is one of the old log's
  have hi'L : i' < tr.length := by
    by_contra hge
    rcases index_split (Nat.le_of_not_lt hge) with rfl | ⟨j, rfl⟩
    · rw [htail, get_at_arrival] at hget2; cases hget2
    · rw [htail, get_after_arrival] at hget2
      rcases List.mem_append.mp (List.mem_of_getElem? hget2) with h | h
      · rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ h).1 with
          ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      · rw [List.mem_singleton] at h; cases h
  have hget2' : tr[i']? = some (.sent s n) := by
    rw [htail, List.getElem?_append_left hi'L] at hget2; exact hget2
  have hstream' : streamSend inc.agreed (proj (tr.take i')) s.seg = true := by
    rw [htail, List.take_append_of_le_length (Nat.le_of_lt hi'L)] at hstream; exact hstream
  have hcy2 : y < c.send.max.val := by rw [← hmax]; exact hy2
  have old := hsum i' s n hii' hi'L hget2' hstream' y (by omega) hcy2 hocc (stay_of_prefix (by simp) hstay)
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
  refine avoid_tail tr.length (tr ++ Entry.received x m :: hs).length _ i' y
    c.congestion.round_end.val c'.congestion.round_end.val _ _ _ _ (by simp; omega) hi'L
    (by rw [hlen0]; omega) (fun k hk => ?_) (fun k hk1 hk2 => ?_) old
    (maxSmss_append_le tr (Entry.received x m :: hs ++ [Entry.congestion t cv]) i' |>.trans
      (by rw [List.append_assoc])) ?_
  · rw [List.append_assoc, List.getElem?_append_left hk,
      List.take_append_of_le_length (Nat.le_of_lt hk)]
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
    rcases hround with ⟨hre, hca⟩ | ⟨hre, hre0⟩
    · left
      refine ⟨congrArg UScalar.val hre, ?_⟩
      split_ifs
      · rw [hpcw, show cv.cwnd = c'.congestion.cwnd.val from rfl, hca hssC]
        exact Nat.sub_self _
      · rfl
    · refine Or.inr (Or.inl ?_)
      refine ⟨by omega, by rw [hre]; exact hcy2, ?_⟩
      refine Nat.le_trans ?_ (smss_le_maxSmss_last _ t cv i' (by rw [hlen0]; omega))
      split_ifs
      · show c'.congestion.cwnd.val - pc.cwnd ≤ c'.congestion.mss.val
        rw [hpcw, hms']; omega
      · exact Nat.zero_le _

#print axioms adv_repair_open

end CongSync
end TcpLayerTopDataGeneralGoAdvCong
