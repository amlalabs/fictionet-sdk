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
import TcpLayer.Lemmas.AckStay
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.LastAck.FinLog.RepOfDecodeReceived
import TcpLayer.Lemmas.Close.Arrive.LastAck.Log
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Burst.ProcRxReactBurstOk
import TcpLayer.Lemmas.Data.Proc.NoPend
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Data.Rfc.React.RecReadsSnocLastNonWireReact
import TcpLayer.Lemmas.Data.Rfc.React.Trace.ReactionEndSnocReactionEqOrEnd
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.EndpointTraceUntimedSnocReceived
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.NoRebuilt

import TcpLayer.Lemmas.Data.Rfc.React.Trace.EndpointTraceUntimedSnocNonWireReact
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen
open TcpLayerTopCloseArriveLastAckLog TcpLayerTopCloseArriveLastAckBurst
open TcpLayerTopCloseArriveClosingLastAck
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGo (segRel_of_take)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
open TcpLayerTopDataProcNoPend TcpLayerTopDataProcTail
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness proc_rx_rtt_trace_ok)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveLastAckFinLog

section LogHelpers

variable {α : Type}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private def CaAckedClause {Message : Type} (a : Agreed) (tr : List (Entry Message)) (x : Rx) : Prop :=
  (∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
    streamSend a (proj (tr.take i)) s.seg = true →
    (∃ y, occupies s.seg y = true ∧ (∀ k, i < k → k ≤ tr.length → outstanding (sndState a (proj (tr.take k))) y = true) ∧
      lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
    (((List.range tr.length).filter (fun k => decide (i < k))).map fun k =>
      match tr[k]?, congestionNow (tr.take k) with
      | some (.congestion _ c), some pc =>
        if cubicOn (tr.take k) = false ∧ pc.ssthresh < pc.cwnd ∧ caGrowth a (tr.take k) = true then c.cwnd - pc.cwnd else 0
      | _, _ => 0).sum ≤ maxSmssInRange tr i (tr.length - 1))

private theorem adv_ca_acked {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg} {x : Rx}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296) :
    CaAckedClause inc.agreed (entries inc.log) x := by
  unfold CaAckedClause
  intro i s n hi hget hss hy
  set tr := entries inc.log with htr
  obtain ⟨y, hocc, hstay, -⟩ := hy
  have hout : outstanding (sndState inc.agreed inc.proto) y = true := by
    have h := hstay _ hi (Nat.le_refl _)
    rwa [List.take_of_length_le (Nat.le_refl _)] at h
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, avoid, -⟩ := hm.cong_sync hft hestL
  have hw := avoid i s n hi hget hss yN h1 h2 hocc hstay
  dsimp only at hw
  obtain ⟨hz, hb⟩ := hw
  by_cases hr : c.congestion.round_end.val ≤ yN
  · refine Nat.le_trans (sum_filter_le tr.length i _ _ ?_)
      (Nat.le_trans (Nat.le_of_eq (hz hr)) (Nat.zero_le _))
    intro k
    generalize congestionNow (tr.take k) = q
    generalize tr[k]? = o
    rcases o with _ | e
    · exact Nat.zero_le _
    · cases e <;> try exact Nat.zero_le _
      rcases q with _ | pc
      · exact Nat.zero_le _
      · dsimp only
        split_ifs with hp hq
        · exact Nat.le_refl _
        · exact absurd ⟨hp.1, Nat.le_of_lt hp.2.1, hp.2.2⟩ hq
        · exact Nat.zero_le _
        · exact Nat.zero_le _
  · refine Nat.le_trans (sum_filter_le tr.length i _ _ ?_) (hb (by omega))
    intro k
    generalize congestionNow (tr.take k) = q
    generalize tr[k]? = o
    rcases o with _ | e
    · exact Nat.zero_le _
    · cases e <;> try exact Nat.zero_le _
      rcases q with _ | pc
      · exact Nat.zero_le _
      · dsimp only
        split_ifs with hp hq
        · exact Nat.le_refl _
        · exact absurd ⟨hp.1, Nat.le_of_lt hp.2.1, hp.2.2⟩ hq
        · exact Nat.zero_le _
        · exact Nat.zero_le _

private def RepairAckedClause {Message : Type} (a : Agreed) (tr : List (Entry Message)) (x : Rx) : Prop :=
  ∀ i s n rx0 m0, i < tr.length → tr[i]? = some (.received rx0 m0) →
    repairs a (tr.take i) rx0 = true →
    ∀ i', i < i' → i' < tr.length → tr[i']? = some (.sent s n) →
    streamSend a (proj (tr.take i')) s.seg = true →
    (∃ y, occupies s.seg y = true ∧ (∀ k, i' < k → k ≤ tr.length → outstanding (sndState a (proj (tr.take k))) y = true) ∧
      lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
    (∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr i ≤ k →
           ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True)) →
    (((List.range tr.length).filter (fun k => decide (i' < k))).map fun k =>
      match tr[k]?, congestionNow (tr.take k) with
      | some (.congestion _ c), some pc => if cubicOn (tr.take k) = false then c.cwnd - pc.cwnd else 0
      | _, _ => 0).sum ≤ maxSmssInRange tr i' (tr.length - 1)

private theorem adv_repair_acked {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg} {x : Rx}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296) :
    RepairAckedClause inc.agreed (entries inc.log) x := by
  unfold RepairAckedClause
  intro i s n rx0 m0 hi hget hrep i' hii' hi' hget' hss hy hprem
  obtain ⟨y, hocc, hstay, -⟩ := hy
  have hout : outstanding (sndState inc.agreed inc.proto) y = true := by
    have h := hstay _ hi' (Nat.le_refl _)
    rwa [List.take_of_length_le (Nat.le_refl _)] at h
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, rep⟩ := hm.cong_sync hft hestL
  unfold rowRepairHistory at rep
  dsimp only at rep
  obtain ⟨-, hsum⟩ := rep i rx0 m0 hi hget hrep (fun k h1 h2 e' he => by
    have := hprem k h1 h2 e' he
    cases e' <;> exact this)
  have hw := hsum i' s n hii' hi' hget' hss yN h1 h2 hocc hstay
  refine Nat.le_trans (sum_filter_le (entries inc.log).length i' _ _ ?_) (le_of_round_cases hw)
  intro k
  generalize congestionNow ((entries inc.log).take k) = q
  generalize (entries inc.log)[k]? = o
  rcases o with _ | e
  · exact Nat.le_refl _
  · cases e <;> rcases q with _ | pc <;> exact Nat.le_refl _

end LogHelpers


def CongWitnessClauses {Message : Type} (lcfg : LocalConfig) (net : Network)
    (a : Agreed) (tr3 : List (Entry Message)) (t : Nat) (cv : CongestionVars) : Prop :=
  CongestionRecordOk lcfg net a tr3 cv ∧
  (∀ i j s n x0 m0, i < j → j < tr3.length → tr3[i]? = some (.sent s n) → tr3[j]? = some (.received x0 m0) →
    reactionEnd tr3 j = tr3.length →
    streamSend a (proj (tr3.take i)) s.seg = true →
    (∃ y, occupies s.seg y = true ∧ (∀ k, i < k → k ≤ j → outstanding (sndState a (proj (tr3.take k))) y = true) ∧
      lt32 y (sndState a (proj (tr3.take (j + 1)))).una = true) →
    (((List.range (tr3.length + 1)).filter (fun k => decide (i < k ∧ k ≤ tr3.length))).map fun k =>
      match (tr3 ++ [Entry.congestion t cv])[k]?, congestionNow ((tr3 ++ [Entry.congestion t cv]).take k) with
      | some (Entry.congestion _ c0), some pc =>
        if cubicOn ((tr3 ++ [Entry.congestion t cv]).take k) = false ∧ pc.ssthresh < pc.cwnd ∧
           caGrowth a ((tr3 ++ [Entry.congestion t cv]).take k) = true then c0.cwnd - pc.cwnd else 0
      | _, _ => 0).sum ≤ maxSmssInRange (tr3 ++ [Entry.congestion t cv]) i tr3.length) ∧
  (∀ i x0 m0, i < tr3.length → tr3[i]? = some (.received x0 m0) → repairs a (tr3.take i) x0 = true →
    reactionEnd tr3 i < tr3.length →
    cubicOn tr3 = false →
    (∀ j, i < j → j < tr3.length → ∀ e', tr3[j]? = some e' →
      (match e' with | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False | _ => True)) →
    ∀ pc, congestionNow tr3 = some pc → cv.cwnd ≤ pc.cwnd + cv.smss) ∧
  (∀ i j s n x0 m0, i < tr3.length → tr3[i]? = some (.received x0 m0) → repairs a (tr3.take i) x0 = true →
    ∀ i', i < i' → i' < j → j < tr3.length → tr3[i']? = some (.sent s n) →
    streamSend a (proj (tr3.take i')) s.seg = true →
    ∀ x' m', tr3[j]? = some (.received x' m') →
    reactionEnd tr3 j = tr3.length →
    (∃ y, occupies s.seg y = true ∧ (∀ k, i' < k → k ≤ j → outstanding (sndState a (proj (tr3.take k))) y = true) ∧
      lt32 y (sndState a (proj (tr3.take (j + 1)))).una = true) →
    (∀ k, i < k → k < tr3.length → ∀ e', tr3[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr3 i ≤ k →
           ∀ pc', congestionNow (tr3.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True)) →
    (((List.range (tr3.length + 1)).filter (fun k => decide (i' < k ∧ k ≤ tr3.length))).map fun k =>
      match (tr3 ++ [Entry.congestion t cv])[k]?, congestionNow ((tr3 ++ [Entry.congestion t cv]).take k) with
      | some (Entry.congestion _ c0), some pc => if cubicOn ((tr3 ++ [Entry.congestion t cv]).take k) = false then c0.cwnd - pc.cwnd else 0
      | _, _ => 0).sum ≤ maxSmssInRange (tr3 ++ [Entry.congestion t cv]) i' tr3.length)

theorem witnessOptCong_ok {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    (lcfg : LocalConfig) (net : Network)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt : Option Nat}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296) :
    ∀ cv, witnessOptCong inc.agreed (entries inc.log) x = some cv →
      CongWitnessClauses lcfg net inc.agreed
        (entries inc.log ++ Entry.received x m :: headEs x.t optRtt none) x.t cv := by
  intro cv hcv
  unfold CongWitnessClauses
  unfold witnessOptCong at hcv
  split_ifs at hcv with hrep
  obtain rfl := (Option.some.inj hcv).symm
  let hs : List (Entry Msg) := headEs x.t optRtt none
  have hhs : hs = headEs x.t optRtt none := rfl
  generalize htr3_def' : entries inc.log ++ Entry.received x m :: headEs x.t optRtt none = tr3
  have htr3_def : tr3 = entries inc.log ++ Entry.received x m :: hs := htr3_def'.symm
  obtain ⟨⟨pc, hpc, -⟩, -⟩ := hm.cong_sync hft hestL
  have hnow : congestionNow tr3 = some pc := by
    rw [htr3_def, hhs, congestionNow_head]; exact hpc
  have hlen3 : tr3.length = (entries inc.log).length + (1 + hs.length) := by
    simp [htr3_def, List.length_append, List.length_cons]; omega
  have htail_zero : ∀ k, (entries inc.log).length ≤ k → k < tr3.length + 1 →
      (∀ t0 c0, (tr3 ++ [Entry.congestion x.t ⟨0, 0, 0⟩])[k]? = some (Entry.congestion t0 c0) →
        c0.cwnd = 0) := by
    intro k hk1 hk2 t0 c0 hget
    by_cases hk3 : k < tr3.length
    · rw [List.getElem?_append_left hk3] at hget
      rcases index_split hk1 with rfl | ⟨j, rfl⟩
      · rw [htr3_def, get_at_arrival] at hget; cases hget
      · rw [htr3_def, get_after_arrival] at hget
        rcases (headEs_quiet3 (M := Msg) x.t optRtt none _ (List.mem_of_getElem? hget)).1 with
          ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
        · cases h
        · cases h
        · exact absurd h ((headEs_quiet3 (M := Msg) x.t optRtt none _
            (List.mem_of_getElem? hget)).2 _ _)
    · have hk_eq : k = tr3.length := by omega
      subst hk_eq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
      obtain ⟨_, rfl⟩ := Entry.congestion.inj (Option.some.inj hget)
      rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, Nat.zero_le _, fun _ _ => Or.inl (Nat.zero_le _)⟩
    rw [hnow]
    unfold CongestionStepOk
    rw [htr3_def, TcpLayerTopDataProcTail.lastTrigger_append_head_react (entries inc.log) (.received x m) hs rfl
      (headEs_react _ _ _)]
    dsimp only
    rw [TcpLayerTopDataProcTail.drop_append_head_react,
      TcpLayerTopDataProcTail.take_append_head_react]
    have hnc : hs.any Entry.isCongestion = false := headEs_noCong _ _ _
    have hnew' : acksNew inc.agreed (proj (entries inc.log)) x = true := hnew
    refine ⟨Or.inl (Nat.zero_le _), ?_⟩
    simp only [hnc, Bool.false_eq_true, ↓reduceIte, hnew']
    split_ifs <;>
      first
      | exact Nat.zero_le _
      | exact ⟨Or.inl (Nat.zero_le _), Nat.zero_le _⟩
  · intro i j s n x0 m0 hij hj hgi hgj hre hss hy
    have hjL : j = (entries inc.log).length := by
      rcases Nat.lt_trichotomy j (entries inc.log).length with h | h | h
      · have := reactionEnd_le_last (entries inc.log) hs x m j h
        rw [← htr3_def, hre] at this
        omega
      · exact h
      · exfalso
        rw [htr3_def] at hgj
        obtain ⟨k, rfl⟩ : ∃ k, j = (entries inc.log).length + 1 + k := ⟨j - (entries inc.log).length - 1, by omega⟩
        rw [get_after_arrival] at hgj
        rcases (headEs_quiet3 (M := Msg) x.t optRtt none _ (List.mem_of_getElem? hgj)).1 with
          ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    subst hjL
    have hi : i < (entries inc.log).length := hij
    have htakeJ : tr3.take (entries inc.log).length = entries inc.log := by rw [htr3_def]; exact List.take_left' rfl
    have hget : (entries inc.log)[i]? = some (.sent s n) := by
      rw [htr3_def, List.getElem?_append_left hi] at hgi; exact hgi
    have htakeI : tr3.take i = (entries inc.log).take i := by
      rw [htr3_def, List.take_append_of_le_length (Nat.le_of_lt hi)]
    rw [htakeI] at hss
    have htakeJ1 : proj (tr3.take ((entries inc.log).length + 1)) = proj (entries inc.log) ++ [Event.received x] := by
      rw [htr3_def, show entries inc.log ++ Entry.received x m :: hs = (entries inc.log ++ [Entry.received x m]) ++ hs by simp,
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      exact TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received (entries inc.log) x m
    rw [htakeJ1] at hy
    obtain ⟨y0, hy1, hy2, hy3⟩ := hy
    have hca0 := adv_ca_acked (x := x) hm hft hestL hU hN hle hspan i s n hi hget hss
      ⟨y0, hy1, fun k hk1 hk2 => by
        have h := hy2 k hk1 hk2; rwa [htr3_def, List.take_append_of_le_length hk2] at h, hy3⟩
    have hmax_le : maxSmssInRange (entries inc.log) i ((entries inc.log).length - 1) ≤
        maxSmssInRange (tr3 ++ [Entry.congestion x.t ⟨0, 0, 0⟩]) i tr3.length := by
      have h1 := maxSmss_append_le (entries inc.log) (Entry.received x m :: hs ++ [Entry.congestion x.t ⟨0, 0, 0⟩]) i
      have h2 : entries inc.log ++ (Entry.received x m :: hs ++ [Entry.congestion x.t ⟨0, 0, 0⟩]) =
          tr3 ++ [Entry.congestion x.t ⟨0, 0, 0⟩] := by simp [htr3_def]
      rw [h2, List.length_append, List.length_singleton, Nat.add_sub_cancel] at h1
      exact h1
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans hca0 hmax_le)
    rw [show tr3.length + 1 = (entries inc.log).length + (1 + hs.length + 1) by omega]
    exact sum_range_add (entries inc.log).length (1 + hs.length + 1) _ _ _ _
      (fun k hk => by simp only [decide_eq_decide]; omega)
      (fun k hk => by
        have hk3 : k < tr3.length := by omega
        rw [List.getElem?_append_left hk3, List.take_append_of_le_length (Nat.le_of_lt hk3),
          htr3_def, List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)])
      (fun k hk1 hk2 => by
        cases hgetk : (tr3 ++ [Entry.congestion x.t ⟨0, 0, 0⟩])[k]? with
        | none => rfl
        | some ek =>
          cases ek with
          | congestion t0 c0 =>
            have hcw0 : c0.cwnd = 0 := htail_zero k hk1 (by omega) t0 c0 hgetk
            cases congestionNow ((tr3 ++ [Entry.congestion x.t ⟨0, 0, 0⟩]).take k) with
            | none => rfl
            | some pc0 => simp [hcw0]
          | _ => rfl)
  · intro _ _ _ _ _ _ _ _ _ _ _; exact Nat.zero_le _
  · intro i j s n x0 m0 hi hgi hrepi i' hii' hi'j hj hgi' hss x' m' hgj hre hy hprem
    have hjL : j = (entries inc.log).length := by
      rcases Nat.lt_trichotomy j (entries inc.log).length with h | h | h
      · have := reactionEnd_le_last (entries inc.log) hs x m j h
        rw [← htr3_def, hre] at this
        omega
      · exact h
      · exfalso
        rw [htr3_def] at hgj
        obtain ⟨k, rfl⟩ : ∃ k, j = (entries inc.log).length + 1 + k := ⟨j - (entries inc.log).length - 1, by omega⟩
        rw [get_after_arrival] at hgj
        rcases (headEs_quiet3 (M := Msg) x.t optRtt none _ (List.mem_of_getElem? hgj)).1 with
          ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    subst hjL
    have hiL : i < (entries inc.log).length := Nat.lt_trans hii' hi'j
    have hget_i : (entries inc.log)[i]? = some (.received x0 m0) := by
      rw [htr3_def, List.getElem?_append_left hiL] at hgi; exact hgi
    have htake_i : tr3.take i = (entries inc.log).take i := by
      rw [htr3_def, List.take_append_of_le_length (Nat.le_of_lt hiL)]
    rw [htake_i] at hrepi
    have hget_i' : (entries inc.log)[i']? = some (.sent s n) := by
      rw [htr3_def, List.getElem?_append_left hi'j] at hgi'; exact hgi'
    have htake_i' : tr3.take i' = (entries inc.log).take i' := by
      rw [htr3_def, List.take_append_of_le_length (Nat.le_of_lt hi'j)]
    rw [htake_i'] at hss
    have htakeJ : tr3.take (entries inc.log).length = entries inc.log := by rw [htr3_def]; exact List.take_left' rfl
    have htakeJ1 : proj (tr3.take ((entries inc.log).length + 1)) = proj (entries inc.log) ++ [Event.received x] := by
      rw [htr3_def, show entries inc.log ++ Entry.received x m :: hs = (entries inc.log ++ [Entry.received x m]) ++ hs by simp,
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      exact TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received (entries inc.log) x m
    rw [htakeJ1] at hy
    obtain ⟨y0, hy1, hy2, hy3⟩ := hy
    have hrep0 := adv_repair_acked (x := x) hm hft hestL hU hN hle hspan i s n x0 m0 hiL hget_i hrepi
      i' hii' hi'j hget_i' hss ⟨y0, hy1, fun k hk1 hk2 => by
        have h := hy2 k hk1 hk2; rwa [htr3_def, List.take_append_of_le_length hk2] at h, hy3⟩ (fun k hk1 hk2 e' he => by
        have hk3 : k < tr3.length := by omega
        have h := hprem k hk1 hk3 e' (by rw [htr3_def, List.getElem?_append_left hk2]; exact he)
        cases e' <;> try exact h
        intro hre' pc' hpc'
        exact h (by rw [htr3_def, TcpLayerTopInv.repairHist_reactionEnd_append _ _ _ (by omega)]; exact hre') pc'
          (by rw [htr3_def, List.take_append_of_le_length (Nat.le_of_lt hk2)]; exact hpc'))
    have hmax_le : maxSmssInRange (entries inc.log) i' ((entries inc.log).length - 1) ≤
        maxSmssInRange (tr3 ++ [Entry.congestion x.t ⟨0, 0, 0⟩]) i' tr3.length := by
      have h1 := maxSmss_append_le (entries inc.log) (Entry.received x m :: hs ++ [Entry.congestion x.t ⟨0, 0, 0⟩]) i'
      have h2 : entries inc.log ++ (Entry.received x m :: hs ++ [Entry.congestion x.t ⟨0, 0, 0⟩]) =
          tr3 ++ [Entry.congestion x.t ⟨0, 0, 0⟩] := by simp [htr3_def]
      rw [h2, List.length_append, List.length_singleton, Nat.add_sub_cancel] at h1
      exact h1
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans hrep0 hmax_le)
    rw [show tr3.length + 1 = (entries inc.log).length + (1 + hs.length + 1) by omega]
    exact sum_range_add (entries inc.log).length (1 + hs.length + 1) _ _ _ _
      (fun k hk => by simp only [decide_eq_decide]; omega)
      (fun k hk => by
        have hk3 : k < tr3.length := by omega
        rw [List.getElem?_append_left hk3, List.take_append_of_le_length (Nat.le_of_lt hk3),
          htr3_def, List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)])
      (fun k hk1 hk2 => by
        cases hgetk : (tr3 ++ [Entry.congestion x.t ⟨0, 0, 0⟩])[k]? with
        | none => rfl
        | some ek =>
          cases ek with
          | congestion t0 c0 =>
            have hcw0 : c0.cwnd = 0 := htail_zero k hk1 (by omega) t0 c0 hgetk
            cases congestionNow ((tr3 ++ [Entry.congestion x.t ⟨0, 0, 0⟩]).take k) with
            | none => rfl
            | some pc0 => simp [hcw0]
          | _ => rfl)

theorem finAckedLog_of_recvOk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (net : fictionet_proto_tcp.segment.Network) (dst : fictionet_core.addresses.Address) (diffserv : Nat)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState} {x : Rx}
    {offer : Nat → List (Option Bool)} {handed : Bool}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .LastAck)
    (hiss_lt_una : c.send.iss.val < c.send.una.val)
    (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hflight : c.send.max.val - c.send.una.val ≤ 1073741826)
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key (netSwap (TcpSegmentRfc.netOf net)) 0
      tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt))
    (hrecv : RecvOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf rb deviceMtu key)
      inc.agreed inc.proto x)
    (hact : x.d.action = .process)
    (hsyn : x.seg.header.flags.syn = false)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (htime : ∀ y ∈ entries inc.log, y.time ≤ x.t)
    (hlocal : ({ localAddress := toAddr dst, ipOptions := [], diffserv := diffserv } : RecvMore).localAddress =
      (netSwap (TcpSegmentRfc.netOf net)).localAddress)
    (hret : x.arrival.returnRoute.isSome → ([] : List (Nat × List UInt8)).any ipOptionUnderstood)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb deviceMtu key) tcpEndpointConfig
      inc.agreed (entries inc.log) x) :
    ∃ rsE : List (Entry Msg), FinAckedLog deviceMtu rb key net dst diffserv inc x rsE offer handed (inc.own.any Ev.isRebuilt) := by
  let net' := netSwap (TcpSegmentRfc.netOf net)
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [], diffserv := diffserv }
  let tr := entries inc.log
  let optRtt := witnessOptRtt inc.agreed tr x
  let optCong := witnessOptCong inc.agreed tr x
  let rsE : List (Entry Msg) :=
    optEntry optRtt (Entry.rtt x.t) ++ optEntry optCong (Entry.congestion x.t)
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hst]; exact conn.State.noConfusion
  have hiss_lt_max : c.send.iss.val < c.send.max.val := by omega
  obtain ⟨-, hst_una, hst_nxt, hsynack, -⟩ := hm.snd_sync hft hiss_lt_max
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hsynack]; simp [hiss_lt_una]
  have hsettled : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true :=
    (hm.agreed_sync hft hnss).2.2.2.2.2 hestL
  have hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
    intro _
    have h0 := (hm.state_sync hft).2.2.2
    rw [hst] at h0
    exact h0
  have hpeer : (peerFinSeq inc.agreed inc.proto).isSome = true := by
    have h0 := (hm.state_sync hft).2.2.1
    rw [hst] at h0
    unfold lastAck at h0
    simp only [Bool.and_eq_true] at h0
    exact h0.2
  have hV := TcpLayerTopDataGeneralGoAdvReact.validTraceUntimed_snoc_process_open_lastAck
    htr.2.2.2.2.1 hm.not_ended hm.not_awaiting_rst hm.not_pending_abort hla env.time_wait hports
    rfl (fun last hl => TcpLayerTopHandshakeReclaim.entry_time_le_of_proj htime last
      (List.mem_of_getLast? hl)) hsyn hsettled hrecv
  have hca_rx := adv_ca_acked (x := x) hm hft hestL hst_una hst_nxt huna_le_max (by omega)
  have hloss_rec5_rx := adv_repair_acked (x := x) hm hft hestL hst_una hst_nxt huna_le_max (by omega)
  have hrtt_ok := witnessOptRtt_ok inc.agreed tr x
  have hrtt_new := witnessOptRtt_new (cookie := inc.own.any Ev.isRebuilt) inc.agreed tr x m hnew
  have hrep_new := witnessOptCong_rep_new inc.agreed tr x
  have hcong_ok := witnessOptCong_ok (optRtt := optRtt) (m := m)
    (tcpLocalConfigOf rb deviceMtu key) net' hm hft hestL hnew hst_una hst_nxt huna_le_max (by omega)
  -- Step 1: `.received x m` (`k = 0`)
  have htsTw : timeWait inc.agreed (proj tr) = true →
      x.d.timestampOffer = tsOfferSetting inc.agreed tr inc.start.isReopened := by
    intro waiting
    have h : timeWait inc.agreed inc.proto = true := waiting
    rw [env.time_wait] at h; cases h
  have hnot_start : phase inc.agreed (proj tr) ≠ .start := by
    intro hp
    have h2 : phase inc.agreed inc.proto = .start := hp
    rw [env.phase] at h2; cases h2
  set tr1 := tr ++ [Entry.received x m]
  have htr1 : EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net' 0 tcpEndpointConfig
      inc.agreed tr1 inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) :=
    endpointTraceUntimed_snoc_received htr hm.no_pending_obl
      (fun
        | .inl h => htsTw h
        | .inr ⟨hp, _, _⟩ => absurd hp hnot_start)
      hchallenge hm.not_ended htime hV hlocal hret hm.no_abort_call
      (fun hp _ => absurd hp hnot_start)
      (fun _ hs _ => by simp [Segment.isSyn, hsyn] at hs)
      hca_rx hloss_rec5_rx (Or.inl (by simp [isTwSynDrop, hact]))
  -- Step 2: optional `.rtt x.t r`
  set tr2 := tr1 ++ optEntry optRtt (Entry.rtt x.t)
  have htr2 : EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net' 0 tcpEndpointConfig
      inc.agreed tr2 inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) := by
    cases hr_opt : optRtt with
    | none =>
      have : tr2 = tr1 := by simp [tr2, hr_opt]
      rw [this]; exact htr1
    | some r =>
      have htr2_eq : tr2 = tr1 ++ [Entry.rtt x.t r] := by simp [tr2, hr_opt]
      rw [htr2_eq]
      exact proc_rx_rtt_trace_ok htr1 hm.no_pending_obl hact htime (hrtt_ok r hr_opt)
  -- Step 3: optional `.congestion x.t c`
  have hne_rst : x.d.action ≠ .reset := by rw [hact]; decide
  have htime1 : ∀ y ∈ tr1, y.time ≤ x.t := time_le_append_const htime (by simp [Entry.time])
  have htime2 : ∀ y ∈ tr2, y.time ≤ x.t := by
    refine time_le_append_const htime1 ?_
    intro y hy
    cases hr_opt : optRtt with
    | none => simp [hr_opt] at hy
    | some r => simp [hr_opt] at hy; subst hy; rfl
  have htr2_eq : tr2 = tr ++ Entry.received x m :: headEs x.t optRtt none := by
    simp [tr2, tr1, headEs, optEntry]
  have hreact2 : ∀ e : Entry Msg, e ∈ headEs x.t optRtt none → e.isReaction = true :=
    headEs_react x.t optRtt none
  set tr4 := tr2 ++ optEntry optCong (Entry.congestion x.t)
  have htr4 : EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net' 0 tcpEndpointConfig
      inc.agreed tr4 inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) := by
    cases hc_opt : optCong with
    | none =>
      have : tr4 = tr2 := by simp [tr4, hc_opt]
      rw [this]; exact htr2
    | some c =>
      have htr4_eq : tr4 = tr2 ++ [Entry.congestion x.t c] := by simp [tr4, hc_opt]
      rw [htr4_eq]
      have htail2 := burst_tail_obligations (head := Entry.received x m)
        (rs := headEs x.t optRtt none)
        hm.no_pending_obl hreact2
        (fun x0 m0 h => by obtain ⟨rfl, rfl⟩ := Entry.received.inj h; exact hne_rst)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      rw [← htr2_eq] at htail2
      obtain ⟨hrecord, hca, hlrec4, hlrec5⟩ := hcong_ok c hc_opt
      rw [← htr2_eq] at hrecord hca hlrec4 hlrec5
      exact endpointTraceUntimed_snoc_nonWireReact (e := Entry.congestion x.t c)
        (Or.inr (Or.inl ⟨x.t, c, rfl⟩)) htr2 (by simpa [Entry.time] using htime2)
        (fun i hi => ⟨fun x0 m0 h hr => False.elim ((htail2.1 i hi).1 x0 m0 h hr),
                      fun t0 c0 h hc => False.elim ((htail2.1 i hi).2 t0 c0 h hc)⟩)
        (fun i t0 ic hi h h1 h2 h3 => False.elim (htail2.2.1 i t0 ic hi h h1 h2 h3))
        htail2.2.2.1 htail2.2.2.2.1 htail2.2.2.2.2.1 htail2.2.2.2.2.2.1
        (fun i t0 hi h hexp => False.elim (htail2.2.2.2.2.2.2 i t0 hi h hexp))
        (fun _ _ h => by cases h)
        (fun _ c0 hc0 => by obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0; exact hrecord)
        (fun _ c0 hc0 => by obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0; exact hca)
        (fun _ c0 hc0 => by obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0; exact hlrec4)
        (fun _ c0 hc0 => by obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0; exact hlrec5)
        (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
  have hrsE_info : ∀ e ∈ rsE, IsAckReact e ∧ e.time = x.t := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · cases hr_opt : optRtt with
      | none => simp [hr_opt] at he
      | some r => simp [hr_opt] at he; subst he; exact ⟨Or.inl ⟨x.t, r, rfl⟩, rfl⟩
    · cases hc_opt : optCong with
      | none => simp [hc_opt] at he
      | some c => simp [hc_opt] at he; subst he; exact ⟨Or.inr ⟨x.t, c, rfl⟩, rfl⟩
  have hrsE_react : ∀ e ∈ rsE, e.isReaction = true := by
    intro e he
    rcases (hrsE_info e he).1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have htr_full : EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net' 0 tcpEndpointConfig
      inc.agreed (tr ++ Entry.received x m :: rsE) inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) := by
    have heq : tr ++ Entry.received x m :: rsE = tr4 := by
      simp [tr4, tr2, tr1, rsE, List.append_assoc]
    rw [heq]; exact htr4
  have htrk : ∀ k, k ≤ rsE.length →
      EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net' 0 tcpEndpointConfig
        inc.agreed (tr ++ Entry.received x m :: rsE.take k) inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      simpa using htr1
    · by_cases hkl : k = rsE.length
      · subst hkl
        rw [List.take_length]
        exact htr_full
      · have hlt : 0 < k ∧ k < rsE.length := ⟨by omega, by omega⟩
        cases hr_opt : optRtt with
        | none =>
          cases hc_opt : optCong <;> simp [rsE, hr_opt, hc_opt] at hlt; omega
        | some r =>
          cases hc_opt : optCong with
          | none =>
            simp [rsE, hr_opt, hc_opt] at hlt
            omega
          | some c =>
            have hk1 : k = 1 := by
              simp [rsE, hr_opt, hc_opt] at hlt
              omega
            subst hk1
            have htake1 : rsE.take 1 = [Entry.rtt x.t r] := by
              simp [rsE, hr_opt, hc_opt]
            rw [htake1]
            have htr2_r : tr2 = tr ++ Entry.received x m :: [Entry.rtt x.t r] := by
              simp [tr2, tr1, hr_opt]
            rw [← htr2_r]
            exact htr2
  have hnp_full : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (tr ++ Entry.received x m :: rsE) inc.start.isReopened (inc.own.any Ev.isRebuilt) := by
    refine noPendingEndpointObligations_snoc_process_react hact hrsE_react (by exact_flag hm.no_pending_obl)
      ?_ ?_ ?_
    · dsimp only
      intro _ hnone
      exfalso
      change (peerFinSeq inc.agreed inc.proto).isNone = true at hnone
      cases hp : peerFinSeq inc.agreed inc.proto with
      | none => rw [hp] at hpeer; cases hpeer
      | some v => rw [hp] at hnone; cases hnone
    · intro hrep
      obtain ⟨c, hc_opt, hcw_le⟩ := hrep_new hrep
      refine ⟨(optEntry optRtt (Entry.rtt x.t)).length, x.t, c, by simp [rsE, optCong, hc_opt]; omega, ?_, hcw_le⟩
      cases hr_opt : optRtt <;> simp [rsE, optCong, hr_opt, hc_opt]
    · intro i s n hilt hi hck hss hso hocc sampling
      rcases hrtt_new i s n hilt hi hck hss hso hocc sampling with hold | ⟨r, hr_opt⟩
      · exact Or.inl hold
      · refine Or.inr ⟨0, x.t, r, by simp [rsE, optRtt, hr_opt], ?_⟩
        simp [rsE, optRtt, hr_opt]
  exact ⟨rsE, hrsE_info, htrk, (by exact_flag hnp_full)⟩

#print axioms witnessOptCong_ok
#print axioms finAckedLog_of_recvOk
end TcpLayerTopCloseArriveLastAckFinLog
