import TcpLayerTopCloseArriveClosingLastAck
import TcpLayerAckStay
import TcpLayerTopCloseArriveClosingGoStep
import TcpLayerTopDataGeneralGoAdvReact

/-! # Phase 3 (close): endpoint log for a LAST-ACK arrival that acknowledges our FIN

Discharges the `FinAckedLog` endpoint-log obligation of a quiet `LAST-ACK`
arrival whose in-range ACK acknowledges our FIN (`FinAckedRun`), and provides
`lastAck_fin_acked_closed` (the `ArriveObl` of
`TcpLayerTopCloseArriveClosingLastAck.lastAck_fin_acked` with its `log`
parameter discharged internally).

* `optionsTolerated_unique` & `rep_of_decode_received`: `OptionsTolerated` is
  deterministic on any option area, so any segment accepted by `Received` on a
  datagram decoded by `decode_received` satisfies `TcpSegmentRfc.Rep` and hence
  `SegRel`.
* `witnessOptRtt` & `witnessOptCong`: canonical reaction witnesses for the
  closed row's endpoint log (choosing any valid `ReceiveRttWitness` when one
  exists, and a zero congestion record `⟨0, 0, 0⟩` when `repairs a tr x = true`).
* `lastAck_finAckedLog`: constructs `x : Rx` and `rsE : List (Entry Msg)` and
  proves `FinAckedLog config.receive_bytes key net dst inc x rsE`.
* `lastAck_fin_acked_closed`: proves `ArriveObl` for the quiet `LAST-ACK`
  FIN-acked arrival without any external `log` hypothesis.
-/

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
open TcpLayerTopDataGeneralGo (segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
open TcpLayerTopDataProcNoPend TcpLayerTopDataProcTail
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness proc_rx_rtt_trace_ok)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveLastAckFinLog

/-! ## Log range, position, and congestion-history helpers -/

section LogHelpers

variable {α : Type}

private theorem sum_zero_of_all {l : List Nat} (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.sum_cons, h y List.mem_cons_self, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

private theorem sum_range_add (n m : Nat) (P Q : Nat → Bool) (F G : Nat → Nat)
    (hPQ : ∀ k < n, P k = Q k) (hFG : ∀ k < n, F k = G k)
    (hz : ∀ k, n ≤ k → k < n + m → F k = 0) :
    (((List.range (n + m)).filter P).map F).sum = (((List.range n).filter Q).map G).sum := by
  rw [List.range_add, List.filter_append, List.map_append, List.sum_append]
  have h2 : ((((List.range m).map (n + ·)).filter P).map F).sum = 0 := by
    apply sum_zero_of_all
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hk).1
    rw [List.mem_range] at hj
    exact hz (n + j) (by omega) (by omega)
  rw [h2, Nat.add_zero]
  rw [List.filter_congr (fun k hk => hPQ k (List.mem_range.mp hk))]
  congr 1
  apply List.map_congr_left
  intro k hk
  exact hFG k (List.mem_range.mp (List.mem_filter.mp hk).1)

private theorem foldl_max_ge (l : List Nat) (a : Nat) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact Nat.le_refl _
  | cons y l ih => exact Nat.le_trans (Nat.le_max_left a y) (ih (max a y))

private theorem foldl_max_range_add (n m : Nat) (P Q : Nat → Bool) (F G : Nat → Option Nat)
    (hPQ : ∀ k < n, P k = Q k) (hFG : ∀ k < n, F k = G k) :
    (((List.range n).filter Q).filterMap G).foldl max 0 ≤
      (((List.range (n + m)).filter P).filterMap F).foldl max 0 := by
  rw [List.range_add, List.filter_append, List.filterMap_append, List.foldl_append]
  have h1 : ((List.range n).filter P).filterMap F = ((List.range n).filter Q).filterMap G := by
    rw [List.filter_congr (fun k hk => hPQ k (List.mem_range.mp hk))]
    apply List.filterMap_congr
    intro k hk
    exact hFG k (List.mem_range.mp (List.mem_filter.mp hk).1)
  rw [h1]
  exact foldl_max_ge _ _

private theorem get_at_arrival (tr rs : List α) (e0 : α) : (tr ++ e0 :: rs)[tr.length]? = some e0 := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

private theorem get_after_arrival (tr rs : List α) (e0 : α) (j : Nat) :
    (tr ++ e0 :: rs)[tr.length + 1 + j]? = rs[j]? := by
  rw [List.getElem?_append_right (by omega), show tr.length + 1 + j - tr.length = j + 1 by omega,
    List.getElem?_cons_succ]

private theorem index_split {n k : Nat} (h : n ≤ k) : k = n ∨ ∃ j, k = n + 1 + j := by
  rcases Nat.eq_or_lt_of_le h with h | h
  · exact Or.inl h.symm
  · exact Or.inr ⟨k - n - 1, by omega⟩

def headEs {M : Type} (t : Nat) (optRtt optUrg : Option Nat) : List (Entry M) :=
  optEntry optRtt (Entry.rtt t) ++ optEntry optUrg (fun n => Entry.report t (.urgent n))

private theorem headEs_react {M : Type} (t : Nat) (optRtt optUrg : Option Nat) :
    ∀ e ∈ (headEs t optRtt optUrg : List (Entry M)), e.isReaction = true := by
  intro e he
  simp only [headEs, List.mem_append] at he
  rcases he with he | he
  · cases optRtt with
    | none => simp [optEntry] at he
    | some r => simp only [optEntry, List.mem_singleton] at he; rw [he]; rfl
  · cases optUrg with
    | none => simp [optEntry] at he
    | some n => simp only [optEntry, List.mem_singleton] at he; rw [he]; rfl

private theorem headEs_noCong {M : Type} (t : Nat) (optRtt optUrg : Option Nat) :
    (headEs t optRtt optUrg : List (Entry M)).any Entry.isCongestion = false := by
  simp only [headEs, List.any_append]
  cases optRtt <;> cases optUrg <;> rfl

private def Quiet3 {M : Type} (e : Entry M) : Prop :=
  (∃ t r, e = .rtt t r) ∨ (∃ t rep, e = .report t rep) ∨ (∃ t c, e = .congestion t c)

private theorem headEs_quiet3 {M : Type} (t : Nat) (optRtt optUrg : Option Nat) :
    ∀ e ∈ (headEs t optRtt optUrg : List (Entry M)), Quiet3 e ∧ ∀ t c, e ≠ .congestion t c := by
  intro e he
  simp only [headEs, List.mem_append] at he
  rcases he with he | he
  · cases optRtt with
    | none => simp [optEntry] at he
    | some r =>
      simp only [optEntry, List.mem_singleton] at he
      subst he; exact ⟨Or.inl ⟨t, r, rfl⟩, fun _ _ h => by cases h⟩
  · cases optUrg with
    | none => simp [optEntry] at he
    | some n =>
      simp only [optEntry, List.mem_singleton] at he
      subst he; exact ⟨Or.inr (Or.inl ⟨t, _, rfl⟩), fun _ _ h => by cases h⟩

private theorem congestionNow_append_noCong {M : Type} (tr es : List (Entry M))
    (hes : ∀ e ∈ es, ∀ t c, e ≠ .congestion t c)
    (hesr : ∀ e ∈ es, ∀ t c, e ≠ .idleRestart t c) :
    congestionNow (tr ++ es) = congestionNow tr := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton es e ih =>
    rw [← List.append_assoc, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
      (hes e (List.mem_append_right _ (List.mem_singleton_self e)))
      (hesr e (List.mem_append_right _ (List.mem_singleton_self e)))]
    exact ih (fun e' he' => hes e' (List.mem_append_left _ he'))
      (fun e' he' => hesr e' (List.mem_append_left _ he'))

private theorem congestionNow_head {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) (t : Nat)
    (optRtt optUrg : Option Nat) :
    congestionNow (tr ++ Entry.received x m :: headEs t optRtt optUrg) = congestionNow tr := by
  rw [show tr ++ Entry.received x m :: headEs t optRtt optUrg =
    (tr ++ [Entry.received x m]) ++ headEs t optRtt optUrg by simp,
    congestionNow_append_noCong, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong]
  all_goals first
    | (intro t c h; cases h; done)
    | (intro e he t' c h
       subst h
       have := headEs_noCong (M := M) t optRtt optUrg
       rw [List.any_eq_false] at this
       exact absurd rfl (this _ he))
    | (intro e he t' c h
       subst h
       simp only [headEs, List.mem_append] at he
       rcases he with he | he
       · cases optRtt <;> simp [optEntry] at he
       · cases optUrg <;> simp [optEntry] at he)

private theorem takeWhile_length_le (p : α → Bool) (l : List α) (k : Nat) (e : α)
    (h : l[k]? = some e) (hp : p e = false) : (l.takeWhile p).length ≤ k := by
  induction l generalizing k with
  | nil => cases h
  | cons a l ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [List.takeWhile_cons, hp]
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      rw [List.takeWhile_cons]
      split
      · simp only [List.length_cons]; exact Nat.succ_le_succ (ih k h)
      · simp

private theorem reactionEnd_le_last {M : Type} (tr rs : List (Entry M)) (x : Rx) (m : RecvMore)
    (j : Nat) (hj : j < tr.length) :
    reactionEnd (tr ++ Entry.received x m :: rs) j ≤ tr.length := by
  unfold reactionEnd
  dsimp only
  have hget : ((tr ++ Entry.received x m :: rs).drop (j + 1))[tr.length - (j + 1)]? =
      some (Entry.received x m) := by
    rw [List.getElem?_drop, show j + 1 + (tr.length - (j + 1)) = tr.length by omega,
      get_at_arrival]
  have := takeWhile_length_le Entry.isReaction _ _ _ hget rfl
  omega

private theorem maxSmss_append_le {M : Type} (tr es : List (Entry M)) (i : Nat) :
    maxSmssInRange tr i (tr.length - 1) ≤ maxSmssInRange (tr ++ es) i ((tr ++ es).length - 1) := by
  unfold maxSmssInRange
  rw [List.length_append]
  exact foldl_max_range_add tr.length es.length _ _ _ _
    (fun k hk => by simp only [decide_eq_decide]; omega)
    (fun k hk => by rw [List.getElem?_append_left hk])

private theorem sum_map_le (l : List α) (f g : α → Nat) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

private theorem sum_filter_le (L i : Nat) (F G : Nat → Nat) (h : ∀ k, F k ≤ G k) :
    (((List.range L).filter (fun k => decide (i < k))).map F).sum ≤
      (((List.range L).filter (fun k => decide (i < k ∧ k ≤ L - 1))).map G).sum := by
  have hfil : (List.range L).filter (fun k => decide (i < k)) =
      (List.range L).filter (fun k => decide (i < k ∧ k ≤ L - 1)) := by
    apply List.filter_congr
    intro k hk
    rw [List.mem_range] at hk
    simp only [decide_eq_decide]
    omega
  rw [hfil]
  exact sum_map_le _ F G (fun k _ => h k)

private theorem le_of_round_cases {a b S M : Nat} (h : (b ≤ a → S = 0) ∧ (a < b → S ≤ M)) : S ≤ M := by
  by_cases hr : b ≤ a
  · rw [h.1 hr]; exact Nat.zero_le _
  · exact h.2 (by omega)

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
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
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
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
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

/-! ## Determinism of `OptionsTolerated` and `Rep` for any accepted `segSpec` -/

theorem optionsTolerated_unique {bs : Bytes} {os1 os2 : List TcpOption}
    (h1 : OptionsTolerated bs os1) (h2 : OptionsTolerated bs os2) : os1 = os2 := by
  induction h1 generalizing os2 with
  | nil =>
    cases h2
    rfl
  | eol rest =>
    cases h2 with
    | eol => rfl
    | option heol => exact absurd rfl heol
    | skipWrongLength heol => exact absurd rfl heol
    | stopIllegal heol => exact absurd rfl heol
  | nop h1 ih =>
    cases h2 with
    | nop h2 => exact ih h2
    | option _ hnop => exact absurd rfl hnop
    | skipWrongLength _ hnop => exact absurd rfl hnop
    | stopIllegal _ hnop => exact absurd rfl hnop
  | option heol hnop hge2 hfit hw h1 ih =>
    cases h2 with
    | eol => exact absurd rfl heol
    | nop => exact absurd rfl hnop
    | option _ _ _ _ _ h2 => rw [ih h2]
    | skipWrongLength _ _ _ _ hw2 => rw [hw] at hw2; cases hw2
    | stopIllegal _ _ hill => rcases hill with h | h <;> omega
  | skipWrongLength heol hnop hge2 hfit hw h1 ih =>
    cases h2 with
    | eol => exact absurd rfl heol
    | nop => exact absurd rfl hnop
    | option _ _ _ _ hw2 => rw [hw] at hw2; cases hw2
    | skipWrongLength _ _ _ _ _ h2 => exact ih h2
    | stopIllegal _ _ hill => rcases hill with h | h <;> omega
  | stopIllegal heol hnop hill =>
    cases h2 with
    | eol => exact absurd rfl heol
    | nop => exact absurd rfl hnop
    | option _ _ h1 h2 => rcases hill with h | h <;> omega
    | skipWrongLength _ _ h1 h2 => rcases hill with h | h <;> omega
    | stopIllegal => rfl

theorem rep_of_decode_received {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {net' : Network} {segSpec : Segment}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hrecv : Received net' (tcpOcts bytes.val) (.accept segSpec)) :
    TcpSegmentRfc.Rep decoded.options segSpec.options := by
  have h := TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec
  dsimp only at h
  obtain ⟨sS, hrec, _, hrep⟩ := h
  have htol1 : OptionsTolerated (optionArea (tcpOcts bytes.val)) sS.options := by
    cases net <;> exact hrec.2.2.2.2.2.2.2
  have htol2 : OptionsTolerated (optionArea (tcpOcts bytes.val)) segSpec.options :=
    hrecv.2.2.2.2.2.2.2
  rw [← optionsTolerated_unique htol1 htol2]
  exact hrep

/-! ## `EndpointTraceUntimed` snoc for `.congestion t ⟨0, 0, 0⟩` -/

section ZeroCongTrace

variable {Message : Type}

private theorem nwr_ne_sent {e : Entry Message} (he : IsNonWireReactEntry e) (s : Tx) (n : SendMore) :
    e ≠ .sent s n := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

private theorem nwr_ne_received {e : Entry Message} (he : IsNonWireReactEntry e) (x : Rx) (m : RecvMore) :
    e ≠ .received x m := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

private theorem nwr_ne_timer {e : Entry Message} (he : IsNonWireReactEntry e) (t : Nat) :
    e ≠ .timerExpired t := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

private theorem nwr_ne_wire {e : Entry Message} (he : IsNonWireReactEntry e) (ev : Event) :
    e ≠ .wire ev := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

private theorem nwr_ne_icmp {e : Entry Message} (he : IsNonWireReactEntry e) (t : Nat) (ic : IcmpError Message) :
    e ≠ .icmp t ic := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

private theorem nwr_ne_loss {e : Entry Message} (he : IsNonWireReactEntry e) (t : Nat) (y : UInt32) :
    e ≠ .lossDetected t y := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

private theorem nwr_ne_user {e : Entry Message} (he : IsNonWireReactEntry e) (t : Nat) (c : UserCall) :
    e ≠ .user t c := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

/-- `endpointTraceUntimed_snoc_nonWireReact` with the full `LossRecoveryOk`
intermediate-entry premise forwarded to `hcong_lrec5`. -/
private theorem endpointTraceUntimed_snoc_nonWireReact_full {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {e : Entry Message}
    (he : IsNonWireReactEntry e)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (htime : ∀ y ∈ tr, y.time ≤ e.time)
    (hclose_tail : ∀ i, i + 1 = tr.length →
      (∀ x m, tr[i]? = some (.received x m) → x.d.action = .reset →
        ∃ t, e = .report t (resetReport a (proj (tr.take i)))) ∧
      (∀ t c, tr[i]? = some (.wire (.closed t c)) → (c = .finished ∨ c = .timeWaitDone) →
        ∃ t', e = .report t' .closedNormally))
    (hicmp_tail : ∀ i t ic, i + 1 = tr.length → tr[i]? = some (.icmp t ic) →
      ic.soft = true → ic.seqInFlight a (proj (tr.take i)) = true →
      reportsOn cfg (tr.take i) = true →
      ∃ t', e = .report t' (.icmp ic.ipv6 ic.type ic.code))
    (hr2_tail : ∀ i t, i + 1 = tr.length → tr[i]? = some (.timerExpired t) →
      ∀ y, earliestRtoPosition a (tr.take i) = some y →
      ∀ r2, (thresholds cfg a (tr.take i) y).2 = some r2 →
      r2ReachedAtTimeout a (tr.take i) y t r2 = true →
      probesAnswered a (proj (tr.take i)) = false → False)
    (hcloseCall_tail : ∀ i t, tr[i]? = some (.user t .close) →
      connectionLive a (tr.take i) reopened = true →
      (phase a (proj (tr.take i)) = .start ∨ phase a (proj (tr.take i)) = .synSent) →
      i + 1 < tr.length ∧ (0 < queued a (tr.take i) → i + 2 < tr.length))
    (huserTo_tail : ∀ i t, tr[i]? = some (.timerExpired t) →
      userTimeoutExpiredAt a (tr.take i) t = true → i + 2 < tr.length)
    (huserTo_close_tail : ∀ i t, i + 1 = tr.length → tr[i]? = some (.wire (.closed t .timeout)) →
      userTimeoutExpiredAt a (tr.take i) t = true →
      ∃ t', e = .report t' .userTimeout)
    (hrtt_new : ∀ t r, e = .rtt t r →
      ∃ j x m, j < tr.length ∧ lastTrigger tr = some (j, .received x m) ∧
        !(tr.drop (j + 1)).any Entry.isRtt = true ∧
        let p := proj (tr.take j)
        acksNew a p x = true ∧
        ((∃ i s n, i < j ∧ tr[i]? = some (.sent s n) ∧ streamSend a (proj (tr.take i)) s.seg = true ∧
          (∃ y, occupies s.seg y = true ∧ outstanding (sndState a p) y = true ∧
            lt32 y (sndState a (p ++ [.received x])).una = true) ∧
          r = x.t - s.t ∧ sentOnce a (tr.take j) i s) ∨
         (tsOkNow a (p ++ [.received x]) = true ∧
          ∃ ticks, x.d.rttSampleTicks = some ticks ∧ ticks.toNat < 2147483648 ∧
            r = ticks.toNat)))
    (hcong_new : ∀ t c, e = .congestion t c → CongestionRecordOk (cfgOf secret) net a tr c)
    (hcong_ca : ∀ t c, e = .congestion t c →
      ∀ i j s n x m, i < j → j < tr.length → tr[i]? = some (.sent s n) → tr[j]? = some (.received x m) →
      reactionEnd tr j = tr.length →
      streamSend a (proj (tr.take i)) s.seg = true →
      (∃ y, occupies s.seg y = true ∧ (∀ k, i < k → k ≤ j → outstanding (sndState a (proj (tr.take k))) y = true) ∧
        lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
      (((List.range (tr.length + 1)).filter (fun k => decide (i < k ∧ k ≤ tr.length))).map fun k =>
        match (tr ++ [e])[k]?, congestionNow ((tr ++ [e]).take k) with
        | some (Entry.congestion _ c0), some pc =>
          if cubicOn ((tr ++ [e]).take k) = false ∧ pc.ssthresh < pc.cwnd ∧ caGrowth a ((tr ++ [e]).take k) = true then c0.cwnd - pc.cwnd else 0
        | _, _ => 0).sum ≤ maxSmssInRange (tr ++ [e]) i tr.length)
    (hcong_lrec4 : ∀ t c, e = .congestion t c →
      ∀ i x m, i < tr.length → tr[i]? = some (.received x m) → repairs a (tr.take i) x = true →
      reactionEnd tr i < tr.length →
      cubicOn tr = false →
      (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
        (match e' with | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False | _ => True)) →
      ∀ pc, congestionNow tr = some pc → c.cwnd ≤ pc.cwnd + c.smss)
    (hcong_lrec5 : ∀ t c, e = .congestion t c →
      ∀ i j s n x m, i < tr.length → tr[i]? = some (.received x m) → repairs a (tr.take i) x = true →
      ∀ i', i < i' → i' < j → j < tr.length → tr[i']? = some (.sent s n) →
      streamSend a (proj (tr.take i')) s.seg = true →
      ∀ x' m', tr[j]? = some (.received x' m') →
      reactionEnd tr j = tr.length →
      (∃ y, occupies s.seg y = true ∧ (∀ k, i' < k → k ≤ j → outstanding (sndState a (proj (tr.take k))) y = true) ∧
        lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
      (∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
        (match e' with
         | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
         | .congestion _ c' =>
             reactionEnd tr i ≤ k →
             ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
         | _ => True)) →
      (((List.range (tr.length + 1)).filter (fun k => decide (i' < k ∧ k ≤ tr.length))).map fun k =>
        match (tr ++ [e])[k]?, congestionNow ((tr ++ [e]).take k) with
        | some (Entry.congestion _ c0), some pc => if cubicOn ((tr ++ [e]).take k) = false then c0.cwnd - pc.cwnd else 0
        | _, _ => 0).sum ≤ maxSmssInRange (tr ++ [e]) i' tr.length)
    (hicmp_rep : ∀ t ipv6 typ code, e = .report t (.icmp ipv6 typ code) →
      ¬ (ipv6 = false ∧ typ = 4))
    (hrep_sound : ∀ t r, e = .report t r →
      match r with
      | .closedNormally =>
        ∃ j tc c, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.wire (.closed tc c)) ∧
          (c = .finished ∨ c = .timeWaitDone)
      | .aborted =>
        (∃ j x m, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.received x m) ∧ x.d.action = .reset) ∨
        (∃ j tc, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.wire (.closed tc .abort))) ∨
        (∃ j tc, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.wire (.closed tc .timeout))) ∨
        (∃ j tu, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.user tu .abort)) ∨
        (∃ j trc, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.reclaimed trc))
      | .refused =>
        ∃ j x m, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.received x m) ∧
          x.d.action = .reset ∧ phase a (proj (tr.take j)) = .synReceived
      | .closing =>
        ∃ j tu, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.user tu .close) ∧
          (phase a (proj (tr.take j)) = .start ∨ phase a (proj (tr.take j)) = .synSent) ∧
          0 < queued a (tr.take j)
      | .urgent n =>
        ∃ j x m, j < tr.length ∧ tr.length < reactionEnd (tr ++ [e]) j ∧ tr[j]? = some (.received x m) ∧
          x.d.action = .process ∧
          let p := proj (tr.take j)
          phase a (p ++ [.received x]) = .synchronized ∧ (peerFinSeq a p).isNone = true ∧
          let consumed := (receivedStream (tr.take j)).length
          ∃ uOff, rxUrgentOffset a p x = some uOff ∧ consumed < uOff ∧
            (match rcvUpOffset a p with
             | none => true
             | some v => decide (v ≤ consumed) || decide (v < uOff)) = true ∧
            n = uOff - consumed
      | .icmp ipv6 typ code =>
        ∃ j ti ic, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.icmp ti ic) ∧
          ic.ipv6 = ipv6 ∧ ic.type = typ ∧ ic.code = code ∧
          ic.sourceQuench = false ∧ ic.seqInFlight a (proj (tr.take j)) = true
      | .excessiveRetransmission =>
        ∃ y, (outstanding (sndState a (proj tr)) y = true ∨ earliestRtoPosition a tr = some y) ∧
          reached a tr y t (thresholds cfg a tr y).1 = true ∧
          probesAnswered a (proj tr) = false
      | .userTimeout =>
        (∃ j te, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.timerExpired te) ∧
          userTimeoutExpiredAt a (tr.take j) te = true) ∨
        (∃ j tc, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.wire (.closed tc .timeout)) ∧
          userTimeoutExpiredAt a (tr.take j) tc = true)
      | .abandoned n =>
        ∃ j x m, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.received x m) ∧
          x.d.action = .toListen ∧ x.seg.header.flags.rst = true ∧
          0 < queued a (tr.take j) ∧ queued a (tr.take j) ≤ n) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [e]) reopened := by
  have hproj : proj (tr ++ [e]) = proj tr := proj_snoc_none tr e (isNonWireReact_event?_none he)
  have hreact : e.isReaction = true := isNonWireReact_isReaction he
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsNew, hValid,
     hRttClear, hRetrans, hTimeoutResend, hRttSamples, hRttPerRtt,
     hR1, hR2, hTimeoutClose, hKeepAlive,
     hCongRec, hCaPerRtt, hCwndBound, hEceTimer, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWndUpd,
     hUserState, hOpen, hPush, hIcmp, hIpFields, hLossRec, hLocalAddr, hRetRoute,
     hSendData, hSendAfterClose, hFinAfterClose, hAbortCall, hRecvData,
     hAbortClose, hRefused, hCloseCall, hLossDet, hSynReq, hUserTimeout, hRepSound, hTsOffer, hChallenge, hIsn⟩
  refine ⟨?_, ?_, hCfgV, hTsNew, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hShape x hx
    · simp only [List.mem_singleton] at hx; subst hx
      rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · intro i j hij x y hi hj
    by_cases hltj : j < tr.length
    · rw [getElem?_snoc_lt (by omega)] at hi
      rw [getElem?_snoc_lt hltj] at hj
      exact hTimes i j hij x y hi hj
    · by_cases heqj : j = tr.length
      · subst heqj
        simp at hj; subst hj
        rw [getElem?_snoc_lt hij] at hi
        exact htime x (List.mem_of_getElem? hi)
      · have : (tr ++ [e]).length ≤ j := by simp; omega
        rw [List.getElem?_eq_none this] at hj; cases hj
  · rw [hproj]; exact hValid
  · unfold RttClearOk; rw [forall_snoc]; refine ⟨hRttClear, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · unfold RetransmitTimingOk; rw [forall_snoc]; refine ⟨hRetrans, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · intro i j t hij hi hout
    dsimp only
    intro x m hj hsack hmid hltuna hdata hret z hz
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he x m)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hout hsack hltuna
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hltuna hret hz
    have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
        r.d.action = .process → r.seg.sackValues = [] := by
      intro k hk1 hk2 r m' hk hact
      exact hmid k hk1 hk2 r m' (by rw [getElem?_snoc_lt (by omega)]; exact hk) hact
    obtain ⟨k, y, n, hk1, hk2, hk, hss, hocc⟩ :=
      hTimeoutResend i j t hij hi hout x m hj' hsack hmid' hltuna hdata hret z hz
    exact ⟨k, y, n, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk,
      by rw [take_snoc_of_le (by omega)]; exact hss, hocc⟩
  · intro k t r hk
    by_cases hltk : k < tr.length
    · rw [getElem?_snoc_lt hltk] at hk
      obtain ⟨j, x, m, hjk, htrig, hno, hacks, hdisj⟩ := hRttSamples k t r hk
      refine ⟨j, x, m, hjk, ?_, ?_, ?_, ?_⟩
      · rw [take_snoc_of_le (Nat.le_of_lt hltk)]; exact htrig
      · rw [take_snoc_of_le (Nat.le_of_lt hltk)]; exact hno
      · rw [take_snoc_of_le (by omega)]; exact hacks
      · rcases hdisj with ⟨i, s, n, hij, hi, hss, hocc, hdt, hok⟩ | ⟨hts, hticks⟩
        · left
          refine ⟨i, s, n, hij, by rw [getElem?_snoc_lt (by omega)]; exact hi,
            by rw [take_snoc_of_le (by omega)]; exact hss,
            by rw [take_snoc_of_le (by omega)]; exact hocc,
            hdt, by rw [take_snoc_of_le (by omega)]; exact hok⟩
        · right
          exact ⟨by rw [take_snoc_of_le (by omega)]; exact hts, hticks⟩
    · by_cases heqk : k = tr.length
      · subst heqk; simp at hk
        obtain ⟨j, x, m, hjk, htrig, hno, hacks, evidence⟩ := hrtt_new t r hk
        refine ⟨j, x, m, hjk, ?_, ?_, ?_, ?_⟩
        · rw [take_snoc_of_le (Nat.le_refl _), List.take_length]; exact htrig
        · rw [take_snoc_of_le (Nat.le_refl _), List.take_length]; exact hno
        · rw [take_snoc_of_le (Nat.le_of_lt hjk)]; exact hacks
        · rcases evidence with ⟨i, s, n, hij, hi, hss, hocc, hdt, hso⟩ | ⟨hts, hticks⟩
          · left
            refine ⟨i, s, n, hij, by rw [getElem?_snoc_lt (by omega)]; exact hi,
              by rw [take_snoc_of_le (by omega)]; exact hss,
              by rw [take_snoc_of_le (Nat.le_of_lt hjk)]; exact hocc,
              hdt, by rw [take_snoc_of_le (Nat.le_of_lt hjk)]; exact hso⟩
          · right
            exact ⟨by rw [take_snoc_of_le (Nat.le_of_lt hjk)]; exact hts, hticks⟩
      · have : (tr ++ [e]).length ≤ k := by simp; omega
        rw [List.getElem?_eq_none this] at hk; cases hk
  · intro i j s n x m hij hre hi hj hss hso hocc hno_ret
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_received he x m)
    obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hltj hreact hre
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hso
    have hno_ret' := (rttSamplingPossible_append a tr [e] i j hltj).mp hno_ret
    obtain ⟨k, hik, hkre, t, r, hk⟩ := hRttPerRtt i j s n x m hij hre_lt hi hj' hss hso hocc hno_ret'
    exact ⟨k, hik, by rw [hre_eq]; exact hkre, t, r, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  · exact r1Ok_snoc_nonSend cfg a tr e (nwr_ne_sent he) hR1
  · refine ⟨?_, ?_⟩
    · intro j z n hj hss y hocc hout r2 hr2
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he z n)
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss hout hr2 ⊢
      exact hR2.1 j z n hj' hss y hocc hout r2 hr2
    · intro i t hi _ y hy r2 hr2 hreach hpa
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_timer he t)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hy hr2 hreach hpa
      by_cases hi1 : i + 1 < tr.length
      · obtain ⟨k, t', hresp, hk⟩ := hR2.2 i t hi' hi1 y hy r2 hr2 hreach hpa
        have hltk : k < tr.length := by
          rcases hk with hk | ⟨_, _, hk⟩ <;> exact (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp, ?_⟩
        rcases hk with hk | ⟨hp, hpo, hk⟩
        · exact Or.inl (by rw [getElem?_snoc_lt hltk]; exact hk)
        · exact Or.inr ⟨by rw [take_snoc_of_le (Nat.le_of_lt hlti)]; exact hp,
            by rw [take_snoc_of_le (Nat.le_of_lt hlti)]; exact hpo,
            by rw [getElem?_snoc_lt hltk]; exact hk⟩
      · exact False.elim (hr2_tail i t (by omega) hi' y hy r2 hr2 hreach hpa)
  · intro i t cause hcause hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_wire he _)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)]
    rcases hTimeoutClose i t cause hcause hi' with ⟨j, te, y, r2, hresp, hj, hrest⟩ | h2 | h3
    · have hji := lt_of_inResponse hresp
      exact Or.inl ⟨j, te, y, r2,
        by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
        by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hrest⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · unfold KeepAliveOk; rw [forall_snoc]; refine ⟨hKeepAlive, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · exact hCongRec.snoc_nonSend (nwr_ne_sent he) hcong_new
      (fun _ _ h => by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h)
  · intro i j s n x m hij hi hj hss hocc
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_received he x m)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [TcpLayerAckStay.ackStay_append hltj] at hocc
    dsimp only
    rcases reactionEnd_snoc_reaction_eq_or_end hltj hreact with ⟨hre_lt, hre_eq⟩ | ⟨hre_end, hre_succ⟩
    · have hre_pos : 0 < reactionEnd tr j := Nat.lt_of_le_of_lt (Nat.zero_le _) (reactionEnd_gt tr j)
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by omega
      rw [hre_eq, maxSmssInRange_snoc_of_lt tr e i (reactionEnd tr j - 1) hhi_lt,
        List.length_append, List.length_singleton]
      have hflt : (List.range (tr.length + 1)).filter (fun k => decide (i < k ∧ k ≤ reactionEnd tr j - 1)) =
          (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ reactionEnd tr j - 1)) :=
        range_filter_snoc_lt tr.length _ (reactionEnd tr j - 1) hhi_lt (fun k hk => (of_decide_eq_true hk).2)
      rw [hflt]
      refine Nat.le_trans (Nat.le_of_eq ?_) (hCaPerRtt i j s n x m hij hi hj' hss hocc)
      congr 1
      apply List.map_congr_left
      intro k hk
      rw [List.mem_filter] at hk
      have hkle : k ≤ reactionEnd tr j - 1 := (of_decide_eq_true hk.2).2
      rw [getElem?_snoc_lt (by omega), take_snoc_of_le (by omega)]
    · rw [hre_succ]
      have hsub : tr.length + 1 - 1 = tr.length := by omega
      rw [hsub, List.length_append, List.length_singleton]
      rcases he with ⟨t, r, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rep, rfl⟩
      · have hbase := hCaPerRtt i j s n x m hij hi hj' hss hocc
        rw [hre_end] at hbase
        have hmax_eq : maxSmssInRange (tr ++ [Entry.rtt t r]) i tr.length = maxSmssInRange tr i (tr.length - 1) := by
          unfold maxSmssInRange
          rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, List.filterMap_append]
          simp only [List.filter_cons, List.filter_nil, hlti, Nat.le_refl, and_self, decide_true,
            ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, List.append_nil]
          congr 1
          have hflt_eq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
              (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
            apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
            have h1 : k ≤ tr.length := Nat.le_of_lt hk
            have h2 : k ≤ tr.length - 1 := by omega
            simp [h1, h2]
          rw [hflt_eq]
          apply List.filterMap_congr; intro k hk; rw [List.mem_filter, List.mem_range] at hk
          rw [getElem?_snoc_lt hk.1]
        rw [hmax_eq]
        refine Nat.le_trans (Nat.le_of_eq ?_) hbase
        rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
        simp only [List.filter_cons, List.filter_nil, hlti, Nat.le_refl, and_self, decide_true,
          ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Nat.add_zero]
        have hflt_eq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
            (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
          apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
          have h1 : k ≤ tr.length := Nat.le_of_lt hk
          have h2 : k ≤ tr.length - 1 := by omega
          simp [h1, h2]
        rw [hflt_eq]; congr 1
        apply List.map_congr_left; intro k hk; rw [List.mem_filter, List.mem_range] at hk
        rw [getElem?_snoc_lt hk.1, take_snoc_of_le (Nat.le_of_lt hk.1)]
      · exact hcong_ca t c rfl i j s n x m hij hltj hi hj' hre_end hss hocc
      · have hbase := hCaPerRtt i j s n x m hij hi hj' hss hocc
        rw [hre_end] at hbase
        have hmax_eq : maxSmssInRange (tr ++ [Entry.report t rep]) i tr.length = maxSmssInRange tr i (tr.length - 1) := by
          unfold maxSmssInRange
          rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, List.filterMap_append]
          simp only [List.filter_cons, List.filter_nil, hlti, Nat.le_refl, and_self, decide_true,
            ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, List.append_nil]
          congr 1
          have hflt_eq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
              (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
            apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
            have h1 : k ≤ tr.length := Nat.le_of_lt hk
            have h2 : k ≤ tr.length - 1 := by omega
            simp [h1, h2]
          rw [hflt_eq]
          apply List.filterMap_congr; intro k hk; rw [List.mem_filter, List.mem_range] at hk
          rw [getElem?_snoc_lt hk.1]
        rw [hmax_eq]
        refine Nat.le_trans (Nat.le_of_eq ?_) hbase
        rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
        simp only [List.filter_cons, List.filter_nil, hlti, Nat.le_refl, and_self, decide_true,
          ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Nat.add_zero]
        have hflt_eq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
            (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
          apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
          have h1 : k ≤ tr.length := Nat.le_of_lt hk
          have h2 : k ≤ tr.length - 1 := by omega
          simp [h1, h2]
        rw [hflt_eq]; congr 1
        apply List.map_congr_left; intro k hk; rw [List.mem_filter, List.mem_range] at hk
        rw [getElem?_snoc_lt hk.1, take_snoc_of_le (Nat.le_of_lt hk.1)]
  · unfold CwndBoundOk; rw [forall_snoc]; refine ⟨hCwndBound, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · refine ⟨?_, ?_⟩
    · intro i x m hi hact hece hecn hred c hcn hcw j s n hij hj hnew
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hecn hred hcn
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew
      obtain ⟨k, t, hk1, hk2, hk, hdt⟩ := hEceTimer.1 i x m hi hact hece hecn hred c hcn hcw j s n hij hj' hnew
      have hre_le_j : reactionEnd tr i ≤ j := reactionEnd_le_of_nonReaction hij hj' rfl
      refine ⟨k, t, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, ?_⟩
      unfold rtoAtReaction at hdt ⊢
      rw [reactionEnd_snoc_reaction_of_lt hlti (by omega), take_snoc_of_le (by omega)]
      exact hdt
    · intro i x m hi hact hece hecn hred c hcn hcw k t hik hk hno
      have hltk := ecnHoldExpiry_snoc_lt hk (by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
      rw [getElem?_snoc_lt hltk] at hk
      obtain ⟨expiry, found, isExpiry⟩ := Option.bind_eq_some_iff.mp hk
      have nonReaction : expiry.isReaction = false := by cases expiry <;> cases isExpiry <;> rfl
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hecn hred hcn
      have hno' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (e'.ecnHoldExpiry? = none) := by
        intro j hj1 hj2 e' hj
        exact hno j hj1 hj2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hj)
      have hdt := hEceTimer.2 i x m hi hact hece hecn hred c hcn hcw k t hik hk hno'
      have hre_le_k : reactionEnd tr i ≤ k := reactionEnd_le_of_nonReaction hik found nonReaction
      unfold rtoAtReaction at hdt ⊢
      rw [reactionEnd_snoc_reaction_of_lt hlti (by omega), take_snoc_of_le (by omega)]
      exact hdt
  · intro i x m pc hi hact hece hest hecn hcn hred j s n hij hj hss hdata
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he s n)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hecn hcn hred ⊢
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
    obtain ⟨k, t', c, hk1, hk2, hk, hss2, hcw2⟩ :=
      hEcnResp i x m pc hi hact hece hest hecn hcn hred j s n hij hj' hss hdata
    exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hss2, hcw2⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i t c pc hi hcn hltcw hndef hect j x m hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcn hndef hect
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ := hCwndRed.1 i t c pc hi hcn hltcw hndef hect j x m hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i t hi hest hect heo hprobe j x m hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hect heo hprobe
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ := hCwndRed.2.1 i t hi hest hect heo hprobe j x m hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i x m pc hi hact hece hest hecn hect hcn hcw hred j s n hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hecn hect hcn hred
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ :=
        hCwndRed.2.2.1 i x m pc hi hact hece hest hecn hect hcn hcw hred j s n hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i t hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_wire he _)
      obtain ⟨j, hji, hmid, hwhy⟩ := hCwndRed.2.2.2 i t hi'
      refine ⟨j, hji, ?_, ?_⟩
      · intro k hk1 hk2 t' hk
        rw [getElem?_snoc_lt (by omega)] at hk
        exact hmid k hk1 hk2 t' hk
      · rcases hwhy with ⟨t', c, pc, hj, hcn, hcw, hndef⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, m, hj, hact, hece, hecn, hred⟩
        · exact Or.inl ⟨t', c, pc, by rw [getElem?_snoc_lt (by omega)]; exact hj,
            by rw [take_snoc_of_le (by omega)]; exact hcn, hcw,
            by rw [take_snoc_of_le (by omega)]; exact hndef⟩
        · exact Or.inr (Or.inl ⟨t', by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rw [getElem?_snoc_lt (by omega)]; exact hj⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, m, by rw [getElem?_snoc_lt (by omega)]; exact hj, hact, hece,
            by rw [take_snoc_of_le (by omega)]; exact hecn,
            by rw [take_snoc_of_le (by omega)]; exact hred⟩))
  · intro i hi_lt
    have hlti : i < tr.length := by simp at hi_lt; omega
    refine ⟨?_, ?_⟩
    · intro x m hi hact
      rw [getElem?_snoc_lt hlti] at hi
      by_cases hi1 : i + 1 < tr.length
      · obtain ⟨k, t, hresp, hk⟩ := (hCloseRep i hi1).1 x m hi hact
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t, by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk, take_snoc_of_le (Nat.le_of_lt hlti)]; exact hk⟩
      · obtain ⟨t, he_eq⟩ := (hclose_tail i (by omega)).1 x m hi hact
        refine ⟨i + 1, t, inResponse_next _ i, ?_⟩
        have : i + 1 = tr.length := by omega
        rw [this, he_eq, take_snoc_of_le (Nat.le_of_lt hlti)]; simp
    · intro t c hi hc
      rw [getElem?_snoc_lt hlti] at hi
      by_cases hi1 : i + 1 < tr.length
      · obtain ⟨k, t', hresp, hk⟩ := (hCloseRep i hi1).2 t c hi hc
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
      · obtain ⟨t', he_eq⟩ := (hclose_tail i (by omega)).2 t c hi hc
        refine ⟨i + 1, t', inResponse_next _ i, ?_⟩
        have : i + 1 = tr.length := by omega
        rw [this, he_eq]; simp
  · intro i x m hi hre hact
    dsimp only
    intro hest hfin uOff hu hu_lt hup
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_received he x m)
    obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hfin hu hu_lt hup ⊢
    obtain ⟨k, t, n, hik, hkre, hk, hn⟩ := hUrgRep i x m hi' hre_lt hact hest hfin uOff hu hu_lt hup
    exact ⟨k, t, n, hik, by rw [hre_eq]; exact hkre, by rw [getElem?_snoc_lt (by omega)]; exact hk, hn⟩
  · unfold SendUrgentOk; rw [forall_snoc]; refine ⟨hSendUrg, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · intro i x m hi
    dsimp only
    intro hba hwu hall j t n hji hj hack hnsyn hnrst hmid
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_sent he x m)
    rw [getElem?_snoc_lt (by omega)] at hj
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hba hwu hall ⊢
    rw [take_snoc_of_le (by omega)]
    have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
        !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) := by
      intro k hk1 hk2 y o hk
      exact hmid k hk1 hk2 y o (by rw [getElem?_snoc_lt (by omega)]; exact hk)
    exact hWndUpd i x m hi' hba hwu hall j t n hji hj hack hnsyn hnrst hmid'
  · unfold UserCallsStateOk; rw [forall_snoc]; refine ⟨hUserState, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · refine ⟨?_, ?_⟩
    · intro i t c hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_user he t c)
      obtain ⟨ha, hb, hc⟩ := hOpen.1 i t c hi'
      refine ⟨?_, ?_, hc⟩
      · intro l hl
        obtain ⟨hnl, hs, hr⟩ := ha l hl
        refine ⟨hnl, ?_, ?_⟩
        · intro x m hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact hs x m hmem
          · simp only [List.mem_singleton] at hmem
            exact absurd hmem.symm (nwr_ne_sent he x m)
        · intro x m hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact hr x m hmem
          · simp only [List.mem_singleton] at hmem
            exact absurd hmem.symm (nwr_ne_received he x m)
      · intro b r hc0 hb0 hrem j x m hij hj hsyn hnosyn
        obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he x m)
        have hnosyn' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
            y.seg.header.flags.syn = false := by
          intro k hk1 hk2 y n hk
          exact hnosyn k hk1 hk2 y n (by rw [getElem?_snoc_lt (by omega)]; exact hk)
        obtain ⟨k, s, addr, hk1, hk2, hk, haddr⟩ := hb b r hc0 hb0 hrem j x m hij hj' hsyn hnosyn'
        exact ⟨k, s, addr, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk,
          fun n hn => haddr n (by rw [getElem?_snoc_lt hltj] at hn; exact hn)⟩
    · intro i t c err hi l b r hc0 hinv j x m hij hj hsyn
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      obtain ⟨k, t', l', b', r', hkj, hk⟩ := hOpen.2 i t c err hi l b r hc0 hinv j x m hij hj' hsyn
      exact ⟨k, t', l', b', r', hkj, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  · unfold PushOk; intro hpf; rw [forall_snoc]; refine ⟨hPush hpf, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · obtain ⟨hIcmp, hPmtu⟩ := hIcmp
    refine ⟨?_, hPmtu.append_neutral [e]
      (fun i ts ic => by cases i <;> simp [nwr_ne_icmp he])
      (fun i ts limit => by cases i <;> simp [nwr_ne_wire he])⟩
    refine ⟨?_, ?_⟩
    · intro i t c hi
      by_cases hlti : i < tr.length
      · rw [getElem?_snoc_lt hlti] at hi
        exact hIcmp.1 i t c hi
      · by_cases heqi : i = tr.length
        · subst heqi; simp at hi
          exact hicmp_rep t false 4 c hi ⟨rfl, rfl⟩
        · have : (tr ++ [e]).length ≤ i := by simp; omega
          rw [List.getElem?_eq_none this] at hi; cases hi
    · intro i t ic hi _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_icmp he t ic)
      refine ⟨?_, ?_⟩
      · intro hsoft hfl hrep
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hfl hrep
        by_cases hi1 : i + 1 < tr.length
        · obtain ⟨t', ht'⟩ := (hIcmp.2 i t ic hi' hi1).1 hsoft hfl hrep
          exact ⟨t', by rw [getElem?_snoc_lt hi1]; exact ht'⟩
        · obtain ⟨t', he_eq⟩ := hicmp_tail i t ic (by omega) hi' hsoft hfl hrep
          refine ⟨t', ?_⟩
          have : i + 1 = tr.length := by omega
          rw [this, he_eq]; simp
      · intro hsoft k hik hmid
        by_cases hltk : k < tr.length
        · have hi1 : i + 1 < tr.length := by omega
          have hmid' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) := by
            intro j hj1 hj2
            obtain ⟨t', r, hj⟩ := hmid j hj1 hj2
            rw [getElem?_snoc_lt (by omega)] at hj
            exact ⟨t', r, hj⟩
          obtain ⟨hs1, hs2⟩ := (hIcmp.2 i t ic hi' hi1).2 hsoft k hik hmid'
          refine ⟨?_, ?_⟩
          · intro x m hk hrst
            rw [getElem?_snoc_lt hltk] at hk
            rw [take_snoc_of_le (Nat.le_of_lt hltk)]
            exact hs1 x m hk hrst
          · intro t' hk
            rw [getElem?_snoc_lt hltk] at hk
            exact hs2 t' hk
        · by_cases heqk : k = tr.length
          · subst heqk
            refine ⟨fun x m hk _ => (by simp at hk; exact absurd hk (nwr_ne_sent he x m)),
              fun t' hk => (by simp at hk; exact absurd hk (nwr_ne_wire he _))⟩
          · have hge : (tr ++ [e]).length ≤ k := by simp; omega
            refine ⟨fun x m hk _ => (by rw [List.getElem?_eq_none hge] at hk; cases hk),
              fun t' hk => (by rw [List.getElem?_eq_none hge] at hk; cases hk)⟩
  · unfold IpFieldsOk; rw [forall_snoc]; refine ⟨hIpFields, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i t y hi hre hep
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_loss he t y)
      obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hep ⊢
      obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := hLossRec.1 i t y hi' hre_lt hep
      exact ⟨k, t', c, hik, by rw [hre_eq]; exact hkre, by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
    · exact recoveryRoundOk_snoc_nonSend hLossRec.2.1 (nwr_ne_sent he)
    · intro i x m hi hrep hre
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_received he x m)
      obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
      obtain ⟨k, t, c, hik, hkre, hk, hc⟩ := hLossRec.2.2.1 i x m hi' hrep hre_lt
      exact ⟨k, t, c, hik, by rw [hre_eq]; exact hkre, by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
    · intro i x m hi hrep k t c hrek hk hcub hmid pc hpc
      by_cases hltk : k < tr.length
      · rw [getElem?_snoc_lt hltk] at hk
        have hlti : i < tr.length := by have := reactionEnd_gt (tr ++ [e]) i; omega
        rw [getElem?_snoc_lt hlti] at hi
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
        have hre_lt : reactionEnd (tr ++ [e]) i < (tr ++ [e]).length := by simp; omega
        obtain ⟨hre_eq, _⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre_lt
        rw [hre_eq] at hrek
        rw [take_snoc_of_le (Nat.le_of_lt hltk)] at hcub hpc
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ j →
                 ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro j hj1 hj2 e' hj
          have hm := hmid j hj1 hj2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hj)
          cases e' with
          | congestion t' c' =>
            intro hle pc' hpc'
            exact hm (by rw [hre_eq]; exact hle) pc' (by rw [take_snoc_of_le (by omega)]; exact hpc')
          | _ => exact hm
        exact hLossRec.2.2.2.1 i x m hi hrep k t c hrek hk hcub hmid' pc hpc
      · by_cases heqk : k = tr.length
        · subst heqk; simp at hk
          have hlti : i < tr.length := by have := reactionEnd_gt (tr ++ [e]) i; omega
          rw [getElem?_snoc_lt hlti] at hi
          rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
          rw [take_snoc_of_le (Nat.le_refl _), List.take_length] at hcub hpc
          have hre_lt : reactionEnd (tr ++ [e]) i < (tr ++ [e]).length := by simp; omega
          obtain ⟨_, hre_lt_tr⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre_lt
          have hmid' : ∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
              (match e' with | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False | _ => True) := by
            intro j hj1 hj2 e' hj
            have hm := hmid j hj1 hj2 e' (by rw [getElem?_snoc_lt hj2]; exact hj)
            cases e' <;> first | exact hm | trivial
          exact hcong_lrec4 t c hk i x m hlti hi hrep hre_lt_tr hcub hmid' pc hpc
        · have : (tr ++ [e]).length ≤ k := by simp; omega
          rw [List.getElem?_eq_none this] at hk; cases hk
    · intro i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hocc
      dsimp only
      intro hmid
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_received he x' m')
      have hlti : i < tr.length := by omega
      have hlti' : i' < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [getElem?_snoc_lt hlti'] at hi'
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
      rw [take_snoc_of_le (Nat.le_of_lt hlti')] at hss
      rw [TcpLayerAckStay.ackStay_append hltj] at hocc
      rcases reactionEnd_snoc_reaction_eq_or_end hltj hreact with ⟨hre_lt, hre_eq⟩ | ⟨hre_end, hre_succ⟩
      · have hre_pos : 0 < reactionEnd tr j := Nat.lt_of_le_of_lt (Nat.zero_le _) (reactionEnd_gt tr j)
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by omega
        rw [hre_eq] at hmid ⊢
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ k →
                 ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hk1 hk2 e' hk
          have hm := hmid k hk1 hk2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hk)
          cases e' with
          | congestion t' c' =>
            intro hle pc' hpc'
            have hre_i_eq : reactionEnd (tr ++ [e]) i = reactionEnd tr i :=
              reactionEnd_snoc_reaction_of_lt hlti (by omega)
            exact hm (by rw [hre_i_eq]; exact hle) pc' (by rw [take_snoc_of_le (by omega)]; exact hpc')
          | _ => exact hm
        rw [maxSmssInRange_snoc_of_lt tr e i' (reactionEnd tr j - 1) hhi_lt,
          List.length_append, List.length_singleton]
        have hflt : (List.range (tr.length + 1)).filter (fun k => decide (i' < k ∧ k ≤ reactionEnd tr j - 1)) =
            (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ reactionEnd tr j - 1)) :=
          range_filter_snoc_lt tr.length _ (reactionEnd tr j - 1) hhi_lt (fun k hk => (of_decide_eq_true hk).2)
        rw [hflt]
        refine Nat.le_trans (Nat.le_of_eq ?_)
          (hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj' hocc hmid')
        congr 1
        apply List.map_congr_left
        intro k hk
        rw [List.mem_filter] at hk
        have hkle : k ≤ reactionEnd tr j - 1 := (of_decide_eq_true hk.2).2
        rw [getElem?_snoc_lt (by omega), take_snoc_of_le (by omega)]
      · rw [hre_succ] at hmid ⊢
        have hsub : tr.length + 1 - 1 = tr.length := by omega
        rw [hsub] at hmid ⊢
        have hmid_full : ∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ k →
                 ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hk1 hk2 e' hk
          have hm := hmid k hk1 (Nat.le_of_lt hk2) e' (by rw [getElem?_snoc_lt hk2]; exact hk)
          cases e' with
          | congestion t' c' =>
            intro hle pc' hpc'
            have hre_i_eq : reactionEnd (tr ++ [e]) i = reactionEnd tr i :=
              reactionEnd_snoc_reaction_of_lt hlti (by omega)
            exact hm (by rw [hre_i_eq]; exact hle) pc' (by rw [take_snoc_of_le (Nat.le_of_lt hk2)]; exact hpc')
          | _ => exact hm
        rw [List.length_append, List.length_singleton]
        rcases he with ⟨t, r, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rep, rfl⟩
        · have hbase := hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj' hocc
            (fun k hk1 hk2 e' hk => by rw [hre_end] at hk2; exact hmid_full k hk1 (by omega) e' hk)
          rw [hre_end] at hbase
          have hmax_eq : maxSmssInRange (tr ++ [Entry.rtt t r]) i' tr.length = maxSmssInRange tr i' (tr.length - 1) := by
            unfold maxSmssInRange
            rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, List.filterMap_append]
            simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
              ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, List.append_nil]
            congr 1
            have hflt_eq : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length)) =
                (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) := by
              apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
              have h1 : k ≤ tr.length := Nat.le_of_lt hk
              have h2 : k ≤ tr.length - 1 := by omega
              simp [h1, h2]
            rw [hflt_eq]
            apply List.filterMap_congr; intro k hk; rw [List.mem_filter, List.mem_range] at hk
            rw [getElem?_snoc_lt hk.1]
          rw [hmax_eq]
          refine Nat.le_trans (Nat.le_of_eq ?_) hbase
          rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
          simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
            ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Nat.add_zero]
          have hflt_eq : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length)) =
              (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) := by
            apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
            have h1 : k ≤ tr.length := Nat.le_of_lt hk
            have h2 : k ≤ tr.length - 1 := by omega
            simp [h1, h2]
          rw [hflt_eq]; congr 1
          apply List.map_congr_left; intro k hk; rw [List.mem_filter, List.mem_range] at hk
          rw [getElem?_snoc_lt hk.1, take_snoc_of_le (Nat.le_of_lt hk.1)]
        · exact hcong_lrec5 t c rfl i j s n x m hlti hi hrep i' hii' hi'j hltj hi' hss x' m' hj' hre_end hocc hmid_full
        · have hbase := hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj' hocc
            (fun k hk1 hk2 e' hk => by rw [hre_end] at hk2; exact hmid_full k hk1 (by omega) e' hk)
          rw [hre_end] at hbase
          have hmax_eq : maxSmssInRange (tr ++ [Entry.report t rep]) i' tr.length = maxSmssInRange tr i' (tr.length - 1) := by
            unfold maxSmssInRange
            rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, List.filterMap_append]
            simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
              ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, List.append_nil]
            congr 1
            have hflt_eq : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length)) =
                (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) := by
              apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
              have h1 : k ≤ tr.length := Nat.le_of_lt hk
              have h2 : k ≤ tr.length - 1 := by omega
              simp [h1, h2]
            rw [hflt_eq]
            apply List.filterMap_congr; intro k hk; rw [List.mem_filter, List.mem_range] at hk
            rw [getElem?_snoc_lt hk.1]
          rw [hmax_eq]
          refine Nat.le_trans (Nat.le_of_eq ?_) hbase
          rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
          simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
            ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Nat.add_zero]
          have hflt_eq : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length)) =
              (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) := by
            apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
            have h1 : k ≤ tr.length := Nat.le_of_lt hk
            have h2 : k ≤ tr.length - 1 := by omega
            simp [h1, h2]
          rw [hflt_eq]; congr 1
          apply List.map_congr_left; intro k hk; rw [List.mem_filter, List.mem_range] at hk
          rw [getElem?_snoc_lt hk.1, take_snoc_of_le (Nat.le_of_lt hk.1)]
    · intro i t y hi hre
      dsimp only
      intro hcond
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_loss he t y)
      obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcond ⊢
      obtain ⟨k, t', c, pc, hik, hkre, hk, hpc, hcw, hss, hcw2, hss2⟩ := hLossRec.2.2.2.2.2.1 i t y hi' hre_lt hcond
      exact ⟨k, t', c, pc, hik, by rw [hre_eq]; exact hkre, by rw [getElem?_snoc_lt (by omega)]; exact hk,
        hpc, hcw, hss, hcw2, hss2⟩
    · intro i s n ep r hi hss hep hmin hlen7
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_sent he s n)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss hep hmin
      refine Nat.le_trans (Nat.le_of_eq (minRttWindowCount_snoc_noStreamSend hlti ?_))
        (hLossRec.2.2.2.2.2.2 i s n ep r hi' hss hep hmin hlen7)
      intro s0 n0 h0
      exact absurd h0 (nwr_ne_sent he s0 n0)
  · intro i j x m hij hj
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he x m)
    have hlti : i < tr.length := by omega
    obtain ⟨hs, hr⟩ := hLocalAddr i j x m hij hj'
    exact ⟨fun y n hi => hs y n (by rw [getElem?_snoc_lt hlti] at hi; exact hi),
      fun y n hi => hr y n (by rw [getElem?_snoc_lt hlti] at hi; exact hi)⟩
  · intro x m hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hRetRoute x m hmem
    · simp only [List.mem_singleton] at hmem
      exact absurd hmem.symm (nwr_ne_received he x m)
  · unfold SendDataOk; rw [forall_snoc]; refine ⟨hSendData, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · unfold SendAfterCloseOk; rw [forall_snoc]; refine ⟨hSendAfterClose, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · unfold FinAfterCloseOk; rw [forall_snoc]; refine ⟨hFinAfterClose, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · unfold AbortCallOk; rw [forall_snoc]; refine ⟨hAbortCall, fun _ => ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · unfold ReceiveDataOk; rw [forall_snoc]; refine ⟨hRecvData, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · intro i t hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_wire he _)
    rw [hproj, take_snoc_of_le (Nat.le_of_lt hlti)]
    rcases hAbortClose i t hi' with
      ⟨j, hji, t', hj⟩ | ⟨j, hji, t', bs, err, hj, hrx, htx, hrxs⟩ |
      ⟨j, hji, t', ic, hj, hh, hfl⟩ | ⟨j, hji, t', hj, hlen⟩ | ⟨j, hji, t', hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩
    · exact Or.inl ⟨j, hji, t', by rw [getElem?_snoc_lt (by omega)]; exact hj⟩
    · exact Or.inr (Or.inl ⟨j, hji, t', bs, err, by rw [getElem?_snoc_lt (by omega)]; exact hj, hrx, htx, hrxs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hji, t', ic, by rw [getElem?_snoc_lt (by omega)]; exact hj, hh,
        by rw [take_snoc_of_le (by omega)]; exact hfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, t', by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hlen⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, t', by rw [getElem?_snoc_lt (by omega)]; exact hj⟩))))
    · have hjl := TcpProtoSpec.lt_of_inResponse hji
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,
        by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hab⟩))))
  · unfold RefusedOk; rw [forall_snoc]; refine ⟨hRefused, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · refine ⟨?_, ?_⟩
    · intro i t hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_wire he _)
      obtain ⟨j, t', hij, hj, hlive⟩ := hCloseCall.1 i t hi'
      exact ⟨j, t', hij, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hlive⟩
    · intro i t hi hlive hph
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_user he t .close)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hlive hph ⊢
      obtain ⟨hi1, hi2⟩ := hcloseCall_tail i t hi' hlive hph
      obtain ⟨ha, hb⟩ := hCloseCall.2 i t hi' hlive hph
      refine ⟨fun _ => ?_, fun hq _ => ?_⟩
      · obtain ⟨k, t', hresp, hk⟩ := ha hi1
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
      · obtain ⟨k, t', hresp, hk⟩ := hb hq (hi2 hq)
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
  · unfold LossDetectedOk; rw [forall_snoc]; refine ⟨hLossDet, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · unfold SynRequiresOpenOk; rw [forall_snoc]; refine ⟨hSynReq, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · refine ⟨?_, ?_⟩
    · intro i t hi hexp
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_timer he t)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hexp
      have hi2 := huserTo_tail i t hi' hexp
      obtain ⟨ha, hb⟩ := hUserTimeout.1 i t hi' hexp
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · obtain ⟨k, t', hresp, hk, hnos⟩ := ha (by omega)
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        refine ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk, fun j hj1 hj2 x m hj => ?_⟩
        rw [getElem?_snoc_lt (by omega)] at hj
        exact hnos j hj1 hj2 x m hj
      · obtain ⟨k, t', hresp, hk⟩ := hb hi2
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
    · intro i t hi hexp _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_wire he _)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hexp
      by_cases hi1 : i + 1 < tr.length
      · obtain ⟨k, t', hk, hresp⟩ := hUserTimeout.2 i t hi' hexp hi1
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        refine ⟨k, t', by rw [getElem?_snoc_lt hltk]; exact hk, ?_⟩
        rcases hresp with hri | ⟨j, te, hji, hj, hr1, hr2⟩
        · exact Or.inl (by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hri)
        · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by omega)]; exact hj,
            by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hr1,
            by rw [inResponse_snoc_of_le tr e j k (Nat.le_of_lt hltk)]; exact hr2⟩
      · have heq : i + 1 = tr.length := by omega
        obtain ⟨t', he_eq⟩ := huserTo_close_tail i t heq hi' hexp
        refine ⟨tr.length, t', by rw [he_eq]; simp, Or.inl ?_⟩
        rw [← heq]; exact inResponse_next _ i
  · intro i t r hi
    by_cases hlti : i < tr.length
    · rw [getElem?_snoc_lt hlti] at hi
      have hsound := hRepSound i t r hi
      cases r with
      | closedNormally =>
        obtain ⟨j, tc, c, hresp, hj, hc⟩ := hsound
        have hji := lt_of_inResponse hresp
        exact ⟨j, tc, c, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj, hc⟩
      | aborted =>
        rcases hsound with ⟨j, x, m, hresp, hj, hact⟩ | ⟨j, tc, hresp, hj⟩ | ⟨j, tc, hresp, hj⟩ |
          ⟨j, tu, hresp, hj⟩ | ⟨j, trc, hresp, hj⟩
        · have hji := lt_of_inResponse hresp
          exact Or.inl ⟨j, x, m, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
            by rw [getElem?_snoc_lt (by omega)]; exact hj, hact⟩
        · have hji := lt_of_inResponse hresp
          exact Or.inr (Or.inl ⟨j, tc, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
            by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)
        · have hji := lt_of_inResponse hresp
          exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
            by rw [getElem?_snoc_lt (by omega)]; exact hj⟩))
        · have hji := lt_of_inResponse hresp
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
            by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)))
        · have hji := lt_of_inResponse hresp
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
            by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)))
      | refused =>
        obtain ⟨j, x, m, hresp, hj, hact, hph⟩ := hsound
        have hji := lt_of_inResponse hresp
        exact ⟨j, x, m, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj, hact,
          by rw [take_snoc_of_le (by omega)]; exact hph⟩
      | closing =>
        obtain ⟨j, tu, hresp, hj, hph, hq⟩ := hsound
        have hji := lt_of_inResponse hresp
        exact ⟨j, tu, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj,
          by rw [take_snoc_of_le (by omega)]; exact hph,
          by rw [take_snoc_of_le (by omega)]; exact hq⟩
      | urgent n =>
        obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, hu, hlt, hup, hn⟩ := hsound
        have hmono := reactionEnd_mono_reaction (e := e) (by omega : j < tr.length) hreact
        exact ⟨j, x, m, hji, Nat.lt_of_lt_of_le hire hmono,
          by rw [getElem?_snoc_lt (by omega)]; exact hj, hact,
          by rw [take_snoc_of_le (by omega)]; exact hest,
          by rw [take_snoc_of_le (by omega)]; exact hfin,
          uOff, by rw [take_snoc_of_le (by omega)]; exact hu,
          by rw [take_snoc_of_le (by omega)]; exact hlt,
          by rw [take_snoc_of_le (by omega)]; exact hup,
          by rw [take_snoc_of_le (by omega)]; exact hn⟩
      | icmp ipv6 typ code =>
        obtain ⟨j, ti, ic, hresp, hj, h1, h2, h3, h4, h5⟩ := hsound
        have hji := lt_of_inResponse hresp
        exact ⟨j, ti, ic, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj, h1, h2, h3, h4,
          by rw [take_snoc_of_le (by omega)]; exact h5⟩
      | excessiveRetransmission =>
        rw [take_snoc_of_le (Nat.le_of_lt hlti)]
        exact hsound
      | userTimeout =>
        rcases hsound with ⟨j, te, hresp, hj, hexp⟩ | ⟨j, tc, hresp, hj, hexp⟩
        · have hji := lt_of_inResponse hresp
          exact Or.inl ⟨j, te, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
            by rw [getElem?_snoc_lt (by omega)]; exact hj,
            by rw [take_snoc_of_le (by omega)]; exact hexp⟩
        · have hji := lt_of_inResponse hresp
          exact Or.inr ⟨j, tc, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
            by rw [getElem?_snoc_lt (by omega)]; exact hj,
            by rw [take_snoc_of_le (by omega)]; exact hexp⟩
      | abandoned n =>
        obtain ⟨j, x, m, hresp, hj, hact, hrstq, hposq, hleq⟩ := hsound
        have hji := lt_of_inResponse hresp
        exact ⟨j, x, m, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj, hact, hrstq,
          by rw [take_snoc_of_le (by omega)]; exact hposq,
          by rw [take_snoc_of_le (by omega)]; exact hleq⟩
    · by_cases heqi : i = tr.length
      · subst heqi; simp at hi
        have hs := hrep_sound t r hi
        cases r with
        | closedNormally =>
          obtain ⟨j, tc, c, hresp, hj, hc⟩ := hs
          have hji := lt_of_inResponse hresp
          exact ⟨j, tc, c, hresp, by rw [getElem?_snoc_lt hji]; exact hj, hc⟩
        | aborted =>
          rcases hs with ⟨j, x, m, hresp, hj, hact⟩ | ⟨j, tc, hresp, hj⟩ | ⟨j, tc, hresp, hj⟩ |
            ⟨j, tu, hresp, hj⟩ | ⟨j, trc, hresp, hj⟩
          · have hji := lt_of_inResponse hresp
            exact Or.inl ⟨j, x, m, hresp, by rw [getElem?_snoc_lt hji]; exact hj, hact⟩
          · have hji := lt_of_inResponse hresp
            exact Or.inr (Or.inl ⟨j, tc, hresp, by rw [getElem?_snoc_lt hji]; exact hj⟩)
          · have hji := lt_of_inResponse hresp
            exact Or.inr (Or.inr (Or.inl ⟨j, tc, hresp, by rw [getElem?_snoc_lt hji]; exact hj⟩))
          · have hji := lt_of_inResponse hresp
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, hresp, by rw [getElem?_snoc_lt hji]; exact hj⟩)))
          · have hji := lt_of_inResponse hresp
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, hresp, by rw [getElem?_snoc_lt hji]; exact hj⟩)))
        | refused =>
          obtain ⟨j, x, m, hresp, hj, hact, hph⟩ := hs
          have hji := lt_of_inResponse hresp
          exact ⟨j, x, m, hresp,
            by rw [getElem?_snoc_lt hji]; exact hj, hact,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hph⟩
        | closing =>
          obtain ⟨j, tu, hresp, hj, hph, hq⟩ := hs
          have hji := lt_of_inResponse hresp
          exact ⟨j, tu, hresp, by rw [getElem?_snoc_lt hji]; exact hj,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hph,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hq⟩
        | urgent n =>
          obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, hu, hlt, hup, hn⟩ := hs
          exact ⟨j, x, m, hji, hire, by rw [getElem?_snoc_lt hji]; exact hj, hact,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hest,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hfin,
            uOff, by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hu,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hlt,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hup,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hn⟩
        | icmp ipv6 typ code =>
          obtain ⟨j, ti, ic, hresp, hj, h1, h2, h3, h4, h5⟩ := hs
          have hji := lt_of_inResponse hresp
          exact ⟨j, ti, ic, hresp, by rw [getElem?_snoc_lt hji]; exact hj, h1, h2, h3, h4,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact h5⟩
        | excessiveRetransmission =>
          rw [take_snoc_of_le (Nat.le_refl _), List.take_length]; exact hs
        | userTimeout =>
          rcases hs with ⟨j, te, hresp, hj, hexp⟩ | ⟨j, tc, hresp, hj, hexp⟩
          · have hji := lt_of_inResponse hresp
            exact Or.inl ⟨j, te, hresp, by rw [getElem?_snoc_lt hji]; exact hj,
              by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hexp⟩
          · have hji := lt_of_inResponse hresp
            exact Or.inr ⟨j, tc, hresp, by rw [getElem?_snoc_lt hji]; exact hj,
              by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hexp⟩
        | abandoned n =>
          obtain ⟨j, x, m, hresp, hj, hact, hrstq, hposq, hleq⟩ := hs
          have hji := lt_of_inResponse hresp
          exact ⟨j, x, m, hresp,
            by rw [getElem?_snoc_lt hji]; exact hj, hact, hrstq,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hposq,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hleq⟩
      · have : (tr ++ [e]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  · exact timestampOfferOk_snoc (fun x m h => (nwr_ne_sent he x m h).elim)
      (fun x m h => (nwr_ne_received he x m h).elim) hTsOffer
  · exact hChallenge.snoc_nonReceive (nwr_ne_received he)
  · exact hIsn.snoc_nonSend (nwr_ne_sent he)

end ZeroCongTrace

/-! ## Canonical reaction witnesses for an advancing ACK closing LAST-ACK -/

open Classical in
noncomputable def witnessOptRtt (a : Agreed) (tr : List (Entry Msg)) (x : Rx) : Option Nat :=
  if h : ∃ r, ReceiveRttWitness a tr x r then some (Classical.choose h) else none

theorem witnessOptRtt_ok (a : Agreed) (tr : List (Entry Msg)) (x : Rx) :
    ∀ r, witnessOptRtt a tr x = some r → ReceiveRttWitness a tr x r := by
  classical
  intro r hr
  unfold witnessOptRtt at hr
  split_ifs at hr with h
  · obtain rfl := Option.some.inj hr
    exact Classical.choose_spec h

theorem witnessOptRtt_new (a : Agreed) (tr : List (Entry Msg)) (x : Rx) (m : RecvMore)
    (hacks : acksNew a (proj tr) x = true) :
    ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
      streamSend a (proj (tr.take i)) s.seg = true → sentOnce a tr i s →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
        lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
      RttSamplingPossible a (tr ++ [.received x m]) i tr.length →
      (∃ k t r, i < k ∧ k < tr.length ∧ tr[k]? = some (.rtt t r)) ∨
        ∃ r, witnessOptRtt a tr x = some r := by
  classical
  intro i s n hi hget hss hso hy _
  right
  have hex : ∃ r, ReceiveRttWitness a tr x r :=
    ⟨x.t - s.t, hacks, Or.inl ⟨i, s, n, hi, hget, hss, hy, rfl, hso⟩⟩
  refine ⟨Classical.choose hex, ?_⟩
  unfold witnessOptRtt
  simp only [hex, ↓reduceDIte]

def witnessOptCong (a : Agreed) (tr : List (Entry Msg)) (x : Rx) : Option CongestionVars :=
  if repairs a tr x then some ⟨0, 0, 0⟩ else none

theorem witnessOptCong_rep_new (a : Agreed) (tr : List (Entry Msg)) (x : Rx) :
    repairs a tr x = true → ∃ c, witnessOptCong a tr x = some c ∧ c.cwnd ≤ c.ssthresh := by
  intro hrep
  refine ⟨⟨0, 0, 0⟩, ?_, Nat.le_refl 0⟩
  unfold witnessOptCong
  simp only [hrep, ↓reduceIte]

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
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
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

/-! ## `FinAckedLog` assembly from `RecvOk` and `acksNew` -/

private theorem time_le_append_const {tr1 tr2 : List (Entry Msg)} {t : Nat}
    (h1 : ∀ y ∈ tr1, y.time ≤ t) (h2 : ∀ y ∈ tr2, y.time ≤ t) :
    ∀ y ∈ tr1 ++ tr2, y.time ≤ t := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact h1 y hy
  · exact h2 y hy

theorem finAckedLog_of_recvOk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (net : fictionet_proto_tcp.segment.Network) (dst : fictionet_core.addresses.Address)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState} {x : Rx}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .LastAck)
    (hiss_lt_una : c.send.iss.val < c.send.una.val)
    (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hflight : c.send.max.val - c.send.una.val ≤ 1073741826)
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb) key (netSwap (TcpSegmentRfc.netOf net)) 0
      tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened)
    (hrecv : RecvOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf rb key)
      inc.agreed inc.proto x)
    (hact : x.d.action = .process)
    (hsyn : x.seg.header.flags.syn = false)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (htime : ∀ y ∈ entries inc.log, y.time ≤ x.t)
    (hlocal : ({ localAddress := toAddr dst, ipOptions := [] } : RecvMore).localAddress =
      (netSwap (TcpSegmentRfc.netOf net)).localAddress)
    (hret : x.arrival.returnRoute.isSome → ([] : List (Nat × List UInt8)).any ipOptionUnderstood)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb key) tcpEndpointConfig
      inc.agreed (entries inc.log) x) :
    ∃ rsE : List (Entry Msg), FinAckedLog rb key net dst inc x rsE := by
  let net' := netSwap (TcpSegmentRfc.netOf net)
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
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
  have hrtt_new := witnessOptRtt_new inc.agreed tr x m hnew
  have hrep_new := witnessOptCong_rep_new inc.agreed tr x
  have hcong_ok := witnessOptCong_ok (optRtt := optRtt) (m := m)
    (tcpLocalConfigOf rb key) net' hm hft hestL hnew hst_una hst_nxt huna_le_max (by omega)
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
  have htr1 : EndpointTraceUntimed (tcpLocalConfigOf rb) key net' 0 tcpEndpointConfig
      inc.agreed tr1 inc.start.isReopened :=
    endpointTraceUntimed_snoc_received htr hm.no_pending_obl
      (fun
        | .inl h => htsTw h
        | .inr ⟨hp, _, _⟩ => absurd hp hnot_start)
      hchallenge hm.not_ended htime hV hlocal hret hm.no_abort_call
      (fun hp _ => absurd hp hnot_start)
      (fun _ hs _ => by simp [Segment.isSyn, hsyn] at hs)
      hca_rx hloss_rec5_rx
  -- Step 2: optional `.rtt x.t r`
  set tr2 := tr1 ++ optEntry optRtt (Entry.rtt x.t)
  have htr2 : EndpointTraceUntimed (tcpLocalConfigOf rb) key net' 0 tcpEndpointConfig
      inc.agreed tr2 inc.start.isReopened := by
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
  have htr4 : EndpointTraceUntimed (tcpLocalConfigOf rb) key net' 0 tcpEndpointConfig
      inc.agreed tr4 inc.start.isReopened := by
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
      exact endpointTraceUntimed_snoc_nonWireReact_full (e := Entry.congestion x.t c)
        (Or.inr (Or.inl ⟨x.t, c, rfl⟩)) htr2 (by simpa [Entry.time] using htime2)
        (fun i hi => ⟨fun x0 m0 h hr => False.elim ((htail2.1 i hi).1 x0 m0 h hr),
                      fun t0 c0 h hc => False.elim ((htail2.1 i hi).2 t0 c0 h hc)⟩)
        (fun i t0 ic hi h h1 h2 h3 => False.elim (htail2.2.1 i t0 ic hi h h1 h2 h3))
        htail2.2.2.1 htail2.2.2.2.1 htail2.2.2.2.2.1
        (fun i t0 hi h hexp => False.elim (htail2.2.2.2.2.2 i t0 hi h hexp))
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
  have htr_full : EndpointTraceUntimed (tcpLocalConfigOf rb) key net' 0 tcpEndpointConfig
      inc.agreed (tr ++ Entry.received x m :: rsE) inc.start.isReopened := by
    have heq : tr ++ Entry.received x m :: rsE = tr4 := by
      simp [tr4, tr2, tr1, rsE, List.append_assoc]
    rw [heq]; exact htr4
  have htrk : ∀ k, k ≤ rsE.length →
      EndpointTraceUntimed (tcpLocalConfigOf rb) key net' 0 tcpEndpointConfig
        inc.agreed (tr ++ Entry.received x m :: rsE.take k) inc.start.isReopened := by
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
      (tr ++ Entry.received x m :: rsE) inc.start.isReopened := by
    refine noPendingEndpointObligations_snoc_process_react hact hrsE_react hm.no_pending_obl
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
    · intro i s n hilt hi hss hso hocc sampling
      rcases hrtt_new i s n hilt hi hss hso hocc sampling with hold | ⟨r, hr_opt⟩
      · exact Or.inl hold
      · refine Or.inr ⟨0, x.t, r, by simp [rsE, optRtt, hr_opt], ?_⟩
        simp [rsE, optRtt, hr_opt]
  exact ⟨rsE, hrsE_info, htrk, hnp_full⟩

/-! ## `lastAck_finAckedLog`: endpoint log of a quiet LAST-ACK arrival acknowledging our FIN -/

private theorem decodedArrival_unique {b : Bl}
    {dg dg' : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst src' dst' : fictionet_core.addresses.Address}
    {net net' : fictionet_proto_tcp.segment.Network} {bytes bytes' : Slice U8}
    {decoded decoded' : fictionet_proto_tcp.segment.Decoded} {sg sg' : arrive.Seg}
    (h1 : DecodedArrival b dg src dst net bytes decoded sg)
    (h2 : DecodedArrival b dg' src' dst' net' bytes' decoded' sg') :
    dg = dg' ∧ src = src' ∧ dst = dst' ∧ net = net' ∧ bytes = bytes' ∧ decoded = decoded' ∧
      sg = sg' := by
  obtain ⟨⟨p1, hb1⟩, ha1, hn1, hby1, hd1, hs1⟩ := h1
  obtain ⟨⟨p2, hb2⟩, ha2, hn2, hby2, hd2, hs2⟩ := h2
  rw [hb1] at hb2
  injection hb2 with hu
  injection hu with _ hdg
  subst hdg
  rw [ha1] at ha2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ha2)
  rw [hn1] at hn2
  obtain rfl := Option.some.inj (Result.ok_injective hn2)
  rw [hby1] at hby2
  obtain rfl := Result.ok_injective hby2
  rw [hd1] at hd2
  have hdd := Result.ok_injective hd2
  injection hdd with hdd
  subst hdd
  rw [hs1] at hs2
  obtain rfl := Result.ok_injective hs2
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem lastAck_finAckedLog {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool)
    (rel : TcpTopRel mem laws config key s l h)
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .LastAck)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (cs : Nat → List (Inc Msg)) (inc : Inc Msg)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg)
    (segSpec : TcpProtoSpec.Segment)
    (harrival : DecodedArrival b dg src dst net bytes decoded sg)
    (hrecv : Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec))
    (hrun_fin : FinAckedRun mem row decoded sg bytes (dgCeBit dg) (arrivalClock s now)) :
    ∃ (x : Rx) (rsE : List (Entry Msg)),
      x.t = (arrivalClock s now).val ∧
      x.bytes = tcpOcts bytes.val ∧
      x.arrival = dgArrival dg net segSpec ∧
      x.d.action = .process ∧
      FinAckedLog config.receive_bytes key net dst inc x rsE := by
  let now1 : U64 := arrivalClock s now
  have hnow1_eq : now1.val = max now.val s.clock.val := by
    dsimp only [now1, arrivalClock]
    by_cases hgt : now > s.clock
    · have : s.clock.val < now.val := hgt; simp only [hgt, ↓reduceIte]; omega
    · have : ¬ (s.clock.val < now.val) := hgt; simp only [hgt, ↓reduceIte]; omega
  have hclk_le : s.clock.val ≤ now1.val := by omega
  obtain ⟨proto0, dg0, src0, dst0, net0, bytes0, decoded0, sy, hb_eq0, haddr0, hnet0, hbytes0,
    hdec0, hsy, hign, hfind, hslot, _⟩ := selected.target
  obtain ⟨_, _, _, h4do0, _⟩ := decode_received_ok_hdr_facts hdec0
  obtain ⟨sg0, hseg0, -, -, hseg_fl0, -, -, -, -, -⟩ := seg_of_spec decoded0 bytes0 h4do0
  have harrival0 : DecodedArrival b dg0 src0 dst0 net0 bytes0 decoded0 sg0 :=
    ⟨⟨proto0, hb_eq0⟩, haddr0, hnet0, hbytes0, hdec0, hseg0⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    decodedArrival_unique harrival0 harrival
  obtain ⟨cs0, _, hRows0, _, _⟩ := rel.witness
  have h4t : HasFourTuple row.state := by rw [state]; trivial
  have hrmi := hact.2.2.2
  have hinc_last := hact.2.2.1
  have hinc_mem := List.mem_of_getLast? hinc_last
  have hle : row.now.val ≤ now1.val :=
    Nat.le_trans (rel.clock_inv.row_now_le i row hslot) hclk_le
  -- the row's send facts
  have hwf0 := hRows0.slot_wf i row hslot
  have hiss_lo := (hwf0.connected h4t).iss_min
  have hiss_una := (hwf0.connected h4t).iss_le_una
  have huna_nxt := (hwf0.connected h4t).una_le_next
  have hnxt_max := (hwf0.connected h4t).next_le_max
  have hmax_lim := (hwf0.connected h4t).max_lt_limit
  have hflight := (hwf0.connected h4t).send_room
  have hmaxw := (hwf0.connected h4t).max_window_limit
  have hfin_wf := (hwf0.connected h4t).fin_sent
  have hmax_buf := hRows0.send_max_le_buf i row hslot h4t
  have huna_iss := (hRows0.syn_una_iss_sync i row hslot h4t).2
  have hiss_lt_una : row.send.iss.val < row.send.una.val := by
    rcases Nat.lt_or_eq_of_le hiss_una with hlt | heq
    · exact hlt
    · exfalso
      rcases huna_iss (UScalar.eq_of_val_eq heq.symm) with h1 | h1 | h1 | h1 <;>
        rw [state] at h1 <;> cases h1
  have hiss_lt_max : row.send.iss.val < row.send.max.val := by omega
  -- addresses, ports, and pair network
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net0 decoded0.fields.source_port
    decoded0.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net0 row.ends.network := by
    cases h1 : net0 <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr_dg, hnet_dg, _, _, hfam⟩ := dg_addresses_ok dg0
  rw [haddr0] at haddr_dg; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr_dg)
  rw [hnet0] at hnet_dg; obtain rfl := Option.some.inj (Result.ok_injective hnet_dg)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq := hrmi.pair_eq h4t
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  have hrep : TcpSegmentRfc.Rep decoded0.options segSpec.options :=
    rep_of_decode_received hdec0 hrecv
  obtain ⟨hseg_rel, -, -, -⟩ := segRel_of_take hdec0 hseg0 hrecv hrep
  have hhdr_eq : segSpec.header = parseHeader (tcpOcts bytes0.val) := hrecv.2.2.2.2.2.1
  have hsrcp_s : segSpec.header.srcPort = UInt16.ofNat decoded0.fields.source_port.val := by
    have h := TcpLayerCalls.decode_received_rfc_with_options net0 bytes0 _ hdec0
    dsimp only at h
    obtain ⟨sS, hrecS, hhdrS, _⟩ := h
    have hsS_hdr : sS.header = parseHeader (tcpOcts bytes0.val) := by
      cases net0 <;> exact hrecS.2.2.2.2.2.1
    rw [hhdr_eq, ← hsS_hdr, hhdrS]
  have hdstp_s : segSpec.header.dstPort = UInt16.ofNat decoded0.fields.destination_port.val := by
    have h := TcpLayerCalls.decode_received_rfc_with_options net0 bytes0 _ hdec0
    dsimp only at h
    obtain ⟨sS, hrecS, hhdrS, _⟩ := h
    have hsS_hdr : sS.header = parseHeader (tcpOcts bytes0.val) := by
      cases net0 <;> exact hrecS.2.2.2.2.2.1
    rw [hhdr_eq, ← hsS_hdr, hhdrS]
  have hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq, hdstp_s]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq, hsrcp_s]; unfold endsToPair; rw [hsp_eq]
  -- endpoint trace of `inc`
  obtain ⟨net_inc, hnet_inc, _, hev_inc⟩ :=
    (hR.1 (slotRecordId i row) hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  rw [hnet_pair] at hnet_inc; obtain rfl := Option.some.inj hnet_inc
  -- `OpenEnv` on `row` and `row0 := { row with now := now1 }`
  have hph : phase inc.agreed inc.proto = .synchronized := by
    rw [hrmi.phase_eq]; unfold rowPhase; rw [state]
  have hpeer_syn := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
  have hsynack := (hrmi.snd_sync h4t hiss_lt_max).2.2.2.1
  have hest : established inc.agreed inc.proto = true := by
    unfold established; rw [hpeer_syn, hsynack]; simp [hiss_lt_una]
  have hst6 : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr state))))
  have hvu : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (netSwap (TcpSegmentRfc.netOf net0)) 0 inc.agreed inc.proto := hev_inc.2.2.2.2.1
  have hsyns_ne : ourSyns inc.proto ≠ [] :=
    TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized hvu hrmi.not_ended hph
  have hhs_seen : handshakeSeen inc.proto = true := by
    unfold handshakeSeen; rw [hpeer_syn]
    cases h0 : ourSyns inc.proto with
    | nil => exact absurd h0 hsyns_ne
    | cons _ _ => rfl
  have hAg := TcpLayerTopDataGeneralEnvTraceSyn.agreedOk_of_valid hvu
    (by intro h0; rw [h0] at hpeer_syn; simp [peerSyn, rxs] at hpeer_syn)
  have hnss : row.state ≠ .SynSent := by rw [state]; exact conn.State.noConfusion
  obtain ⟨-, hag_rcv, -, hag_ts, -, hag_set⟩ := hrmi.agreed_sync h4t hnss
  have hsettled_ag := TcpLayerTopDataGeneralEnvTraceSyn.agreed_shifts_and_tsOk_of_settled
    hAg hhs_seen (hag_set hest)
  have henv_tr : TcpLayerTopDataGeneralEnv.EnvTrace (bufLaw laws) row inc.agreed inc.proto :=
    { ts_now := hsettled_ag.2.2.trans hag_ts
      lr_le := TcpLayerTopDataGeneralEnvTrace.lr_le_of_slot hR hst6 hinc_last hrmi
      in_window := TcpLayerTopDataGeneralEnvTrace.in_window_of_slot hst6 hrmi
      eff_wnd := TcpLayerTopDataGeneralEnvTrace.eff_wnd_of_slot hst6 hrmi
      rcv_shift := hsettled_ag.1.trans hag_rcv
      iss_lt_max := hiss_lt_max }
  obtain ⟨ackState, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows0 hslot hst6 hrmi henv_tr
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have env0 : OpenEnv (bufLaw laws) (runsLaw laws) row0 inc.agreed inc.proto ackState :=
    openEnv_now env hle
  have hrmi0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row0 inc :=
    TcpLayerTopTimersTickRfc.rmi_now_bump hrmi hle
  -- unpack `FinAckedRun` and classify action on `row0`
  obtain ⟨hrst, hmissing, hchecks, hsyn, hack_flag, ack, reply, final, hlift, hin, hfin, hrun⟩ :=
    hrun_fin
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net0
    decoded0.fields.source_port decoded0.fields.destination_port
  have hreset := hRows0.live_no_reset i row hslot (by rw [state]; exact conn.State.noConfusion)
  have hwf_now : SlotWf laws config cs0 l i row0 :=
    slotWf_now laws config hwf0 rfl hle
  have hwake0 : ¬ (row0.timers.wake ≤ row0.now ∧ row0.timers.wake < seq.FAR) := quiet
  obtain ⟨_, -, -, -, -, hclose0⟩ := TcpLayerTopCloseArriveLastAckFinish.lastAck_arrive_row_closed
    laws config row0 s.key decoded0 sg0 bytes0 net0 decoded0.fields.source_port
    decoded0.fields.destination_port (dgCeBit dg0) ends hwf_now env0 state hreset hwake0 hends
    hrst hmissing hchecks hsyn hack_flag hlift hin hfin reply final hrun
  let bts : Bytes := tcpOcts bytes0.val
  let arv : Arrival := dgArrival dg0 net0 segSpec
  have hfl_s : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg0.flags.val := hseg_rel.flags
  have hign_seg : syn_ignored sg0.flags sy net0 = ok false := by rw [hseg_fl0]; exact hign
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl_s
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net0)).localGroup)) = false := by
    change (discardsSyn arv || (segSpec.header.flags.syn && _)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hce' : (if sackUsed row decoded0 sg0 (dgCeBit dg0) = true then dgCeBit dg0 else false) = true →
      arv.ce = true := by
    intro hc
    change dgCeBit dg0 = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  obtain ⟨⟨_, hv2⟩, ⟨hrst_a, hsyn_a, hack_a⟩, hact_ok⟩ :=
    TcpLayerTopCloseArriveLastAckFinish.lastAck_closed_action
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      config.receive_bytes key (netSwap (TcpSegmentRfc.netOf net0))
      (bufLaw laws) (runsLaw laws) env0 bts arv hseg_rel hrecv hdisc hce'
      state hclose0.1 hrst hrun
  let x : Rx := openRx row0 row0.now.val bts arv .process (arv.ce && ecnOn row0) [] none
  have hrq : ReceiveQueueOk inc.agreed inc.proto x := by
    unfold ReceiveQueueOk
    split
    · rfl
    · intro y hy; cases hy
  have hrecvx : RecvOk (netSwap (TcpSegmentRfc.netOf net0))
      (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x :=
    TcpLayerTopDataGeneralGoTextRecv.recvOk_go config.receive_bytes key
      (netSwap (TcpSegmentRfc.netOf net0)) env0 row0.now.val bts arv
      hrecv rfl hdisc hv2 hrst_a hsyn_a hack_a arv.ce (fun h0 => h0) (fun h0 _ _ => h0)
      (fun h0 => (hrmi0.ecn_sync h4t).2.2.1 h0 env0.peer_syn) [] none (hact_ok _ _ _) hrq (fun _ h0 => by cases h0)
  -- `acksNew inc.agreed inc.proto x = true`
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  obtain ⟨at', hsent, hle_at, hmax_at, hof⟩ :=
    TcpLayerTopCloseArriveFinAckRfc.lastAck_fin_position hrmi state hev_inc hiss_una (by omega)
      hfin_wf hmax_buf
  obtain ⟨at2, hsent2, hlt_at⟩ := hfin
  rw [hsent] at hsent2
  obtain rfl : at' = at2 := by cases hsent2; rfl
  have hadv_ack : row.send.una.val < ack.val := by
    split_ifs at hlt_at with hlt
    · exact hlt
    · omega
  obtain ⟨hst_iss, hst_una, hst_nxt, -⟩ := hrmi.snd_sync h4t hiss_lt_max
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hst_iss]; rfl
  have hlift_v : ack.val = TcpLayerAcceptable.lifted row.send.una.val sg0.ack.val := by
    have spec := TcpLayerAcceptable.lift_seq_spec row.send.una sg0.ack (by omega)
    rw [hlift] at spec
    simpa using spec
  have hx_ack : x.seg.header.ack = UInt32.ofNat sg0.ack.val := hseg_rel.ack
  have hcmp := TcpLayerTopDataGeneralGoAckSeq.lifted_ack_cmp row.send.una.val row.send.max.val
    row.send.max_window.val sg0.ack.val (by omega) (by omega) (by omega) hmaxw sg0.ack.hBounds
    (by rw [← hlift_v]; exact hin.1) (by rw [← hlift_v]; exact hin.2)
  have hnew : acksNew inc.agreed inc.proto x = true := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.acksNew_iff_process_ack inc.agreed inc.proto x rfl hack_a
      hiss_some, hst_una, hst_nxt, hx_ack, hcmp.2.1, hcmp.2.2.2.1, ← hlift_v]
    simp [hadv_ack]
  have hports : ConnectionPortsOk (inc.proto ++ [.received x]) :=
    connectionPortsOk_snoc_rx hR hrmi.in_names hinc_mem ⟨hloc_port, hrem_port⟩
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := rel.clock_inv.host_time_le ev hev te hte
    show te ≤ now1.val
    omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ x.t :=
    entries_time_le_of_host hR hrmi.in_names hinc_mem htimeH
  have hlocal : ({ localAddress := toAddr dst0, ipOptions := [] } : RecvMore).localAddress =
      (netSwap (TcpSegmentRfc.netOf net0)).localAddress :=
    hloc_a.symm.trans (TcpLayerTopRecoverable.network_localAddress hnet_pair).symm
  have hret : x.arrival.returnRoute.isSome → ([] : List (Nat × List UInt8)).any ipOptionUnderstood := by
    intro hrr
    change (dgArrival dg0 net0 segSpec).returnRoute.isSome = true at hrr
    unfold dgArrival at hrr
    cases hrr
  obtain ⟨rsE, hlog⟩ := finAckedLog_of_recvOk config.receive_bytes key net0 dst0
    env0 hrmi0 state hiss_lt_una (Nat.le_trans huna_nxt hnxt_max) (span_of_room hflight) hev_inc hrecvx rfl
    hsyn_a hnew hports htime hlocal hret (by simp [ChallengeArrivalOk, x, openRx])
  exact ⟨x, rsE, rfl, rfl, rfl, rfl, hlog⟩

/-- **LAST-ACK -> CLOSED, the public arrival with `FinAckedLog` discharged
internally** (RFC 9293 §3.10.7.4, fifth check, LAST-ACK STATE): wraps
`TcpLayerTopCloseArriveClosingLastAck.lastAck_close_take_general_ticked`
and `lastAck_finAckedLog`, removing the external `log` premise of
`TcpLayerTopCloseArriveClosingLastAck.lastAck_fin_acked`. -/
theorem lastAck_fin_acked_closed {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .LastAck)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (acked : ∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
      FinAckedRun mem row decoded sg bytes (dgCeBit dg) (arrivalClock s now)) :
    ArriveObl mem laws config key s l h now b := by
  have hphase3 : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (by rw [state]; trivial)⟩
  refine TcpLayerTopCloseArrivalRoute.arrive_close_transport now b rel hphase3 fun unicast => ?_
  let now1 : U64 := arrivalClock s now
  have hnow1_eq : now1.val = max now.val s.clock.val := by
    dsimp only [now1, arrivalClock]
    by_cases hgt : now > s.clock
    · have : s.clock.val < now.val := hgt; simp only [hgt, ↓reduceIte]; omega
    · have : ¬ (s.clock.val < now.val) := hgt; simp only [hgt, ↓reduceIte]; omega
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_clk : now1.val = (tcpHostForm config.receive_bytes key).clock l now := by
    unfold Machines.Rfc.clock; rw [← rel.clock_inv.clock_eq]; omega
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy,
    hign, hfind, hslot, hfin_eq⟩ := selected.target
  obtain ⟨cs, inc, hR, hRows, hNb, hDue, hact⟩ := selected.active
  obtain ⟨_, _, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, -, -, -⟩ := seg_of_spec decoded bytes h4do
  have harrival : DecodedArrival b dg src dst net bytes decoded sg :=
    ⟨⟨proto, hb_eq⟩, haddr, hnet, hbytes, hdec, hseg⟩
  obtain ⟨segSpec, hrec_net, hfl_s, hack_s, hsrcp_s, hdstp_s⟩ := decode_received_seg_facts hdec hseg
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  obtain ⟨hdis_f, -⟩ := syn_ignored_false_facts hsy hign_seg hfl_s
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  have h4t : HasFourTuple row.state := by rw [state]; trivial
  have hrmi := hact.2.2.2
  have hinc_last := hact.2.2.1
  have hinc_mem := List.mem_of_getLast? hinc_last
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (by rw [state]; trivial)
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy
    (dgCeBit dg) now hdec hfind hslot hfin_eq hp3
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq := hrmi.pair_eq h4t
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  have hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq, hdstp_s]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq, hsrcp_s]; unfold endsToPair; rw [hsp_eq]
  obtain ⟨pre, hcs_eq⟩ : ∃ pre, cs (slotRecordId i row) = pre ++ [inc] := by
    cases h0 : cs (slotRecordId i row) with
    | nil => rw [h0] at hinc_last; simp at hinc_last
    | cons a rest =>
      rw [h0] at hinc_last
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hinc_last
      obtain rfl := Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  have hrun_fin := acked dg src dst net bytes decoded sg harrival
  obtain ⟨hrst, hmissing, hchecks, hsyn, hack_flag, ack, reply, final, hlift, hin, hfin, hrun⟩ :=
    acked dg src dst net bytes decoded sg harrival
  obtain ⟨x, rsE, hxt, hxb, hxarr, hact_proc, hrsE, htrk, hno1⟩ :=
    lastAck_finAckedLog now b i row hasFin rel selected state quiet cs inc hR hact
      dg src dst net bytes decoded sg segSpec harrival hrec_net hrun_fin
  have hxs : x.seg = segSpec := by unfold Rx.seg; rw [hxarr]; rfl
  have hnd : Lookup.discardsIngress x.arrival = false := by
    rw [hxarr]
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hwf0 := hRows.slot_wf i row hslot
  have hiss_lo := (hwf0.connected h4t).iss_min
  have hiss_una := (hwf0.connected h4t).iss_le_una
  have huna_nxt := (hwf0.connected h4t).una_le_next
  have hnxt_max := (hwf0.connected h4t).next_le_max
  have hmax_lim := (hwf0.connected h4t).max_lt_limit
  have hflight := (hwf0.connected h4t).send_room
  have hmaxw := (hwf0.connected h4t).max_window_limit
  have hfin_wf := (hwf0.connected h4t).fin_sent
  have hmax_buf := hRows.send_max_le_buf i row hslot h4t
  have huna_iss := (hRows.syn_una_iss_sync i row hslot h4t).2
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hiss_lt_una : row.send.iss.val < row.send.una.val := by
    rcases Nat.lt_or_eq_of_le hiss_una with hlt | heq
    · exact hlt
    · exfalso
      rcases huna_iss (UScalar.eq_of_val_eq heq.symm) with h1 | h1 | h1 | h1 <;>
        rw [state] at h1 <;> cases h1
  have hiss_lt_max : row.send.iss.val < row.send.max.val := by omega
  have hph : phase inc.agreed inc.proto = .synchronized := by
    rw [hrmi.phase_eq]; unfold rowPhase; rw [state]
  have hpeer := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
  have hsynack := (hrmi.snd_sync h4t hiss_lt_max).2.2.2.1
  have hest : established inc.agreed inc.proto = true := by
    unfold established; rw [hpeer, hsynack]; simp [hiss_lt_una]
  have hss := hrmi.state_sync h4t
  rw [state] at hss
  obtain ⟨-, -, hla_log, -⟩ := hss
  have hnss : row.state ≠ .SynSent := by rw [state]; exact conn.State.noConfusion
  obtain ⟨rs, hrs, -, hfinDone, -, hpeerFin, -⟩ := hrmi.rcv_sync h4t hnss
  have hdone : rs.finDone = true := by
    rw [hfinDone, ← hpeerFin]
    have hla' := hla_log
    unfold lastAck at hla'
    simp only [Bool.and_eq_true] at hla'
    exact hla'.2
  have hst6 : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr state))))
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto := by
    intro hne; rw [hest] at hne; cases hne
  obtain ⟨ackState, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot hst6 hrmi
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot hst6
      hinc_last hrmi hco)
  obtain ⟨_net0, _hnet0, _hown, hev_inc⟩ :=
    (hR.1 (slotRecordId i row) hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hack_x : x.seg.header.flags.ack = true := by rw [hxs, hfl_s]; exact hack_flag
  have hlift_v : ack.val = TcpLayerAcceptable.lifted row.send.una.val sg.ack.val := by
    have spec := TcpLayerAcceptable.lift_seq_spec row.send.una sg.ack (by omega)
    rw [hlift] at spec
    simpa using spec
  obtain ⟨hiss1, hend1, hnrst1, hpab1, hla1, hfa1, htw1⟩ :=
    TcpLayerTopCloseArriveFinAckRfc.lastAck_rfc_after hrmi state hev_inc hiss_una (by omega) (span_of_room hflight)
      hfin_wf hmax_buf huna_iss x sg.ack.val ack.val row.send.max_window.val hact_proc hack_x
      (by rw [hxs, hack_s]) sg.ack.hBounds (by omega) hlift_v hin hmaxw hfin
  have hws1 := TcpLayerTopDataGeneralGoSyns.syns_agree_append_quiet inc.proto [.received x]
    (by
      intro e he
      rw [List.mem_singleton] at he
      subst he
      refine ⟨rfl, fun r hr => ?_⟩
      cases hr
      rw [hxs, hfl_s]; exact hsyn)
    (hRows.all_syns_ws (slotRecordId i row) hrmi.in_names inc hinc_mem)
  have hwake : ¬ (row.timers.wake ≤ now1 ∧ row.timers.wake < seq.FAR) := quiet
  have htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true) := by
    rw [(hNb.time_wait_only i row hslot (by rw [state]; exact conn.State.noConfusion)).2]
    exact fun h => Bool.false_ne_true h.2
  obtain ⟨rows_final, es, htake, hrel', hat, htime⟩ :=
    lastAck_close_take_general_ticked mem laws config key now now1 b rel hR hRows hNb hDue hact
      hcs_eq state hclk_le hnow1_clk hb_eq haddr hnet hbytes hrem_a.symm hloc_a.symm hloc_port
      hrem_port hnet_pair hxt hxb hxarr hact_proc hnd hrs hdone hiss1 hend1 hnrst1 hpab1 hla1 hfa1
      htw1 hws1 hrsE htrk hno1 sy (dgCeBit dg) hdec hseg hign_seg hfind hsame hwake htw env hlift
      hin hfin hrst hmissing hchecks hsyn hack_flag reply hrun
  have harr : (tcpTakes mem).arrive s now b =
      ok (.Done, { s with clock := now1, rows := rows_final, reports_owed := true }) := by
    rw [hb_eq]
    exact takes_arrive_of_take_with_ce mem s
      { s with clock := now1, rows := rows_final, reports_owed := true } now proto dg
      haddr hnet hbytes hsy hce (htwc.trans htake) (unicast _ _ _ _ _ hb_eq haddr hnet)
  exact ⟨.Done, _, harr, trivial,
    Or.inl ⟨es, hrel', hat, htime, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

#print axioms optionsTolerated_unique
#print axioms rep_of_decode_received
#print axioms witnessOptRtt_ok
#print axioms witnessOptRtt_new
#print axioms witnessOptCong_rep_new
#print axioms witnessOptCong_ok
#print axioms finAckedLog_of_recvOk
#print axioms lastAck_finAckedLog
#print axioms lastAck_fin_acked_closed

end TcpLayerTopCloseArriveLastAckFinLog
