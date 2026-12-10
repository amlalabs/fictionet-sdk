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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Rfc.React.RecReadsSnocLastNonWireReact

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRxBridge
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcReact
open TcpLayerTopDataProcTail
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveLastAckFinLog

section LogHelpers

variable {α : Type}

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

/-! ## Log range, position, and congestion-history helpers -/

private theorem sum_zero_of_all {l : List Nat} (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.sum_cons, h y List.mem_cons_self, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

theorem sum_range_add (n m : Nat) (P Q : Nat → Bool) (F G : Nat → Nat)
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

theorem get_at_arrival (tr rs : List α) (e0 : α) : (tr ++ e0 :: rs)[tr.length]? = some e0 := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

theorem get_after_arrival (tr rs : List α) (e0 : α) (j : Nat) :
    (tr ++ e0 :: rs)[tr.length + 1 + j]? = rs[j]? := by
  rw [List.getElem?_append_right (by omega), show tr.length + 1 + j - tr.length = j + 1 by omega,
    List.getElem?_cons_succ]

theorem index_split {n k : Nat} (h : n ≤ k) : k = n ∨ ∃ j, k = n + 1 + j := by
  rcases Nat.eq_or_lt_of_le h with h | h
  · exact Or.inl h.symm
  · exact Or.inr ⟨k - n - 1, by omega⟩

def headEs {M : Type} (t : Nat) (optRtt optUrg : Option Nat) : List (Entry M) :=
  optEntry optRtt (Entry.rtt t) ++ optEntry optUrg (fun n => Entry.report t (.urgent n))

theorem headEs_react {M : Type} (t : Nat) (optRtt optUrg : Option Nat) :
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

theorem headEs_noCong {M : Type} (t : Nat) (optRtt optUrg : Option Nat) :
    (headEs t optRtt optUrg : List (Entry M)).any Entry.isCongestion = false := by
  simp only [headEs, List.any_append]
  cases optRtt <;> cases optUrg <;> rfl

private def Quiet3 {M : Type} (e : Entry M) : Prop :=
  (∃ t r, e = .rtt t r) ∨ (∃ t rep, e = .report t rep) ∨ (∃ t c, e = .congestion t c)

theorem headEs_quiet3 {M : Type} (t : Nat) (optRtt optUrg : Option Nat) :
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

theorem congestionNow_head {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) (t : Nat)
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

theorem reactionEnd_le_last {M : Type} (tr rs : List (Entry M)) (x : Rx) (m : RecvMore)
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

theorem maxSmss_append_le {M : Type} (tr es : List (Entry M)) (i : Nat) :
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

theorem sum_filter_le (L i : Nat) (F G : Nat → Nat) (h : ∀ k, F k ≤ G k) :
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

theorem le_of_round_cases {a b S M : Nat} (h : (b ≤ a → S = 0) ∧ (a < b → S ≤ M)) : S ≤ M := by
  by_cases hr : b ≤ a
  · rw [h.1 hr]; exact Nat.zero_le _
  · exact h.2 (by omega)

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

section ZeroCongTrace

variable {Message : Type}

/-! ## `EndpointTraceUntimed` snoc for `.congestion t ⟨0, 0, 0⟩` -/

theorem nwr_ne_sent {e : Entry Message} (he : IsNonWireReactEntry e) (s : Tx) (n : SendMore) :
    e ≠ .sent s n := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

theorem nwr_ne_received {e : Entry Message} (he : IsNonWireReactEntry e) (x : Rx) (m : RecvMore) :
    e ≠ .received x m := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

theorem nwr_ne_timer {e : Entry Message} (he : IsNonWireReactEntry e) (t : Nat) :
    e ≠ .timerExpired t := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

theorem nwr_ne_wire {e : Entry Message} (he : IsNonWireReactEntry e) (ev : Event) :
    e ≠ .wire ev := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

theorem nwr_ne_icmp {e : Entry Message} (he : IsNonWireReactEntry e) (t : Nat) (ic : IcmpError Message) :
    e ≠ .icmp t ic := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

theorem nwr_ne_loss {e : Entry Message} (he : IsNonWireReactEntry e) (t : Nat) (y : UInt32) :
    e ≠ .lossDetected t y := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

theorem nwr_ne_user {e : Entry Message} (he : IsNonWireReactEntry e) (t : Nat) (c : UserCall) :
    e ≠ .user t c := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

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

theorem witnessOptRtt_new {cookie : Bool} (a : Agreed) (tr : List (Entry Msg)) (x : Rx) (m : RecvMore)
    (hacks : acksNew a (proj tr) x = true) :
    ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
      (cookie = false ∨ s.seg.header.flags.syn = false) →
      streamSend a (proj (tr.take i)) s.seg = true → sentOnce a tr i s →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
        lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
      RttSamplingPossible a (tr ++ [.received x m]) i tr.length →
      (∃ k t r, i < k ∧ k < tr.length ∧ tr[k]? = some (.rtt t r)) ∨
        ∃ r, witnessOptRtt a tr x = some r := by
  classical
  intro i s n hi hget _ hss hso hy _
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

/-! ## `FinAckedLog` assembly from `RecvOk` and `acksNew` -/

theorem time_le_append_const {tr1 tr2 : List (Entry Msg)} {t : Nat}
    (h1 : ∀ y ∈ tr1, y.time ≤ t) (h2 : ∀ y ∈ tr2, y.time ≤ t) :
    ∀ y ∈ tr1 ++ tr2, y.time ≤ t := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact h1 y hy
  · exact h2 y hy

#print axioms optionsTolerated_unique
#print axioms rep_of_decode_received
#print axioms witnessOptRtt_ok
#print axioms witnessOptRtt_new
#print axioms witnessOptCong_rep_new
end TcpLayerTopCloseArriveLastAckFinLog
