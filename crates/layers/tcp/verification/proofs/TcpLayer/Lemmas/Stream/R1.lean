import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core

/-! # TcpLayerTopStreamR1: `R1Ok` across an appended send

`R1Ok cfg a (tr ++ [.sent x m])` is `R1Ok cfg a tr` for every pair of sends already in `tr`,
and two new instances for the appended send as the later of the pair. `R1AtSend`, of the
stream sends: for every octet `y` it occupies whose R1 is reached, unless it is the first
<SYN,ACK>, a negative advice entry after the last earlier stream send of `y`, and the
excessive-retransmission report of the stall. `R1ProbeAtSend`, of the closed window's probes:
when it is a probe and the unanswered probes reached R1, a negative advice entry after the last
earlier probe, and the excessive-retransmission report of the probes' stall.
`r1Ok_snoc_sent` splits it so. -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopStreamR1

variable {M : Type}

/-- The `R1Ok` instance whose later send is a stream send `x` appended to `tr`: the log
before it is `tr`, so every clause reads only `tr`. -/
def R1AtSend (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M)) (x : Tx) : Prop :=
  ∀ i s n y, tr[i]? = some (.sent s n) →
    streamSend a (proj (tr.take i)) s.seg = true → occupies s.seg y = true →
    streamSend a (proj tr) x.seg = true → occupies x.seg y = true →
    ¬ (x.seg.isSynAck = true ∧ (sndState a (proj tr)).iss = some y ∧
      (ourSyns (proj tr)).any (·.isSynAck) = false) →
    reached a tr y x.t (thresholds cfg a tr y).1 = true →
    probesAnswered a (proj tr) = false →
    (∀ k, i < k → k < tr.length → ∀ w o, tr[k]? = some (.sent w o) →
      streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false) →
    (∃ k t, i < k ∧ k < tr.length ∧ tr[k]? = some (.negativeAdvice t)) ∧
    (∀ k₀ t₀, sameR1Stall a tr y k₀ tr.length → tr[k₀]? = some (.timerExpired t₀) →
      reached a (tr.take (k₀ + 1)) y t₀ (thresholds cfg a (tr.take (k₀ + 1)) y).1 = true →
      reportsOn cfg (tr.take k₀) = true →
      ∃ k t, sameR1Stall a tr y k tr.length ∧
        reached a (tr.take k) y t (thresholds cfg a (tr.take k) y).1 = true ∧
        tr[k]? = some (.report t .excessiveRetransmission))

/-- The probe conjunct of `R1Ok` whose later send is `x` appended to `tr`: the log before it
is `tr`, so every clause reads only `tr`. -/
def R1ProbeAtSend (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M)) (x : Tx) : Prop :=
  ∀ i s n, tr[i]? = some (.sent s n) →
    isWindowProbe a (tr.take i) s.seg = true → isWindowProbe a tr x.seg = true →
    windowProbesReached a tr x.t (windowThresholds cfg tr).1 = true →
    windowProbesAnswered a tr = false →
    (∀ k, i < k → k < tr.length → ∀ w o, tr[k]? = some (.sent w o) →
      isWindowProbe a (tr.take k) w.seg = false) →
    (∃ k t, i < k ∧ k < tr.length ∧ tr[k]? = some (.negativeAdvice t)) ∧
    (∀ k₀ t₀, sameProbeStall a tr k₀ tr.length → probeTimedOut a tr k₀ t₀ →
      windowProbesReached a (tr.take (k₀ + 1)) t₀ (windowThresholds cfg (tr.take (k₀ + 1))).1 = true →
      reportsOn cfg (tr.take k₀) = true →
      ∃ k t, sameProbeStall a tr k tr.length ∧
        windowProbesReached a (tr.take k) t (windowThresholds cfg (tr.take k)).1 = true ∧
        tr[k]? = some (.report t .excessiveRetransmission))

/-- The probe report clause of `R1Ok` for the send at `j` reads only the log before `j`. -/
private theorem probeReport_of_take_eq {cfg : EndpointConfig} {a : Agreed} {tr tr' : List (Entry M)}
    {j : Nat} (same : tr.take j = tr'.take j)
    (h : ∀ k₀ t₀, sameProbeStall a tr k₀ j → probeTimedOut a tr k₀ t₀ →
      windowProbesReached a (tr.take (k₀ + 1)) t₀ (windowThresholds cfg (tr.take (k₀ + 1))).1 = true →
      reportsOn cfg (tr.take k₀) = true →
      ∃ k t, sameProbeStall a tr k j ∧
        windowProbesReached a (tr.take k) t (windowThresholds cfg (tr.take k)).1 = true ∧
        tr[k]? = some (.report t .excessiveRetransmission)) :
    ∀ k₀ t₀, sameProbeStall a tr' k₀ j → probeTimedOut a tr' k₀ t₀ →
      windowProbesReached a (tr'.take (k₀ + 1)) t₀ (windowThresholds cfg (tr'.take (k₀ + 1))).1 = true →
      reportsOn cfg (tr'.take k₀) = true →
      ∃ k t, sameProbeStall a tr' k j ∧
        windowProbesReached a (tr'.take k) t (windowThresholds cfg (tr'.take k)).1 = true ∧
        tr'[k]? = some (.report t .excessiveRetransmission) := by
  have takeEq (i : Nat) (within : i ≤ j) : tr'.take i = tr.take i := by
    have taken := congrArg (fun history : List (Entry M) => history.take i) same.symm
    simpa only [List.take_take, Nat.min_eq_left within] using taken
  have entry (i : Nat) (within : i < j) : tr'[i]? = tr[i]? := by
    have selected := congrArg (fun history : List (Entry M) => history[i]?) same.symm
    simpa only [List.getElem?_take_of_lt within] using selected
  intro k₀ t₀ stall₀ timer₀ hit₀ enabled
  have earlier₀ : k₀ < j := stall₀.1
  rw [takeEq k₀ (Nat.le_of_lt earlier₀)] at enabled
  rw [takeEq (k₀ + 1) earlier₀] at hit₀
  replace timer₀ := probeTimedOut_of_take_eq (takeEq (k₀ + 1) earlier₀) timer₀
  obtain ⟨k, t, continuity, hit, reported⟩ :=
    h k₀ t₀ (sameProbeStall_of_take_eq a tr' tr k₀ j same.symm stall₀) timer₀ hit₀ enabled
  have earlier : k < j := continuity.1
  exact ⟨k, t, sameProbeStall_of_take_eq a tr tr' k j same continuity,
    by rwa [takeEq k (Nat.le_of_lt earlier)], by rwa [entry k earlier]⟩

/-- **`R1Ok` across an appended send**: the old pairs from `R1Ok cfg a tr`, the new ones from
`R1AtSend` and `R1ProbeAtSend`. -/
theorem r1Ok_snoc_sent (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M))
    (x : Tx) (m : SendMore) (hR1 : R1Ok cfg a tr) (hnew : R1AtSend cfg a tr x)
    (hprobe : R1ProbeAtSend cfg a tr x) :
    R1Ok cfg a (tr ++ [Entry.sent x m]) := by
  have htake : (tr ++ [Entry.sent x m]).take tr.length = tr :=
    List.take_append_of_le_length (Nat.le_refl _) |>.trans (List.take_length)
  refine ⟨?_, ?_⟩
  swap
  · intro i j s ms z n hij hi hj hp1 hp2 hreach hpa hmid
    have hjle : j < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
    by_cases hjeq : j = tr.length
    · subst hjeq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hj
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      rw [htake] at hp2 hreach hpa
      rw [List.getElem?_append_left hij] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hij)] at hp1
      have hmid' : ∀ k, i < k → k < tr.length → ∀ w o, tr[k]? = some (.sent w o) →
          isWindowProbe a (tr.take k) w.seg = false :=
        fun k hik hkj w o hk => by
          have clear := hmid k hik hkj w o (by rwa [List.getElem?_append_left hkj])
          rwa [List.take_append_of_le_length (Nat.le_of_lt hkj)] at clear
      obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ := hprobe i s ms hi hp1 hp2 hreach hpa hmid'
      refine ⟨⟨k1, t1, h1a, h1b, by rwa [List.getElem?_append_left h1b]⟩, ?_⟩
      have same : tr.take tr.length = (tr ++ [Entry.sent x m]).take tr.length := by
        rw [htake, List.take_length]
      exact probeReport_of_take_eq same hrep
    · have hjlt : j < tr.length := by omega
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hp1
      rw [List.take_append_of_le_length (by omega)] at hp2 hreach hpa
      have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
          isWindowProbe a (tr.take k) w.seg = false :=
        fun k hik hkj w o hk => by
          have clear := hmid k hik hkj w o (by rwa [List.getElem?_append_left (by omega)])
          rwa [List.take_append_of_le_length (by omega)] at clear
      obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ :=
        hR1.2 i j s ms z n hij hi hj hp1 hp2 hreach hpa hmid'
      refine ⟨⟨k1, t1, h1a, h1b, by rwa [List.getElem?_append_left (by omega)]⟩,
        probeReport_of_take_eq (List.take_append_of_le_length (l₁ := tr) (l₂ := [Entry.sent x m])
          (Nat.le_of_lt hjlt)).symm hrep⟩
  intro i j s ms z n y hij hi hj hss1 hocc1 hss2 hocc2 hnsa hreach hpa hmid
  have hjle : j < tr.length + 1 := by
    have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
  by_cases hjeq : j = tr.length
  · subst hjeq
    rw [List.getElem?_append_right (Nat.le_refl _)] at hj
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
    obtain ⟨rfl, rfl⟩ := hj
    rw [htake] at hss2 hnsa hreach hpa
    rw [List.getElem?_append_left hij] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hij)] at hss1
    have hmid' : ∀ k, i < k → k < tr.length → ∀ w o, tr[k]? = some (.sent w o) →
        streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false :=
      fun k hik hkj w o hk hsw =>
        hmid k hik hkj w o (by rwa [List.getElem?_append_left hkj])
          (by rwa [List.take_append_of_le_length (Nat.le_of_lt hkj)])
    obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ :=
      hnew i s ms y hi hss1 hocc1 hss2 hocc2 hnsa hreach hpa hmid'
    refine ⟨⟨k1, t1, h1a, h1b, by rwa [List.getElem?_append_left h1b]⟩, ?_⟩
    have same : tr.take tr.length = (tr ++ [Entry.sent x m]).take tr.length := by
      rw [htake, List.take_length]
    exact r1Report_of_take_eq same hrep
  · have hjlt : j < tr.length := by omega
    have hilt : i < tr.length := by omega
    rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
    rw [List.take_append_of_le_length (by omega)] at hss1
    rw [List.take_append_of_le_length (by omega)] at hss2 hnsa hreach hpa
    have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
        streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false :=
      fun k hik hkj w o hk hsw =>
        hmid k hik hkj w o (by rwa [List.getElem?_append_left (by omega)])
          (by rwa [List.take_append_of_le_length (by omega)])
    obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ :=
      hR1.1 i j s ms z n y hij hi hj hss1 hocc1 hss2 hocc2 hnsa hreach hpa hmid'
    refine ⟨⟨k1, t1, h1a, h1b, by rwa [List.getElem?_append_left (by omega)]⟩,
      r1Report_of_take_eq (List.take_append_of_le_length (l₁ := tr) (l₂ := [Entry.sent x m])
        (Nat.le_of_lt hjlt)).symm hrep⟩

end TcpLayerTopStreamR1
