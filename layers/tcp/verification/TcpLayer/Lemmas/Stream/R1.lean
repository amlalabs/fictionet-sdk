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
and one new instance for the appended send as the later of the pair (`R1AtSend`): for every
octet `y` it occupies whose R1 is reached, unless it is the first <SYN,ACK>, a negative advice
entry after the last earlier stream send of `y`, and the excessive-retransmission report of the
stall. `r1Ok_snoc_sent` splits it so. -/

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

/-- **`R1Ok` across an appended send**: the old pairs from `R1Ok cfg a tr`, the new one from
`R1AtSend`. -/
theorem r1Ok_snoc_sent (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M))
    (x : Tx) (m : SendMore) (hR1 : R1Ok cfg a tr) (hnew : R1AtSend cfg a tr x) :
    R1Ok cfg a (tr ++ [Entry.sent x m]) := by
  intro i j s ms z n y hij hi hj hss1 hocc1 hss2 hocc2 hnsa hreach hpa hmid
  have hjle : j < tr.length + 1 := by
    have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
  have htake : (tr ++ [Entry.sent x m]).take tr.length = tr :=
    List.take_append_of_le_length (Nat.le_refl _) |>.trans (List.take_length)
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
      hR1 i j s ms z n y hij hi hj hss1 hocc1 hss2 hocc2 hnsa hreach hpa hmid'
    refine ⟨⟨k1, t1, h1a, h1b, by rwa [List.getElem?_append_left (by omega)]⟩,
      r1Report_of_take_eq (List.take_append_of_le_length (l₁ := tr) (l₂ := [Entry.sent x m])
        (Nat.le_of_lt hjlt)).symm hrep⟩

end TcpLayerTopStreamR1
