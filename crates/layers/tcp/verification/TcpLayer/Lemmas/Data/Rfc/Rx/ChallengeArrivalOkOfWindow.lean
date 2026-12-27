import RfcFormTcpReading
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Data.Rfc.Rx.EndpointTraceUntimedSnocReceived

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcRx

variable {Message : Type}

/-- The native fixed window only counts arrivals inside the current modeled
interval while its start has not expired. -/
theorem challengeCountSince_le_interval {M : Type} {lcfg : LocalConfig} {a : Agreed}
    {tr : List (Entry M)} {start now interval : Nat} (live : now < start + interval) :
    challengeCountSince lcfg a tr start ≤
      ((List.range tr.length).filter fun j =>
        match (tr[j]? : Option (Entry M)) with
        | some (.received y _) =>
          challengeAnswered lcfg a (proj (tr.take j)) y && decide (now < y.t + interval)
        | _ => false).length := by
  let since (j : Nat) : Bool :=
    match (tr[j]? : Option (Entry M)) with
    | some (.received y _) => challengeAnswered lcfg a (proj (tr.take j)) y && decide (start ≤ y.t)
    | _ => false
  let recent (j : Nat) : Bool :=
    match (tr[j]? : Option (Entry M)) with
    | some (.received y _) =>
      challengeAnswered lcfg a (proj (tr.take j)) y && decide (now < y.t + interval)
    | _ => false
  have subset : ∀ j, since j = true → recent j = true := by
    intro j counted
    unfold since recent at *
    cases seen : tr[j]? with
    | none => simp [seen] at counted
    | some e =>
        cases e <;> simp only [seen, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at counted ⊢
        exact ⟨counted.1, Nat.lt_of_lt_of_le live (Nat.add_le_add_right counted.2 _)⟩
  change ((List.range tr.length).filter since).length ≤ ((List.range tr.length).filter recent).length
  have eq : ((List.range tr.length).filter recent).filter since = (List.range tr.length).filter since := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro j _
    cases counted : since j
    · simp [counted]
    · simp [counted, subset j counted]
  rw [← eq]
  exact List.filter_sublist.length_le

/-- A native suppression with no host policy is justified by its live window
count or invalid/challenge ACK pacing. An expired native window can suppress
only at a zero limit or when paced. -/
theorem challengeArrivalOk_of_window {M : Type} {lcfg : LocalConfig} {cfg : EndpointConfig}
    {a : Agreed} {tr : List (Entry M)} {x : Rx} {nativeCount start : Nat}
    (host : x.d.hostThrottled = false)
    (reason : x.d.throttled = true → challengeLimitNow cfg tr = 0 ∨
      (x.t < start + challengeIntervalNow cfg tr ∧
        challengeLimitNow cfg tr ≤ nativeCount ∧ nativeCount ≤ challengeCountSince lcfg a tr start)) :
    ChallengeArrivalOk lcfg cfg a tr x := by
  refine ⟨?_, ?_⟩
  · intro h
    rw [host] at h
    cases h
  · intro suppressed
    apply Or.inr
    apply Or.inr
    rcases reason suppressed with zero | ⟨live, reached, count⟩
    · rw [zero]
      exact Nat.zero_le _
    · exact reached.trans (count.trans (challengeCountSince_le_interval live))

/-- A native suppression justified either by the per-connection invalid/challenge
ACK pacing window or by the per-interval challenge count limit. -/
theorem challengeArrivalOk_of_paced_or_window {M : Type} {lcfg : LocalConfig} {cfg : EndpointConfig}
    {a : Agreed} {tr : List (Entry M)} {x : Rx} {nativeCount start : Nat}
    (host : x.d.hostThrottled = false)
    (reason : x.d.throttled = true →
      invalidAckPaced lcfg a (proj tr) x.t = true ∨
      challengeLimitNow cfg tr = 0 ∨
      (x.t < start + challengeIntervalNow cfg tr ∧
        challengeLimitNow cfg tr ≤ nativeCount ∧ nativeCount ≤ challengeCountSince lcfg a tr start)) :
    ChallengeArrivalOk lcfg cfg a tr x := by
  refine ⟨?_, ?_⟩
  · intro h
    rw [host] at h
    cases h
  · intro suppressed
    rcases reason suppressed with paced | zero | ⟨live, reached, count⟩
    · exact Or.inr (Or.inl paced)
    · exact Or.inr (Or.inr (by rw [zero]; exact Nat.zero_le _))
    · exact Or.inr (Or.inr (reached.trans (count.trans (challengeCountSince_le_interval live))))

#print axioms challengeCountSince_snoc
#print axioms challengeArrivalOk_of_window

end TcpLayerTopDataRfcRx
