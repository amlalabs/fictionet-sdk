import Dns.Witnesses.Fixtures
import TcpProtoSpec
import TimersSpec.TickRate

section

namespace Dns.Resolver
open TimersSpec
/-! ## Examples -/

/-- Section 7.2: with a predicted 5 s, the timeout is 7.5 s to 10 s. -/
example : TimeoutOk 2000 5000 7500 ∧ TimeoutOk 2000 5000 10000 := by decide
example : ¬ TimeoutOk 2000 5000 7000 ∧ ¬ TimeoutOk 2000 5000 10001 := by decide

/-- Section 4.2.1: a 1 s minimum interval is too short. -/
example : ¬ MinIntervalOk .millisecond 1000 := by decide

/-- RFC 1123: a 4 minute limit does not exceed twice the MSL. -/
example : ¬ UpperBoundOk .millisecond 0 240000 := by decide

/-- RFC 1123 section 6.1.3.3 item 5: 2 s doubling to a 60 s cap is an
exponential backoff. -/
example : BackoffOk 2000 60000 (fun k => min (2000 * 2 ^ k) 60000) := by
  refine ⟨by decide, fun k => ?_, 2, 1, by decide, by decide, fun k => ?_⟩
  · have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    dsimp only
    omega
  · dsimp only
    rw [Nat.pow_succ]
    generalize 2 ^ k = p
    omega

/-- A constant interval below the upper bound is not an exponential
backoff. -/
example : ¬ BackoffOk 2000 5000 (fun _ => 2000) := by
  rintro ⟨_, _, num, den, hden, hnum, h⟩
  have := h 0
  dsimp only at this
  omega

/-- A zero lower bound is refused. -/
example : ¬ BackoffOk 0 5000 (fun _ => 0) := fun h => absurd h.1 (by decide)

example : RetryExhaustionOk ⟨128, 3, by decide, by decide⟩ 4 3 false false true := by decide
example : ¬ RetryExhaustionOk ⟨128, 3, by decide, by decide⟩ 4 3 false true false := by decide
example : ¬ RetryExhaustionOk ⟨128, 3, by decide, by decide⟩ 4 3 false false false := by decide

/-- RFC 1035 7.2: with two of three addresses tried, the third is next;
choosing a tried one again before it is not the recommended choice. -/
example : NextAddressRecommended [⟨[192, 0, 2, 1], 53⟩, ⟨[192, 0, 2, 2], 53⟩, ⟨[192, 0, 2, 3], 53⟩]
    [⟨[192, 0, 2, 1], 53⟩, ⟨[192, 0, 2, 2], 53⟩] ⟨[192, 0, 2, 3], 53⟩ := by
  unfold NextAddressRecommended; decide
example : ¬ NextAddressRecommended [⟨[192, 0, 2, 1], 53⟩, ⟨[192, 0, 2, 2], 53⟩, ⟨[192, 0, 2, 3], 53⟩]
    [⟨[192, 0, 2, 1], 53⟩, ⟨[192, 0, 2, 2], 53⟩] ⟨[192, 0, 2, 1], 53⟩ := by
  unfold NextAddressRecommended; decide

/-- RFC 1035 7.3: a sample from a retransmitted query whose transmission is
unknown is refused; one from the only transmission is allowed. -/
example : ¬ RttSampleOk [0, 3000] none 3500 (some 500) := by
  intro h
  rcases h 500 rfl with ⟨i, t, hm, _, _⟩ | ⟨t, ht, _⟩
  · cases hm
  · cases ht
end Dns.Resolver

end

section

namespace Dns.ClientWitnesses
open Dns.Run Dns.Resolver Dns.Satisfiable
/-- RFC 1034 3.6.2: signalling the loop as a temporary failure meets the
rule. -/
theorem loop_signalled :
    ResolverCnameLoopSignalledRecommended loopQ loopReply .temporaryFailure :=
  fun _ _ h => by cases h

/-- RFC 1034 3.6.2: handing the address at b to the application as data
fails the rule. -/
theorem loop_as_data :
    ¬ ResolverCnameLoopSignalledRecommended loopQ loopReply (.data [bA]) :=
  fun h => h loop_in [bA] rfl

/-- RFC 6724 5 rule 2: the query to the off-link server leaves from the
global address the IP layer selects. -/
theorem source_selected :
    QuerySourceSelected select offLinkServer
      [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x10] :=
  fun _ h => by simp [select] at h; exact h

/-- RFC 6724 5 rule 2: the query to the off-link server leaving from the
link-local address fe80::1 fails the rule. -/
theorem source_link_local :
    ¬ QuerySourceSelected select offLinkServer
      [0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro h
  have := h _ rfl
  simp at this

end Dns.ClientWitnesses

end
