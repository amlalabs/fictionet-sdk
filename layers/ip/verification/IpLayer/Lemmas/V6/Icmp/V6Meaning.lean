import IpLayer.Lemmas.V6.Icmp.V6BuildEchoReplyWitness

/-! # What the rules read in an ICMPv6 message

A message without an error has a meaning, and that meaning is the message. An error the host discards leaves the
records it changed. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

theorem icmp6Meaning_ne_none_of_no_error (src dst : BitVec 128) (m : Bytes)
    (hno : ∀ e, ¬ Icmp6HasError src dst m e) : icmp6Meaning m ≠ none := by
  intro hn
  have htr : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hno .truncated
  unfold icmp6Meaning at hn
  rw [v6_if_f htr] at hn
  by_cases h1 : icmpType m = 1; · rw [v6_if_t h1] at hn; cases hn
  rw [v6_if_f h1] at hn
  by_cases h2 : icmpType m = 2; · rw [v6_if_t h2] at hn; cases hn
  rw [v6_if_f h2] at hn
  by_cases h3 : icmpType m = 3; · rw [v6_if_t h3] at hn; cases hn
  rw [v6_if_f h3] at hn
  by_cases h4 : icmpType m = 4; · rw [v6_if_t h4] at hn; cases hn
  rw [v6_if_f h4] at hn
  by_cases h128 : icmpType m = 128; · rw [v6_if_t h128] at hn; cases hn
  rw [v6_if_f h128] at hn
  by_cases h129 : icmpType m = 129; · rw [v6_if_t h129] at hn; cases hn
  rw [v6_if_f h129] at hn
  by_cases hlt : icmpType m < 128
  · rw [v6_if_t hlt] at hn; cases hn
  · rw [v6_if_f hlt] at hn; cases hn

theorem discardPaths6_of_quote {cacheSlots : Nat} {cfg : HostConfig} {st next : HostPaths}
    {now : Nat} {sent : List (List UInt8 × List UInt8)} {message : Icmp6Message}
    (observation : match message with
      | .packetTooBig mtu q =>
          (invokingProtocol q = none → next = st) ∧
          ∀ pr, invokingProtocol q = some pr → ∀ seen,
            cachedTooBig6 cacheSlots cfg st now (Whole.key6 q) mtu.toNat seen next
      | _ => next = st) :
    discardPaths6 cfg st now sent false message next cacheSlots := by
  cases message
  case packetTooBig mtu q =>
    cases raw : invokingProtocol q with
    | none =>
      simpa [discardPaths6, raw] using observation.1 raw
    | some pr =>
      simpa [discardPaths6, raw] using
        observation.2 pr raw (decide ((source6 q, destination6 q) ∈ sent))
  all_goals exact observation

theorem icmp6Message_eq_of_meaning (m : Bytes) (x : Icmp6Message)
    (hx : icmp6Meaning m = some x) : icmp6Message m = x := by
  unfold icmp6Meaning at hx
  by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
  · rw [v6_if_t htr] at hx; cases hx
  rw [v6_if_f htr] at hx
  unfold icmpType icmpCode at hx
  unfold icmp6Message
  by_cases h1 : byteAt m 0 = 1; · rw [v6_if_t h1] at hx; simp only [Option.some.injEq] at hx; rw [h1]; exact hx
  rw [v6_if_f h1] at hx
  by_cases h2 : byteAt m 0 = 2; · rw [v6_if_t h2] at hx; simp only [Option.some.injEq] at hx; rw [h2]; exact hx
  rw [v6_if_f h2] at hx
  by_cases h3 : byteAt m 0 = 3; · rw [v6_if_t h3] at hx; simp only [Option.some.injEq] at hx; rw [h3]; exact hx
  rw [v6_if_f h3] at hx
  by_cases h4 : byteAt m 0 = 4; · rw [v6_if_t h4] at hx; simp only [Option.some.injEq] at hx; rw [h4]; exact hx
  rw [v6_if_f h4] at hx
  by_cases h128 : byteAt m 0 = 128
  · rw [v6_if_t h128] at hx; simp only [Option.some.injEq] at hx; rw [h128]; exact hx
  rw [v6_if_f h128] at hx
  by_cases h129 : byteAt m 0 = 129
  · rw [v6_if_t h129] at hx; simp only [Option.some.injEq] at hx; rw [h129]; exact hx
  rw [v6_if_f h129] at hx
  dsimp only
  split
  · exact absurd (by assumption) h1
  · exact absurd (by assumption) h2
  · exact absurd (by assumption) h3
  · exact absurd (by assumption) h4
  · exact absurd (by assumption) h128
  · exact absurd (by assumption) h129
  · by_cases hlt : byteAt m 0 < 128
    · rw [v6_if_t hlt] at hx; simp only [Option.some.injEq] at hx; rw [v6_if_t hlt]; exact hx
    · rw [v6_if_f hlt] at hx; simp only [Option.some.injEq] at hx; rw [v6_if_f hlt]; exact hx

end IpLayerV6
