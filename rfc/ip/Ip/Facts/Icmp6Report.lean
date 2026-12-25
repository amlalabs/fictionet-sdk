import Ip.Facts.IcmpActs
import Ip.Spec.Icmp6Report

section

namespace FictionetSpec.Ip
namespace Witness
theorem example6_transitErrors (cfg : Ipv6Config) :
    ipv6TransitErrors cfg false example6 = [] := by
  unfold ipv6TransitErrors
  have a1 : ¬ example6.length < 40 := by decide +kernel
  have a2 : ¬ example6.length < 40 + v6PacketPayloadLength example6 := by decide +kernel
  have b : ¬ v6Version example6 ≠ 6 := by decide +kernel
  have c : v6PayloadLength example6 ≠ 0 := by decide +kernel
  simp only [a1, a2, b, c, ↓reduceIte, Bool.false_eq_true, false_and]

theorem example6_may_forward : ¬ Ipv6MustNotForward link6 example6 := by
  unfold Ipv6MustNotForward Ipv6PointToPointLoop
  simp only [link6, v6Unspecified, v6Loopback, Bool.false_eq_true, and_false, false_and, or_false]
  decide +kernel

/-- The router forwards the packet with Hop Limit 63. -/
theorem forward_example6 (cfg : Ipv6Config) :
    Ipv6Forward cfg false link6 example6 (.forward forwarded6) := by
  refine ⟨by decide, ?_, by decide +kernel, by decide +kernel, example6_may_forward, rfl⟩
  rw [example6_transitErrors]
  intro e he; cases he

/-- A router may not drop it. -/
theorem forward_discard_not_allowed (cfg : Ipv6Config) :
    ¬ Ipv6Forward cfg false link6 example6 .discard :=
  fun h => example6_may_forward h.2

theorem transit6_transitErrors (cfg : Ipv6Config) :
    ipv6TransitErrors cfg false transit6 = [] := by
  unfold ipv6TransitErrors
  have a1 : ¬ transit6.length < 40 := by decide +kernel
  have a2 : ¬ transit6.length < 40 + v6PacketPayloadLength transit6 := by decide +kernel
  have b : ¬ v6Version transit6 ≠ 6 := by decide +kernel
  have c : v6PayloadLength transit6 ≠ 0 := by decide +kernel
  simp only [a1, a2, b, c, ↓reduceIte, Bool.false_eq_true, false_and]

theorem transit6_timeExceeded (cfg : Ipv6Config) :
    Ipv6Forward cfg false link6 transit6 .timeExceeded := by
  refine ⟨by decide, ?_, by decide +kernel, ?_⟩
  · rw [transit6_transitErrors]; intro e he; cases he
  · unfold v6MulticastScope; decide +kernel

theorem timeExceeded6_walk (cfg : Ipv6Config) :
    ipv6Walk cfg timeExceeded6 = { exts := [], soft := [], result := .ok (.upper 58 40) } := by
  have pl : v6PayloadLength timeExceeded6 = 58 := by decide +kernel
  have nh : v6NextHeader timeExceeded6 = 58 := by decide +kernel
  have ppl : v6PacketPayloadLength timeExceeded6 = 58 := by decide +kernel
  unfold ipv6Walk
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [pl]; omega)), ppl, nh, pl,
    walkChain.eq_def]
  simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth, nhIcmpv6]

theorem timeExceeded6_early (cfg : Ipv6Config) : v6EarlyHbhError cfg timeExceeded6 = none := by
  have pl : v6PayloadLength timeExceeded6 = 58 := by decide +kernel
  unfold v6EarlyHbhError; simp [pl]

theorem timeExceeded6_valid (cfg : Ipv6Config) : Ipv6Valid cfg timeExceeded6 := by
  intro e he
  have ppl : v6PacketPayloadLength timeExceeded6 = 58 := by decide +kernel
  have len : timeExceeded6.length = 98 := by decide +kernel
  have ver : v6Version timeExceeded6 = 6 := by decide +kernel
  cases e with
  | truncated => simp only [Ipv6HasError, ppl, len] at he; omega
  | badVersion => exact he.2 ver
  | _ =>
    obtain ⟨-, -, early | ⟨-, soft | ⟨es, err, -⟩⟩⟩ := (hasError_walk rfl).mp he
    · rw [timeExceeded6_early] at early; cases early
    · rw [timeExceeded6_walk] at soft; simp at soft
    · rw [timeExceeded6_walk] at err; cases err

theorem timeExceeded6_meaning (cfg : Ipv6Config) :
    ipv6Meaning cfg timeExceeded6 = some timeExceeded6Packet := by
  unfold ipv6Meaning
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩),
    timeExceeded6_walk]
  have ppl : v6PacketPayloadLength timeExceeded6 = 58 := by decide +kernel
  simp only [timeExceeded6Packet, Ipv6Tail.offset, ppl]

theorem timeExceeded6_encodes (cfg : Ipv6Config) :
    Ipv6Encodes cfg timeExceeded6Packet timeExceeded6 := by
  refine ⟨timeExceeded6_valid cfg.withIpsec, by decide +kernel, timeExceeded6_meaning cfg.withIpsec, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact absurd (by decide +kernel : v6JumboField timeExceeded6 = none) h
  · intro off h; cases h
  · intro e he; cases he
  · intro off h; cases h
  · intro off h; cases h
  · intro e he; cases he

theorem transit6_not_forbidden : ¬ Icmp6ErrorForbidden transitArrival false := by
  have upper : chainUpperBy true (v6NextHeader transit6) 40
      (slice transit6 40 (v6ErrorInspectLength transit6 - 40)) = some (58, 40) := by
    decide +kernel
  unfold Icmp6ErrorForbidden carriesIcmp6ErrorOrRedirect
  simp only [transitArrival, upper, Option.some.injEq, Prod.mk.injEq, nhIcmpv6]
  rintro (⟨off, ⟨-, rfl⟩, -, -, ty⟩ | rest)
  · revert ty; decide +kernel
  · revert rest; simp only [Bool.false_eq_true, or_false]; decide +kernel

theorem timeExceeded6_response (cfg : Ipv6Config) :
    Icmp6ErrorResponse cfg routerNode transitArrival .hopLimitExceeded timeExceeded6 timeExceeded6X := by
  have src : BitVec.ofNat 128 (v6Src timeExceeded6) = routerAddr := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, transit6_not_forbidden, (fun h => by cases h),
    ⟨by decide +kernel, _, rfl⟩, ⟨timeExceeded6Packet, 40, timeExceeded6_encodes cfg, ?_, rfl, ?_, ?_⟩,
    by decide +kernel, ?_⟩
  · unfold Ipv6NodeMaySend
    simp only [timeExceeded6Packet, routerNode, v6Unspecified, v6Loopback, v6MulticastScope]
    decide +kernel
  · rw [src]
    refine ⟨?_, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (intro e; cases e <;> simp only [Icmp6HasError, Icmp6ChecksumVerifies, ChecksumVerifies] <;>
          decide +kernel)
      | (intro h; revert h; decide +kernel)
  · show Icmp6Quote (40 - 40) (transit6.take (v6ErrorInspectLength transit6)) transit6
    exact ⟨by decide, by decide +kernel⟩
  · rw [src]
    refine ⟨by decide +kernel, by decide +kernel, fun h => ?_, fun _ => ⟨rfl, id⟩⟩
    exact absurd h.1 (by simp only [routerNode]; decide +kernel)

/-! ## Rate limiting -/

theorem length_le_of_increasing {l : List Nat} (inc : l.Pairwise (· < ·)) {t w : Nat}
    (within : ∀ x ∈ l, t ≤ x ∧ x < t + w) : l.length ≤ w := by
  induction l generalizing t w with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hx := within x (List.mem_cons_self ..)
    have rest : xs.length ≤ t + w - (x + 1) := by
      refine ih (List.pairwise_cons.mp inc).2 (t := x + 1) (fun y hy => ?_)
      have := (List.pairwise_cons.mp inc).1 y hy
      have := within y (List.mem_cons_of_mem _ hy)
      omega
    simp only [List.length_cons]
    omega

/-- Errors that leave at distinct seconds, in order, never exceed a limit of
at least one a second. -/
theorem rateLimited_of_increasing {burst perSecond : Nat} (rate : 1 ≤ perSecond) {times : List Nat}
    (inc : times.Pairwise (· < ·)) : Icmp6RateLimited burst perSecond times := by
  intro t w
  have := length_le_of_increasing (inc.filter _) (t := t) (w := w) (fun x hx => by
    exact of_decide_eq_true (List.mem_filter.mp hx).2)
  have : w ≤ perSecond * w := Nat.le_mul_of_pos_left w rate
  omega

/-- The router reports the Hop Limit that ran out, at time 0 with no error sent
before, under a limit of one a second with a burst of one. -/
theorem timeExceeded_reported (cfg : Ipv6Config) :
    Icmp6ForwardReport cfg false routerNode link6 transitArrival .timeExceeded 1 1 0 []
      (some (timeExceeded6, timeExceeded6X)) := by
  refine ⟨transit6_timeExceeded cfg, ?_⟩
  show Icmp6ReportFor cfg routerNode transitArrival .hopLimitExceeded True 1 1 0 []
    (some (timeExceeded6, timeExceeded6X))
  exact ⟨by decide, by decide, (fun _ h => by cases h),
    rateLimited_of_increasing (Nat.le_refl 1) List.Pairwise.nil,
    ⟨rateLimited_of_increasing (Nat.le_refl 1) (List.pairwise_singleton _ _),
      timeExceeded6_response cfg⟩⟩

/-- The router that drops the packet silently breaks the rule: the message is
required, nothing forbids it, and the limit allows it. -/
theorem timeExceeded_none_breaks (cfg : Ipv6Config) :
    ¬ Icmp6ForwardReport cfg false routerNode link6 transitArrival .timeExceeded 1 1 0 [] none := by
  rintro ⟨-, h⟩
  have h' : Icmp6ReportFor cfg routerNode transitArrival .hopLimitExceeded True 1 1 0 [] none := h
  obtain ⟨-, -, -, -, notRequired | forbidden | over⟩ := h'
  · exact notRequired trivial
  · exact transit6_not_forbidden forbidden
  · exact over (rateLimited_of_increasing (Nat.le_refl 1) (List.pairwise_singleton _ _))

/-- The limit never silences a router whose Hop Limit errors come at most one
a second: from any history of earlier sends at distinct seconds, the next one
is within the limit. -/
theorem rate_never_blocks {burst perSecond now : Nat} (rate : 1 ≤ perSecond) {past : List Nat}
    (inc : past.Pairwise (· < ·)) (earlier : ∀ t ∈ past, t < now) :
    Icmp6RateLimited burst perSecond (past ++ [now]) :=
  rateLimited_of_increasing rate (List.pairwise_append.mpr ⟨inc, List.pairwise_singleton _ _,
    fun a ha b hb => by simp at hb; subst hb; exact earlier a ha⟩)

end Witness
end FictionetSpec.Ip

end
