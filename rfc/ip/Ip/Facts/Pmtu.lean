import Ip.Facts.HostRules
import Ip.Spec.Pmtu

section

namespace FictionetSpec.Ip.Host
namespace Witness

theorem plateaus_ge (n : Nat)
    (h : n ∈ [65535, 32000, 17914, 8166, 4352, 2002, 1492, 1006, 508, 296, 68]) : 68 ≤ n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-- The plateau search never goes below 68. -/
theorem legacyMtu_ge (current total headerOctets : Nat) :
    68 ≤ legacyMtu current total headerOctets := by
  unfold legacyMtu
  dsimp only
  cases hf : List.find? _ [65535, 32000, 17914, 8166, 4352, 2002, 1492, 1006, 508, 296, 68] with
  | none => simp
  | some n => exact plateaus_ge n (List.mem_of_find?_eq_some hf)

/-- Above 68 the plateau search always lowers the estimate. -/
theorem legacyMtu_lt (current total headerOctets : Nat) (above : 68 < current) :
    legacyMtu current total headerOctets < current := by
  unfold legacyMtu
  dsimp only
  cases hf : List.find? _ [65535, 32000, 17914, 8166, 4352, 2002, 1492, 1006, 508, 296, 68] with
  | none => simpa using above
  | some n =>
    have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    simp only [Option.getD_some]
    omega

theorem legacyMtu_le (current total headerOctets : Nat) (floor : 68 ≤ current) :
    legacyMtu current total headerOctets ≤ current := by
  by_cases above : 68 < current
  · exact Nat.le_of_lt (legacyMtu_lt current total headerOctets above)
  · have : current = 68 := by omega
    subst this
    unfold legacyMtu
    dsimp only
    cases hf : List.find? _ [65535, 32000, 17914, 8166, 4352, 2002, 1492, 1006, 508, 296, 68] with
    | none => simp
    | some n =>
      have := List.find?_some hf
      simp only [decide_eq_true_eq] at this
      simp only [Option.getD_some]
      omega

/-- The plateau search meets the bounds `HostConfig.Valid` places on `oldMtu`. -/
theorem legacyMtu_valid (current total headerOctets : Nat) (floor : 68 ≤ current) :
    68 ≤ legacyMtu current total headerOctets ∧ legacyMtu current total headerOctets ≤ current :=
  ⟨legacyMtu_ge _ _ _, legacyMtu_le _ _ _ floor⟩

theorem plateauRun_ge (start : Nat) (quoted : Nat → Nat × Nat) (floor : 68 ≤ start) :
    ∀ n, 68 ≤ plateauRun start quoted n
  | 0 => floor
  | _ + 1 => legacyMtu_ge _ _ _

/-- Applying the host's floor to any proposed estimate preserves the
RFC bounds and records whether discovery must clear DF. -/
theorem floor_step_allowed (before hint : Nat) (held : Bool) :
    Ipv4PmtuAfterTooBig before hint (min before (max 552 hint))
      held (held || decide (hint < 552)) := by
  refine ⟨Nat.min_le_left _ _, ?_, ?_, ?_, rfl⟩ <;> omega

/-- The search itself stays between 68 and the previous estimate. The
host applies its discovery floor to that result after a zero report. -/
theorem plateau_step_allowed (start : Nat) (quoted : Nat → Nat × Nat) (floor : 68 ≤ start)
    (n : Nat) :
    let before := plateauRun start quoted n
    let hint := plateauRun start quoted (n + 1)
    hint ≤ before ∧ 68 ≤ hint ∧
      ∀ held, Ipv4PmtuAfterTooBig before hint (min before (max 552 hint))
        held (held || decide (hint < 552)) := by
  have ge := plateauRun_ge start quoted floor n
  exact ⟨legacyMtu_le _ _ _ ge, legacyMtu_ge _ _ _, floor_step_allowed _ _⟩

/-- Each message lowers the estimate by at least one until it is 68. -/
theorem plateauRun_descends (start : Nat) (quoted : Nat → Nat × Nat) (floor : 68 ≤ start) :
    ∀ n, plateauRun start quoted n = 68 ∨ plateauRun start quoted n + n ≤ start
  | 0 => Or.inr (by simp [plateauRun])
  | n + 1 => by
    have ge := plateauRun_ge start quoted floor n
    rcases plateauRun_descends start quoted floor n with eq | le
    · left
      have := legacyMtu_le (plateauRun start quoted n) (quoted n).1 (quoted n).2 ge
      have := legacyMtu_ge (plateauRun start quoted n) (quoted n).1 (quoted n).2
      show legacyMtu _ _ _ = 68
      omega
    · by_cases above : 68 < plateauRun start quoted n
      · right
        have := legacyMtu_lt (plateauRun start quoted n) (quoted n).1 (quoted n).2 above
        show legacyMtu _ _ _ + (n + 1) ≤ start
        omega
      · left
        have := legacyMtu_le (plateauRun start quoted n) (quoted n).1 (quoted n).2 ge
        have := legacyMtu_ge (plateauRun start quoted n) (quoted n).1 (quoted n).2
        show legacyMtu _ _ _ = 68
        omega

/-- Liveness (RFC 1191 3, "the host MUST force the PMTU Discovery process to
converge"): with the plateau search and Don't Fragment kept, after finitely
many Datagram Too Big messages the host sends datagrams that fit the path,
for every path MTU of at least 68 and whatever the messages quote. -/
theorem plateau_converges (start : Nat) (quoted : Nat → Nat × Nat) (floor : 68 ≤ start) :
    Ipv4PmtuConverges (fun n => (plateauRun start quoted n, true)) := by
  intro pmtu atLeast
  refine ⟨start, Or.inr ?_⟩
  rcases plateauRun_descends start quoted floor start with eq | le
  · simp only; omega
  · have := plateauRun_ge start quoted floor start
    simp only; omega

/-- The host that keeps sending at a fixed size above 68 with Don't Fragment
set does nothing about the messages and breaks the rule on a path of MTU 68. -/
theorem constant_not_converges (size : Nat) (above : 68 < size) :
    ¬ Ipv4PmtuConverges (fun _ => (size, true)) := by
  intro h
  obtain ⟨n, hn⟩ := h 68 (Nat.le_refl 68)
  simp at hn
  omega

/-- `HostConfig.Valid.oldMtu` bounds the search to `[68, current]`, which the
search that keeps the estimate meets; its run never converges. This is why
`HostConfig.Valid.oldMtuDescends` is a separate field. -/
theorem identity_valid_not_converges (start : Nat) (above : 68 < start) :
    (∀ current (_total _headerOctets : Nat), 68 ≤ current →
      68 ≤ (fun c (_ _ : Nat) => c) current _total _headerOctets ∧
      (fun c (_ _ : Nat) => c) current _total _headerOctets ≤ current) ∧
    ¬ Ipv4PmtuConverges (fun _ => (start, true)) :=
  ⟨fun _ _ _ h => ⟨h, Nat.le_refl _⟩, constant_not_converges start above⟩

end Witness
end FictionetSpec.Ip.Host

end
