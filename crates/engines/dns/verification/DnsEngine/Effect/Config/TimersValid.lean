import FictionetEngineDns

/-! # `timers_valid`, the one place proofs read it

`timers_valid` checks that the retry minimum (`2_000..=5_000` ms), the
no-history RTT (`5_000..=10_000` ms), the retry limit (`≠ 0`), and the TCP
wait (`1..CLOCK_LIMIT`) fit the resolver's scheduling bounds. `timers_valid_eq`
is the only proof that unfolds `timers_valid` and its bound constants. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Config

/-- The scheduling bounds `timers_valid` checks of a resolver configuration. -/
structure TimersBounds (udp_minimum no_history retry_limit : U32) (tcp_wait : U64) : Prop where
  udp_minimum_lo : 2000 ≤ udp_minimum.val
  udp_minimum_hi : udp_minimum.val ≤ 5000
  no_history_lo : 5000 ≤ no_history.val
  no_history_hi : no_history.val ≤ 10000
  retry_pos : 0 < retry_limit.val
  tcp_wait_pos : 0 < tcp_wait.val
  tcp_wait_lt : tcp_wait.val < CLOCK_LIMIT.val

/-- Whether the configured retry timing fits the resolver's scheduling bounds. -/
def timersValid (udp_minimum no_history retry_limit : U32) (tcp_wait : U64) : Bool :=
  ((((((udp_minimum >= 2000#u32) && (udp_minimum <= 5000#u32)) &&
    (no_history >= 5000#u32)) && (no_history <= 10000#u32)) &&
    (retry_limit != 0#u32)) && (tcp_wait != 0#u64)) && (tcp_wait < CLOCK_LIMIT)

/-- The effect lemma of `timers_valid`. -/
theorem timers_valid_eq (udp_minimum no_history retry_limit : U32) (tcp_wait : U64) :
    timers_valid udp_minimum no_history retry_limit tcp_wait =
      ok (timersValid udp_minimum no_history retry_limit tcp_wait) := by
  unfold timers_valid timersValid UDP_MINIMUM_LOWER_MS UDP_MINIMUM_UPPER_MS
    NO_HISTORY_LOWER_MS NO_HISTORY_UPPER_MS
  rfl

/-- `timersValid` holds iff every bound in `TimersBounds` holds. -/
theorem timersValid_iff (udp_minimum no_history retry_limit : U32) (tcp_wait : U64) :
    timersValid udp_minimum no_history retry_limit tcp_wait = true ↔
      TimersBounds udp_minimum no_history retry_limit tcp_wait := by
  unfold timersValid
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  constructor
  · intro h
    obtain ⟨h1, hlt⟩ := h
    obtain ⟨h2, htw⟩ := h1
    obtain ⟨h3, hret⟩ := h2
    obtain ⟨h4, hnh_hi⟩ := h3
    obtain ⟨h5, hnh_lo⟩ := h4
    obtain ⟨hum_lo, hum_hi⟩ := h5
    exact {
      udp_minimum_lo := by scalar_tac
      udp_minimum_hi := by scalar_tac
      no_history_lo := by scalar_tac
      no_history_hi := by scalar_tac
      retry_pos := by scalar_tac
      tcp_wait_pos := by scalar_tac
      tcp_wait_lt := by scalar_tac }
  · intro h
    cases h
    refine ⟨⟨⟨⟨⟨⟨by scalar_tac, by scalar_tac⟩, by scalar_tac⟩, by scalar_tac⟩,
      by scalar_tac⟩, by scalar_tac⟩, by scalar_tac⟩

end DnsEffect.Config
