import FictionetLayerTcp.Groups.icmp_MTU_MIN_V4
import Library
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Icmp.Constants
import TcpSegmentRfc.Constants

/-! # `flight::SMALLEST_MSS`, the one place proofs read it

`flight.SMALLEST_MSS` evaluates to `16#u64` (`68 - 20 - 20 - 12`).

`flight_smallest_mss_eq` is the only proof that unfolds `flight.SMALLEST_MSS`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The effect lemma of `flight::SMALLEST_MSS`, the only proof that unfolds it. -/
theorem flight_smallest_mss_eq : flight.SMALLEST_MSS = ok 16#u64 := by
  unfold flight.SMALLEST_MSS
  simp only [icmp.MTU_MIN_V4_eq, fictionet_proto_tcp.segment.FIXED_LEN_eq, arrive.TIMESTAMPS_LEN_eq,
    lift, bind_ok]
  have h1 : UScalar.cast .U64 68#u32 = 68#u64 := by
    apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; rfl
  have h2 : UScalar.cast .U64 20#usize = 20#u64 := by
    apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; rfl
  have hs1 : (68#u64 : U64) - 20#u64 = ok 48#u64 := by
    obtain ⟨r, hr, hv⟩ := Library.sub_ok 68#u64 20#u64 (by decide)
    have : r = 48#u64 := by apply UScalar.eq_of_val_eq; rw [hv]; decide
    rwa [this] at hr
  have hs2 : (48#u64 : U64) - 20#u64 = ok 28#u64 := by
    obtain ⟨r, hr, hv⟩ := Library.sub_ok 48#u64 20#u64 (by decide)
    have : r = 28#u64 := by apply UScalar.eq_of_val_eq; rw [hv]; decide
    rwa [this] at hr
  have hs3 : (28#u64 : U64) - 12#u64 = ok 16#u64 := by
    obtain ⟨r, hr, hv⟩ := Library.sub_ok 28#u64 12#u64 (by decide)
    have : r = 16#u64 := by apply UScalar.eq_of_val_eq; rw [hv]; decide
    rwa [this] at hr
  rw [h1, h2, hs1, bind_ok, hs2, bind_ok, hs3]

end TcpEffect
