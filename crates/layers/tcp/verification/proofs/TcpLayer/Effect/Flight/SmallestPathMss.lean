import FictionetLayerTcp.Groups.flight_SMALLEST_PATH_MSS
import Library
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Icmp.FlooredPathMss

/-! # `flight::SMALLEST_PATH_MSS`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- No notice of a smaller path MTU sets a send MSS below 500 octets: 552 less two headers and
Timestamps. -/
theorem flight_smallest_path_mss_eq : flight.SMALLEST_PATH_MSS = ok 500#u64 := by
  unfold flight.SMALLEST_PATH_MSS
  have floor : flooredPathMss 0#u64 = 512#u64 := UScalar.eq_of_val_eq (by rw [flooredPathMss_val]; rfl)
  rw [floored_path_mss_eq, bind_ok, floor, arrive.TIMESTAMPS_LEN_eq]
  obtain ⟨r, hr, hv⟩ := Library.sub_ok 512#u64 12#u64 (by decide)
  have : r = 500#u64 := by apply UScalar.eq_of_val_eq; rw [hv]; decide
  rwa [this] at hr

end TcpEffect
