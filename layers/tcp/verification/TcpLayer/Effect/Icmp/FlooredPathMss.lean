module

public import FictionetLayerTcp.Groups.icmp_MIN_PMTU_V4
public import Library
public import TcpLayer.Effect.Seq.Max64
import all FictionetLayerTcp.Groups.icmp_MIN_PMTU_V4

/-! # `icmp::floored_path_mss` and `MIN_PMTU_V4`, the one place proofs read them

`floored_path_mss m` raises a path's MSS before options, `mtu - ip - 20`,
to what `MIN_PMTU_V4` (552, Linux's `net.ipv4.route.min_pmtu`) leaves over
IPv4: `flooredPathMss m`, the larger of `m` and 512. `floored_path_mss_eq`
is the only proof that unfolds `icmp.floored_path_mss`, and
`MIN_PMTU_V4_eq` the only one that unfolds the constant;
`flooredPathMss_val` is the answer as a number.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

theorem icmp.MIN_PMTU_V4_eq : icmp.MIN_PMTU_V4 = 552#u64 := by unfold icmp.MIN_PMTU_V4; rfl

theorem icmp.MIN_PMTU_V4_val : icmp.MIN_PMTU_V4.val = 552 := by rw [icmp.MIN_PMTU_V4_eq]; rfl

end fictionet_layer_tcp

namespace TcpEffect

/-- `m` raised to 512, what `MIN_PMTU_V4` leaves over IPv4. -/
def flooredPathMss (m : U64) : U64 := greater m 512#u64

/-- The effect lemma of `icmp::floored_path_mss`. -/
theorem floored_path_mss_eq (m : U64) : icmp.floored_path_mss m = ok (flooredPathMss m) := by
  unfold icmp.floored_path_mss flooredPathMss
  rw [icmp.MIN_PMTU_V4_eq]
  have sub : (552#u64 : U64) - 40#u64 = ok 512#u64 := by
    obtain ⟨z, run, value⟩ := Library.ok_of_spec (UScalar.sub_spec (x := 552#u64) (y := 40#u64)
      (by scalar_tac))
    have eq : z = 512#u64 := UScalar.eq_of_val_eq (by scalar_tac)
    rw [run, eq]
  rw [sub, bind_ok]
  exact max64_eq _ _

/-- `flooredPathMss` as a number: the larger of `m` and 512. -/
theorem flooredPathMss_val (m : U64) : (flooredPathMss m).val = max m.val 512 := by
  unfold flooredPathMss
  rw [greater_val]
  rfl

end TcpEffect

end
