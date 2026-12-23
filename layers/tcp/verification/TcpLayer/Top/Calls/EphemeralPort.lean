import Library
import FictionetLayerTcp.Groups.user_EPHEMERAL_FIRST

/-! # `ephemeral_port`

RFC 6056 section 3.3.1, Algorithm 1: "next_ephemeral = min_ephemeral + (random() % num_ephemeral)",
over the Dynamic Ports of RFC 6335 section 6, 49152 to 65535. The call reads no host: its answer is
a function of the draw. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

/-- RFC 6335 section 6: "the Dynamic Ports, also known as the Private or Ephemeral Ports, from
49152-65535 (never assigned)". -/
def minEphemeral : Nat := 49152
def maxEphemeral : Nat := 65535

/-- RFC 6056 section 3.3.1: "num_ephemeral = max_ephemeral - min_ephemeral + 1". -/
def numEphemeral : Nat := maxEphemeral - minEphemeral + 1

theorem ephemeral_port_eq (draw : U32) :
    ∃ p, user.ephemeral_port draw = ok p ∧
      p.val = minEphemeral + draw.val % numEphemeral ∧
      minEphemeral ≤ p.val ∧ p.val ≤ maxEphemeral := by
  unfold user.ephemeral_port
  obtain ⟨r, read, value⟩ :=
    Library.ok_of_spec (UScalar.rem_spec (x := draw) (y := 16384#u32) (by decide))
  have small : r.val < 16384 := by
    rw [value]; exact Nat.mod_lt _ (by decide)
  have cast : (UScalar.cast .U16 r).val = r.val := by scalar_tac
  obtain ⟨p, sum, port⟩ := Library.ok_of_spec
    (UScalar.add_spec (x := user.EPHEMERAL_FIRST) (y := UScalar.cast .U16 r)
      (by rw [user.EPHEMERAL_FIRST]; scalar_tac))
  have first : user.EPHEMERAL_FIRST.val = 49152 := by rw [user.EPHEMERAL_FIRST]; rfl
  refine ⟨p, by rw [read, bind_ok, lift, bind_ok, sum], ?_⟩
  simp only [minEphemeral, maxEphemeral, numEphemeral]
  have modulus : (16384#u32).val = 16384 := rfl
  rw [modulus] at value
  omega

end TcpTop
