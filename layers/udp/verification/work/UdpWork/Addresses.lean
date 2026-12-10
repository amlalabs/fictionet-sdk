import FictionetLayerUdpCounted.held4_loop
import FictionetLayerUdpCounted.held6_loop
import FictionetLayerUdpCounted.any_group4_loop
import FictionetLayerUdpCounted.any_group6_loop
import FictionetLayerUdpCounted.source4_of_loop
import UdpWork.Loops.Held4Loop
import UdpWork.Loops.Held6Loop
import UdpWork.Loops.AnyGroup4Loop
import UdpWork.Loops.AnyGroup6Loop
import UdpWork.Loops.Source4OfLoop

/-! # The work of the scans of the host's address lists

Each scans one list once; `A` bounds the list's length. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

theorem held4.work (addresses : Slice U32) (a : U32) {A : Nat}
    (hA : (Slice.len addresses).val ≤ A) : Bounded (held4 addresses a) (1 + A) := by
  unfold held4
  bound_done

theorem held6.work (addresses : Slice U128) (a : U128) {A : Nat}
    (hA : (Slice.len addresses).val ≤ A) : Bounded (held6 addresses a) (1 + A) := by
  unfold held6
  bound_done

theorem any_group4.work (addresses : Slice U32) {A : Nat}
    (hA : (Slice.len addresses).val ≤ A) : Bounded (any_group4 addresses) (1 + 2 * A) := by
  unfold any_group4
  bound_done

theorem any_group6.work (addresses : Slice U128) {A : Nat}
    (hA : (Slice.len addresses).val ≤ A) : Bounded (any_group6 addresses) (1 + 2 * A) := by
  unfold any_group6
  bound_done

theorem source4_of.work {T0 : Type _} (inst : memory.AddressList T0) (source4 : U32)
    (addresses : T0) {A : Nat} (hA : ∀ s, inst.ipv4 addresses = ok s → (Slice.len s).val ≤ A) :
    Bounded (source4_of inst source4 addresses) (2 + 2 * A) := by
  unfold source4_of
  bound_done

end fictionet_layer_udp.Counted
