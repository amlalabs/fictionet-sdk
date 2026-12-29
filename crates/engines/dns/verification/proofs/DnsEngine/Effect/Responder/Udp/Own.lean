import FictionetEngineDns
import CoreProofs.Lemmas.AddressSame
import CoreProofs.Lemmas.Loop.For

/-! # `responder::udp::own`, the one place proofs read it

`own local addresses` answers whether `local`'s address is one of the
server's. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses

set_option autoImplicit false

namespace DnsEffect.Responder.Udp

private theorem own_loop_eq (e : Endpoint) (addresses : Slice Address) (at_ : Usize) :
    responder.udp.own_loop e addresses at_ =
      ok (decide (e.address ∈ addresses.val.drop at_.val)) := by
  unfold responder.udp.own_loop
  by_cases below : at_.val < addresses.val.length
  · obtain ⟨next, step, after⟩ := Loop.loopIndex_next at_ (Slice.len addresses) (by simpa using below)
    have read : Slice.index_usize addresses at_ = ok addresses.val[at_.val] := by
      simp [Slice.index_usize, List.getElem?_eq_getElem below]
    rw [List.drop_eq_getElem_cons below, ← after]
    simp only [show at_ < Slice.len addresses by simpa using below, ↓reduceIte, read,
      AddressSame.address_eq, step, own_loop_eq e addresses next, bind_ok]
    by_cases same : addresses.val[at_.val] = e.address
    · simp [same]
    · simp [same, Ne.symm same]
  · simp [show ¬ at_ < Slice.len addresses by simpa using below,
      List.drop_eq_nil_of_le (Nat.le_of_not_lt below)]
termination_by addresses.val.length - at_.val
decreasing_by omega

theorem own_eq (e : Endpoint) (addresses : Slice Address) :
    responder.udp.own e addresses = ok (decide (e.address ∈ addresses.val)) :=
  own_loop_eq e addresses 0#usize

end DnsEffect.Responder.Udp
