import FictionetProtoIpCounted.ipv6_extension
import Ipv6Walk
import FictionetProtoIpCounted.ipv6_decode
import FictionetProtoIpCounted.ipv6_step
import FictionetProtoIpCounted.ipv6_walk_loop

/-! # Progress of the indexed walk from its existing step relation -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_ip.Counted

theorem ipv6.step_next_progress {R : Type} (inst : ipv6.Recognizes R)
    (cfg : FictionetSpec.Ip.Ipv6Config)
    (hrep : Ipv6Walk.Represents inst cfg)
    (hup : ∀ n, cfg.recognizesUpper n = true)
    (p : Slice U8) (bd : ipv6.Bounds)
    (next : U8) (at' field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ at'.val)
    (hpos : at'.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val)
    (n' : U8) (a' f' : Usize) (cost : Nat)
    (hrun : (ipv6.step inst p bd next at' field first).run =
      ok (.Next n' a' f', cost)) :
    at'.val < a'.val ∧ a'.val ≤ bd.end.val := by
  have huv := (ipv6.step.erase inst p bd next at' field first (.Next n' a' f')).mpr ⟨cost, hrun⟩
  obtain ⟨s, hs, rel⟩ := Ipv6Walk.ok_of_spec
    (Ipv6Walk.step_spec hrep hup p bd next at' field first hE h40 hpos hend)
  rw [huv] at hs
  simp only [ok.injEq] at hs
  subst s
  exact ⟨rel.1, rel.2.1⟩

end fictionet_proto_ip.Counted
