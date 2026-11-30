import Ip.Facts.Reassemble4
import Ip.Spec.SourceRoute

section

namespace FictionetSpec.Ip
namespace Witness
theorem lsrr_options :
    lsrrDatagram.header.options = [.looseSourceRoute 4 [0xC6336407], .endOfList] := by
  unfold lsrrDatagram meaningOf; decide +kernel

theorem lsrr_forward (onLink : BitVec 32 → Prop) :
    Ipv4IncompleteRouteAllowed false onLink routeCtx lsrrDatagram (.forward lsrrForwarded 0xC6336407) := by
  refine ⟨?_, ⟨_, by rw [lsrr_options]; exact List.mem_cons_self .., by decide⟩, Or.inl rfl,
    0xC6336407, 8, [0xC0000202], ?_, ?_, rfl, rfl⟩
  · unfold lsrrDatagram meaningOf; decide +kernel
  · rw [lsrr_options]
    refine ⟨?_, ?_⟩
    · have dst : lsrrDatagram.header.dst = 0xC0000202 := by unfold lsrrDatagram meaningOf; decide +kernel
      rw [dst]; unfold SourceRouteStep routeLen; decide
    · refine ⟨rfl, fun i op op' h h' => ?_⟩
      match i with
      | 0 => cases h; cases h'; decide
      | 1 => cases h; cases h'; decide
      | _ + 2 => simp at h
  · have ttl : lsrrDatagram.header.ttl = 64 := by unfold lsrrDatagram meaningOf; decide +kernel
    unfold Ipv4TtlForward lsrrForwarded lsrrForwardedHeader; rw [ttl]; decide

/-- The host may not deliver it: it is not at its final destination. -/
theorem lsrr_not_accepted (cfg : Ipv4HostConfig) (arrivedFromNetwork : Bool) :
    ¬ Ipv4HostAccepts cfg arrivedFromNetwork lsrrDatagram := by
  intro h
  exact h.2.2 ⟨_, by rw [lsrr_options]; exact List.mem_cons_self .., by decide⟩

end Witness
end FictionetSpec.Ip

end
