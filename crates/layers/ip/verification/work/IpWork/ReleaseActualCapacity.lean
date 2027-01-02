import IpWork.ReleaseCapacity
import IpWork.UnitCapacity
import IpWork.RefusalEntranceCapacity

/-! # Work of release from the abstract storage capacity -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

theorem Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release_actual_capacity_work
  (self : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : Std.U64)
  (refused : Option (Option Refused)) (N : Nat)
    (hRead : ∀ bytes, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref
      self.reasm.memory = ok bytes → bytes.length ≤ N)
    (hWrite : ∀ bytes back, mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut
      self.reasm.memory = ok (bytes, back) → bytes.length ≤ N)
    (waits : icmp.Icmp.Waits mem self.host.icmp) :
    Bounded (Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem self now refused)
      (20000 + 1000 * N + self.reasm.count.val +
        v4.reportBound N self.host.v4_len.val
          self.host.routes4_len.val self.host.groups4_len.val +
        fictionet_proto_ip.Counted.decodeInputBound N +
        v6.reportBound self.host.v6_len.val self.host.routes6_len.val +
        roomForAnswerBound self.host.icmp.count.val) := by
  have room := roomForAnswerBound_mono waits.fits
  have h4 := fun after kept => v4.refused_after (after := after) waits kept
  have h6 := fun after kept => v6.refused_after (after := after) waits kept
  have hRel := reasm.Reassembly.release.work mem self.reasm hWrite
  have hUnit := reasm.Reassembly.unit_capacity mem self.reasm self.reasm.holding N hRead
  unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
  bound_walk_split
  bound_prep
  all_goals first
    | exact (Host.tick_clocked (by assumption)).toHostKept
    | try
        have hu := hUnit _ _ (by assumption)
        have hd := fictionet_proto_ip.Counted.decodeInputBound_mono hu
      simp only [v4.reportBound, v6.reportBound, Nat.mul_add] at *
      scalar_tac

end fictionet_layer_ip.Counted
