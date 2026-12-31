import IpWork.ReleaseCapacity
import IpWork.UnitCapacity
import IpWork.RefusalEntranceCapacity

/-! # Work of release from the abstract storage capacity -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release_actual_capacity_work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64)
  (refused : Option (Option Refused)) (N : Nat)
    (hRead : ∀ bytes, memoryMemoryInst.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref
      self.reasm.memory = ok bytes → bytes.length ≤ N)
    (hWrite : ∀ bytes back, memoryMemoryInst.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut
      self.reasm.memory = ok (bytes, back) → bytes.length ≤ N)
    (fits : self.host.icmp.len.val ≤ self.host.icmp.count.val) :
    Bounded (Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release memoryMemoryInst self now refused)
      (20000 + 1000 * N + self.reasm.count.val +
        v4.reportBound N self.host.icmp.size.val self.host.v4_len.val
          self.host.routes4_len.val self.host.groups4_len.val +
        fictionet_proto_ip.Counted.decodeInputBound N +
        v6.reportBound self.host.icmp.size.val self.host.v6_len.val self.host.routes6_len.val +
        roomForAnswerBound self.host.icmp.count.val) := by
  have room := roomForAnswerBound_mono fits
  have h4 := v4.refused_capacity_work memoryMemoryInst
  have h6 := v6.refused_capacity_work memoryMemoryInst
  have hRel := reasm.Reassembly.release.work memoryMemoryInst self.reasm hWrite
  have hUnit := reasm.Reassembly.unit_capacity memoryMemoryInst self.reasm self.reasm.holding N hRead
  unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
  bound_walk_split
  bound_prep
  all_goals
    try
      have hf := Host.tick_capacity_sizes memoryMemoryInst self.host now (by assumption)
      rcases hf with ⟨hs, hv4, hr4, hg4, hv6, hr6, _⟩
    try
      have hu := hUnit _ _ (by assumption)
      have hd := fictionet_proto_ip.Counted.decodeInputBound_mono hu
    try rw [hs, hv4, hr4, hg4, hv6, hr6]
    try
      have length := Host.tick_queue_len memoryMemoryInst self.host now (by assumption)
      rw [length] at *
    try simp only [v4.reportBound, v6.reportBound, Nat.mul_add] at *
    scalar_tac

end fictionet_layer_ip.Counted
