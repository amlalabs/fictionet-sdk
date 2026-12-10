import IpWork.V6ReassembledCapacity
import IpWork.ExpireKeyActual
import IpWork.SlotCapacityFrame
import IpWork.ArenaPlacementFrame
import IpWork.ReassemblyAllocate
import IpWork.ProtocolHelpers
import FictionetLayerIpCounted.reasm_Reassembly_abandon

/-! # Actual arena composition under storage capacities and input length -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_proto_ip.Counted.ipv6.fragment_at
counted_work fictionet_proto_ip.Counted.ipv6.ecn

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

def v6.gatherBound (n bytes count size v4 r4 g4 v6 r6 : Nat) : Nat :=
  200000 + 5000 * (n + bytes) + 100 * count +
  maintenanceHostBound n size v4 r4 g4 v6 r6 +
  fictionet_layer_ip.Counted.v6.reassembledBound n count size v6 r6

theorem v6.gather_capacity_work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (ip : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64)
  (cast : fictionet_interface_packets.LinkCast) (p : Slice Std.U8)
  (h : fictionet_proto_ip.ipv6.Packet) (at_f : Std.Usize) (N : Nat)
    (hRead : ∀ a bytes, memoryMemoryInst.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a =
      ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, memoryMemoryInst.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a =
      ok (bytes, back) → bytes.length ≤ N) :
    Bounded (v6.gather memoryMemoryInst ip now cast p h at_f)
      (v6.gatherBound N p.length ip.reasm.count.val ip.host.icmp.size.val ip.host.v4_len.val
        ip.host.routes4_len.val ip.host.groups4_len.val ip.host.v6_len.val ip.host.routes6_len.val) := by
  have hComplete := fun r j => reasm.Reassembly.complete.work memoryMemoryInst r j N hRead
  have hKeep := fun r j headers => reasm.Reassembly.keep_headers.work memoryMemoryInst r j headers N hMut
  have hPlace := fun r j start data overlaps => reasm.Reassembly.place.work memoryMemoryInst r j start data overlaps N hRead hMut
  have hFree := fun r j => reasm.Reassembly.free.work memoryMemoryInst r j (hMut r.memory)
  have hReassembled := fun st t j => v6.reassembled_capacity_work memoryMemoryInst st t j N hRead hMut
  unfold v6.gather
  apply Bounded.bind_tick_sub
  · apply Bounded.bind_sub (fictionet_proto_ip.Counted.ipv6.fragment_at.work p at_f)
    · intro option _ _
      cases option with
      | none => exact Bounded.pure_le _ _
      | some frag =>
        dsimp only
        apply Bounded.bind_lift
        intro i hi
        apply Bounded.bind_lift
        intro start hStart
        apply Bounded.bind_lift
        intro i1 hi1
        apply Bounded.bind_lift
        intro data hData
        apply Bounded.bind_lift
        intro b hb
        apply Bounded.ite_same
        · intro _; exact Bounded.pure_le _ _
        · intro _
          apply Bounded.ite_same
          · intro _; exact Bounded.pure_le _ _
          · intro _
            apply Bounded.ite_same
            · intro _; exact Bounded.pure_le _ _
            · intro _
              apply Bounded.bind_lift
              intro i4 hi4
              apply Bounded.ite_same
              · intro _; exact Bounded.pure_le _ _
              · intro _
                apply Bounded.bind_sub (K₁ := 0)
                · apply Bounded.ite_same <;> intro _ <;> exact Bounded.pure _
                · intro eff _ _
                  apply Bounded.bind_lift
                  intro stop hStop
                  apply Bounded.bind_sub (Ip.expire_key_actual_work memoryMemoryInst ip _ eff N hRead hMut)
                  · intro ip1 c hKey
                    have hk := Ip.expire_key_capacity_sizes memoryMemoryInst ip _ eff hKey
                    rcases hk with ⟨hc, hs, hl, hv4, hr4, hg4, hv6, hr6, hg6⟩
                    apply Bounded.bind_sub (v4.slot_for.work memoryMemoryInst ip1.reasm _ _ _)
                    · intro slot cSlot hSlot
                      have hSlotCount := v4.slot_for_count memoryMemoryInst ip1.reasm _ _ _ slot cSlot hSlot
                      rcases slot with ⟨j, r⟩
                      dsimp only at hSlotCount
                      dsimp only
                      apply Bounded.ite_same
                      · intro _; exact Bounded.pure_le _ _
                      · intro _
                        have hDataLen : data.length ≤ p.length := by
                          first
                          | exact Counted.len_le_index_range hData
                          | exact Counted.len_le_index_range_from hData
                          | exact Counted.len_le_index_range_to hData
                        apply Bounded.bind_sub (hPlace r j start data _)
                        · intro placed cp hPlaced
                          have hpc := reasm.Reassembly.place_count memoryMemoryInst r j start data _ placed cp hPlaced
                          rcases placed with ⟨placed, r1⟩
                          change r1.count = r.count at hpc
                          dsimp only
                          apply Bounded.bind_sub (K₁ := 0)
                          · cases placed <;> exact Bounded.pure _
                          · intro b1 _ _
                            apply Bounded.ite_same
                            · intro _
                              bound_walk_split
                              bound_prep
                              all_goals
                                unfold v6.gatherBound
                                try cost_norm
                                scalar_tac
                            · intro _
                              apply Bounded.bind_sub (reasm.Reassembly.ends.work memoryMemoryInst r1 j _ _)
                              · intro ended ce hEnded
                                have hec := reasm.Reassembly.ends_count memoryMemoryInst r1 j _ _ ended ce hEnded
                                rcases ended with ⟨b2, r2⟩
                                change r2.count = r1.count at hec
                                dsimp only
                                apply Bounded.ite_same
                                · intro _
                                  apply Bounded.bind_sub (fictionet_proto_ip.Counted.ipv6.ecn.work _)
                                  · intro code _ _
                                    apply Bounded.bind_sub (reasm.Reassembly.mark_ecn.work memoryMemoryInst r2 j code)
                                    · intro marked cm hMarked
                                      have hmc := reasm.Reassembly.mark_ecn_count memoryMemoryInst r2 j code marked cm hMarked
                                      rcases marked with ⟨b3, r3⟩
                                      change r3.count = r2.count at hmc
                                      dsimp only
                                      apply Bounded.ite_same
                                      · intro _
                                        have hKeepCount := reasm.Reassembly.keep_headers_count memoryMemoryInst
                                        bound_walk_split
                                        bound_prep
                                        all_goals
                                          unfold v6.gatherBound
                                          try cost_norm
                                          try rw [hmc, hec, hpc, hSlotCount, hc]
                                          try rw [hs, hv6, hr6]
                                          scalar_tac
                                      · intro _
                                        bound_walk_split
                                        bound_prep
                                        all_goals unfold v6.gatherBound
                                        all_goals scalar_tac
                                    · unfold v6.gatherBound
                                      try cost_norm
                                      scalar_tac
                                  · unfold v6.gatherBound
                                    try cost_norm
                                    scalar_tac
                                · intro _
                                  bound_walk_split
                                  bound_prep
                                  all_goals unfold v6.gatherBound
                                  all_goals scalar_tac
                              · unfold v6.gatherBound
                                try cost_norm
                                scalar_tac
                          · omega
                        · unfold v6.gatherBound
                          try cost_norm
                          scalar_tac
                    · unfold v6.gatherBound
                      try cost_norm
                      scalar_tac
                  · unfold v6.gatherBound
                    try cost_norm
                    omega
                · omega
    · unfold v6.gatherBound
      bound_le
  · unfold v6.gatherBound
    omega

end fictionet_layer_ip.Counted
