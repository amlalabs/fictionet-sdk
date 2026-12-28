import IpWork.FixedMessageFrame
import IpWork.RouteCalls
import IpWork.QueueSlotLength
import FictionetLayerIpCounted.v4_ICMP
import FictionetLayerIpCounted.v6_send
import IpWork.SendCalls
import IpWork.TableViews

/-! # Work of storage-backed fixed writes

The successful slot view has the configured size. Its subview and
back-function length facts bound all copying and folding costs. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem v6.send.work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (host : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (ends : (Std.U128 × Std.U128)) (message : fictionet_proto_ip.icmp.Message)
  (data : Array (Slice Std.U8) 3#usize) :
    Bounded (v6.send memoryMemoryInst host ends message data)
      (5000 + 500 * (host.icmp.size.val + data.length) +
        40 * (host.v6_len.val + host.routes6_len.val)) := by
  unfold v6.send
  apply Bounded.bind_tick_sub
  · iterate 7 apply Bounded.bind_lift; intro _ _
    dsimp only
    apply Bounded.bind_sub (Host.next_hop6.work memoryMemoryInst host _)
    · intro hop _ _
      cases hop with
      | none => exact Bounded.pure_le _ _
      | some hop =>
        apply Bounded.bind_sub (icmp.Icmp.slot.bounded memoryMemoryInst host.icmp)
        · intro slot cost hslot
          rcases slot with ⟨view, restore⟩
          dsimp only
          cases view with
          | none => exact Bounded.pure_le _ _
          | some place =>
            dsimp only
            have hSize := icmp.Icmp.slot_length memoryMemoryInst host.icmp place restore cost hslot
            split
            · exact Bounded.pure_le _ _
            · apply Bounded.bind_lift
              intro outPair hOut
              rcases outPair with ⟨out, outBack⟩
              dsimp only
              have hout := Counted.len_le_index_mut_range_to hOut
              apply Bounded.bind_lift
              intro k hk
              apply Bounded.bind_lift
              intro copyPair hCopy
              rcases copyPair with ⟨copyView, copyBack⟩
              dsimp only
              have hcopy := Counted.len_le_index_mut_range hCopy
              have hcopyBack := (Counted.len_index_mut_range hCopy).2.2
              apply Bounded.bind_sub (Bounded.copy_from_slice_dst core.marker.CopyU8 copyView _)
              · intro copied _ _
                apply Bounded.bind_lift
                intro k1 hk1
                apply Bounded.bind_lift
                intro k2 hk2
                apply Bounded.bind_lift
                intro copyPair2 hCopy2
                rcases copyPair2 with ⟨copyView2, copyBack2⟩
                dsimp only
                have hcopy2 := Counted.len_le_index_mut_range hCopy2
                have hcopyBack2 := (Counted.len_index_mut_range hCopy2).2.2
                rw [hcopyBack] at hcopy2
                apply Bounded.bind_sub (Bounded.copy_from_slice_dst core.marker.CopyU8 copyView2 _)
                · intro copied2 _ _
                  apply Bounded.bind_lift
                  intro k3 hk3
                  apply Bounded.bind_lift
                  intro copyPair3 hCopy3
                  rcases copyPair3 with ⟨copyView3, copyBack3⟩
                  dsimp only
                  have hcopy3 := Counted.len_le_index_mut_range_from hCopy3
                  have hcopyBack3 := (Counted.len_index_mut_range_from hCopy3).2
                  rw [hcopyBack2, hcopyBack] at hcopy3
                  apply Bounded.bind_sub (Bounded.copy_from_slice_dst core.marker.CopyU8 copyView3 _)
                  · intro copied3 _ _
                    apply Bounded.bind_lift
                    intro writePair hWrite
                    rcases writePair with ⟨writeView, writeBack⟩
                    dsimp only
                    have hwriteBack := (Counted.len_index_mut_range_from hWrite).2
                    apply Bounded.bind_sub (fictionet_proto_ip.Counted.icmp.write.work _ writeView)
                    · intro writeResult _ _
                      rcases writeResult with ⟨status, bytes⟩
                      dsimp only
                      cases status with
                      | Ok n =>
                        dsimp only
                        split
                        · apply Bounded.bind_lift
                          intro sealPair hSeal
                          rcases sealPair with ⟨sealView, sealBack⟩
                          dsimp only
                          have hSealLen := Counted.len_le_index_mut_range_from hSeal
                          rw [hwriteBack, hcopyBack3, hcopyBack2, hcopyBack] at hSealLen
                          have hSealSize : sealView.length ≤ host.icmp.size.val := by omega
                          apply Bounded.bind_sub (fictionet_proto_ip.Counted.icmp.seal6.work _ _ sealView)
                          · intro sealed _ _
                            rcases sealed with ⟨_, sealedBytes⟩
                            dsimp only
                            apply Bounded.bind_sub (fictionet_proto_ip.Counted.ipv6.write.work _ _)
                            · intro written _ _
                              rcases written with ⟨okFlag, writtenBytes⟩
                              dsimp only
                              split
                              · refine Bounded.mono (K := 100) (by bound_walk; bound_prep; all_goals decide)
                                  (by (try cost_norm); omega)
                              · exact Bounded.pure_le _ _
                            · (try cost_norm); omega
                          · (try cost_norm); omega
                        · exact Bounded.pure_le _ _
                      | Err _ => exact Bounded.pure_le _ _
                    · (try cost_norm); omega
                  · (try cost_norm); omega
                · (try cost_norm); omega
              · (try cost_norm); omega
        · (try cost_norm); omega
    · (try cost_norm); omega
  · omega

end fictionet_layer_ip.Counted
