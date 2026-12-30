import IpWork.FixedMessageWork
import IpWork.RouteCalls
import IpWork.QueueSlotLength
import FictionetLayerIpCounted.v4_ICMP
import FictionetLayerIpCounted.v4_send
import IpWork.SendCalls
import IpWork.TableViews

/-! # Work of storage-backed fixed writes

The successful slot view has the configured size. Its subview and
back-function length facts bound all copying and folding costs. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem v4.reply_to.work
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
  (ends : (Std.U32 × Std.U32)) (hop : fictionet_core.addresses.Address) (message : fictionet_proto_ip.icmp.Message)
  (data : Slice Std.U8) :
    Bounded (v4.reply_to memoryMemoryInst host ends hop message data)
      (4900 + 500 * (host.icmp.size.val + data.length)) := by
  rcases ends with ⟨source, destination⟩
  unfold v4.reply_to
  apply Bounded.bind_tick_sub
  · apply Bounded.bind_lift
    intro header hheader
    apply Bounded.bind_lift
    intro length hlength
    refine Bounded.bind_sub (Host.payload_max4.work memoryMemoryInst host destination) (fun most _ _ => ?_)
      (by cost_norm; omega)
    apply Bounded.bind_lift
    intro path _
    dsimp only
    apply Bounded.bind_lift
    intro whole _
    refine Bounded.bind_sub (K₁ := 0) (by bound_done) (fun piece _ _ => ?_) (Nat.zero_le _)
    refine Bounded.bind_sub (Host.identification_lifetime.bounded memoryMemoryInst host)
      (fun _ _ _ => ?_) (by cost_norm; omega)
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
          intro copyPair hCopyView
          rcases copyPair with ⟨copyView, copyBack⟩
          dsimp only
          have hcopyBack := (Counted.len_index_mut_range_from hCopyView).2
          apply Bounded.bind_sub (Bounded.copy_from_slice core.marker.CopyU8 copyView data)
          · intro copied _ _
            apply Bounded.bind_lift
            intro writePair hWriteView
            rcases writePair with ⟨writeView, writeBack⟩
            dsimp only
            have hwriteBack := (Counted.len_index_mut_range_from hWriteView).2
            apply Bounded.bind_sub (fictionet_proto_ip.Counted.icmp.write.work _ writeView)
            · intro writeResult _ _
              rcases writeResult with ⟨status, bytes⟩
              dsimp only
              apply Bounded.bind_sub (K₁ := 0)
              · cases status with
                | Ok n =>
                  dsimp only
                  apply Bounded.bind (K₁ := 0) (K₂ := 0)
                  · split <;> exact Bounded.pure _
                  · intro b
                    exact Bounded.pure _
                | Err _ => exact Bounded.pure _
              · intro finalPair _ _
                rcases finalPair with ⟨flag, finalBytes⟩
                dsimp only
                split
                · apply Bounded.bind_lift
                  intro sealPair hSealView
                  rcases sealPair with ⟨sealView, sealBack⟩
                  dsimp only
                  have hSealLen := Counted.len_le_index_mut_range_from hSealView
                  rw [hwriteBack, hcopyBack] at hSealLen
                  have hSealSize : sealView.length ≤ host.icmp.size.val := by omega
                  apply Bounded.bind_sub (fictionet_proto_ip.Counted.icmp.seal4.work sealView)
                  · intro sealed _ _
                    rcases sealed with ⟨_, sealedBytes⟩
                    refine Bounded.bind_sub (id4.Identifications.take.bounded _ _ _ _ _)
                      (fun ⟨_, _⟩ _ _ => ?_) (by cost_norm; omega)
                    dsimp only
                    apply Bounded.bind_sub (fictionet_proto_ip.Counted.ipv4.write.work _ _)
                    · intro written _ _
                      rcases written with ⟨okFlag, writtenBytes⟩
                      dsimp only
                      split
                      · apply Bounded.bind_sub (icmp.Icmp.push_fragmented.bounded _ _ _ _ _ _)
                        · intro final _ _
                          exact Bounded.pure_le _ _
                        · try cost_norm
                          omega
                      · exact Bounded.pure_le _ _
                    · (try cost_norm); omega
                  · (try cost_norm); omega
                · exact Bounded.pure_le _ _
              · (try cost_norm); omega
            · (try cost_norm); omega
          · (try cost_norm); omega
    · try cost_norm
      omega
  · omega

theorem v4.send.work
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
  (ends : (Std.U32 × Std.U32)) (message : fictionet_proto_ip.icmp.Message)
  (data : Slice Std.U8) :
    Bounded (v4.send memoryMemoryInst host ends message data)
      (5000 + 500 * (host.icmp.size.val + data.length) +
        40 * (host.v4_len.val + host.routes4_len.val)) := by
  unfold v4.send
  bound_done_split

end fictionet_layer_ip.Counted
