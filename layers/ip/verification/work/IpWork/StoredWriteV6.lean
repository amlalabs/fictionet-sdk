import IpWork.FixedMessageFrame
import IpWork.RouteCalls
import IpWork.QueueSlotLength
import FictionetLayerIpCounted.v4_ICMP
import FictionetLayerIpCounted.v6_ICMP6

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
  (data : Array (Slice Std.U8) 3#usize) (room : Std.Usize) :
    Bounded (v6.send memoryMemoryInst host ends message data room)
      (5000 + 500 * (host.icmp.size.val + data.length) +
        40 * (host.v6_len.val + host.routes6_len.val)) := by
  unfold v6.send
  apply Bounded.bind_tick_sub
  · apply Bounded.bind_lift
    intro s hs
    dsimp only
    split
    · exact Bounded.pure_le _ _
    · apply Bounded.bind_lift
      intro s1 hs1
      dsimp only
      apply Bounded.bind_lift
      intro i3 hi3
      split
      · exact Bounded.pure_le _ _
      · apply Bounded.bind_lift
        intro s2 hs2
        dsimp only
        apply Bounded.bind_lift
        intro i6 hi6
        dsimp only
        apply Bounded.bind_lift
        intro i8 hi8
        split
        · exact Bounded.pure_le _ _
        · apply Bounded.bind_lift
          intro i9 hi9
          dsimp only
          apply Bounded.bind_lift
          intro i11 hi11
          dsimp only
          apply Bounded.bind_lift
          intro i13 hi13
          dsimp only
          apply Bounded.bind_lift
          intro length hlength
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
                    bound_done_split
              · bound_le
          · bound_le
  · omega

end fictionet_layer_ip.Counted
