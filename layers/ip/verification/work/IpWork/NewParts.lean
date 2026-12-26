import FictionetLayerIpCounted.multicast_NO_GROUP4
import FictionetLayerIpCounted.memory_Layout
import FictionetLayerIpCounted.reasm_init_slots_loop
import IpWork.Loops.ReassemblyNew

/-! # Initialization work

Bounds are in terms of the capacities returned by the storage interface.
The layout supplies the slot count and room per slot. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem icmp.Icmp.new.work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6) (queue : Clause0_Messages) (bytes : Clause0_MessageBytes)
  (layout : memory.Layout) {n : Nat}
    (h0 : ∀ s back, memoryMemoryInst.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut queue =
      ok (s, back) → (Slice.len s).val ≤ n) :
    Bounded (icmp.Icmp.new memoryMemoryInst queue bytes layout)
      (3 + n) := by
  unfold icmp.Icmp.new
  bound_done

theorem Host.new.work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6) (config : Config) (v4 : Clause0_Addresses4)
  (v6 : Clause0_Addresses6) (rt4 : Clause0_Routes4) (rt6 : Clause0_Routes6)
  (owed : icmp.Icmp M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (path_mtus : (Clause0_PathMtu4 × Clause0_PathMtu6)) {n : Nat}
    (h0 : ∀ s back, memoryMemoryInst.coreconvertAsMutSelf_Addresses4SliceCidr4Inst.as_mut v4 =
      ok (s, back) → (Slice.len s).val ≤ n)
    (h1 : ∀ s back, memoryMemoryInst.coreconvertAsMutSelf_Addresses6SliceCidr6Inst.as_mut v6 =
      ok (s, back) → (Slice.len s).val ≤ n)
    (h2 : ∀ s back, memoryMemoryInst.coreconvertAsMutSelf_Routes4SliceRoute4Inst.as_mut rt4 =
      ok (s, back) → (Slice.len s).val ≤ n)
    (h3 : ∀ s back, memoryMemoryInst.coreconvertAsMutSelf_Routes6SliceRoute6Inst.as_mut rt6 =
      ok (s, back) → (Slice.len s).val ≤ n)
    (h4 : ∀ s back, memoryMemoryInst.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst.as_mut (path_mtus.1) =
      ok (s, back) → (Slice.len s).val ≤ n)
    (h5 : ∀ s back, memoryMemoryInst.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst.as_mut (path_mtus.2) =
      ok (s, back) → (Slice.len s).val ≤ n) :
    Bounded (Host.new memoryMemoryInst config v4 v6 rt4 rt6 owed path_mtus)
      (17 + 6 * n + icmp.Limit.new.cost + payload_limits.cost +
        fictionet_core.Counted.siphash.fold_key.cost) := by
  unfold Host.new
  bound_done

theorem reasm.init_slots_loop_rounds_le (slots : Slice reasm.Slot) (count j : Usize) :
    Bounded (reasm.init_slots_loop slots count j) (count.val - j.val) := by
  generalize hk : count.val - j.val = k
  induction k using Nat.strong_induction_on generalizing slots j with
  | _ k ih =>
    subst hk
    rw [reasm.init_slots_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j count (by scalar_tac)
      have IH : ∀ s, Bounded (reasm.init_slots_loop s count nxt) (count.val - nxt.val) :=
        fun s => ih _ (by scalar_tac) s nxt rfl
      clear ih
      bound_done
    · bound_done

theorem reasm.init_slots.work (slots : Slice reasm.Slot) (count : Usize) :
    Bounded (reasm.init_slots slots count) (2 + slots.length + count.val) := by
  have hLoop := fun s => reasm.init_slots_loop_rounds_le s count 0#usize
  unfold reasm.init_slots
  bound_walk
  all_goals
    simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at *
    scalar_tac

theorem reasm.Reassembly.new.work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6) (octets : Clause0_Reassembly) (slots : Clause0_Slots)
  (layout : memory.Layout) {n : Nat}
    (h0 : ∀ s back, memoryMemoryInst.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut slots =
      ok (s, back) → (Slice.len s).val ≤ n) :
    Bounded (reasm.Reassembly.new memoryMemoryInst octets slots layout)
      (4 + n + layout.slots.val * (5 + layout.data_max.val)) := by
  unfold reasm.Reassembly.new
  bound_walk
  bound_prep
  all_goals
    have hmul : layout.slots.val * (5 + layout.data_max.val) =
        layout.slots.val * (4 + layout.data_max.val) + layout.slots.val := by
      rw [show 5 + layout.data_max.val = (4 + layout.data_max.val) + 1 by omega, Nat.mul_add, Nat.mul_one]
    simp only [Slice.len_val, show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at *
    scalar_tac

end fictionet_layer_ip.Counted
