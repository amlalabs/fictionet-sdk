import FictionetLayerIpCounted.memory_Limits
import IpLayer.Effect.MemoryLayout
import IpWork.NewParts
import FictionetLayerIpCounted.Ip_new
import FictionetLayerIpCounted.memory_limits_valid
import FictionetLayerIpCounted.memory_reassembles

/-! # Work of creating an IP layer

The bound reads one upper bound for arena capacities and the configured
slot count and data room, after the checks of the settings
(`config_valid`) and of the limits (`limits_valid`). It covers clearing both tables and marker arrays. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem Ip.new.work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6) (config : Config) (limits : memory.Limits)
  (arenas : memory.Arenas M Clause0_Addresses4 Clause0_Addresses6
  Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly
  Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) {n : Nat}
    (h0 : ∀ s back, memoryMemoryInst.coreconvertAsMutSelf_Addresses4SliceCidr4Inst.as_mut arenas.addresses4 =
      ok (s, back) → (Slice.len s).val ≤ n)
    (h1 : ∀ s back, memoryMemoryInst.coreconvertAsMutSelf_Addresses6SliceCidr6Inst.as_mut arenas.addresses6 =
      ok (s, back) → (Slice.len s).val ≤ n)
    (h2 : ∀ s back, memoryMemoryInst.coreconvertAsMutSelf_Routes4SliceRoute4Inst.as_mut arenas.routes4 =
      ok (s, back) → (Slice.len s).val ≤ n)
    (h3 : ∀ s back, memoryMemoryInst.coreconvertAsMutSelf_Routes6SliceRoute6Inst.as_mut arenas.routes6 =
      ok (s, back) → (Slice.len s).val ≤ n)
    (h4 : ∀ s back, memoryMemoryInst.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst.as_mut arenas.path_mtu4 =
      ok (s, back) → (Slice.len s).val ≤ n)
    (h5 : ∀ s back, memoryMemoryInst.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst.as_mut arenas.path_mtu6 =
      ok (s, back) → (Slice.len s).val ≤ n)
    (h6 : ∀ s back, memoryMemoryInst.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut arenas.messages =
      ok (s, back) → (Slice.len s).val ≤ n)
    (h7 : ∀ s back, memoryMemoryInst.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut arenas.slots =
      ok (s, back) → (Slice.len s).val ≤ n) :
    Bounded (Ip.new memoryMemoryInst config limits arenas)
      (1 + config_valid.cost + memory.limits_valid.cost + memory.layout.cost + memory.Arenas.fit.cost + (3 + n) +
        (20 + 6 * n + icmp.Limit.new.cost + payload_limits.cost +
        fictionet_core.Counted.siphash.fold_key.cost) +
        (4 + n + limits.slots.val * (5 + limits.data_max.val))) := by
  have hIcmp : ∀ l, Bounded (icmp.Icmp.new memoryMemoryInst arenas.messages
      arenas.message_bytes l) (3 + n) :=
    fun l => icmp.Icmp.new.work memoryMemoryInst arenas.messages arenas.message_bytes l h6
  have hHost : ∀ owed, Bounded (Host.new memoryMemoryInst config arenas.addresses4
      arenas.addresses6 arenas.routes4 arenas.routes6 owed (arenas.path_mtu4, arenas.path_mtu6))
      (20 + 6 * n + icmp.Limit.new.cost + payload_limits.cost +
        fictionet_core.Counted.siphash.fold_key.cost) :=
    fun owed => Host.new.work memoryMemoryInst config arenas.addresses4 arenas.addresses6
      arenas.routes4 arenas.routes6 owed (arenas.path_mtu4, arenas.path_mtu6) h0 h1 h2 h3 h4 h5
  have hProduct : ∀ l c, (memory.layout limits).run = ok (l, c) →
      l.slots.val * (5 + l.data_max.val) ≤ limits.slots.val * (5 + limits.data_max.val) := by
    intro l c h
    have native := (memory.layout.erase limits l).2 ⟨c, h⟩
    obtain ⟨_, rel⟩ := IpEffect.layout_to_run limits l native
    have hcap : (IpEffect.cappedDataMax limits).val ≤ limits.data_max.val := by
      unfold IpEffect.cappedDataMax
      split <;> scalar_tac
    have hdata : l.data_max.val ≤ limits.data_max.val := by
      rw [rel.data_max_val]
      exact (Nat.div_mul_le_self _ _).trans hcap
    rw [rel.slotsEq]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold Ip.new
  bound_done

end fictionet_layer_ip.Counted
