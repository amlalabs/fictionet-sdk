import IpWork.Build
import IpWork.BuildAddrs
import IpWork.BuildGroupStorage
import IpWork.New

/-! # Initialization work from actual arena capacities

Each mutable storage interface has one upper bound on its returned
capacity. The fixed group arrays have independent constant bounds. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem Ip.build_capacity_work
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
  Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6) (groups4 : Slice Std.U32)
  (groups6 : Slice Std.U128) (N : Nat)
    (h0 : ∀ a s back, memoryMemoryInst.coreconvertAsMutSelf_Addresses4SliceCidr4Inst.as_mut a =
      ok (s, back) → (Slice.len s).val ≤ N)
    (h1 : ∀ a s back, memoryMemoryInst.coreconvertAsMutSelf_Addresses6SliceCidr6Inst.as_mut a =
      ok (s, back) → (Slice.len s).val ≤ N)
    (h2 : ∀ a s back, memoryMemoryInst.coreconvertAsMutSelf_Routes4SliceRoute4Inst.as_mut a =
      ok (s, back) → (Slice.len s).val ≤ N)
    (h3 : ∀ a s back, memoryMemoryInst.coreconvertAsMutSelf_Routes6SliceRoute6Inst.as_mut a =
      ok (s, back) → (Slice.len s).val ≤ N)
    (h4 : ∀ a s back, memoryMemoryInst.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst.as_mut a =
      ok (s, back) → (Slice.len s).val ≤ N)
    (h5 : ∀ a s back, memoryMemoryInst.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst.as_mut a =
      ok (s, back) → (Slice.len s).val ≤ N)
    (h6 : ∀ a s back, memoryMemoryInst.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut a =
      ok (s, back) → (Slice.len s).val ≤ N)
    (h7 : ∀ a s back, memoryMemoryInst.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut a =
      ok (s, back) → (Slice.len s).val ≤ N) :
    Bounded (Ip.build memoryMemoryInst config limits arenas addrs4 addrs6 groups4 groups6)
      (20 +
        (1 + config_valid.cost + memory.limits_valid.cost + memory.layout.cost + memory.Arenas.fit.cost + (3 + N) +
          (20 + 6 * N + icmp.Limit.new.cost + payload_limits.cost +
        fictionet_core.Counted.siphash.fold_key.cost) +
          (4 + N + limits.slots.val * (5 + limits.data_max.val))) +
        (3 + N + 2 * payload_limits.cost + Host.mtu6.cost) + (addrs4.length * (2 + addrs4.length * 2) + addrs6.length) +
        addrs4.length * (1 + (3 + N * (2 + N * 2))) + addrs6.length * 5 +
        groups4.length * (1 + (100 + multicast.is_reportable_group4.cost)) + groups6.length * (1 + (100 + multicast.is_reportable_group6.cost)) +
        1 + 2 * addrs6.length) := by
  have hNew := Ip.new.work memoryMemoryInst config limits arenas
    (h0 arenas.addresses4) (h1 arenas.addresses6) (h2 arenas.routes4) (h3 arenas.routes6)
    (h4 arenas.path_mtu4) (h5 arenas.path_mtu6) (h6 arenas.messages) (h7 arenas.slots)
  have hRefresh : Ip.configured.cost ≤ 3 + N + 2 * payload_limits.cost + Host.mtu6.cost := by
    unfold Ip.configured.cost payload_limits.cost Host.mtu6.cost
    omega
  have hRound0 : ∀ host x, Bounded (Host.add4 memoryMemoryInst host x) (3 + N * (2 + N * 2)) :=
    fun host x => Host.add4.work memoryMemoryInst host x N (h0 host.v4)
  have hRound1 := Host.add6.work memoryMemoryInst
  have hRound2 := Host.join_group4_storage_le memoryMemoryInst
  have hRound3 := Host.join_group6_storage_le memoryMemoryInst
  have composed := Ip.build_work_from_calls memoryMemoryInst config limits arenas addrs4 addrs6 groups4 groups6
    (1 + config_valid.cost + memory.limits_valid.cost + memory.layout.cost + memory.Arenas.fit.cost + (3 + N) + (20 + 6 * N + icmp.Limit.new.cost + payload_limits.cost +
        fictionet_core.Counted.siphash.fold_key.cost) + (4 + N + limits.slots.val * (5 + limits.data_max.val))) (3 + N * (2 + N * 2)) 4 (100 + multicast.is_reportable_group4.cost) (100 + multicast.is_reportable_group6.cost)
    hNew hRound0 hRound1 hRound2 hRound3
  apply Bounded.mono composed
  cost_norm
  scalar_tac

end fictionet_layer_ip.Counted
