import FictionetLayerIpCounted.Ip_configured

/-! # Work of refreshing the configuration

The storage callback exposes the table capacity; filling the table takes
one step for each element. All other calls have constant bounds. -/

open Aeneas Aeneas.Std Result Counted

namespace fictionet_layer_ip.Counted

theorem Ip.configured.work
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
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) {n : Nat}
  (hSize : ∀ s back,
    memoryMemoryInst.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst.as_mut self.host.pmtu4 =
      ok (s, back) → (Slice.len s).val ≤ n) :
    Bounded (Ip.configured memoryMemoryInst self)
      (3 + n + 2 * payload_limits.cost + Host.mtu6.cost) := by
  unfold Ip.configured
  bound_done

end fictionet_layer_ip.Counted
