import IpWork.Loops.QueueFront
import FictionetLayerIpCounted.Host_tick
import FictionetLayerIpCounted.Host_settle_owed

/-! # Composition of queue scan work from the fixed reader bound -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem icmp.Icmp.drop_unfitting.work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : icmp.Icmp M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (pmtu6 : Slice Pmtu6)
  (link : Std.U32) (clock : (Std.U64 × Std.U64)) :
    Bounded (icmp.Icmp.drop_unfitting memoryMemoryInst self pmtu6 link clock)
      (1 + self.len.val * icmp.Icmp.dropRound) := by
  rcases clock with ⟨now, expiry_ms⟩
  unfold icmp.Icmp.drop_unfitting
  apply Bounded.bind_tick_sub
  · apply Bounded.bind_sub (icmp.Icmp.drop_unfitting_loop_rounds_le memoryMemoryInst self
      pmtu6 link now expiry_ms false)
    · intro x c h
      bound_done
    · omega
  · omega

theorem Host.settle_owed.work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64) :
    Bounded (Host.settle_owed memoryMemoryInst self now)
      (100 + self.icmp.len.val * icmp.Icmp.dropRound) := by
  unfold Host.settle_owed
  bound_done_split

end fictionet_layer_ip.Counted
