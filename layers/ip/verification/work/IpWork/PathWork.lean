import IpWork.Loops.LowerPath
import FictionetLayerIp.Groups.Host_tick
import FictionetLayerIp.Groups.Host_too_big6
import FictionetLayerIpCounted.Ip_path_too_big

/-! # Work of fixed table update calls -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem v4.lower_path.work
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
  (destination : Std.U32) (t : fictionet_interface_datagrams.TooBig) :
    Bounded (v4.lower_path memoryMemoryInst host destination t)
      (20 + Host.lower_pmtu4.cost + Host.payload_max4.cost + routes.is_unicast4.cost) := by
  unfold v4.lower_path
  bound_done

theorem Ip.path_too_big.work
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
  (t : fictionet_interface_datagrams.TooBig) :
    Bounded (Ip.path_too_big memoryMemoryInst self now t)
      (2 + Host.tick.cost + Host.too_big6.cost + (20 + Host.lower_pmtu4.cost + Host.payload_max4.cost + routes.is_unicast4.cost)) := by
  unfold Ip.path_too_big
  bound_done

end fictionet_layer_ip.Counted
