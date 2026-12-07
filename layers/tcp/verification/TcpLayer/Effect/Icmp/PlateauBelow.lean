import FictionetLayerTcp.Groups.icmp_plateau_below

/-! The IPv4 path MTU plateau selected below a quoted total length. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

namespace TcpEffect

def plateauBelow (mtu : U64) : U32 :=
  if mtu > 17914#u64 then 17914#u32
  else if mtu > 8166#u64 then 8166#u32
  else if mtu > 4352#u64 then 4352#u32
  else if mtu > 2002#u64 then 2002#u32
  else if mtu > 1492#u64 then 1492#u32
  else if mtu > 1006#u64 then 1006#u32
  else if mtu > 508#u64 then 508#u32
  else if mtu > 296#u64 then 296#u32
  else icmp.MTU_MIN_V4

theorem plateau_below_eq (mtu : U64) :
    icmp.plateau_below mtu = ok (plateauBelow mtu) := by
  unfold icmp.plateau_below plateauBelow
  repeat first | rfl | split

end TcpEffect
