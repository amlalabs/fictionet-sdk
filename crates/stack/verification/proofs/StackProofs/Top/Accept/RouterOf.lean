import IpLayer.Top.Routes.Select4
import IpLayer.Top.Routes.Select6
import StackProofs.Acceptance.RoutesRight

/-! # What `routerOf` gives, as a function of the rows -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip fictionet_layer_ip.given IpLayerTop

set_option autoImplicit false

namespace StackAccept

/-- For IPv4: the route selected in the order in which they are tried, else the default gateway. -/
theorem routerOf_v4 (table : Routing) (tried : Usize) (dst : Std.Array U8 4#usize) (now : U64) :
    routerOf table tried (.V4 dst) now =
      ok ((selectRoute4 (triedOrder (·.prefix_len) tried.val (table.routes4.val.take table.routes4_len.val))
        (core.num.U32.from_be_bytes dst) now <|> if table.gateway4 = 0#u32 then none else some table.gateway4).map (·.val)) := by
  simp only [routerOf, lookup4_eq_selectRoute4, bind_ok, Array.val_to_slice]

/-- For IPv6 the same. -/
theorem routerOf_v6 (table : Routing) (tried : Usize) (dst : Std.Array U8 16#usize) (now : U64) :
    routerOf table tried (.V6 dst) now =
      ok ((selectRoute6 (triedOrder (·.prefix_len) tried.val (table.routes6.val.take table.routes6_len.val))
        (core.num.U128.from_be_bytes dst) now <|> if table.gateway6 = 0#u128 then none else some table.gateway6).map (·.val)) := by
  simp only [routerOf, lookup6_eq_selectRoute6, bind_ok, Array.val_to_slice]

end StackAccept
