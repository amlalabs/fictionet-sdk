import IpLayer.Top.Routed.At
import IpLayer.Top.Routes.SameRows

/-! # A router chosen from IP's IPv6 routes is one of the record

IP reads the routes in the order it tries them, the record's rule for IPv6 in any order. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip FictionetSpec.Ip.Host FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerTop

theorem RoutedAt.longest6 {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} (at_ : RoutedAt mem c₀ h s st)
    {router : Option U128} {now : Nat} (selected : ∀ gw, router = some gw →
      ∃ dst, LongestPrefixRoute6 (h.routes6.map toSpecRoute6) dst now (some gw.bv)) :
    ∀ gw, router = some gw → ∃ dst, LongestPrefixRoute6 (st.routes6.map toSpecRoute6) dst now (some gw.bv) :=
  fun gw some_ => (at_.routes6 ▸ selected gw some_).imp fun _ => longest6_set

end IpLayerTop
