import IpLayer.Inv.IpInv
import IpLayer.Lemmas.Pmtu6Records
import IpLayer.Step.PathReport6

/-! # The least an IPv6 path is taken to carry

No estimate falls below the MTU every IPv6 link has (RFC 8201 4), if the interface sends as much. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem path6_floor {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (pmtu : Pmtu6Related mem s.host q.pmtu6Slots c.mtu.val q.aged q.paths.paths) (pmax : PayloadMax c e4 e6 g4 g6 s q)
    {path : PathKey} (six : path.ipv6 = true) :
    min c.mtu.val 1280 ≤ q.paths.estimate (q.cfg6 (hostOf c e4 e6 g4 g6)) path := by
  obtain ⟨_, _, _, records, bounds⟩ := pmtu
  exact (IpLayerPmtu.estimate_bounds_effective _ pmax.mtu6_floor pmax.mtu6_le
    (records ▸ IpLayerPmtu.shape_of_table (IpLayerPathReport.tableOk_held6 bounds)) six).1

#print axioms path6_floor

end IpLayerTop
