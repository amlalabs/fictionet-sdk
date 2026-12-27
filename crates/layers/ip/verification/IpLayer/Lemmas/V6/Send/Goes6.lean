import IpLayer.Inv.IpInv
import IpLayer.Lemmas.V6.Send.HostSameCore

/-! # Where an owed IPv6 frame goes

`Goes6`: the frame is an IPv6 packet to `dst`, and its next hop is the one `hop6Of` gives by the router `gw`.
For the router of the settings that is `OwedFrameOk` (`Goes6.owed_ok`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

/-- The frame `f` is an IPv6 packet to `dst` that goes to the next hop by the router `gw`. -/
structure Goes6 (e6 : Addresses6) (gw dst : U128) (f : StackBoundary.Frame) : Prop where
  length_ge : 40 ≤ f.bytes.length
  version : byteAt f.bytes 0 / 16 = 6
  tos : f.tos = 0
  destination : v6Dst f.bytes = dst.val
  traffic_class : trafficClass6 f.bytes = 0
  next_hop : ∃ nh, hop6Of gw e6 dst = some nh ∧ f.nextHop = natBytes 16 nh.val

/-- The path of such a frame. -/
theorem Goes6.key {e6 : Addresses6} {gw dst : U128} {f : StackBoundary.Frame} (goes : Goes6 e6 gw dst f) :
    Whole.key6 f.bytes = ⟨true, natBytes 16 (v6Src f.bytes), natBytes 16 dst.val, 0⟩ := by
  unfold Whole.key6
  rw [source6_eq f.bytes goes.length_ge, destination6_eq f.bytes goes.length_ge, goes.destination,
    goes.traffic_class]

/-- Such a frame is no IPv4 message. -/
theorem Goes6.header4 {e6 : Addresses6} {gw dst : U128} {f : StackBoundary.Frame} (goes : Goes6 e6 gw dst f)
    (four : byteAt f.bytes 0 / 16 = 4) : OwedHeader4 f.bytes := by
  have := goes.version
  omega

/-- By the router of the settings, the frame is ready to go. -/
theorem Goes6.owed_ok {c : Config} {e6 : Addresses6} {dst : U128} {f : StackBoundary.Frame}
    (goes : Goes6 e6 c.gateway6 dst f) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128)
    (redir : Option (U32 × U32 × U8 × U32)) (fits : f.bytes.length ≤ c.mtu.val) :
    OwedFrameOk c e4 e6 g4 g6 redir f := by
  have six : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true :=
    decide_eq_true ⟨goes.length_ge, goes.version⟩
  unfold OwedFrameOk
  dsimp only
  refine ⟨fits, goes.tos, fun four => absurd (six.symm.trans four) (by decide), fun st paths => ?_⟩
  obtain ⟨nh, hop, next⟩ := goes.next_hop
  have first := firstHop6_of_hop6 c e4 e6 g4 g6 redir st paths (natBytes 16 (v6Src f.bytes)) dst 0
  rw [hop] at first
  simp only [six, ↓reduceIte, goes.key, next]
  exact first

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The next hop of a host without static routes. -/
theorem _root_.IpLayerSend.IpInv.next_hop6 {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config}
    {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (inv : IpInv mem c e4 e6 g4 g6 s q) (dst : U128) :
    Host.next_hop6 mem s.host dst =
      ok ((hop6Of c.gateway6 e6 dst).map fun y => .V6 (core.num.U128.to_be_bytes y)) := by
  obtain ⟨table, read, bound, same⟩ := inv.addr6
  obtain ⟨hop, ran, answer⟩ := ok_of_spec (next_hop6_spec mem s.host table read bound inv.routes6Empty dst)
  rw [ran, answer, same, ← inv.six.networks, inv.cfgEq]

end IpLayerV6
