module

public import FictionetLayerIp
public import Endpoints.Ipv6Id
import all Aeneas.Std.Core.Core
import all FictionetLayerIp.Groups.id6_Identifications
import all FictionetLayerIp.Groups.id6_Identifications_take

/-! # The IPv6 Identification counter

The one file that reads `id6::Identifications::take`. -/

public section

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerId6

/-- What `take` gives for a pair of addresses: the count so far from the pair's offset, and the counter one further. -/
structure Took (i : id6.Identifications) (source destination : U128) (identification : U32)
    (i' : id6.Identifications) : Prop where
  run : id6.Identifications.take i source destination = ok (identification, i')
  value : identification.bv = (EndpointsProofs.ipv6IdOffset i.key source destination).bv + i.taken.bv
  key : i'.key = i.key
  taken : i'.taken.bv = i.taken.bv + 1#32

theorem took (i : id6.Identifications) (source destination : U128) :
    ∃ identification i', Took i source destination identification i' :=
  ⟨core.num.U32.wrapping_add (EndpointsProofs.ipv6IdOffset i.key source destination) i.taken,
    { i with taken := core.num.U32.wrapping_add i.taken 1#u32 },
    by simp only [id6.Identifications.take, lift, EndpointsProofs.ipv6_id_offset_eq, bind_ok], rfl, rfl, rfl⟩

end IpLayerId6
