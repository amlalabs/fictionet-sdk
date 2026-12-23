import FictionetLayerLink

/-! # The sizes of a link's tables, the one place proofs read them

Each answers the number of places its table has in the link's memory, and
reads no other part of the link. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type _} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

theorem neighbours_len_of {s : Link M A N O N6 R6 D6 Ow OU} {places : Slice Neighbour}
    (read : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok places) :
    Link.neighbours_len mem s = ok places.len := by
  simp only [Link.neighbours_len, read, Std.bind_ok]

theorem neighbours_len_same {s t : Link M A N O N6 R6 D6 Ow OU}
    (same : s.neighbours = t.neighbours) :
    Link.neighbours_len mem s = Link.neighbours_len mem t := by
  simp only [Link.neighbours_len, same]

theorem up_capacity_of {s : Link M A N O N6 R6 D6 Ow OU} {places : Slice OwedUp}
    (read : mem.coreconvertAsRefSelf_OwedUpSliceOwedUpInst.as_ref s.owed_up = ok places) :
    Link.up_capacity mem s = ok places.len := by
  simp only [Link.up_capacity, read, Std.bind_ok]

theorem up_capacity_same {s t : Link M A N O N6 R6 D6 Ow OU} (same : s.owed_up = t.owed_up) :
    Link.up_capacity mem s = Link.up_capacity mem t := by
  simp only [Link.up_capacity, same]

theorem cache_len_of {n : nd.Nd M A N O N6 R6 D6 Ow OU} {places : Slice nd.Neighbour6}
    (read : mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref n.cache = ok places) :
    nd.Nd.cache_len mem n = ok places.len := by
  simp only [nd.Nd.cache_len, read, Std.bind_ok]

theorem routers_len_of {n : nd.Nd M A N O N6 R6 D6 Ow OU} {places : Slice nd.Router6}
    (read : mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref n.routers = ok places) :
    nd.Nd.routers_len mem n = ok places.len := by
  simp only [nd.Nd.routers_len, read, Std.bind_ok]

end LinkEffect
