import StackProofs.Top.Glue.PollUdpPublicResolvingSourcePullAllState

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
variable {n : Usize} {history final : PublicSourceHistory} {u out : Udp UM U P Rows Addr}
variable {answers : List (layer.Pulled Ab)} {lefts : List PublicSourcePullLeft}

/-- Every entry queued before went exactly one way. -/
theorem PublicSourcePullTotals.fate
    (totals : PublicSourcePullTotals mem history u answers lefts final out)
    (initial : history.OnState mem c₀ facts₀ n u) {e : PublicSourceEntry} (queued : e ∈ history.entries) :
    PublicSourcePullFate history final lefts e := by
  obtain ⟨_, _, _, st⟩ := initial
  by_cases gone : e.pos < publicSourceLeftCount lefts e.slot
  · have turn := List.getElem?_eq_getElem (show e.pos < (publicSourceLeftAt lefts e.slot).length from gone)
    exact .left _ turn ((totals.order _ _ _ turn).trans (publicSourceOccAt_of_mem st.body.ordered queued))
  · have le := Nat.le_of_not_lt gone
    have member : (e.at_ (e.pos - publicSourceLeftCount lefts e.slot)).place ∈ final.entries.map (·.place) := by
      rw [totals.entries]
      refine List.mem_map_of_mem (mem_publicSourceAfterDrops.mpr ?_)
      rw [PublicSourceEntry.at_pos, PublicSourceEntry.at_slot, PublicSourceEntry.at_at, Nat.sub_add_cancel le,
        e.at_self]
      exact queued
    obtain ⟨e', here, same_⟩ := List.mem_map.mp member
    have occ : e'.occ = e.occ := (congrArg Prod.fst same_).trans (e.at_occ _)
    have pos : e'.pos = e.pos - publicSourceLeftCount lefts e.slot := (congrArg Prod.snd same_).trans (e.at_pos _)
    refine .kept e' here occ (by omega) fun first => ?_
    rw [totals.lookups]
    exact ite_eq_left (by omega)

#print axioms PublicSourcePullTotals.fate

end StackGlue.Poll
