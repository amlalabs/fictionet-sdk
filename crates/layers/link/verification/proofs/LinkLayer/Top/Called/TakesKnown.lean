import FictionetLayerLink.Groups.Link_takes_known
import LinkLayer.Effect.Discovery.ClaimOf
import LinkLayer.Lemmas.Arp.Place
import LinkLayer.Lemmas.Nd.Core.Query.Routers
import LinkLayer.Step.Called

/-! # A link that calls lead to always answers whether a lookup takes a known neighbour's place

A link no call leads to need not answer: `place_of` reads as many rows as the link says are used, and past the
eighth there is none. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

private theorem claim_returns (s : lm.State) (address : U128) :
    ∃ claim, discovery.Link.claim_of lm.mem s address .Multicast = ok claim := by
  obtain ⟨listed, router⟩ : ∃ listed, nd.Nd.is_router lm.mem s.nd address = ok listed := ⟨_, is_router_spec s.nd address⟩
  cases listed with
  | true => exact ⟨_, (LinkEffect.claim_of_effect ..).mpr (.router router)⟩
  | false => exact ⟨_, (LinkEffect.claim_of_effect ..).mpr (.send router nofun)⟩

private theorem takes_known6_returns (s : lm.State) (address : U128) :
    ∃ known, discovery.Link.takes_known6 lm.mem s address = ok known := by
  obtain ⟨place, placed⟩ := place_spec s.nd address
  obtain ⟨claim, claimed⟩ := claim_returns s address
  obtain ⟨victim, chosen⟩ := victim_spec s.nd claim
  rw [discovery.Link.takes_known6, cache_len_eq, Std.bind_ok, placed.run, Std.bind_ok]
  split
  · exact ⟨_, rfl⟩
  · rw [claimed, Std.bind_ok, chosen.run, Std.bind_ok]
    split
    · rename_i inside
      obtain ⟨row, read, _⟩ := Library.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice victim
        (by simpa [cache_slice_val] using inside))
      obtain ⟨_, resolved, _⟩ := resolved_spec s.nd row.address
      rw [mem_cache_ref, Std.bind_ok, read, Std.bind_ok, resolved, Std.bind_ok]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- **`takes_known` always answers**, on every link that calls lead to and for every next hop. -/
theorem LinkCalled.takes_known_returns {config : memory.Config} {defers : Prop} {s : lm.State}
    (called : LinkCalled config defers s) (hop : fictionet_core.addresses.Address) :
    ∃ known, Link.takes_known lm.mem s hop = ok known := by
  cases hop with
  | V4 octets =>
    obtain ⟨_, placed⟩ := neighbour_place called.ready.2.1 (core.num.U32.from_be_bytes octets)
    obtain ⟨_, free⟩ := place_for_spec s s.now .Ours
    simp only [Link.takes_known, lift, Std.bind_ok, placed.run, neighbours_len_eq, free.run, held_eq_spec]
    split <;> exact ⟨_, rfl⟩
  | V6 octets =>
    simp only [Link.takes_known, lift, Std.bind_ok]
    exact takes_known6_returns s _

#print axioms LinkCalled.takes_known_returns

end LinkLayerTop
