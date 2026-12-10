import FictionetStack.Groups.Stack_configure_loop0
import CoreProofs.Lemmas.Loop.Admissible
import Library

/-! # `Stack::configure`'s withdrawal loop, by what it calls on the link

The loop of `Stack::configure` that withdraws the link's own IPv6 addresses
missing from the configuration (`configure_loop3`) changes the link by
`Link::request` with `Withdraw` alone. So a property of the link that each
such call keeps holds of the link the loop answers. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- The link as the stack holds it. -/
abbrev StackLink :=
  fictionet_layer_link.Link fictionet_layer_link.memory.Arrays (Array U32 4#usize)
    (Array fictionet_layer_link.Neighbour 8#usize) (Array fictionet_layer_link.nd.Own 4#usize)
    (Array fictionet_layer_link.nd.Neighbour6 8#usize) (Array fictionet_layer_link.nd.Router6 2#usize)
    (Array fictionet_layer_link.nd.Dest6 8#usize) (Array fictionet_layer_link.Owed 8#usize)
    (Array fictionet_layer_link.OwedUp 32#usize)

/-- The fields of `link`, as `configure_loop3` answers them. -/
def loop3Fields (link : StackLink) :=
  (link.medium, link.receive_limit, link.device_mtu, link.address,
    link.addresses, link.addresses_len, link.ipv4_broadcasts,
    link.broadcasts_capacity, link.broadcasts_len, link.neighbours,
    link.neighbours_used, link.neighbour_hint, link.keep_ms,
    link.unreachable_ms, link.nd.own, link.nd.own_len, link.nd.cache,
    link.nd.routers, link.nd.base_reachable_ms, link.nd.reachable_ms,
    link.nd.retrans_ms, link.nd.cur_hop_limit, link.nd.link_mtu,
    link.nd.dad_transmits, link.nd.solicitations, link.nd.solicit_at,
    link.nd.random, link.nd.nonces, link.nd.generation, link.nd.dests,
    link.nd.enabled, link.nd.enabled_at, link.nd.rs_delay, link.nd.last_rs,
    link.nd.ns_unheld, link.nd.dest_next, link.owed, link.owed_start,
    link.owed_len, link.owed_up, link.owed_up_start, link.owed_up_len,
    link.upward_notices, link.now, link.due, link.arp_due,
    link.deferred, link.last_deferral, link.prior_deferral)

/-- A property of the link that every `request(now, Withdraw _)` keeps
holds of the link `configure_loop3` answers. -/
theorem configure_loop3_keeps (addrs6 : Array fictionet_layer_ip.Cidr6 8#usize) (now : U64)
    (len6 : Usize) (P : StackLink → Prop)
    (step : ∀ (link : StackLink) (a : U128) link', P link →
      fictionet_layer_link.discovery.Link.request
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        link now (fictionet_interface_packets.AddressRequest.Withdraw a) = ok link' → P link') :
    ∀ (link : StackLink) (at_ : Usize) res, Stack.configure_loop3 addrs6 now len6 link at_ = ok res →
      P link → ∃ link', P link' ∧ res = loop3Fields link' := by
  apply Stack.configure_loop3.fixpoint_induct
    (motive := fun f => ∀ (link : StackLink) (at_ : Usize) res, f link at_ = ok res →
      P link → ∃ link', P link' ∧ res = loop3Fields link')
  · exact Loop.answers_admissible2 (fun (link : StackLink) (_ : Usize) res =>
      P link → ∃ link', P link' ∧ res = loop3Fields link')
  · intro f ih link at_ res run held
    dsimp only at run
    split at run
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨at1, -, run⟩ := Library.bind_ok_inv run
        exact ih link at1 res run held
      · obtain ⟨link1, withdrawn, run⟩ := Library.bind_ok_inv run
        exact ih link1 at_ res run (step link _ link1 held withdrawn)
    · cases Library.ok_inj run
      exact ⟨link, held, rfl⟩

end StackEffect
