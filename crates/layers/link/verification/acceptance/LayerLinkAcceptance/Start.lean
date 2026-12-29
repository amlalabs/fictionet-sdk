import LayerLinkAcceptance.HostStarts
import LinkLayer.Effect.New
import LinkLayer.Effect.Constants
import LinkLayer.Effect.NdNew
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Top.Nd.Bridge

/-! # The link `Link::new` builds at the default configuration

It is on Ethernet, on the memory of a program with an allocator (`starts`). `Started` is what a test reads of
it. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open _root_.Link.Calls (LinkMemory)

namespace LinkLayerAcceptance

/-- What a test reads of a new Ethernet link. -/
structure Started (s : LinkMemory.owned.State) : Prop where
  medium : s.medium = .Ethernet
  receive_limit : s.receive_limit = core.num.Usize.MAX
  device_mtu : s.device_mtu = MTU
  address : s.address = defaultMac
  addresses_len : s.addresses_len = 0#usize
  broadcasts_len : s.broadcasts_len = 0#usize
  neighbours : LinkMemory.rows s = List.replicate 8 NO_NEIGHBOUR
  hint : s.neighbour_hint = NeighbourHint.EMPTY
  own_len : s.nd.own_len = 0#usize
  now : s.now = 0#u64
  keep_ms : s.keep_ms = KEEP_MS
  owed_up_len : s.owed_up_len = 0#usize
  upward_notices : s.upward_notices = memory.Config.DEFAULT.upward_notices
  dad_transmits : s.nd.dad_transmits = nd.DUP_ADDR_DETECT_TRANSMITS

/-- The constructor builds such a link. -/
theorem started : ∃ s₀, Link.new LinkMemory.owned.mem memory.Config.DEFAULT ownedArenas .Ethernet defaultMac defaultSources MTU =
    ok (some s₀) ∧ Started s₀ := by
  obtain ⟨s₀, made⟩ := starts
  refine ⟨s₀, made, ?_⟩
  cases LinkEffect.link_new_to_run LinkMemory.owned.mem _ _ _ _ _ _ _ made with
  | created _ _ _ _ _ _ ndCall nbMut nbFill _ _ fields =>
    obtain ⟨w, run⟩ := LinkEffect.nd_new_to_run LinkMemory.owned.mem _ _ _ _ _ _ _ _ ndCall
    obtain ⟨rows, ran, -, value⟩ := LinkStationSend.ok_of_spec
      (core.slice.Slice.fill.spec Neighbour.Insts.CoreCloneClone ownedArenas.neighbours.slice
        NO_NEIGHBOUR (LinkLayerState.nb_clone_eq _))
    change ok (ownedArenas.neighbours.slice, fun rows => alloc.vec.Vec.mk rows) = _ at nbMut
    cases Result.ok_injective nbMut
    rw [ran] at nbFill
    cases Result.ok_injective nbFill
    exact {
      medium := fields.mediumEq
      receive_limit := fields.receiveLimitEq
      device_mtu := fields.deviceMtuEq
      address := fields.addressEq
      addresses_len := fields.addressesLenEq
      broadcasts_len := fields.broadcastsLenEq
      neighbours := by rw [LinkMemory.rows, fields.neighboursEq]; exact value
      hint := fields.neighbourHintEq
      own_len := by rw [fields.ndEq]; exact run.ownLenEq
      now := fields.nowEq
      keep_ms := fields.keepMsEq
      owed_up_len := fields.owedUpLenEq
      upward_notices := LinkEffect.link_new_upward_notices LinkMemory.owned.mem _ _ _ _ _ _ _ made
      dad_transmits := by rw [fields.ndEq]; exact run.dadTransmitsEq }

end LinkLayerAcceptance
