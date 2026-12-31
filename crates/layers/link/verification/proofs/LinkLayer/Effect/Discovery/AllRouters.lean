import Library
import FictionetLayerLink.Groups.discovery_Link_discovery
import FictionetProtoLink.Groups.ndp_kind_NEIGHBOR_ADVERTISEMENT
import FictionetProtoLink.Groups.ndp_kind_NEIGHBOR_SOLICITATION

/-! # Duplicate address detection on the all-routers group -/

open Aeneas Aeneas.Std Result fictionet_layer_link fictionet_proto_link

set_option autoImplicit false

namespace LinkEffect

/-- A router passes a valid advertisement to duplicate detection even when
the ordinary listener test says false. A solicitation from a unicast source
for the same tentative target leaves the link as it was after its timers
and expiry of queued anycast replies. A probe from the unspecified address
cannot pass the decoder at this destination (RFC 4861 section 7.1.1). -/
theorem all_routers_tentative {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s timed before : Link M A N O N6 R6 D6 Ow OU}
    {now : U64} (from_ : Std.Array U8 6#usize) {packet : Slice U8}
    {env : ndwire.Envelope} {heard : Bool} {view : ndwire.View} {read : ndwire.Read}
    {target : U128} {slot : Usize} {entries : Slice nd.Own} {entry : nd.Own}
    (router : mem.IS_ROUTER = ok true)
    (enabled : Link.ipv6_disabled mem s = ok false)
    (ip : ndwire.envelope packet = ok (some env))
    (group : env.destination = nd.ALL_ROUTERS)
    (remote : env.source ≠ 1#u128) (source : nd.is_multicast env.source = ok false)
    (tick : (if now ≥ s.due then discovery.Link.timers mem s now else ok s) = ok timed)
    (listens : nd.Nd.listens mem timed.nd env.destination = ok heard)
    (own : nd.Nd.owned mem timed.nd = ok view.own)
    (dests : mem.coreconvertAsRefSelf_Destinations6SliceDest6Inst.as_ref timed.nd.dests = ok view.dests)
    (cache : mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref timed.nd.cache = ok view.cache)
    (routers : mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref timed.nd.routers = ok view.routers)
    (decoded : ndwire.read_as packet env { view with role := .Router, max_mtu := timed.device_mtu } =
      ok (some read))
    (expire : (if timed.owed_len > 0#usize then discovery.Link.expire_anycast_owed mem timed now
      else ok timed) = ok before)
    (place : nd.Nd.own_place mem before.nd target = ok slot)
    (live : slot < before.nd.own_len)
    (table : mem.coreconvertAsRefSelf_OwnSliceOwnInst.as_ref before.nd.own = ok entries)
    (row : Slice.index_usize entries slot = ok entry)
    (testing : entry.state = .Tentative) :
    (Slice.index_usize packet env.start = ok ndp.kind.NEIGHBOR_ADVERTISEMENT →
      ∀ r sol override, read.header = .NeighborAdvertisement r sol override target →
        discovery.Link.discovery mem s now from_ packet =
          (do let after ← discovery.Link.found_duplicate mem before slot
              ok (true, after))) ∧
    (Slice.index_usize packet env.start = ok ndp.kind.NEIGHBOR_SOLICITATION →
      read.header = .NeighborSolicitation target → env.source ≠ 0#u128 →
        discovery.Link.discovery mem s now from_ packet = ok (true, before)) := by
  unfold discovery.Link.discovery
  simp only [enabled, ip, tick, router, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  constructor
  case' left =>
    intro kind r sol override header
    unfold ndp.kind.NEIGHBOR_ADVERTISEMENT at kind
  case' right =>
    intro kind header nonzero
    unfold ndp.kind.NEIGHBOR_SOLICITATION at kind
  all_goals
    rw [ite_eq_left group, kind, Std.bind_ok]
    conv_lhs => arg 1; arg 1; change ok true
    simp only [Std.bind_ok, uncurry_apply_pair, listens, source, Bool.or_true, remote,
      Bool.or_false, Bool.false_eq_true, not_true_eq_false, decide_false, ↓reduceIte,
      own, dests, cache, routers, decoded, expire, header]
  case left =>
    simp only [discovery.Link.advertised, place, live, ↓reduceIte, table, row, testing,
      Std.bind_ok, uncurry_apply_pair]
  case right =>
    simp only [discovery.Link.solicited, place, ne_of_lt live, ↓reduceIte, table,
      row, testing, nd.dad_on_ns, bne_iff_ne.mpr nonzero, Std.bind_ok, uncurry_apply_pair,
      Bool.false_eq_true]

end LinkEffect
