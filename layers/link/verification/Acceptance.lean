import RfcAcceptance
import LinkStationSend
import LinkNdHostRfc

/-! # RFC acceptance: the link layer

The top theorems of `layers/link`, each checked against the link spec
(`rfc/link`). The examples are `rfc/link`'s own: station X (`xMac`,
`xIp`). See `core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open Link.Examples

namespace LinkLayerAcceptance

/-- The link's memory of arrays (`memory::Arrays`): the default layout. -/
abbrev Mem := memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayOwed8

/-- The link over that memory. -/
abbrev ArrayLink := Link memory.Arrays (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
  (Std.Array nd.Own 4#usize) (Std.Array nd.Neighbour6 8#usize) (Std.Array nd.Router6 2#usize)
  (Std.Array Owed 8#usize)

/-- The link as station X: Ethernet at `xMac` (2:0:0:0:0:1), every arena
empty, Neighbor Discovery at its defaults. -/
def x : ArrayLink :=
  { medium := .Ethernet
    address := Std.Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]
    addresses := Std.Array.repeat 4#usize 0#u32
    addresses_len := 0#usize
    neighbours := Std.Array.repeat 8#usize NO_NEIGHBOUR
    keep_ms := 60000#u64
    nd :=
      { own := Std.Array.repeat 4#usize nd.NO_OWN
        own_len := 0#usize
        cache := Std.Array.repeat 8#usize nd.NO_NEIGHBOUR6
        routers := Std.Array.repeat 2#usize nd.NO_ROUTER6
        base_reachable_ms := 30000#u64
        reachable_ms := 30000#u64
        retrans_ms := 1000#u64
        cur_hop_limit := 0#u8
        link_mtu := 1500#u32
        dad_transmits := 1#u8
        loopback := .No
        solicitations := 0#u8
        solicit_at := core.num.U64.MAX
        seed := 1#u64
        generation := 0#u64
        dests := Std.Array.repeat 8#usize nd.NO_DEST6
        enabled := .No
        enabled_at := 0#u64
        rs_delay := 0#u64
        last_rs := .Never
        ns_unheld := .Never
        dest_next := 0#usize }
    owed := Std.Array.repeat 8#usize NOTHING_OWED
    owed_start := 0#usize
    owed_len := 0#usize
    owed_up := Std.Array.repeat 16#usize NOTHING_UP
    owed_up_start := 0#usize
    owed_up_len := 0#usize
    now := 0#u64
    due := core.num.U64.MAX
    unheld_since := .Never
    arp_due := core.num.U64.MAX }

/-- The cache station X's neighbour arena holds. -/
def xCache : Slice Neighbour := Slice.from (Std.Array.repeat 8#usize NO_NEIGHBOUR).val (by scalar_tac)

theorem x_cache_view :
    Mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref x.neighbours = ok xCache := rfl

/-- The limited broadcast address, 255.255.255.255. -/
def allOnes : Std.Array U8 4#usize := Std.Array.make 4#usize [255#u8, 255#u8, 255#u8, 255#u8]

/-- IP's unit to the limited broadcast address. -/
def toAll : fictionet_interface_packets.Frame Std.U32 :=
  { next_hop := .V4 allOnes, bytes := 46#u32, tos := 0#u8 }

/-- A buffer of 60 zero octets: the header's 14 and a 46-octet datagram. -/
def buffer : Slice U8 := Slice.from (List.replicate 60 0#u8) (by simp only [List.length_replicate]; scalar_tac)

/-- Station X as RFC 826 sees it. -/
def xStation : Link.Arp.Station := ⟨Link.Arp.hrdEthernet, xMac.toList, [(Link.Eth.etherTypeIPv4, xIp)]⟩

theorem x_header : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem x toAll =
    ok (.Now ⟨HEADER, (), MIN_FRAME⟩) := by
  rw [LinkStationSend.header_eth _ _ _ allOnes rfl rfl]
  rw [LinkStationSend.destination_broadcast _ _ _ rfl]
  simp [toAll, MTU, core.option.Option.is_some]

theorem x_cache : ∀ n ∈ xCache.val, n.kept = .Resolved → x.now.val < n.until.val →
    ∀ b : Std.Array U8 4#usize, core.num.U32.from_be_bytes b = n.address →
      (⟨Link.Eth.etherTypeIPv4, b.val.map Link.ofWire, n.link.val.map Link.ofWire⟩ : Link.Arp.Entry) ∈
        ([] : Link.Arp.Table) := by
  intro n hn h0
  change n ∈ List.replicate 8 NO_NEIGHBOUR at hn
  obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
  simp [NO_NEIGHBOUR] at h0

#rfc_acceptance LinkStationSend.wrap_sends
  (witness := ⟨memory.Arrays, _, _, _, _, _, _, Mem, x, xCache, x_cache_view, 0#u64, toAll, allOnes,
    buffer, xStation, [], ⟨HEADER, (), MIN_FRAME⟩, rfl, rfl, x_header,
    by simp [buffer, HEADER], by simp [buffer], rfl, rfl, by decide, x_cache, trivial⟩)
  (mutant Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap :=
    fun {M A N O N6 R6 W} _ s _ _ out => ok (s, out))
  (refutes := fun claim => by
    obtain ⟨out', e, -, -, -, -, -, dst, src, -, how, -, ⟨-, -, -, -, -, -, pad, -, hwire⟩, -⟩ :=
      claim Mem x xCache x_cache_view 0#u64 toAll allOnes buffer xStation [] ⟨HEADER, (), MIN_FRAME⟩ rfl rfl x_header
        (by simp [buffer, HEADER]) (by simp [buffer]) rfl rfl (by decide) x_cache
    simp only [ok.injEq, Prod.mk.injEq, true_and] at e
    subst e
    have h6 := congrArg (List.take 6) hwire
    simp [buffer, Link.Eth.header] at h6
    rcases how with ⟨en, hen, -⟩ | ⟨-, rfl⟩ | ⟨a, b, c, d, hab, h14, -⟩
    · simp at hen
    · revert h6; decide
    · simp only [allOnes, Std.Array.make, Std.Array.from_val, List.map_cons, List.map_nil, List.cons.injEq] at hab
      rw [← hab.1] at h14
      revert h14; decide)
  (pin := 9533720637051972586)

end LinkLayerAcceptance

/-! # RFC acceptance: the link layer's Neighbor Discovery

The top theorems of `LinkNdHostRfc`, each checked against `rfc/link`'s
`LinkNdHost` (RFC 4861, RFC 4862). Each mutant gives an answer the spec
rules out on one input: a solicitation or advertisement that teaches
nothing, an advertisement that leaves an INCOMPLETE entry as it was, a
first packet that starts no resolution, an answer to the unspecified
source sent back to it, a test that never ends or never finds a
duplicate. See `core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_layer_link

namespace LinkNdAcceptance

/-- The link-layer address 02-00-00-00-00-02. -/
def peer : Array U8 6#usize := Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 2#u8]

/-- An INCOMPLETE entry of a host. -/
def waiting : nd.Entry := ⟨.Incomplete, Array.repeat 6#usize 0#u8, .No⟩

#rfc_acceptance LinkNdHostRfc.ns_learn_rfc
  (witness := ⟨2#u128, some peer, none, trivial⟩)
  (mutant nd.ns_learn := fun _ _ e => ok e)
  (refutes := fun claim => by
    have h := claim 2#u128 (some peer) none
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 11909463468176281343)

#rfc_acceptance LinkNdHostRfc.ra_learn_rfc
  (witness := ⟨some peer, none, trivial⟩)
  (mutant nd.ra_learn := fun _ e => ok e)
  (refutes := fun claim => by
    have h := claim (some peer) none
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 15009582707071196710)

#rfc_acceptance LinkNdHostRfc.na_update_rfc
  (witness := ⟨false, true, false, some peer, some waiting, trivial⟩)
  (mutant nd.na_update := fun _ _ _ _ e => ok (e, nd.NO_ACTIONS))
  (refutes := fun claim => by
    have h := claim false true false (some peer) (some waiting)
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 13396834932922065222)

#rfc_acceptance LinkNdHostRfc.nud_step_rfc
  (witness := ⟨none, .Send .No, trivial⟩)
  (mutant nd.nud_step := fun e _ => ok (e, nd.NO_ACTIONS))
  (refutes := fun claim => by
    have h := claim none (.Send .No)
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 5580352784712405890)

#rfc_acceptance LinkNdHostRfc.na_reply_rfc
  (witness := ⟨false, peer, 0#u128, 2#u128, 1#u128, false, false, true, trivial⟩)
  (mutant nd.na_reply := fun router link source _ target _ _ _ =>
    ok ⟨source, router, true, true, target, some link⟩)
  (refutes := fun claim => by
    have h := claim false peer 0#u128 2#u128 1#u128 false false true
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 14204479530044823870)

#rfc_acceptance LinkNdHostRfc.needs_dad_rfc
  (witness := ⟨1#u8, false, trivial⟩)
  (mutant nd.needs_dad := fun _ _ => ok true)
  (refutes := fun claim => by
    have h := claim 0#u8 false
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 14546733807683963073)

#rfc_acceptance LinkNdHostRfc.dad_on_ns_rfc
  (witness := ⟨.No, 0#u128, ⟨0#u32, 0#u32⟩, by decide, trivial⟩)
  (mutant nd.dad_on_ns := fun _ _ d => ok (d, nd.Verdict.Pending))
  (refutes := fun claim => by
    have h := claim .No 0#u128 ⟨0#u32, 0#u32⟩ (by decide)
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 1121352029823832400)

#rfc_acceptance LinkNdHostRfc.dad_done_rfc
  (witness := ⟨1#u32, 1000#u64, 0#u64, 1000#u64, ⟨1#u32, 0#u32⟩, trivial⟩)
  (mutant nd.dad_done := fun _ _ _ _ _ => ok nd.Verdict.Pending)
  (refutes := fun claim => by
    have h := claim 1#u32 1000#u64 0#u64 1000#u64 ⟨1#u32, 0#u32⟩
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 12067621533395454234)

#rfc_coverage (spec := LinkNdHost)
  Link.Nd.Host.nsLearn => LinkNdHostRfc.ns_learn_rfc
  Link.Nd.Host.raLearn => LinkNdHostRfc.ra_learn_rfc
  Link.Nd.Host.naUpdate => LinkNdHostRfc.na_update_rfc
  Link.Nd.Host.nudStep => LinkNdHostRfc.nud_step_rfc
  Link.Nd.Host.naReply => LinkNdHostRfc.na_reply_rfc
  Link.Nd.Host.NeedsDad => LinkNdHostRfc.needs_dad_rfc
  Link.Nd.Host.dadOnNs => LinkNdHostRfc.dad_on_ns_rfc
  Link.Nd.Host.dadDone => LinkNdHostRfc.dad_done_rfc
  Link.Nd.Host.Answers => not covered
  Link.Nd.Host.NsSpacing => not covered
  Link.Nd.Host.QueueCapacity => not covered
  Link.Nd.Host.solicitationSource => not covered
  Link.Nd.Host.RsTimes => not covered
  Link.Nd.Host.DadTimes => not covered
  Link.Nd.Host.Memberships => not covered
  Link.Nd.Host.raVariables => not covered
  Link.Nd.Host.routerUpdate => not covered
  Link.Nd.Host.RouterRetention => not covered
  Link.Nd.Host.SelectsRouter => not covered
  Link.Nd.Host.redirectLearn => not covered
  Link.Nd.Host.slaac => not covered
  Link.Arp.RequestSpacing => not covered
  Link.Arp.FlushOk => not covered

end LinkNdAcceptance
