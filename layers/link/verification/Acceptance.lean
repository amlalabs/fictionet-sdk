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

/-- Neighbor Discovery with nothing learned yet: `Nd::new`'s fields with
`ReachableTime` at its base value. -/
def xNd : nd.Nd :=
  { own := Std.Array.repeat 4#usize nd.NO_OWN
    own_len := 0#usize
    cache := Std.Array.repeat 8#usize nd.NO_NEIGHBOUR6
    routers := Std.Array.repeat 2#usize nd.NO_ROUTER6
    base_reachable_ms := nd.REACHABLE_TIME_MS
    reachable_ms := nd.REACHABLE_TIME_MS
    retrans_ms := nd.RETRANS_TIMER_MS
    cur_hop_limit := 0#u8
    link_mtu := nd.MAX_ETHERNET_MTU
    dad_transmits := nd.DUP_ADDR_DETECT_TRANSMITS
    loopback := .No
    solicitations := 0#u8
    solicit_at := core.num.U64.MAX
    seed := 1#u64
    generation := 0#u64
    dests := Std.Array.repeat 8#usize nd.NO_DEST6
    dest_next := 0#usize
    enabled := .No }

/-- The link as station X: Ethernet at `xMac` (2:0:0:0:0:1), an empty cache. -/
def x : Link :=
  { medium := .Ethernet
    address := Std.Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]
    addresses := Std.Array.repeat 4#usize 0#u32
    addresses_len := 0#usize
    neighbours := Std.Array.repeat 8#usize NONE
    keep_ms := KEEP_MS
    nd := xNd
    owed := Std.Array.repeat 8#usize NOTHING_OWED
    owed_start := 0#usize
    owed_len := 0#usize
    now := 0#u64
    due := core.num.U64.MAX
    unheld_until := 0#u64
    arp_due := core.num.U64.MAX }

/-- The limited broadcast address, 255.255.255.255. -/
def allOnes : Std.Array U8 4#usize := Std.Array.make 4#usize [255#u8, 255#u8, 255#u8, 255#u8]

/-- IP's unit to the limited broadcast address. -/
def toAll : fictionet_interface_packets.Frame Unit :=
  { next_hop := .V4 allOnes, bytes := (), tos := 0#u8 }

/-- A buffer of 60 zero octets: the header's 14 and a 46-octet datagram. -/
def buffer : Slice U8 := Slice.from (List.replicate 60 0#u8) (by simp only [List.length_replicate]; scalar_tac)

/-- Station X as RFC 826 sees it. -/
def xStation : Link.Arp.Station := ⟨Link.Arp.hrdEthernet, xMac.toList, [(Link.Eth.etherTypeIPv4, xIp)]⟩

theorem x_header : Link.Insts.Fictionet_coreLayerLayerFrameTupleDevice.header x toAll =
    ok (some ⟨HEADER, (), MIN_FRAME⟩) := by
  rw [LinkStationSend.header_eth _ _ rfl]
  rw [show toAll.next_hop = .V4 allOnes from rfl, LinkStationSend.destination_broadcast _ _ rfl]
  simp only [Std.bind_ok]

theorem x_cache : ∀ n ∈ x.neighbours.val, n.kept = .Resolved → x.now.val < n.until.val →
    ∀ b : Std.Array U8 4#usize, core.num.U32.from_be_bytes b = n.address →
      (⟨Link.Eth.etherTypeIPv4, b.val.map Link.ofWire, n.link.val.map Link.ofWire⟩ : Link.Arp.Entry) ∈
        ([] : Link.Arp.Table) := by
  intro n hn h0
  simp only [x, Std.Array.repeat_val, List.mem_replicate] at hn
  rw [hn.2] at h0
  simp [NONE] at h0

#rfc_acceptance LinkStationSend.wrap_sends
  (witness := ⟨x, 0#u64, toAll, allOnes, buffer, xStation, [], ⟨HEADER, (), MIN_FRAME⟩, rfl, rfl, x_header,
    by simp [buffer, HEADER], by simp [buffer], rfl, rfl, by decide, x_cache, trivial⟩)
  (mutant Link.Insts.Fictionet_coreLayerLayerFrameTupleDevice.wrap :=
    fun s _ _ out => ok (s, out))
  (refutes := fun claim => by
    obtain ⟨out', e, -, -, -, -, -, dst, src, -, how, -, ⟨-, -, -, -, -, -, pad, -, hwire⟩, -⟩ :=
      claim x 0#u64 toAll allOnes buffer xStation [] ⟨HEADER, (), MIN_FRAME⟩ rfl rfl x_header (by simp [buffer, HEADER]) (by simp [buffer])
        rfl rfl (by decide) x_cache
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
  (pin := 16348955084115730679)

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
  (pin := 5927548001368454711)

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
