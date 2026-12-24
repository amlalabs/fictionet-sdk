import LinkLayer.Effect.Prepare
import RfcAcceptance
import TcpLayer.Effect.Conn.Constants
import StackProofs.Top.GivenTime.IpClockShipped
import StackProofs.Top.GivenTime.IpClockWrong
import StackProofs.Effect.Stack.DrainLinkUp
import StackProofs.Effect.Tx.NeedsLinkDrain
import StackProofs.Effect.Tx.HasLinkOwed
import StackProofs.Effect.Ingress.ShortEthDelivery
import LinkLayer.Effect.Arrive
import StackProofs.Effect.Tx.NeedsIpDrain
import StackProofs.Effect.Stack.IpLayer
import StackProofs.Lemmas.IpLayerWitness

/-! # RFC acceptance: `fictionet-stack` differential-testing fixes

Checks the `StackDifftest` theorems against `rfc/link` with positive
witnesses and negative mutants covering every failure mode triaged in
`difftest`:
- Unread `owed_up` busy-poll after DAD completion (`drain_link_up_quiescent_rfc`)
- Omitted `arp_due` in `needs_link_drain` (`needs_link_drain_complete_rfc`)
- Ready owed-frame probe (`has_link_owed_iff_ready_rfc`)
- Short frames reach the link unchanged, which takes a complete 42B ARP (`short_eth_accepts_complete_arp_rfc`)
- and rejects a 41B truncated ARP (`short_eth_pad_sound_and_runt_rejected_rfc`) -/

open Aeneas Aeneas.Std Result fictionet_stack

namespace StackDifftestAcceptance

abbrev LinkMem :=
  fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

abbrev ArrayLink :=
  fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
    (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
    (Std.Array fictionet_layer_link.nd.Own 4#usize)
    (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
    (Std.Array fictionet_layer_link.nd.Router6 2#usize)
    (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize) (Std.Array fictionet_layer_link.OwedUp 32#usize)

/-- The stack of the default configuration, for a 1500-octet link: 7172
octets of reassembly arena and 6000 of ICMP messages. -/
abbrev StdStack := Stack 7172#usize 6000#usize

abbrev ArrayIp :=
  fictionet_layer_ip.Ip (IpArena 7172#usize 6000#usize) (Std.Array fictionet_layer_ip.Cidr4 4#usize)
    (Std.Array fictionet_layer_ip.Cidr6 4#usize)
    (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
    (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
    (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7172#usize)
    (Std.Array fictionet_layer_ip.icmp.Message 4#usize) (Std.Array U8 6000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize)

/-- A ChaCha20 stream state for the link's Neighbor Discovery draws, which
the examples below never read. -/
def baseRandom : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20 :=
  { generator := ()
    seed := Std.Array.repeat 32#usize 0#u8
    counter := 0#u64
    block := Std.Array.repeat 64#usize 0#u8
    used := 64#usize }

def baseLink : ArrayLink :=
  { medium := .Ethernet
    receive_limit := core.num.Usize.MAX
    device_mtu := 1500#u32
    address := Std.Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]
    addresses := Std.Array.repeat 4#usize 0#u32
    addresses_len := 0#usize
    ipv4_broadcasts := Std.Array.repeat 4#usize 0#u32
    broadcasts_capacity := 4#usize
    broadcasts_len := 0#usize
    neighbours := Std.Array.repeat 8#usize fictionet_layer_link.NO_NEIGHBOUR
    neighbours_used := 0#usize
    neighbour_hint := fictionet_layer_link.NeighbourHint.EMPTY
    keep_ms := 60000#u64
    unreachable_ms := 3000#u64
    resolution_serial := 0#u64
    nd :=
      { own := Std.Array.repeat 4#usize fictionet_layer_link.nd.NO_OWN
        own_len := 0#usize
        cache := Std.Array.repeat 8#usize fictionet_layer_link.nd.NO_NEIGHBOUR6
        routers := Std.Array.repeat 2#usize fictionet_layer_link.nd.NO_ROUTER6
        base_reachable_ms := 30000#u64
        reachable_ms := 30000#u64
        retrans_ms := 1000#u64
        cur_hop_limit := 0#u8
        link_mtu := 1500#u32
        dad_transmits := 1#u8
        solicitations := 0#u8
        solicit_at := core.num.U64.MAX
        random := baseRandom
        nonces := baseRandom
        generation := 0#u64
        router_told := 0#u128
        router_next := 0#usize
        dests := Std.Array.repeat 8#usize fictionet_layer_link.nd.NO_DEST6
        enabled := .No
        enabled_at := 0#u64
        rs_delay := 0#u64
        last_rs := .Never
        ns_unheld := .Never
        dest_next := 0#usize }
    owed := Std.Array.repeat 8#usize fictionet_layer_link.NOTHING_OWED
    owed_start := 0#usize
    owed_len := 0#usize
    owed_up := Std.Array.repeat 32#usize fictionet_layer_link.NOTHING_UP
    owed_up_start := 0#usize
    owed_up_len := 0#usize
    upward_notices := 16#usize
    now := 1000#u64
    due := core.num.U64.MAX
    arp_due := core.num.U64.MAX
    deferred := .Never
    last_deferral := .Never
    prior_deferral := .Never }

def baseIp : ArrayIp :=
  { host :=
      { config :=
          { gateway4 := 0#u32
            gateway6 := 0#u128
            hop_limit := 64#u8
            mtu := 1500#usize
            path_mtu_expiry_ms := (fictionet_layer_ip.PATH_MTU_EXPIRY_MS, fictionet_layer_ip.PATH_MTU_EXPIRY_MS)
            reassembly_timeout_ms := 60000#u64
            any_ip := false, loopback := false }
        v4 := Std.Array.repeat 4#usize fictionet_layer_ip.NO_CIDR4
        v4_len := 0#usize
        v6 := Std.Array.repeat 4#usize fictionet_layer_ip.NO_CIDR6
        v6_len := 0#usize
        last4 := (0#u32, none)
        last6 := (0#u128, 0#u128, none)
        limit := { tokens := 0#u64, last := 0#u64 }
        limit4 := { tokens := 0#u64, last := 0#u64 }
        icmp :=
          { queue := Std.Array.repeat 4#usize fictionet_layer_ip.icmp.NO_MESSAGE
            bytes := Std.Array.repeat 6000#usize 0#u8
            count := 4#usize
            size := 1500#usize
            start := 0#usize
            len := 0#usize }
        payload_max := (1480#u32, 1460#u32)
        routes4_len := 0#usize
        routes6_len := 0#usize
        now := 1000#u64
        last4_until := 0#u64
        last6_until := 0#u64
        routes4 := Std.Array.repeat 8#usize fictionet_layer_ip.routes.NO_ROUTE4
        routes6 := Std.Array.repeat 8#usize fictionet_layer_ip.routes.NO_ROUTE6
        want_wake := core.num.U64.MAX
        redirect4_src := 0#u32
        redirect4_dst := 0#u32
        redirect4_tos := 0#u8
        redirect4_set := false
        redirect4_gw := 0#u32
        groups4_len := 0#usize
        groups6_len := 0#usize
        groups4 := Std.Array.repeat 8#usize fictionet_layer_ip.multicast.NO_GROUP4
        groups6 := Std.Array.repeat 8#usize fictionet_layer_ip.multicast.NO_GROUP6
        pmtu6 := Std.Array.repeat 61#usize fictionet_layer_ip.NO_PMTU6
        path_mtu_entries := (61#usize, 61#usize)
        has_pmtu4 := false
        has_pmtu6 := false
        ident4 := { entries := Std.Array.repeat 64#usize fictionet_layer_ip.id4.EMPTY }
        ident4_wake := 0#u64
        link_mtu6 := 0#u32
        acquiring4 := .No
        pmtu4 := Std.Array.repeat 61#usize fictionet_layer_ip.NO_PMTU4
        six := fictionet_layer_ip.NO_CONFIGURED6
        address_limits := (4#usize, 4#usize)
        route_limits := (8#usize, 8#usize) }
    reasm :=
      { memory := Std.Array.repeat 7172#usize 0#u8
        slots := Std.Array.repeat 4#usize fictionet_layer_ip.reasm.FREE
        count := 4#usize
        data_max := 1480#usize
        holding := 0#usize
        earliest := core.num.U64.MAX }
    deferred_at := core.num.U64.MAX
    retry := none
    failed_v6 := 0#u64 }

def baseStack : StdStack :=
  { last_now := 1000#u64
    link_due := core.num.U64.MAX
    config_gen := 1#u64
    generation := 0#u64
    sources := (0#u32, 0#u128)
    addresses := fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE
    sizes := (0#usize, 0#usize)
    link := baseLink
    ip := baseIp
    turn := fictionet_core.layer.Turn.First }

/-- An upper layer with nothing to do: every call answers at once. -/
def quietUpper : Upper Unit :=
  { arrive := fun u _ _ => ok (none, u)
    unblocked := fun u => ok u
    failed_v6 := fun u _ _ => ok u
    too_big_taken := fun u => ok (none, u)
    pull := fun u _ => ok u }

/-- Stack with 1 pending `OwedUp` notice (e.g. DAD completion report). -/
def stackWithOwedUp : StdStack :=
  { baseStack with link := { baseLink with owed_up_len := 1#usize } }

/-- Stack with an expired `arp_due` timer (`1000 ms`) while `due = U64.MAX`. -/
def stackWithArpDue : StdStack :=
  { baseStack with
    link_due := 1000#u64
    link := { baseLink with arp_due := 1000#u64 } }

/-- A ready `Owed::Nd` Neighbor Advertisement to `ALL_NODES` with its multicast MAC. -/
def readyNdOwed : fictionet_layer_link.Owed :=
  .Nd
    { header := .NeighborAdvertisement false false false 0xfe800000000000000000000000000001#u128
      source := 0xfe800000000000000000000000000001#u128
      destination := fictionet_layer_link.nd.ALL_NODES
      «to» := Std.Array.make 6#usize [0x33#u8, 0x33#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8]
      option := .Target
      anycast_at := .Never }

/-- Stack with `owed_len = 1` containing one ready `Owed::Nd` reply. -/
def stackWithReadyOwed : StdStack :=
  { baseStack with
    link :=
      { baseLink with
        owed := Std.Array.repeat 8#usize readyNdOwed
        owed_len := 1#usize } }

/-- `stackWithArpDue` with a frame deferred by the layer below at the link's time. -/
def stackWithArpDueDeferred : StdStack :=
  { stackWithArpDue with link := { stackWithArpDue.link with deferred := .At 1000#u64 } }

/-- `stackWithReadyOwed` with a frame deferred by the layer below at the link's time. -/
def stackWithReadyOwedDeferred : StdStack :=
  { stackWithReadyOwed with link := { stackWithReadyOwed.link with deferred := .At 1000#u64 } }

/-- Valid 42-byte unpadded Ethernet/IPv4 ARP request (RFC 826: `hrd=1, pro=0x0800, hln=6, pln=4`). -/
def arp42 : Slice U8 :=
  Slice.from
    ([ 0xff#u8, 0xff#u8, 0xff#u8, 0xff#u8, 0xff#u8, 0xff#u8,
       0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8,
       0x08#u8, 0x06#u8,
       0x00#u8, 0x01#u8, 0x08#u8, 0x00#u8, 0x06#u8, 0x04#u8, 0x00#u8, 0x01#u8,
       0x02#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8,
       0x0a#u8, 0x00#u8, 0x00#u8, 0x02#u8,
       0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
       0x0a#u8, 0x00#u8, 0x00#u8, 0x01#u8 ])
    (by simp only [List.length_cons, List.length_nil]; scalar_tac)

/-- Decoded RFC 826 packet carried by `arp42`. -/
def arp42Pkt : Link.Arp.Packet :=
  { hrd := 1
    pro := 0x0800
    op := 1
    sha := [0x02, 0x00, 0x00, 0x00, 0x00, 0x02]
    spa := [0x0a, 0x00, 0x00, 0x02]
    tha := [0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
    tpa := [0x0a, 0x00, 0x00, 0x01] }

/-- Truncated 41-byte ARP request missing the last octet of `ar$tpa` (`10.0.0.?`):
    blind zero-padding to 60 bytes would forge `ar$tpa = 10.0.0.0`. -/
def arp41 : Slice U8 :=
  Slice.from (arp42.val.take 41)
    (by
      have hlen : (arp42.val.take 41).length = 41 := by decide
      rw [hlen]; scalar_tac)

private theorem usize_add_lit (a b c : Usize) (h : a.val + b.val = c.val) :
    a + b = ok c := by
  have hspec := Usize.add_spec (x := a) (y := b) (by scalar_tac)
  cases hm : (a + b) <;> simp_all
  scalar_tac

private theorem arp_due_wake :
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
      LinkMem stackWithArpDue.link = ok 1000#u64 := by
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
  simp only [stackWithArpDue, baseLink]
  have h3 : (1000#u64 < core.num.U64.MAX) := by decide
  simp [h3, LinkEffect.deferred_now_eq, LinkEffect.deferredAt]

/-- The real ready owed entry on `stackWithReadyOwed` prepares a header through `Link.prepare`. -/
theorem ready_owed_prepares :
    ∃ hdr next,
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        LinkMem stackWithReadyOwed.link stackWithReadyOwed.last_now = ok (some hdr, next) := by
  have hadv := LinkLayerState.advance_spec stackWithReadyOwed.link stackWithReadyOwed.last_now
  let s1 := { stackWithReadyOwed.link with now :=
      (if LinkLayerState.callNow stackWithReadyOwed.last_now > stackWithReadyOwed.link.now
       then LinkLayerState.callNow stackWithReadyOwed.last_now
       else stackWithReadyOwed.link.now) }
  have hs1_now : s1.now = 1000#u64 := by
    apply UScalar.eq_of_val_eq
    change (if LinkLayerState.callNow stackWithReadyOwed.last_now > stackWithReadyOwed.link.now
      then LinkLayerState.callNow stackWithReadyOwed.last_now
      else stackWithReadyOwed.link.now).val = (1000#u64).val
    rw [LinkLayerState.advance_now_val]
    have hmax := LinkLayerState.u64_max_nat
    simp only [stackWithReadyOwed, baseStack, baseLink]
    have h1000 : (1000#u64).val = 1000 := rfl
    omega
  have hnot_due : ¬ (s1.now ≥ s1.due) := by
    rw [hs1_now]; change ¬ (core.num.U64.MAX ≤ 1000#u64); decide
  have hpos : s1.owed_len > 0#usize := by
    change 0#usize < 1#usize; decide
  have h8 : Slice.len s1.owed.to_slice = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s1.owed.property])
  have hlt0 : (0#usize < 1#usize) := by decide
  have hnot1 : ¬ (1#usize < 1#usize) := by decide
  have h00 : (0#usize + 0#usize : Result Usize) = ok 0#usize := usize_add_lit 0#usize 0#usize 0#usize rfl
  have hr0 : fictionet_layer_link.ring_at s1.owed_start 0#usize 8#usize = ok 0#usize := by
    change fictionet_layer_link.ring_at 0#usize 0#usize 8#usize = ok 0#usize
    unfold fictionet_layer_link.ring_at
    rw [h00, Std.bind_ok, ite_eq_right (show ¬ (0#usize ≥ 8#usize) by decide)]
  have hidx0 : Slice.index_usize s1.owed.to_slice 0#usize = ok readyNdOwed := rfl
  have h01 : (0#usize + 1#usize : Result Usize) = ok 1#usize := usize_add_lit 0#usize 1#usize 1#usize rfl
  have hprune : fictionet_layer_link.discovery.Link.prune_owed LinkMem s1 s1.now = ok s1 := by
    rw [LinkEffect.prune_owed_eq]
    rw [ite_eq_right hnot_due, Std.bind_ok]
    have hexp : fictionet_layer_link.discovery.Link.expire_anycast_owed LinkMem s1 s1.now = ok s1 := by
      unfold fictionet_layer_link.discovery.Link.expire_anycast_owed
      have hloop0 : fictionet_layer_link.discovery.Link.expire_anycast_owed_loop LinkMem s1 s1.now 8#usize 0#usize = ok
          (s1.medium, s1.receive_limit, s1.device_mtu, s1.address, s1.addresses, s1.addresses_len, s1.ipv4_broadcasts,
           s1.broadcasts_capacity, s1.broadcasts_len, s1.neighbours, s1.neighbours_used, s1.neighbour_hint,
           s1.keep_ms, s1.unreachable_ms, s1.resolution_serial, s1.nd, s1.owed, s1.owed_start, s1.owed_len,
           s1.owed_up, s1.owed_up_start, s1.owed_up_len, s1.upward_notices, s1.now, s1.due, s1.arp_due,
           s1.deferred, s1.last_deferral, s1.prior_deferral) := by
        rw [fictionet_layer_link.discovery.Link.expire_anycast_owed_loop.eq_1,
          ite_eq_left (show 0#usize < s1.owed_len from hlt0), hr0, Std.bind_ok,
          LinkLayerState.mem_owed_ref, Std.bind_ok, hidx0, Std.bind_ok]
        dsimp only [readyNdOwed]
        rw [Std.bind_ok, ite_eq_right (show ¬ (false = true) by decide), h01, Std.bind_ok,
          fictionet_layer_link.discovery.Link.expire_anycast_owed_loop.eq_1,
          ite_eq_right (show ¬ (1#usize < s1.owed_len) from hnot1)]
      rw [LinkLayerState.mem_owed_ref, Std.bind_ok]
      dsimp only
      rw [h8, hloop0, Std.bind_ok]
      rfl
    exact hexp
  have hne0 : s1.owed_len ≠ 0#usize := by decide
  obtain ⟨n_len, hn_post⟩ := LinkLayerNdWire.owed_len_of_spec readyNdOwed
  refine ⟨⟨n_len, (), 0#usize⟩, s1, ?_⟩
  exact (LinkEffect.prepare_effect LinkMem stackWithReadyOwed.link stackWithReadyOwed.last_now _ _).mpr
    (.owed ⟨hadv, .early hnot_due, .owed hpos hprune⟩ (by rfl) hne0 (LinkLayerState.mem_owed_ref s1.owed) hidx0 hn_post.run)

/-! ### 1. `drain_link_up_quiescent_rfc` -/

#rfc_acceptance StackDifftest.drain_link_up_quiescent_rfc
  (witness := ⟨_, _, Unit, quietUpper, (), fun u => ⟨u, rfl⟩, fun u _ _ => ⟨u, rfl⟩, stackWithOwedUp,
    by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl, (by simp [stackWithOwedUp, baseStack, baseIp, fictionet_layer_ip.NO_CONFIGURED6]), by decide, by decide, trivial⟩)
  (mutant Stack.drain_link_up := fun _ s upper => ok (s, upper))
  (refutes := fun claim => by
    obtain ⟨s', upper', hok, hup0, -, -, -⟩ :=
      claim quietUpper () (fun u => ⟨u, rfl⟩) (fun u _ _ => ⟨u, rfl⟩) stackWithOwedUp (by decide) (by decide) (by decide)
        (by decide) rfl rfl rfl rfl
        (by simp [stackWithOwedUp, baseStack, baseIp, fictionet_layer_ip.NO_CONFIGURED6]) (by decide)
        (by decide)
    simp only [Result.ok.injEq, Prod.mk.injEq] at hok
    obtain ⟨hs, -⟩ := hok
    subst hs
    simp [stackWithOwedUp] at hup0)
  (pin := 18055401811752885751)

/-! ### 2. `needs_link_drain_complete_rfc` -/

#rfc_acceptance StackDifftest.needs_link_drain_complete_rfc
  (witness := ⟨_, _, stackWithArpDue, by decide, rfl, by simp only [stackWithArpDue, baseLink]; scalar_tac, trivial⟩)
  (mutant tx.Stack.needs_link_drain :=
    fun s => ok ((s.link.owed_len > 0#usize) || (s.last_now >= s.link.due)))
  (refutes := fun claim => by
    obtain ⟨hw, -⟩ := claim stackWithArpDue (by decide) rfl
      (by simp only [stackWithArpDue, baseLink]; scalar_tac)
    have h := hw 1000#u64 arp_due_wake (by decide)
    simp only [stackWithArpDue, baseStack, baseLink, Result.ok.injEq] at h
    have h2 : ¬ (1000#u64 ≥ core.num.U64.MAX) := by decide
    simp [h2] at h)
  (pin := 12743677120978062671)

/-! ### 2a. `needs_link_drain_complete_rfc_deferred` -/

#rfc_acceptance StackDifftest.needs_link_drain_complete_rfc_deferred
  (witness := ⟨_, _, stackWithArpDueDeferred, by decide, rfl, rfl, trivial⟩)
  (mutant tx.Stack.needs_link_drain :=
    fun s => ok ((s.link.owed_len > 0#usize) || (s.last_now >= s.link.due)))
  (refutes := fun claim => by
    obtain ⟨⟨_, -, -, -, hiff⟩, -⟩ := claim stackWithArpDueDeferred (by decide) rfl rfl
    have h := hiff.mpr (Or.inr (by decide))
    simp only [stackWithArpDueDeferred, stackWithArpDue, baseStack, baseLink, Result.ok.injEq] at h
    have h2 : ¬ (1000#u64 ≥ core.num.U64.MAX) := by decide
    simp [h2] at h)
  (pin := 8774402675157059946)

/-! ### 3. `has_link_owed_iff_ready_rfc` -/

#rfc_acceptance StackDifftest.has_link_owed_iff_ready_rfc
  (witness := ⟨_, _, stackWithReadyOwed, rfl, rfl, rfl, (fun _ h => nomatch h), trivial⟩)
  (mutant tx.Stack.has_link_owed := fun _ => ok false)
  (refutes := fun claim => by
    obtain ⟨hiff, -⟩ := claim stackWithReadyOwed rfl rfl rfl (fun _ h => nomatch h)
    have hcap : Link.Nd.Host.QueueCapacity stackWithReadyOwed.link.owed_len.val := by
      unfold Link.Nd.Host.QueueCapacity
      decide
    have hfalse := hiff.mpr hcap
    simp at hfalse)
  (pin := 628236262848949663)

/-! ### 3a. `has_link_owed_iff_ready_rfc_deferred` -/

#rfc_acceptance StackDifftest.has_link_owed_iff_ready_rfc_deferred
  (witness := ⟨_, _, stackWithReadyOwedDeferred, rfl, rfl, rfl, rfl, trivial⟩)
  (mutant tx.Stack.has_link_owed := fun _ => ok false)
  (refutes := fun claim => by
    obtain ⟨hiff, -⟩ := claim stackWithReadyOwedDeferred rfl rfl rfl rfl
    have hcap : Link.Nd.Host.QueueCapacity stackWithReadyOwedDeferred.link.owed_len.val := by
      unfold Link.Nd.Host.QueueCapacity
      decide
    have hfalse := hiff.mpr hcap
    simp at hfalse)
  (pin := 13461226966971593477)

/-- Empty-row check: an always-true `has_link_owed` implementation is rejected on `baseStack`. -/
theorem has_link_owed_rejects_always_true :
    ¬ (∀ s : StdStack, s.link.owed_up_len = 0#usize → s.link.due = core.num.U64.MAX →
        s.link.arp_due = core.num.U64.MAX →
        (ok true = ok true ↔ Link.Nd.Host.QueueCapacity s.link.owed_len.val)) := by
  intro claim
  have hcap := (claim baseStack rfl rfl rfl).mp rfl
  unfold Link.Nd.Host.QueueCapacity at hcap
  simp [baseStack, baseLink] at hcap

/-- The base stack two seconds on, with a link that takes no frame: any
frame it is offered is over its receive limit, and the offer still moves
the link's clock to the stack's. -/
def stackOverLimit : StdStack :=
  { baseStack with
    last_now := 2000#u64
    link := { baseLink with receive_limit := 0#usize } }

/-- A mutant Ethernet entrance that answers without offering the link the
frame contradicts `deliver_frame_eth_short` at `stackOverLimit`: there the
offer moves the link's clock from 1000 to 2000. -/
private theorem dropping_entrance_refuted (frame : Slice U8) (nonempty : 0 < frame.val.length)
    (same : (ok (stackOverLimit, ()) : Result (StdStack × Unit)) =
      Stack.deliver_frame quietUpper stackOverLimit () frame) : False := by
  have over : Slice.len frame > stackOverLimit.link.receive_limit := by
    show stackOverLimit.link.receive_limit.val < (Slice.len frame).val
    have hlen : (Slice.len frame).val = frame.val.length := rfl
    have zero : stackOverLimit.link.receive_limit.val = 0 := rfl
    omega
  have arrive := (LinkEffect.arrive_effect LinkMem stackOverLimit.link stackOverLimit.last_now
    { bytes := frame } _).mpr
    (.overLimitEth (Machines.call_time_eq _) rfl (LinkEffect.advance_eq _ _ _) over)
  have clock : (LinkEffect.advancedNow stackOverLimit.link.now
      (Machines.callNow stackOverLimit.last_now)).val = 2000 := by
    rw [LinkEffect.advancedNow_val, Machines.callNow_val]
    have h1 : stackOverLimit.last_now.val = 2000 := rfl
    have h2 : stackOverLimit.link.now.val = 1000 := rfl
    have room : 2000 ≤ U64.max - 1 := by simp [U64.max, U64.numBits]
    rw [h1, h2]
    omega
  have start : stackOverLimit.link.now.val = 1000 := rfl
  unfold Stack.deliver_frame at same
  rw [arrive, Std.bind_ok] at same
  by_cases due : stackOverLimit.link.due < stackOverLimit.link.arp_due <;>
    simp only [Stack.link_took, quietUpper, StackEffect.sync_link_due_eq, LinkEffect.advancedLink, due, ↓reduceIte,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked,
      Std.bind_ok, uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at same <;>
    · have h := congrArg (fun s : StdStack => s.link.now.val) same.1
      simp only [start, clock] at h
      omega

/-! ### 4A. `short_eth_accepts_complete_arp_rfc` — Mutant A (pre-fix drop of 42B ARP) -/

#rfc_acceptance StackDifftest.short_eth_accepts_complete_arp_rfc
  (witness := ⟨_, _, Unit, quietUpper, baseStack, (), arp42, by decide, by decide, by decide, trivial⟩)
  (mutant Stack.deliver_frame_eth := fun _ s upper _ => ok (s, upper))
  (refutes := fun claim => by
    obtain ⟨same, -⟩ := claim quietUpper stackOverLimit () arp42 (by decide) (by decide) (by decide)
    exact dropping_entrance_refuted arp42 (by decide) same)
  (pin := 13071873790193894844)

/-! ### 4B. `short_eth_pad_sound_and_runt_rejected_rfc` — Mutant B (a 41B ARP runt never offered to the link) -/

#rfc_acceptance StackDifftest.short_eth_pad_sound_and_runt_rejected_rfc
  (witness := ⟨_, _, Unit, quietUpper, baseStack, (), arp41, trivial⟩)
  (mutant Stack.deliver_frame_eth := fun _ s upper _ => ok (s, upper))
  (refutes := fun claim => by
    obtain ⟨same, -⟩ := claim quietUpper stackOverLimit () arp41
    exact dropping_entrance_refuted arp41 (by decide) (same (by decide)))
  (pin := 2127776443748961306)

/-- Stack with an expired `want_wake` timer (`1000 ms`) while `icmp.len = 0` and `reasm.earliest = U64.MAX`. -/
def stackWithWantWake : StdStack :=
  { baseStack with
    ip := { baseIp with host := { baseIp.host with want_wake := 1000#u64 } } }

private theorem quiet_ip_wake_at (s : StdStack) (noRoutes : s.ip.host.routes4_len = 0#usize ∧ s.ip.host.routes6_len = 0#usize)
    (quiet : s.ip.host.icmp.len.val = 0)
    (deadline : min (IpEffect.identificationWake s.ip.host.ident4_wake)
      (min s.ip.host.want_wake.val s.ip.reasm.earliest.val) = 1000) :
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 7172#usize 6000#usize)
      s.ip = ok 1000#u64 := by
  obtain ⟨time, run, effect⟩ := IpEffect.ip_wake_quiet _ s.ip noRoutes quiet
  rw [run, Result.ok.injEq]
  exact UScalar.eq_of_val_eq (effect.trans deadline)

example : tx.Stack.needs_ip_drain stackWithWantWake = ok true := by
  apply (StackDifftest.needs_ip_drain_complete_rfc stackWithWantWake).1 1000#u64
  · apply quiet_ip_wake_at stackWithWantWake ⟨rfl, rfl⟩ rfl
    change min U64.max (min 1000 core.num.U64.MAX.val) = 1000
    have ceiling : core.num.U64.MAX.val = U64.max := by
      simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
    have bound : 1000 ≤ U64.max := by simp [U64.max, U64.numBits]
    rw [ceiling, Nat.min_eq_left bound, Nat.min_eq_right bound]
  · decide

/-- A retry deadline with no owed ICMP, reassembly or ordinary send timer. -/
def stackWithIdentificationWake : StdStack :=
  { baseStack with
    ip := { baseIp with host := { baseIp.host with ident4_wake := 1000#u64 } } }

private theorem identification_ip_wake :
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 7172#usize 6000#usize)
      stackWithIdentificationWake.ip = ok 1000#u64 := by
  apply quiet_ip_wake_at stackWithIdentificationWake ⟨rfl, rfl⟩ rfl
  change min (min 1000 (U64.max - 1)) (min core.num.U64.MAX.val core.num.U64.MAX.val) = 1000
  have ceiling : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  have bound : 1000 ≤ U64.max := by simp [U64.max, U64.numBits]
  have last : 1000 ≤ U64.max - 1 := by simp [U64.max, U64.numBits]
  rw [ceiling, Nat.min_self, Nat.min_eq_left last, Nat.min_eq_left bound]

/-! ### `needs_ip_drain_complete_rfc` -/

#rfc_acceptance StackDifftest.needs_ip_drain_complete_rfc
  (witness := ⟨_, _, stackWithWantWake, trivial⟩)
  (mutant tx.Stack.needs_ip_drain := fun {R MB} s => do
    let i ←
      fictionet_layer_ip.reasm.Reassembly.wake
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        s.ip.reasm
    ok ((s.ip.host.icmp.len > 0#usize) || (i <= s.last_now) ||
      (s.ip.host.want_wake <= s.last_now)))
  (refutes := fun claim => by
    obtain ⟨hw, -⟩ := claim stackWithIdentificationWake
    have h := hw 1000#u64 identification_ip_wake (by decide)
    unfold fictionet_layer_ip.reasm.Reassembly.wake at h
    simp only [stackWithIdentificationWake, baseStack, baseIp, Std.bind_ok, Result.ok.injEq,
      show ¬ (0#usize > 0#usize) by decide,
      show ¬ (core.num.U64.MAX ≤ 1000#u64) by decide, decide_false, Bool.or_self] at h
    exact Bool.noConfusion h)
  (pin := 3247080228321143323)

/-! ### 6. `tcp_mss_fits_ip_payload_max_rfc` (Item 26: `MSS_V6 = 1220` vs `payload_max.2 = mtu - 40`) -/

#rfc_acceptance StackDifftest.tcp_mss_fits_ip_payload_max_rfc
  (witness := by
    obtain ⟨limits, hlimits, hvalid⟩ := StackDifftest.standard_limits_valid
    exact ⟨7172#usize, 6000#usize, 1500#usize, 1500#usize, 1480#usize, limits,
      StackDifftest.standard_message, StackDifftest.standard_data, hlimits, hvalid,
      by unfold FictionetSpec.Ip.ipv6MinMtu; decide, trivial⟩)
  (mutant fictionet_stack.ip_layer := fun R MB mtu => do
    let made ← fictionet_stack.ip_layer R MB mtu
    ok (made.map fun ip => { ip with host := { ip.host with payload_max := (1480#u32, 1239#u32) } }))
  (refutes := fun claim => by
    obtain ⟨limits, hlimits, hvalid⟩ := StackDifftest.standard_limits_valid
    obtain ⟨ip, hip, hfit6, -, -⟩ := claim 7172#usize 6000#usize 1500#usize 1500#usize 1480#usize limits
      StackDifftest.standard_message StackDifftest.standard_data hlimits hvalid
      (by unfold FictionetSpec.Ip.ipv6MinMtu; decide)
    obtain ⟨made, _, hrun, -, -⟩ := StackDifftest.ip_layer_some_of_limits_valid 7172#usize 6000#usize
      1500#usize 1500#usize 1480#usize limits StackDifftest.standard_message StackDifftest.standard_data
      hlimits hvalid (by decide)
    simp only [hrun, Std.bind_ok, Option.map_some, Result.ok.injEq, Option.some.injEq] at hip
    subst hip
    rw [fictionet_layer_tcp.conn.MSS_V6_val] at hfit6
    unfold TcpProtoSpec.fixedHeaderLen at hfit6
    simp at hfit6)
  (pin := 4728587816109494297)

end StackDifftestAcceptance
