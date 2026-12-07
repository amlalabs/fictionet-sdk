import RfcAcceptance
import TcpLayer.Effect.Conn.Constants
import StackProofs.Top.Difftest

/-! # RFC acceptance: `fictionet-stack` differential-testing fixes

Checks the `StackDifftest` theorems against `rfc/link` with positive
witnesses and negative mutants covering every failure mode triaged in
`difftest`:
- Unread `owed_up` busy-poll after DAD completion (`drain_link_up_quiescent_rfc`)
- Omitted `arp_due` in `needs_link_drain` (`needs_link_drain_complete_rfc`)
- `owed_len > 0` false-positive on unresolved `Owed::Nd { Resolve }` (`has_link_owed_iff_ready_rfc`)
- Pre-fix drop of valid 42B ARP (`short_eth_accepts_complete_arp_rfc`)
- Blind-pad forgery of 41B truncated ARP (`short_eth_pad_sound_and_runt_rejected_rfc`) -/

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

abbrev ArrayIp :=
  fictionet_layer_ip.Ip IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
    (Std.Array fictionet_layer_ip.Cidr6 4#usize)
    (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
    (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
    (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 7280#usize)
    (Std.Array fictionet_layer_ip.icmp.Message 2#usize) (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize)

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
        loopback := .No
        solicitations := 0#u8
        solicit_at := core.num.U64.MAX
        random := baseRandom
        generation := 0#u64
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
    arp_due := core.num.U64.MAX }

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
          { queue := Std.Array.repeat 2#usize fictionet_layer_ip.icmp.NO_MESSAGE
            bytes := Std.Array.repeat 3000#usize 0#u8
            count := 2#usize
            size := 3000#usize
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
        link_mtu6 := 0#u32
        acquiring4 := .No
        pmtu4 := Std.Array.repeat 61#usize fictionet_layer_ip.NO_PMTU4
        address_limits := (4#usize, 4#usize)
        route_limits := (8#usize, 8#usize) }
    reasm :=
      { memory := Std.Array.repeat 7280#usize 0#u8
        slots := Std.Array.repeat 4#usize fictionet_layer_ip.reasm.FREE
        count := 4#usize
        data_max := 7280#usize
        holding := 0#usize
        earliest := core.num.U64.MAX } }

def baseStack : Stack :=
  { last_now := 1000#u64
    link_due := core.num.U64.MAX
    config_gen := 1#u64
    generation := 0#u64
    sources := (0#u32, 0#u128)
    addresses := fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE
    sizes := (0#usize, 0#usize)
    addrs6 := Std.Array.repeat 8#usize fictionet_layer_ip.NO_CIDR6
    addrs6_len := 0#usize
    gateway6 := 0#u128
    link := baseLink
    ip := baseIp
    link_failed := false }

/-- Stack with 1 pending `OwedUp` notice (e.g. DAD completion report). -/
def stackWithOwedUp : Stack :=
  { baseStack with link := { baseLink with owed_up_len := 1#usize } }

/-- Stack with an expired `arp_due` timer (`1000 ms`) while `due = U64.MAX`. -/
def stackWithArpDue : Stack :=
  { baseStack with
    link_due := 1000#u64
    link := { baseLink with arp_due := 1000#u64 } }

/-- An `Owed::Nd` entry still waiting on address resolution (`target_link = Resolve`). -/
def unresolvedNdOwed : fictionet_layer_link.Owed :=
  .Nd
    { header := .RouterSolicitation
      source := 0#u128
      destination := 0#u128
      «to» := Std.Array.repeat 6#usize 0#u8
      option := .Nothing
      anycast_at := .Never
      target_link := .Resolve }

/-- Stack with `owed_len = 1` containing only an unresolved `Owed::Nd { Resolve }`. -/
def stackWithUnresolvedNd : Stack :=
  { baseStack with
    link :=
      { baseLink with
        owed := Std.Array.repeat 8#usize unresolvedNdOwed
        owed_len := 1#usize } }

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
  have hro : fictionet_layer_link.discovery.Link.ready_owed_offset LinkMem stackWithArpDue.link =
      ok 0#usize := by
    unfold fictionet_layer_link.discovery.Link.ready_owed_offset
    change (do
      let places ← ok stackWithArpDue.link.owed.to_slice
      let size := Slice.len places
      fictionet_layer_link.discovery.Link.ready_owed_offset_loop 0#usize 0#usize places size 0#usize) = ok 0#usize
    simp only [Std.bind_ok]
    rw [fictionet_layer_link.discovery.Link.ready_owed_offset_loop]
    simp
  rw [hro]
  simp only [Std.bind_ok, stackWithArpDue, baseLink]
  have h3 : (1000#u64 < core.num.U64.MAX) := by decide
  simp [h3]

private theorem unresolved_ready_offset :
    fictionet_layer_link.discovery.Link.ready_owed_offset LinkMem stackWithUnresolvedNd.link =
      ok 1#usize := by
  unfold fictionet_layer_link.discovery.Link.ready_owed_offset
  change (do
    let places ← ok stackWithUnresolvedNd.link.owed.to_slice
    let size := Slice.len places
    fictionet_layer_link.discovery.Link.ready_owed_offset_loop 0#usize 1#usize places size 0#usize) = ok 1#usize
  simp only [Std.bind_ok]
  rw [fictionet_layer_link.discovery.Link.ready_owed_offset_loop]
  have hlt0 : (0#usize < 1#usize) := by decide
  have h00 : (0#usize + 0#usize : Result Usize) = ok 0#usize := usize_add_lit 0#usize 0#usize 0#usize rfl
  have hr0 : fictionet_layer_link.ring_at 0#usize 0#usize (Slice.len stackWithUnresolvedNd.link.owed.to_slice) = ok 0#usize := by
    unfold fictionet_layer_link.ring_at
    rw [h00]
    simp [Slice.len, stackWithUnresolvedNd, baseLink, Std.Array.to_slice, Std.Array.repeat]
  have hidx0 : Slice.index_usize stackWithUnresolvedNd.link.owed.to_slice 0#usize = ok unresolvedNdOwed :=
    rfl
  have h01 : (0#usize + 1#usize : Result Usize) = ok 1#usize := usize_add_lit 0#usize 1#usize 1#usize rfl
  simp only [hlt0, ↓reduceIte, hr0, Std.bind_ok, hidx0, unresolvedNdOwed,
    Bool.false_eq_true, h01]
  rw [fictionet_layer_link.discovery.Link.ready_owed_offset_loop]
  simp

/-! ### 1. `drain_link_up_quiescent_rfc` -/

#rfc_acceptance StackDifftest.drain_link_up_quiescent_rfc
  (witness := ⟨stackWithOwedUp, by decide, by decide, by decide, by decide,
    rfl, rfl, rfl, rfl, trivial⟩)
  (mutant Stack.drain_link_up := fun s => ok s)
  (refutes := fun claim => by
    obtain ⟨s', hok, hup0, -, -, -⟩ :=
      claim stackWithOwedUp (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    simp only [Result.ok.injEq] at hok
    subst hok
    simp [stackWithOwedUp] at hup0)
  (pin := 12242032006473857762)

/-! ### 2. `needs_link_drain_complete_rfc` -/

#rfc_acceptance StackDifftest.needs_link_drain_complete_rfc
  (witness := ⟨stackWithArpDue, by decide, rfl, trivial⟩)
  (mutant tx.Stack.needs_link_drain :=
    fun s => ok ((s.link.owed_len > 0#usize) || (s.last_now >= s.link.due)))
  (refutes := fun claim => by
    obtain ⟨hw, -⟩ := claim stackWithArpDue (by decide) rfl
    have h := hw 1000#u64 arp_due_wake (by decide)
    simp only [stackWithArpDue, baseStack, baseLink, Result.ok.injEq] at h
    have h2 : ¬ (1000#u64 ≥ core.num.U64.MAX) := by decide
    simp [h2] at h)
  (pin := 1251102387735732299)

/-! ### 3. `has_link_owed_iff_ready_rfc` -/

#rfc_acceptance StackDifftest.has_link_owed_iff_ready_rfc
  (witness := ⟨stackWithUnresolvedNd, rfl, rfl, rfl, trivial⟩)
  (mutant tx.Stack.has_link_owed := fun s => ok (decide (s.link.owed_len > 0#usize)))
  (refutes := fun claim => by
    obtain ⟨hiff, -⟩ := claim stackWithUnresolvedNd rfl rfl rfl
    have htrue : ok (decide (stackWithUnresolvedNd.link.owed_len > 0#usize)) = ok true := by
      simp [stackWithUnresolvedNd]
    obtain ⟨off, hoff, hlt, -⟩ := hiff.mp htrue
    rw [unresolved_ready_offset, Result.ok.injEq] at hoff
    subst hoff
    simp [stackWithUnresolvedNd] at hlt)
  (pin := 1530995559583917850)

/-! ### 4A. `short_eth_accepts_complete_arp_rfc` — Mutant A (pre-fix drop of 42B ARP) -/

#rfc_acceptance StackDifftest.short_eth_accepts_complete_arp_rfc
  (witness := ⟨arp42, by decide, by decide, by decide, trivial⟩)
  (mutant is_complete_short_eth := fun _ => ok false)
  (refutes := fun claim => by
    have hiff := claim arp42 (by decide) (by decide) (by decide)
    have hdec : ∃ pkt, Link.Arp.decode ((arp42.val.drop 14).map Link.ofWire) = .ok pkt ∧
        0 < pkt.sha.length ∧ 0 < pkt.spa.length :=
      ⟨arp42Pkt, by decide, by decide, by decide⟩
    have hfalse := hiff.mpr hdec
    simp at hfalse)
  (pin := 431576662287827746)

/-! ### 4B. `short_eth_pad_sound_and_runt_rejected_rfc` — Mutant B (blind-pad forgery on 41B ARP) -/

#rfc_acceptance StackDifftest.short_eth_pad_sound_and_runt_rejected_rfc
  (witness := ⟨arp41, trivial⟩)
  (mutant is_complete_short_eth := fun frame => ok (decide (Slice.len frame < 60#usize)))
  (refutes := fun claim => by
    obtain ⟨-, harp, -⟩ := claim arp41
    have hiff := harp (by decide) (by decide) (by decide)
    have htrue : ok (decide (Slice.len arp41 < 60#usize)) = ok true := by
      have hlen : (Slice.len arp41).val = 41 := by decide
      have hlt : Slice.len arp41 < 60#usize := by scalar_tac
      simp [hlt]
    obtain ⟨pkt, hdec, -, -⟩ := hiff.mp htrue
    have htrunc : Link.Arp.decode ((arp41.val.drop 14).map Link.ofWire) = .error .truncated := by
      decide
    rw [htrunc] at hdec
    cases hdec)
  (pin := 12709285645593141704)

/-- Stack with an expired `want_wake` timer (`1000 ms`) while `icmp.len = 0` and `reasm.earliest = U64.MAX`. -/
def stackWithWantWake : Stack :=
  { baseStack with
    ip := { baseIp with host := { baseIp.host with want_wake := 1000#u64 } } }

private theorem want_wake_ip_wake :
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
      IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
      stackWithWantWake.ip = ok 1000#u64 := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
    fictionet_layer_ip.reasm.Reassembly.wake
  simp only [stackWithWantWake, baseIp, show ¬ (0#usize > 0#usize) by decide,
    show (1000#u64 < core.num.U64.MAX) by decide, ↓reduceIte, Std.bind_ok]

/-! ### 5. `needs_ip_drain_complete_rfc` (Item 25: `want_wake` busy-poll fix) -/

#rfc_acceptance StackDifftest.needs_ip_drain_complete_rfc
  (witness := ⟨stackWithWantWake, trivial⟩)
  (mutant tx.Stack.needs_ip_drain := fun s => do
    let i ←
      fictionet_layer_ip.reasm.Reassembly.wake
        IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
        s.ip.reasm
    ok ((s.ip.host.icmp.len > 0#usize) || (i <= s.last_now)))
  (refutes := fun claim => by
    obtain ⟨hw, -⟩ := claim stackWithWantWake
    have h := hw 1000#u64 want_wake_ip_wake (by decide)
    unfold fictionet_layer_ip.reasm.Reassembly.wake at h
    simp only [stackWithWantWake, baseStack, baseIp, Std.bind_ok, Result.ok.injEq,
      show ¬ (0#usize > 0#usize) by decide,
      show ¬ (core.num.U64.MAX ≤ 1000#u64) by decide, decide_false, Bool.or_self] at h
    exact Bool.noConfusion h)
  (pin := 3386118384021863542)

/-! ### 6. `tcp_mss_fits_ip_payload_max_rfc` (Item 26: `MSS_V6 = 1220` vs `payload_max.2 = mtu - 40`) -/

#rfc_acceptance StackDifftest.tcp_mss_fits_ip_payload_max_rfc
  (witness := ⟨1500#usize, by unfold FictionetSpec.Ip.ipv6MinMtu; decide, by decide, trivial⟩)
  (mutant fictionet_stack.ip_layer := fun _ =>
    ok (some { baseIp with host := { baseIp.host with payload_max := (1480#u32, 1239#u32) } }))
  (refutes := fun claim => by
    obtain ⟨ip, hip, hfit6, -, -⟩ := claim 1500#usize (by unfold FictionetSpec.Ip.ipv6MinMtu; decide) (by decide)
    simp only [Result.ok.injEq, Option.some.injEq] at hip
    subst hip
    rw [fictionet_layer_tcp.conn.MSS_V6_val] at hfit6
    unfold TcpProtoSpec.fixedHeaderLen at hfit6
    simp at hfit6)
  (pin := 9902475778963652418)

end StackDifftestAcceptance
