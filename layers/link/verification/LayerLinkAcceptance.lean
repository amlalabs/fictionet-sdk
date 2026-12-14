import RfcAcceptance
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Top.Nd.Bridge
import RfcFormLinkClassWitnesses
import LinkLayer.Effect.Nd.Source
import LinkLayer.Effect.StaleWouldFillActive

/-! # RFC acceptance: the link layer

The top theorems of `layers/link`, each checked against the link spec
(`rfc/link`). The examples are `rfc/link`'s own: station X (`xMac`,
`xIp`). See `base/core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open Link.Examples

namespace LinkLayerAcceptance

/-- The link's memory of arrays (`memory::Arrays`): the default layout. -/
abbrev Mem := memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

/-- The link over that memory. -/
abbrev ArrayLink := Link memory.Arrays (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
  (Std.Array nd.Own 4#usize) (Std.Array nd.Neighbour6 8#usize) (Std.Array nd.Router6 2#usize)
  (Std.Array nd.Dest6 8#usize) (Std.Array Owed 8#usize) (Std.Array OwedUp 32#usize)

/-- A ChaCha20 stream state for station X's Neighbor Discovery draws, which
the examples below never read. -/
def xRandom : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20 :=
  { generator := ()
    seed := Std.Array.repeat 32#usize 0#u8
    counter := 0#u64
    block := Std.Array.repeat 64#usize 0#u8
    used := 64#usize }

/-- The link as station X: Ethernet at `xMac` (2:0:0:0:0:1), every arena
empty, Neighbor Discovery at its defaults. -/
def x : ArrayLink :=
  { medium := .Ethernet
    receive_limit := core.num.Usize.MAX
    device_mtu := 1500#u32
    address := Std.Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]
    addresses := Std.Array.repeat 4#usize 0#u32
    addresses_len := 0#usize
    ipv4_broadcasts := Std.Array.repeat 4#usize 0#u32
    broadcasts_capacity := 4#usize
    broadcasts_len := 0#usize
    neighbours := Std.Array.repeat 8#usize NO_NEIGHBOUR
    neighbours_used := 0#usize
    neighbour_hint := NeighbourHint.EMPTY
    keep_ms := 60000#u64
    unreachable_ms := 3000#u64
    resolution_serial := 1#u64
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
        solicitations := 0#u8
        solicit_at := core.num.U64.MAX
        random := xRandom
        nonces := xRandom
        generation := 0#u64
        router_told := 0#u128
        router_next := 0#usize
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
    owed_up := Std.Array.repeat 32#usize NOTHING_UP
    owed_up_start := 0#usize
    owed_up_len := 0#usize
    upward_notices := 16#usize
    now := 0#u64
    due := core.num.U64.MAX
    arp_due := core.num.U64.MAX
    deferred := .Never
    last_deferral := .Never
    prior_deferral := .Never }

/-- The cache station X's neighbour arena holds. -/
def xCache : Slice Neighbour := Slice.from (Std.Array.repeat 8#usize NO_NEIGHBOUR).val (by scalar_tac)

theorem x_cache_view :
    Mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref x.neighbours = ok xCache := rfl

/-- The directed broadcasts station X's broadcast arena holds. -/
def xBroadcasts : Slice U32 := Slice.from (Std.Array.repeat 4#usize 0#u32).val (by scalar_tac)

theorem x_broadcasts_view :
    Mem.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref x.ipv4_broadcasts = ok xBroadcasts := rfl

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
    ok (.Now ⟨HEADER, (), MIN_FRAME⟩, x) := by
  have broadcast : core.num.U32.from_be_bytes allOnes = core.num.U32.MAX := by decide
  have cold : Link.cached_link Mem x core.num.U32.MAX x.now = ok none := by
    unfold Link.cached_link
    simp [x, NeighbourHint.EMPTY]
  have slot : Link.destination_slot Mem x toAll.next_hop =
      ok (some BROADCAST, core.num.Usize.MAX) := by
    unfold toAll Link.destination_slot
    simp [lift, broadcast, cold]
  have ready : LinkEffect.HeaderRun Mem x toAll (.Now LinkEffect.resolvedHeader) :=
    .v4 (by simp [toAll, LinkEffect.sendMtu, x]) rfl rfl
      (.resolved (LinkStationSend.destination_broadcast _ _ _ rfl (Or.inl (by unfold x NeighbourHint.EMPTY; rfl)))
        (LinkEffect.stale_v4 Mem x allOnes))
  have decided := LinkEffect.decide_of_run Mem (.now ready rfl slot)
  rw [LinkEffect.header_prepared_now Mem x toAll HEADER MIN_FRAME BROADCAST core.num.Usize.MAX decided]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]

theorem x_cache : ∀ n ∈ xCache.val, n.kept = .Resolved → x.now.val < n.until.val →
    ∀ b : Std.Array U8 4#usize, core.num.U32.from_be_bytes b = n.address →
      (⟨Link.Eth.etherTypeIPv4, b.val.map Link.ofWire, n.link.val.map Link.ofWire⟩ : Link.Arp.Entry) ∈
        ([] : Link.Arp.Table) := by
  intro n hn h0
  change n ∈ List.replicate 8 NO_NEIGHBOUR at hn
  obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
  simp [NO_NEIGHBOUR] at h0

theorem x_hint_ok : x.neighbour_hint.until ≠ 0#u64 →
    ∃ n, xCache.val[x.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
      n.address = x.neighbour_hint.address ∧ n.link = x.neighbour_hint.link ∧
      n.until = x.neighbour_hint.until := by
  intro hnz
  exact absurd (by unfold x NeighbourHint.EMPTY; rfl) hnz

#rfc_acceptance LinkStationSend.wrap_sends
  (witness := ⟨memory.Arrays, _, _, _, _, _, _, _, _, Mem, x, xCache, x_cache_view,
    xBroadcasts, x_broadcasts_view, 0#u64, toAll, allOnes,
    buffer, xStation, [], ⟨HEADER, (), MIN_FRAME⟩, rfl, rfl, x, x_header,
    by simp [buffer, HEADER], by simp [buffer], rfl, rfl, by decide, x_cache, x_hint_ok, trivial⟩)
  (mutant Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap :=
    fun {M A N O N6 R6 D6 W OU} _ s _ _ out => ok (s, out))
  (refutes := fun claim => by
    obtain ⟨s', out', written, -, -, -, -, -, frame⟩ :=
      claim Mem x xCache x_cache_view xBroadcasts x_broadcasts_view 0#u64 toAll allOnes buffer xStation [] ⟨HEADER, (), MIN_FRAME⟩ rfl rfl x x_header
        (by simp [buffer, HEADER]) (by simp [buffer]) rfl rfl (by decide) x_cache x_hint_ok
    simp only [ok.injEq, Prod.mk.injEq] at written
    obtain ⟨-, hOut⟩ := written
    subst hOut
    obtain ⟨-, dst, src, -, -, encoded⟩ := frame
    obtain ⟨pad, -, wire⟩ := encoded.2.2
    let data := (buffer.val.drop 14).map Link.ofWire
    have headerWidth : (dst.toList ++ src.toList).length = 12 := by simp
    have ipv4 : Link.u16 Link.Eth.etherTypeIPv4 = [8, 0] := by decide +kernel
    have wireBytes :
        Link.Eth.header ⟨dst, src, none, .typed Link.Eth.etherTypeIPv4 data⟩ ++ data ++
          pad = (dst.toList ++ src.toList) ++ ([8, 0] ++ data ++ pad) := by
      simp [Link.Eth.header, Link.Eth.Client.lengthType, ipv4, List.append_assoc]
    change buffer.val.map Link.ofWire ++ List.replicate (MIN_FRAME.val - buffer.length) 0 =
      Link.Eth.header ⟨dst, src, none, .typed Link.Eth.etherTypeIPv4 data⟩ ++ data ++
        pad at wire
    rw [wireBytes] at wire
    have etherType := congrArg (fun bytes : Link.Bytes => (bytes.drop 12).take 2) wire
    change ((buffer.val.map Link.ofWire ++ List.replicate (MIN_FRAME.val - buffer.length) 0).drop 12).take 2 =
      (((dst.toList ++ src.toList) ++ ([8, 0] ++ data ++ pad)).drop 12).take 2 at etherType
    have suffix : ((dst.toList ++ src.toList) ++ ([8, 0] ++ data ++ pad)).drop 12 =
        [8, 0] ++ data ++ pad := by
      rw [← headerWidth, List.drop_append_length]
    rw [suffix] at etherType
    have zero : Link.ofWire 0#u8 = 0 := by decide +kernel
    simp [buffer, MIN_FRAME, zero] at etherType)
  (pin := 4294392790899315010)

/-- Default arenas sized for `memory.Config.DEFAULT` (`4, 8, 4, 8, 2, 8, 8`). -/
def defaultArenas : LinkLayerState.ArrayArenas where
  addresses := Std.Array.repeat 4#usize 0#u32
  broadcasts := Std.Array.repeat 4#usize 0#u32
  neighbours := Std.Array.repeat 8#usize NO_NEIGHBOUR
  own := Std.Array.repeat 4#usize nd.NO_OWN
  neighbours6 := Std.Array.repeat 8#usize nd.NO_NEIGHBOUR6
  routers6 := Std.Array.repeat 2#usize nd.NO_ROUTER6
  destinations6 := Std.Array.repeat 8#usize nd.NO_DEST6
  owed := Std.Array.repeat 8#usize NOTHING_OWED
  owed_up := Std.Array.repeat 32#usize NOTHING_UP

/-- Station X's Ethernet address (`02:00:00:00:00:01`). -/
def defaultMac : Std.Array U8 6#usize :=
  Std.Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]

/-- An ND source of 32 zero octets. -/
def defaultSource : fictionet_core.entropy.NdSource := ⟨Std.Array.repeat 32#usize 0#u8⟩

/-- Separate ND and DAD entropy sources for `Link.new`. -/
def defaultSources : Sources := ⟨defaultSource, ⟨Std.Array.repeat 32#usize 0#u8⟩⟩

/-- Check B2 witness: `Link.new` accepts `memory.Config.DEFAULT` on Ethernet
with default arenas and an individual MAC (closed configuration, proved on the
foundations). -/
theorem link_starts_net_default :
    ∃ s₀, Link.new Mem memory.Config.DEFAULT defaultArenas .Ethernet defaultMac defaultSources MTU =
      ok (some s₀) := by
  unfold Link.new
  have hplace16 : memory.owed_up_places OWED_UP 8#usize 8#usize = ok 32#usize := by
    unfold memory.owed_up_places OWED_UP
    simp only [lift, Std.bind_ok, ok.injEq]
    apply UScalar.eq_of_val_eq
    rw [core.num.Usize.saturating_add_val_eq, core.num.Usize.saturating_add_val_eq,
      UScalar.max_USize_eq]
    have hb : 32 < Usize.max := by scalar_tac
    change min Usize.max (min Usize.max (16 + 8) + 8) = 32
    omega
  have hlay : memory.layout memory.Config.DEFAULT =
      ok ⟨4#usize, 8#usize, 4#usize, 8#usize, 2#usize, 8#usize, 8#usize, 16#usize, 32#usize⟩ := by
    unfold memory.layout memory.at_least_one memory.at_least_two memory.Config.DEFAULT
    simp only [ADDRESSES, NEIGHBOURS, nd.ADDRESSES6, nd.NEIGHBOURS6, nd.ROUTERS6, nd.DESTS6, OWED,
      show ¬ (8#usize = 0#usize) by decide, show ¬ (2#usize < 2#usize) by decide,
      ↓reduceIte, Std.bind_ok, hplace16]
    simp [OWED_UP]
  have hfit : memory.Arenas.fit Mem defaultArenas
      ⟨4#usize, 8#usize, 4#usize, 8#usize, 2#usize, 8#usize, 8#usize, 16#usize, 32#usize⟩ = ok true := by
    unfold memory.Arenas.fit defaultArenas
    simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok]
    have hl : ∀ {α : Type} (n : Usize) (v : α), Slice.len (Std.Array.repeat n v).to_slice = n := by
      intro α n v
      apply UScalar.eq_of_val_eq
      simp [Slice.len, Std.Array.to_slice, Std.Array.repeat]
    rw [hl, hl, hl, hl, hl, hl, hl, hl]
    have hplace_fit : memory.owed_up_places 16#usize 8#usize 8#usize = ok 32#usize := by
      simpa [OWED_UP] using hplace16
    rw [hplace_fit, Std.bind_ok]
    simp only [show ¬ (4#usize < 4#usize) by decide, show ¬ (8#usize < 8#usize) by decide,
      show ¬ (2#usize < 2#usize) by decide, show (32#usize ≥ 32#usize) by decide,
      ↓reduceIte, decide_false, Bool.or_self, Bool.false_eq_true, decide_true, Bool.and_self]
  rw [hlay, Std.bind_ok, hfit, Std.bind_ok, LinkEffect.min_device_mtu_eq,
    LinkEffect.max_device_mtu_eq, Std.bind_ok]
  simp only [Std.bind_ok, lift, memory.Config.DEFAULT, UNREACHABLE_DEFAULT_MS, MTU,
    show ¬ (3000#u64 = 0#u64) by decide, show ¬ (1500#u32 < 68#u32) by decide,
    show ¬ (1500#u32 > 65535#u32) by decide,
    not_true_eq_false, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have hidx : ∀ k (hk : k < 6),
      Array.index_usize defaultMac (UScalar.ofNatCore k (by scalar_tac)) =
        ok (defaultMac.val.getD k 0#u8) := by
    intro k hk
    obtain ⟨b, hb, hbv⟩ := LinkStationSend.ok_of_spec
      (Std.Array.index_usize_spec defaultMac (UScalar.ofNatCore k (by scalar_tac))
        (by simp [defaultMac.property]; exact hk))
    rw [hb, hbv]
    have hlt : k < defaultMac.val.length := by rw [defaultMac.property]; exact hk
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  have h0 : Array.index_usize defaultMac 0#usize = ok 2#u8 := hidx 0 (by omega)
  have h1 : Array.index_usize defaultMac 1#usize = ok 0#u8 := hidx 1 (by omega)
  have h2 : Array.index_usize defaultMac 2#usize = ok 0#u8 := hidx 2 (by omega)
  have h3 : Array.index_usize defaultMac 3#usize = ok 0#u8 := hidx 3 (by omega)
  have h4 : Array.index_usize defaultMac 4#usize = ok 0#u8 := hidx 4 (by omega)
  have h5 : Array.index_usize defaultMac 5#usize = ok 1#u8 := hidx 5 (by omega)
  rw [h0, Std.bind_ok, h1, Std.bind_ok, h2, Std.bind_ok, h3, Std.bind_ok, h4, Std.bind_ok,
    h5, Std.bind_ok]
  simp only [show (true && (((2#u8 &&& 1#u8) != 0#u8) ||
      decide ((((((2#u8 ||| 0#u8) ||| 0#u8) ||| 0#u8) ||| 0#u8) ||| 1#u8) = 0#u8))) = false by decide,
    Bool.false_eq_true, ↓reduceIte]
  obtain ⟨r0, hinto, hr0⟩ := LinkEffect.Nd.into_stream_spec defaultSources.nd
  obtain ⟨nonces, hnonces, -⟩ := LinkEffect.Nd.dad_into_stream_spec defaultSources.dad
  obtain ⟨rm, st', hsam, -⟩ := LinkEffect.Nd.sample_from_spec r0 nd.REACHABLE_TIME_MS
    (by simp [nd.REACHABLE_TIME_MS, U32.max, U32.numBits, UScalarTy.numBits]) hr0
  obtain ⟨o1, ho1, -⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Own.Insts.CoreCloneClone defaultArenas.own.to_slice nd.NO_OWN
      (LinkLayerState.own_clone_eq _))
  obtain ⟨c1, hc1, -⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Neighbour6.Insts.CoreCloneClone defaultArenas.neighbours6.to_slice
      nd.NO_NEIGHBOUR6 (LinkLayerState.nb6_clone_eq _))
  obtain ⟨r1, hr1, -⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Router6.Insts.CoreCloneClone defaultArenas.routers6.to_slice
      nd.NO_ROUTER6 (LinkLayerState.router6_clone_eq _))
  obtain ⟨ds1, hds1, -⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Dest6.Insts.CoreCloneClone defaultArenas.destinations6.to_slice
      nd.NO_DEST6 (LinkLayerState.dest6_clone_eq _))
  obtain ⟨nb1, hnb1, -⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec Neighbour.Insts.CoreCloneClone defaultArenas.neighbours.to_slice
      NO_NEIGHBOUR (LinkLayerState.nb_clone_eq _))
  obtain ⟨up1, hup1, -⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec OwedUp.Insts.CoreCloneClone defaultArenas.owed_up.to_slice
      NOTHING_UP (LinkLayerState.up_clone_eq _))
  let nd₀ : LinkLayerState.ArrayNd :=
    { own := LinkLayerState.arrayMutBack defaultArenas.own o1
      own_len := 0#usize
      cache := LinkLayerState.arrayMutBack defaultArenas.neighbours6 c1
      routers := LinkLayerState.arrayMutBack defaultArenas.routers6 r1
      base_reachable_ms := nd.REACHABLE_TIME_MS
      reachable_ms := rm
      retrans_ms := nd.RETRANS_TIMER_MS
      cur_hop_limit := 0#u8
      link_mtu := nd.MAX_ETHERNET_MTU
      dad_transmits := nd.DUP_ADDR_DETECT_TRANSMITS
      solicitations := 0#u8
      solicit_at := core.num.U64.MAX
      random := st'
      nonces := nonces
      generation := 0#u64
      router_told := 0#u128
      router_next := 0#usize
      dests := LinkLayerState.arrayMutBack defaultArenas.destinations6 ds1
      enabled := .No
      enabled_at := 0#u64
      rs_delay := 0#u64
      last_rs := .Never
      ns_unheld := .Never
      dest_next := 0#usize }
  have hnd : nd.Nd.new Mem defaultSources.nd defaultSources.dad defaultArenas.own defaultArenas.neighbours6
      defaultArenas.routers6 defaultArenas.destinations6 1500#u32 = ok nd₀ := by
    unfold nd.Nd.new
    simp [hinto, hnonces, hsam, LinkLayerState.array_as_mut_eq, ho1, hc1, hr1, hds1, nd₀, nd.MAX_ETHERNET_MTU]
  apply Exists.intro
  simp [hnd, LinkLayerState.array_as_mut_eq, hnb1, hup1, OWED_UP]
  rfl

#rfc_acceptance LinkLayerNdBridge.link_meets_rfc
  (witness := ⟨memory.Config.DEFAULT, defaultArenas, .Ethernet, defaultMac, defaultSources, MTU,
    Classical.choose link_starts_net_default, Classical.choose_spec link_starts_net_default, trivial⟩)
  (mutant Link.call :=
    fun {M A N O N6 R6 D6 W OU} _ s _ _ => ok (fictionet_interface_packets.LinkAnswer.Done, s))
  (refutes := fun claim => by
    obtain ⟨s₀, hstart⟩ := link_starts_net_default
    obtain ⟨Rel, hRel0, hMeets⟩ :=
      claim memory.Config.DEFAULT defaultArenas .Ethernet defaultMac defaultSources MTU s₀ hstart
    obtain ⟨ans, s1, es, hcall, hRel1, -, -⟩ :=
      hMeets.call 0#u64 fictionet_interface_packets.LinkCall.Parameters trivial hRel0
    change ok (fictionet_interface_packets.LinkAnswer.Done, s₀) = ok (ans, s1) at hcall
    rw [ok.injEq, Prod.mk.injEq] at hcall
    obtain ⟨hans, -⟩ := hcall
    subst hans
    have hkept := hMeets.kept hRel1
    have habove := hkept.above
    have hup := hkept.up
    simp only [List.nil_append, Machines.Calls.tookAbove, Machines.Calls.ups,
      List.filterMap, Machines.Calls.Ev.asUp, _root_.Link.Calls.linkReading] at habove hup
    let c := _root_.Link.Calls.linkLayerConfig defaultMac defaultSources.nd false
      nd.sample_from KEEP_MS memory.Config.DEFAULT.unreachable_ms
      memory.Config.DEFAULT.upward_notices nd.REACHABLE_TIME_MS
      (_root_.Link.Calls.linkRouterPlaces
        Mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst defaultArenas.routers6)
      MTU
    have hmem_ab : _root_.Link.Calls.Above.queryParameters ∈
        es.flatMap (_root_.Link.Calls.rfc c).above := by
      rw [habove]; simp
    obtain ⟨e, he_mem, he_ab⟩ := List.mem_flatMap.mp hmem_ab
    cases e with
    | queryParameters p =>
      have hmem_up : _root_.Link.Calls.Up.answerParameters p ∈
          (_root_.Link.Calls.rfc c).madeUp es :=
        List.mem_flatMap.mpr ⟨.queryParameters p, he_mem, List.mem_singleton.mpr rfl⟩
      generalize hm : (_root_.Link.Calls.rfc c).madeUp es = ups at hup hmem_up
      cases hup with
      | cons hu hnil =>
        cases hnil
        have heq := List.mem_singleton.mp hmem_up
        dsimp only at hu
        rw [← heq] at hu
        cases hu
    | station se =>
      cases se <;>
        first | exact absurd he_ab List.not_mem_nil | (have h := List.mem_singleton.mp he_ab; cases h)
    | _ =>
      first | exact absurd he_ab List.not_mem_nil | (have h := List.mem_singleton.mp he_ab; cases h))
  (pin := 17143242638143110766)

#print axioms link_starts_net_default
#print axioms LinkLayerNdBridge.link_meets_rfc

/--
info: #stack_shape LinkLayerNdBridge.link_meets_rfc: accepted
constructor: start, fictionet_layer_link.Link.new on [config, arenas, medium, address, sources, deviceMtu] builds s₀
form: Machines.Calls.MeetsRfc
starts: LinkLayerAcceptance.link_starts_net_default
-/
#guard_msgs in
#stack_shape LinkLayerNdBridge.link_meets_rfc (starts := LinkLayerAcceptance.link_starts_net_default)

end LinkLayerAcceptance

/-! # RFC acceptance: the link layer's Neighbor Discovery

The top theorems of `LinkNdHostRfc`, each checked against `rfc/link`'s
`LinkNdHost` (RFC 4861, RFC 4862). Each mutant gives an answer the spec
rules out on one input: a solicitation or advertisement that teaches
nothing, an advertisement that leaves an INCOMPLETE entry as it was, a
first packet that starts no resolution, an answer to the unspecified
source sent back to it, a test that never ends or never finds a
duplicate. See `base/core/verification/README.md`, "The RFC acceptance test". -/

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
  (pin := 3393451236173045660)

#rfc_acceptance LinkNdHostRfc.ra_learn_rfc
  (witness := ⟨some peer, none, trivial⟩)
  (mutant nd.ra_learn := fun _ e => ok e)
  (refutes := fun claim => by
    have h := claim (some peer) none
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 9120402233389531009)

#rfc_acceptance LinkNdHostRfc.na_update_rfc
  (witness := ⟨false, true, false, some peer, some waiting, trivial⟩)
  (mutant nd.na_update := fun _ _ _ _ e => ok (e, nd.NO_ACTIONS))
  (refutes := fun claim => by
    have h := claim false true false (some peer) (some waiting)
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 5374578470895850987)

#rfc_acceptance LinkNdHostRfc.nud_step_rfc
  (witness := ⟨none, .Send .No, trivial⟩)
  (mutant nd.nud_step := fun e _ => ok (e, nd.NO_ACTIONS))
  (refutes := fun claim => by
    have h := claim none (.Send .No)
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 17775659140610100249)

#rfc_acceptance LinkNdHostRfc.na_reply_rfc
  (witness := ⟨false, peer, 0#u128, 2#u128, 1#u128, false, false, true, trivial⟩)
  (mutant nd.na_reply := fun router link source _ target _ _ _ =>
    ok ⟨source, router, true, true, target, some link⟩)
  (refutes := fun claim => by
    have h := claim false peer 0#u128 2#u128 1#u128 false false true
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 10295174591495387708)

#rfc_acceptance LinkNdHostRfc.needs_dad_rfc
  (witness := ⟨1#u8, false, trivial⟩)
  (mutant nd.needs_dad := fun _ _ => ok true)
  (refutes := fun claim => by
    have h := claim 0#u8 false
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 17244841570063118626)

#rfc_acceptance LinkNdHostRfc.dad_on_ns_rfc
  (witness := ⟨0#u128, 0#u64, 0#u64, ⟨1#u32⟩, trivial⟩)
  (mutant nd.dad_on_ns := fun _ _ _ _ => ok nd.Verdict.Pending)
  (refutes := fun claim => by
    have h := claim 0#u128 0#u64 0#u64 ⟨1#u32⟩
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 8318620038415777810)

#rfc_acceptance LinkNdHostRfc.dad_done_rfc
  (witness := ⟨1#u32, 1000#u64, 0#u64, 1000#u64, ⟨1#u32⟩, trivial⟩)
  (mutant nd.dad_done := fun _ _ _ _ _ => ok nd.Verdict.Pending)
  (refutes := fun claim => by
    have h := claim 1#u32 1000#u64 0#u64 1000#u64 ⟨1#u32⟩
    rw [Std.WP.spec_ok] at h
    revert h
    decide +kernel)
  (pin := 6826016553461412677)

#rfc_coverage (spec := Link.Spec.NdHost)
  Link.Nd.Host.nsLearn => LinkNdHostRfc.ns_learn_rfc
  Link.Nd.Host.raLearn => LinkNdHostRfc.ra_learn_rfc
  Link.Nd.Host.naUpdate => LinkNdHostRfc.na_update_rfc
  Link.Nd.Host.nudStep => LinkNdHostRfc.nud_step_rfc
  Link.Nd.Host.naReply => LinkNdHostRfc.na_reply_rfc
  Link.Nd.Host.NeedsDad => LinkNdHostRfc.needs_dad_rfc
  Link.Nd.Host.dadOnNs => not covered
  Link.Nd.Host.dadDone => LinkNdHostRfc.dad_done_rfc
  Link.Nd.Host.dadOnNsNonce => LinkNdHostRfc.dad_on_ns_rfc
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
  Link.Nd.Host.nextInTurn => not covered
  Link.Nd.Host.passOver => not covered
  Link.Nd.Host.redirectLearn => not covered
  Link.Nd.Host.slaac => not covered
  Link.Arp.RequestSpacing => not covered
  Link.Arp.FlushOk => not covered

/-! The envelope rules (`LinkProtoSpec`), kept out of the link codec's list
(`protocols/link/verification/ProtoLinkAcceptance.lean` gives each one's reason). `link_meets_rfc` reaches the first five through
`layers/link/verification/rfc-form/RfcFormLinkCalls.lean`, which this test does not
unfold, so none is covered here: `EncodesInEthernet`, `EthFrameOk` and
`Ipv6PacketMatches` by every NA, NS and RS the layer sends
(`LinkLayerProgress.build_*_encodes`, `LinkLayerNdWire.sender_wellFormed`),
`Ipv6Encodes` by IP's IPv6 sends, `ReceivesInEthernet` through
`LinkLayer/Lemmas/Receive/`. `Recommended` (the sender's SHOULDs) has no theorem
yet. `ProtectedRedirectMaximal` and `SameEnvelope` are about a Redirect under
ESP, which the layer never sends. -/
#rfc_coverage (spec := Link.Spec.Core)
  Link.Nd.EncodesInEthernet => not covered
  Link.Nd.EncodesInEthernetUpTo => not covered
  Link.Nd.EthFrameOk => not covered
  Link.Nd.Ipv6PacketMatches => not covered
  Link.Nd.Ipv6Encodes => not covered
  Link.Nd.Ipv6EncodesUpTo => not covered
  Link.Nd.ReceivesInEthernet => not covered
  Link.Nd.ReceivesInEthernetConfigured => not covered
  Link.Nd.Recommended => not covered
  Link.Nd.ProtectedRedirectMaximal => not covered
  Link.Nd.SameEnvelope => not covered

end LinkNdAcceptance

/-! The report of checks C5, C6, C7 and of the readings' configuration (B3, E):
`#stack_shape_report` (`RfcAcceptance.lean`, "The shape report").
Report only: it prints what it reads and fails no build, so it has no
`#guard_msgs`. -/
#stack_shape_report LinkLayerNdBridge.link_meets_rfc
