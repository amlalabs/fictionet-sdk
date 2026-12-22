import IpLayer.Effect.Configured
import NetProofs.Lemmas.Configured.Storage
import NetProofs.Lemmas.Configured.StackNew
import RfcFormTcpInPlace
import FictionetStack
import StackProofs.Lemmas.StackMemory
import StackProofs.Effect.SetLoopback
import NetProofs.Lemmas.FacadeTime
import StorageLaws
import StackProofs.Top.Glue.PollInitialIfaceReadback
import StackForm
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import IpLayer.Top.Pads
import IpLayer.Top.Rfc.Reasm6Delivers
import UdpLayer.Top.CallForm
import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Top.CallForm.PseudoHeaderOnesSumSwap
import TcpLayer.Top.CallForm.ReportClosed
import TcpLayer.Top.CallForm.TcpMeetsRfc
import TcpLayer.Lemmas.Phases.PrepareStep
import TcpLayer.Lemmas.Handshake.DeviceMss
import LinkLayer.Effect.Header
import TcpLayer.Top.Phases.PhaseFourTimers
import TcpLayer.Top.Assembly.Discharges.ArrivePhaseOnePlus
import TcpLayer.Top.Assembly.Discharges.RowEmitPlusResidualOfMinimal
import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged
import TcpLayer.Top.Assembly.Discharges.TimerRowUnsentPlusOfMinimal
import IpLayer.Effect.Build
import IpLayer.Effect.HostNew
import IpLayer.Effect.IcmpNew
import IpLayer.Effect.MemoryLayout
import IpLayer.Effect.New
import StackProofs.Effect.Stack.New
import FictionetStack.Groups.Stack_configure_loop0
import StackProofs.Effect.Stack.ConfigureLoops
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Lemmas.IpLimits

/-! # `NetTopCore` support: helpers, constructor decomposition and seam lemmas -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open scoped TcpLayerTop

set_option autoImplicit false

namespace NetTopCore

variable {R MB : Usize}


/-! ## Basic monadic and list helpers -/

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

abbrev bind_eq_ok_elim := @TcpLayerArrive.bind_ok_inv

theorem forall2_snoc_left {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {x : α} {ys : List β},
      List.Forall₂ R (xs ++ [x]) ys → ∃ y, R x y
  | [], x, _, h => by
    cases h with
    | cons hxy _ => exact ⟨_, hxy⟩
  | _ :: xs, x, _, h => by
    cases h with
    | cons _ htail => exact forall2_snoc_left htail

/-! ## 1. `IpArena` storage laws and `Stack.new` constructor decomposition -/

theorem ip_build_of_ip_new_and_configured {R MB : Usize} (mtu : Usize)
    (loopback : Bool) (limits : fictionet_layer_ip.memory.Limits) (ip ip_cfg : ArrayIp R MB)
    (hmtu_lo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (validLimits : fictionet_layer_ip.memory.limits_valid limits mtu = ok true)
    (hnew : fictionet_layer_ip.Ip.new (IpMem R MB) (stackIpConfig mtu loopback) limits
      (stackIpArenas R MB) = ok (some ip))
    (hcfg : fictionet_layer_ip.Ip.configured (IpMem R MB) ip = ok ip_cfg) :
    fictionet_layer_ip.Ip.build (IpMem R MB) (stackIpConfig mtu loopback) limits (stackIpArenas R MB)
      (emptySlice fictionet_layer_ip.Cidr4)
      (emptySlice fictionet_layer_ip.Cidr6)
      (emptySlice U32)
      (emptySlice U128) = ok (some ip_cfg) := by
  have hlo : 576 ≤ mtu.val := by
    unfold FictionetSpec.Ip.ipv4MinReassembly at hmtu_lo; exact hmtu_lo
  obtain ⟨half64, hhalf64, hhalf64v⟩ := ok_of_spec
    (U64.div_spec (x := core.num.U64.MAX) (y := 2#u64) (by decide +revert))
  have hempty : ∀ α : Type, Slice.len (emptySlice α) = 0#usize := fun α =>
    UScalar.eq_of_val_eq (by simp [emptySlice, Slice.len])

  have hvalid : fictionet_layer_ip.Ip.addrs_valid (IpMem R MB)
      (emptySlice fictionet_layer_ip.Cidr4) (emptySlice fictionet_layer_ip.Cidr6) = ok true := by
    unfold fictionet_layer_ip.Ip.addrs_valid
    have hl0 : fictionet_layer_ip.Ip.addrs_valid_loop0 (emptySlice fictionet_layer_ip.Cidr4) true 0#usize = ok true := by
      rw [fictionet_layer_ip.Ip.addrs_valid_loop0]
      simp [emptySlice, Slice.len]
    have hl1 : fictionet_layer_ip.Ip.addrs_valid_loop1 (emptySlice fictionet_layer_ip.Cidr6) true 0#usize = ok true := by
      rw [fictionet_layer_ip.Ip.addrs_valid_loop1]
      simp [emptySlice, Slice.len]
    rw [hl0, Std.bind_ok, hl1]
  obtain ⟨layout, halfUsize, dataPlusHdr, hchecks⟩ :=
    IpEffect.buildChecks_of_limits_valid (config := stackIpConfig mtu loopback)
      (limits := limits) (addrs6 := emptySlice fictionet_layer_ip.Cidr6)
      validLimits hhalf64
      (by show (64#u8 : U8) ≠ 0#u8; decide)
      (by show (60000#u64 : U64) ≠ 0#u64; decide)
      (by
        show (60000#u64 : U64).val ≤ half64.val
        have hmax64 : core.num.U64.MAX.val = 18446744073709551615 := by decide +revert
        have h2_64 : (2#u64 : U64).val = 2 := rfl
        have h60 : (60000#u64 : U64).val = 60000 := rfl
        rw [hhalf64v, hmax64, h2_64, h60]
        omega)
      (by
        show fictionet_layer_ip.PATH_MTU_EXPIRY_MS.val ≤ fictionet_layer_ip.PATH_MTU_EXPIRY_MS.val
        exact Nat.le_refl _)
      (by
        show fictionet_layer_ip.PATH_MTU_EXPIRY_MIN6_MS.val ≤ fictionet_layer_ip.PATH_MTU_EXPIRY_MS.val
        unfold fictionet_layer_ip.PATH_MTU_EXPIRY_MIN6_MS fictionet_layer_ip.PATH_MTU_EXPIRY_MS
        decide)
      (by
        show (IpEffect.buildMinMtu (emptySlice fictionet_layer_ip.Cidr6)).val ≤ mtu.val
        rw [IpEffect.buildMinMtu_val]
        simp only [emptySlice, Slice.from]
        exact hlo)
      rfl
  exact IpEffect.ip_build_empty_of_new_and_configured (IpMem R MB) _ _ _ _ _ _ _
    (hempty _) (hempty _) (hempty _) (hempty _) hchecks hvalid hnew hcfg

/-- An accepted link provides the receive-MSS room for IPv4. IPv6 also
requires the enabled-family check before it can deliver a segment. -/
theorem tcp_receive_mss_room_of_link_new
    (config : fictionet_layer_link.memory.Config) (arenas : _)
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources) (mtu : U32) (link : ArrayLink)
    (network : fictionet_proto_tcp.segment.Network)
    (created : fictionet_layer_link.Link.new LinkMem config arenas medium address sources mtu =
      ok (some link))
    (familyEnabled : match network with
      | .V4 _ _ => True
      | .V6 _ _ => fictionet_layer_link.Link.ipv6_disabled LinkMem link = ok false) :
    12 < (TcpEffect.deviceMss network mtu).val := by
  apply TcpLayerDeviceMss.deviceMss_gt_12_of_net_mtu
  cases network with
  | V4 =>
    exact LinkEffect.link_new_device_mtu_min LinkMem config arenas medium address sources mtu link created
  | V6 =>
    have sameMtu := (LinkEffect.link_new_device_mtu LinkMem config arenas medium address sources mtu link
      created).1
    rw [LinkEffect.ipv6_disabled_eq, sameMtu] at familyEnabled
    have enough := of_decide_eq_false (Result.ok_injective familyEnabled)
    change ¬ mtu.val < fictionet_layer_link.nd.MIN_LINK_MTU.val at enough
    simpa [fictionet_layer_link.nd.MIN_LINK_MTU] using Nat.le_of_not_gt enough

/-- A new link's clock is 0, so advancing it to 0 changes nothing. -/
theorem link_new_advanced_zero {arenas : ArrayLinkArenas} {medium : fictionet_layer_link.Medium}
    {address : Std.Array U8 6#usize} {sources : fictionet_layer_link.Sources} {deviceMtu : U32}
    {link : ArrayLink}
    (created : fictionet_layer_link.Link.new LinkMem fictionet_layer_link.memory.Config.DEFAULT
      arenas medium address sources deviceMtu = ok (some link)) :
    LinkEffect.advancedLink link 0#u64 = link := by
  obtain ⟨_, _, _, _, _, _, _, _, now, _, _⟩ :=
    StackGlue.Poll.link_new_initial_fields arenas medium address sources deviceMtu link created
  have zero : LinkEffect.advancedNow link.now 0#u64 = link.now := by
    apply UScalar.eq_of_val_eq
    rw [LinkEffect.advancedNow_val, now]
    simp
  simp [LinkEffect.advancedLink, zero]

/-- **`Stack.new` and the layer constructors**: successful construction
reads back the link, clock, and actual validated IP limits; the empty-list
`Ip.build` call produces the configured IP state before the empty
`Ip.configure6` call increments `six.changes` to `1`. -/
theorem stack_new_parts {R MB : Usize}
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize)
    (mtu : Usize)
    (sources : fictionet_layer_link.Sources)
    (st : Stack R MB)
    (hmtu_lo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (start : Stack.new R MB medium address mtu sources 0#u64 = ok (some st)) :
    (∃ larenas,
      fictionet_layer_link.memory.ArenasArraysArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.arrays =
        ok larenas ∧
      fictionet_layer_link.Link.new LinkMem fictionet_layer_link.memory.Config.DEFAULT
        larenas medium address sources (UScalar.cast .U32 mtu) = ok (some st.link)) ∧
    ∃ limits ip_built, StackDifftest.configuredIpLimits R MB = ok limits ∧
      fictionet_layer_ip.Ip.build (IpMem R MB) (stackIpConfig mtu false) limits (stackIpArenas R MB)
        (emptySlice fictionet_layer_ip.Cidr4) (emptySlice fictionet_layer_ip.Cidr6)
        (emptySlice U32) (emptySlice U128) = ok (some ip_built) ∧
      st.ip = { ip_built with host := { ip_built.host with six := { ip_built.host.six with changes := 1#u64 } } } ∧
      st.last_now = 0#u64 ∧
      ∃ ip, fictionet_layer_ip.Ip.new (IpMem R MB) (stackIpConfig mtu false) limits (stackIpArenas R MB) =
        ok (some ip) ∧ fictionet_layer_ip.Ip.configured (IpMem R MB) ip = ok ip_built := by
  obtain ⟨⟨arenas, link, arenasEq, linkNew, linkEq⟩, clock, _, _, _, _, _, _, _, _,
      ip, ip_cfg, limits, computed, valid, created, configured, ipEq, _, _⟩ :=
    StackGlue.Poll.stack_new_initial_parts medium address mtu sources 0#u64 st start
  have built := ip_build_of_ip_new_and_configured mtu false limits ip ip_cfg
    hmtu_lo valid created configured
  exact ⟨⟨arenas, arenasEq, by rw [linkEq, link_new_advanced_zero linkNew]; exact linkNew⟩,
    limits, ip_cfg, computed, built, ipEq, clock, ip, created, configured⟩

theorem net_stack_new_parts {R MB : Usize}
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize)
    (loopback : Bool) (sources : fictionet_layer_link.Sources) (stack : Stack R MB)
    (mtuLo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (run : netStackNew R MB medium address mtu loopback sources = ok (some stack)) :
    (∃ arenas,
      fictionet_layer_link.memory.ArenasArraysArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.arrays =
        ok arenas ∧
      fictionet_layer_link.Link.new LinkMem fictionet_layer_link.memory.Config.DEFAULT
        arenas medium address sources (UScalar.cast .U32 mtu) = ok (some stack.link)) ∧
    ∃ limits ip_built, StackDifftest.configuredIpLimits R MB = ok limits ∧
      fictionet_layer_ip.Ip.build (IpMem R MB) (stackIpConfig mtu loopback) limits (stackIpArenas R MB)
        (emptySlice fictionet_layer_ip.Cidr4) (emptySlice fictionet_layer_ip.Cidr6)
        (emptySlice U32) (emptySlice U128) = ok (some ip_built) ∧
      stack.ip = { ip_built with host := { ip_built.host with six := { ip_built.host.six with changes := 1#u64 } } } := by
  obtain ⟨initialized, start, applied⟩ := netStackNew_some run
  obtain ⟨⟨arenas, link, arenasEq, linkNew, linkEq⟩, _, _, _, _, _, _, _, _, _,
      ip, ip_cfg, limits, computed, valid, created, configured, ipEq, _, _⟩ :=
    StackGlue.Poll.stack_new_set_loopback_parts medium address mtu sources 0#u64 loopback start applied
  have built := ip_build_of_ip_new_and_configured mtu loopback limits ip ip_cfg
    mtuLo valid created configured
  exact ⟨⟨arenas, arenasEq, by rw [linkEq, link_new_advanced_zero linkNew]; exact linkNew⟩,
    limits, ip_cfg, computed, built, ipEq⟩

/-- Broadcast arena readback derived directly through a native `Stack`: connects
`s.link.ipv4_broadcasts` to `LinkStationSend.wrap_sends` using the live prefix
`s.link.ipv4_broadcasts.val.take s.link.broadcasts_len.val` and preserves
limited broadcast (`255.255.255.255`). -/
theorem stack_wrap_sends_broadcast_readback (s : Stack R MB) (now : U64)
    (rq : fictionet_interface_packets.Frame Std.U32)
    (a : Std.Array U8 4#usize) (out : Slice U8)
    (st : Link.Arp.Station) (tbl : Link.Arp.Table)
    (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (eth : s.link.medium = .Ethernet) (hop : rq.next_hop = .V4 a)
    (prepared : LinkLayerState.ArrayLink)
    (answered : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      LinkMem s.link rq = ok (.Now hd, prepared))
    (room : hd.len.val ≤ out.length) (fits : out.length ≤ 1514)
    (hrd : st.hrd = Link.Arp.hrdEthernet) (hw : st.hw = s.link.address.val.map Link.ofWire)
    (individual : (s.link.address.val.getD 0 0#u8).val % 2 = 0)
    (cache : ∀ n ∈ s.link.neighbours.to_slice.val, n.kept = .Resolved → s.link.now.val < n.until.val →
      ∀ b : Std.Array U8 4#usize, core.num.U32.from_be_bytes b = n.address →
        (⟨Link.Eth.etherTypeIPv4, b.val.map Link.ofWire, n.link.val.map Link.ofWire⟩ : Link.Arp.Entry) ∈ tbl)
    (hint_ok : s.link.neighbour_hint.until ≠ 0#u64 →
      ∃ n, s.link.neighbours.to_slice.val[s.link.neighbour_hint.at.val]? = some n ∧
        n.kept = .Resolved ∧ n.address = s.link.neighbour_hint.address ∧
        n.link = s.link.neighbour_hint.link ∧ n.until = s.link.neighbour_hint.until) :
    LinkMem.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.link.ipv4_broadcasts =
      ok s.link.ipv4_broadcasts.to_slice ∧
    fictionet_layer_link.Link.broadcast4 LinkMem s.link core.num.U32.MAX = ok true ∧
    ∃ s' out', fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
        LinkMem s.link now rq out = ok (s', out') ∧
      s' = { s.link with neighbour_hint := s'.neighbour_hint } ∧
      hd.len.val = 14 ∧ hd.least.val = 60 ∧ out'.length = out.length ∧
      out'.val.drop 14 = out.val.drop 14 ∧
      Link.Eth.SendsIpv4 st tbl ⟨a.val.map Link.ofWire, (out.val.drop 14).map Link.ofWire, rq.tos.val⟩
        (.frame (out'.val.map Link.ofWire ++ List.replicate (hd.least.val - out.length) 0))
        (fun p => p = [255, 255, 255, 255] ∨
          ∃ b : Std.Array U8 4#usize, p = b.val.map Link.ofWire ∧
            let address := core.num.U32.from_be_bytes b
            address = core.num.U32.MAX ∨
              (address &&& 3#u32) = 3#u32 ∧
                address ∈ s.link.ipv4_broadcasts.val.take s.link.broadcasts_len.val) := by
  have hbcast : LinkMem.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.link.ipv4_broadcasts =
      ok s.link.ipv4_broadcasts.to_slice := rfl
  have hmax : fictionet_layer_link.Link.broadcast4 LinkMem s.link core.num.U32.MAX = ok true := by
    obtain ⟨known, run, iff⟩ := ok_of_spec
      (LinkStationSend.broadcast4_spec LinkMem s.link _ hbcast core.num.U32.MAX)
    rw [run, iff.2 (Or.inl rfl)]
  exact ⟨hbcast, hmax, by
    simpa only [Std.Array.val_to_slice] using
      LinkStationSend.wrap_sends LinkMem s.link s.link.neighbours.to_slice rfl
        s.link.ipv4_broadcasts.to_slice hbcast now rq a out st tbl hd eth hop prepared answered
        room fits hrd hw individual cache hint_ok⟩

/-- Broadcast arena readback derived through `netStackNew`: a freshly initialized
net stack has `broadcasts_len = 0`, reads back its broadcast arena slice,
preserves limited broadcast `255.255.255.255`, and matches no other directed
broadcast until configured. -/
theorem net_stack_new_broadcast_readback
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize)
    (loopback : Bool) (sources : fictionet_layer_link.Sources) (stack : Stack R MB)
    (mtuLo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (run : netStackNew R MB medium address mtu loopback sources = ok (some stack)) :
    stack.link.broadcasts_len = 0#usize ∧
    LinkMem.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref stack.link.ipv4_broadcasts =
      ok stack.link.ipv4_broadcasts.to_slice ∧
    fictionet_layer_link.Link.broadcast4 LinkMem stack.link core.num.U32.MAX = ok true ∧
    ∀ addr : U32, addr ≠ core.num.U32.MAX →
      fictionet_layer_link.Link.broadcast4 LinkMem stack.link addr = ok false := by
  obtain ⟨⟨arenas, _, hnew⟩, _⟩ := net_stack_new_parts medium address mtu loopback sources stack mtuLo run
  obtain ⟨_, _, _, _, hblen, _, _, _, _, _, _⟩ :=
    StackGlue.Poll.link_new_initial_fields arenas medium address sources (UScalar.cast .U32 mtu) stack.link hnew
  refine ⟨hblen, rfl, ?_, ?_⟩
  · have h0 := LinkStationSend.broadcast4_zero_capacity LinkMem stack.link
      stack.link.ipv4_broadcasts.to_slice rfl (Or.inl (by rw [hblen]; rfl)) core.num.U32.MAX
    simpa using h0
  · intro addr hne
    have h0 := LinkStationSend.broadcast4_zero_capacity LinkMem stack.link
      stack.link.ipv4_broadcasts.to_slice rfl (Or.inl (by rw [hblen]; rfl)) addr
    simpa [hne] using h0

/-- With every router place empty, `default_router` answers none (0). -/
theorem default_router_zero_of_empty (nd_st : fictionet_layer_link.nd.Nd
    fictionet_layer_link.memory.Arrays
    (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
    (Std.Array fictionet_layer_link.nd.Own 4#usize)
    (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
    (Std.Array fictionet_layer_link.nd.Router6 2#usize) (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize)
    (Std.Array fictionet_layer_link.OwedUp 32#usize))
    (hrt : nd_st.routers.val = List.replicate 2 fictionet_layer_link.nd.NO_ROUTER6)
    {out : U128}
    (hok : fictionet_layer_link.nd.Nd.default_router LinkMem nd_st = ok out) :
    out = 0#u128 := by
  have hno_rt : fictionet_layer_link.nd.NO_ROUTER6.address = 0#u128 := by
    unfold fictionet_layer_link.nd.NO_ROUTER6; rfl
  have hlen_rt : fictionet_layer_link.nd.Nd.routers_len LinkMem nd_st = ok 2#usize := by
    unfold fictionet_layer_link.nd.Nd.routers_len
    change (do let s ← ok nd_st.routers.to_slice; ok (Slice.len s)) = ok 2#usize
    simp only [Std.bind_ok, Result.ok.injEq]
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Std.Array.val_to_slice, nd_st.routers.property]
  have hreach_zero : ∀ (rem : Nat) (idx : Usize) (res : U128), idx.val + rem = 2 →
      fictionet_layer_link.nd.Nd.reachable_router_loop LinkMem nd_st 2#usize idx = ok res →
      res = 0#u128 := by
    intro rem
    induction rem with
    | zero =>
      intro idx res hsum hcall
      have hnot : ¬ (idx < 2#usize) := by intro hlt; have : idx.val < 2 := hlt; omega
      rw [fictionet_layer_link.nd.Nd.reachable_router_loop] at hcall
      simp [hnot] at hcall
      exact hcall.symm
    | succ rem ih =>
      intro idx res hsum hcall
      have hlt2 : idx.val < 2 := by omega
      have hlt_u : idx < 2#usize := hlt2
      rw [fictionet_layer_link.nd.Nd.reachable_router_loop] at hcall
      simp only [hlt_u, ↓reduceIte] at hcall
      obtain ⟨s, hs, hcall⟩ := bind_eq_ok_elim hcall
      have hs_eq : s = nd_st.routers.to_slice := by
        change LinkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref nd_st.routers = ok s at hs
        rw [LinkLayerState.mem_routers_ref, Result.ok.injEq] at hs
        exact hs.symm
      subst hs_eq
      obtain ⟨r, hr, hcall⟩ := bind_eq_ok_elim hcall
      obtain ⟨r', hr', hr'v⟩ := ok_of_spec
        (Slice.index_usize_spec nd_st.routers.to_slice idx
          (by simp [Slice.length, Std.Array.val_to_slice, nd_st.routers.property]; omega))
      rw [hr', Result.ok.injEq] at hr; subst hr
      have hr'v' : r' = nd_st.routers.val[idx.val]'(by rw [nd_st.routers.property]; exact hlt2) := by
        simpa [Std.Array.val_to_slice] using hr'v
      have hr_addr : r'.address = 0#u128 := by
        have hget : nd_st.routers.val[idx.val]? = some r' := by
          rw [List.getElem?_eq_getElem (by rw [nd_st.routers.property]; exact hlt2), hr'v']
        rw [hrt, List.getElem?_replicate] at hget
        simp only [hlt2, ↓reduceIte, Option.some.injEq] at hget
        rw [← hget]; exact hno_rt
      obtain ⟨o_res, _, hcall⟩ := bind_eq_ok_elim hcall
      simp only [hr_addr, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcall
      obtain ⟨idx1, hidx1, hcall⟩ := bind_eq_ok_elim hcall
      obtain ⟨idx1', hidx1', hidx1'v⟩ := ok_of_spec
        (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
      rw [hidx1', Result.ok.injEq] at hidx1; subst hidx1
      have h1 : (1#usize : Usize).val = 1 := rfl
      exact ih idx1' res (by omega) hcall
  have hlen_sl : Slice.len nd_st.routers.to_slice = 2#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Std.Array.val_to_slice, nd_st.routers.property]
  have hall_zero : ∀ (k : Usize) (r : fictionet_layer_link.nd.Router6),
      Slice.index_usize nd_st.routers.to_slice k = ok r → r.address = 0#u128 := by
    intro k r hk
    by_cases hlt2 : k.val < 2
    · obtain ⟨r', hr', hr'v⟩ := ok_of_spec
        (Slice.index_usize_spec nd_st.routers.to_slice k
          (by simp [Slice.length, Std.Array.val_to_slice, nd_st.routers.property]; omega))
      rw [hr', Result.ok.injEq] at hk; subst hk
      have hr'v' : r' = nd_st.routers.val[k.val]'(by rw [nd_st.routers.property]; exact hlt2) := by
        simpa [Std.Array.val_to_slice] using hr'v
      have hget : nd_st.routers.val[k.val]? = some r' := by
        rw [List.getElem?_eq_getElem (by rw [nd_st.routers.property]; exact hlt2), hr'v']
      rw [hrt, List.getElem?_replicate] at hget
      simp only [hlt2, ↓reduceIte, Option.some.injEq] at hget
      rw [← hget]; exact hno_rt
    · exfalso
      simp [Slice.index_usize, Std.Array.val_to_slice, nd_st.routers.property, hlt2] at hk
  have hany_zero : ∀ (rem : Nat) (step : Usize) (res : U128), step.val + rem = 2 →
      fictionet_layer_link.nd.Nd.any_router_loop nd_st.router_next nd_st.routers.to_slice 2#usize step
        = ok res → res = 0#u128 := by
    intro rem
    induction rem with
    | zero =>
      intro step res hsum hcall
      have hnot : ¬ (step < 2#usize) := by intro hlt; have : step.val < 2 := hlt; omega
      rw [fictionet_layer_link.nd.Nd.any_router_loop] at hcall
      simp [hnot] at hcall
      exact hcall.symm
    | succ rem ih =>
      intro step res hsum hcall
      have hlt_u : step < 2#usize := by have : step.val < 2 := by omega
                                        exact this
      rw [fictionet_layer_link.nd.Nd.any_router_loop] at hcall
      simp only [hlt_u, ↓reduceIte] at hcall
      obtain ⟨_, _, hcall⟩ := bind_eq_ok_elim hcall
      obtain ⟨at1, _, hcall⟩ := bind_eq_ok_elim hcall
      obtain ⟨r, hr, hcall⟩ := bind_eq_ok_elim hcall
      simp only [hall_zero at1 r hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hcall
      obtain ⟨step1, hstep1, hcall⟩ := bind_eq_ok_elim hcall
      obtain ⟨s', hs', _⟩ := ok_of_spec
        (Usize.add_spec (x := step) (y := 1#usize) (by scalar_tac))
      rw [hs', Result.ok.injEq] at hstep1; subst hstep1
      have h1 : (1#usize : Usize).val = 1 := rfl
      exact ih s' res (by scalar_tac) hcall
  unfold fictionet_layer_link.nd.Nd.default_router
    fictionet_layer_link.nd.Nd.reachable_router at hok
  rw [hlen_rt, Std.bind_ok] at hok
  obtain ⟨reach, hreach, hok⟩ := bind_eq_ok_elim hok
  have hr0 := hreach_zero 2 0#usize reach rfl hreach
  subst hr0
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
  unfold fictionet_layer_link.nd.Nd.any_router at hok
  rw [LinkLayerState.mem_routers_ref, Std.bind_ok] at hok
  simp only [hlen_sl] at hok
  exact hany_zero 2 0#usize out rfl hok

/-! ## 2. Seam compatibility & `sizedDown` upgrade lemmas -/

/-- `Routed.protocol` on `Up Datagram Errored` is total for every upward IP record. -/
theorem routed_up_total {D E : Type} (x : fictionet_interface_datagrams.Up D E) :
    ∃ n, (fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted D E).protocol x = ok n := by
  rcases x with ⟨_ | _⟩ | ⟨_, _⟩ <;> exact ⟨_, rfl⟩

/-- IP's `ipBackUp` refusal relation equals `pairBack Udp.Host.udpBack`. -/
theorem ipBackUp_eq_pairBack :
    RfcFormIpReading.ipBackUp = Machines.Calls.pairBack Udp.Host.udpBack := by
  funext why x
  apply propext
  cases why with
  | Neither b' =>
    simp only [RfcFormIpReading.ipBackUp, Machines.Calls.pairBack,
      fictionet_core.layer.PairRefusal.Neither.injEq]
    constructor
    · rintro (h | ⟨_, _, _, hc⟩)
      · exact h
      · cases hc
    · intro h; exact Or.inl h
  | Refused pu =>
    rcases pu with ⟨dg⟩
    simp only [RfcFormIpReading.ipBackUp, Machines.Calls.pairBack, Udp.Host.udpBack,
      fictionet_core.layer.PairRefusal.Refused.injEq,
      fictionet_interface_datagrams.PortUnreachable.mk.injEq]
    constructor
    · rintro (hc | ⟨pr, d, hx, rfl⟩)
      · cases hc
      · exact ⟨pr, hx⟩
    · rintro ⟨pr, hx⟩
      exact Or.inr ⟨pr, dg, hx, rfl⟩

/-- `TcpProtoSpec.HostCalls.tcpBack` and `Udp.Host.udpBack` are definitionally equal. -/
theorem tcpBack_eq_udpBack :
    TcpProtoSpec.HostCalls.tcpBack = Udp.Host.udpBack := rfl

/-- `Machines.Storage.SliceLawful` implies `TcpLayerTop`'s `lawfulOwedN` notation. -/
theorem lawfulOwed_of_sliceLawful {M Bf Rn Rw Ow : Type}
    (mem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst) :
    lawfulOwedN mem := by
  classical
  refine ⟨fun o => Classical.choose (hOwed o),
    fun o => (Classical.choose_spec (hOwed o)).choose_spec.1,
    fun o => ?_⟩
  let spec_o := (Classical.choose_spec (hOwed o)).choose_spec
  refine ⟨Classical.choose (Classical.choose_spec (hOwed o)), spec_o.2.1, ?_⟩
  intro x hx
  have hwb := spec_o.2.2 x hx
  have href_bx := (Classical.choose_spec (hOwed (Classical.choose (Classical.choose_spec (hOwed o)) x))).choose_spec.1
  exact TcpLayerArrive.ok_inj (href_bx.symm.trans hwb)

/-- Any `MeetsRfc` over a layer with `Rq = NoUnit` and `bound ≤ Usize.max`
upgrades from `sizedDown = True` to `szD` whenever `rd.down (.unit rq octets) o`
entails `szD rq octets.length`. -/
theorem meetsRfc_sizedDown_of_down
    {S E B U W D Bl Ab Rd Rf Ur Q A N K : Type}
    {m : fictionet_core.layer.Takes S Bl Ab Rf Ur fictionet_core.layer.NoUnit Rd N K}
    {api : Machines.Calls.Api S Q A}
    {r : Machines.Rfc E B U W D}
    {rd : Machines.Reading B U W D
      (Machines.Calls.Took Bl N)
      (Machines.Calls.Told Ab A N)
      (Machines.Calls.Asked fictionet_core.layer.NoUnit Ur Q)
      (Machines.Calls.Item Rd Rf)}
    {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
    {Rel : S → List E → List (Machines.Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Q A N) → Prop}
    {szD : Rd → Nat → Prop} {al : Bool} {ev : Option (Bl → Prop)}
    (hm : Machines.Calls.MeetsRfc m api r rd bound back backUp Rel (fun _ _ => True) (fun _ _ => True) al ev)
    (hb : bound ≤ Usize.max)
    (hdown : ∀ rq octets o, rd.down (.unit rq octets) o → szD rq octets.length) :
    Machines.Calls.MeetsRfc m api r rd bound back backUp Rel (fun _ _ => True) szD al ev where
  kept := hm.kept
  arrive := hm.arrive
  call := hm.call
  pull := hm.pull
  header := fun rq _ => nomatch rq
  want := fun _ rq _ => nomatch rq
  prepare := by
    intro s l h now hrel
    obtain ⟨o, s', es, hprep, hrel', hat, hsome, hnone⟩ := hm.prepare now hrel
    refine ⟨o, s', es, hprep, hrel', hat, fun hd ho => ?_, hnone⟩
    obtain ⟨hlen_b, _, hon, hemit, hunsent, hdef⟩ := hsome hd ho
    have hlen_max : hd.len.val ≤ Usize.max := Nat.le_trans hlen_b hb
    let z : Slice U8 :=
      Slice.from (List.replicate hd.len.val 0#u8)
        (by simp only [List.length_replicate]; exact hlen_max)
    have hz_len : z.length = hd.len.val := by simp [z, Slice.length]
    obtain ⟨s'', out', es', _, hout'_len, hrel'', _, _⟩ := hemit z hz_len
    have hkept_dn := (hm.kept hrel'').down
    have hdowns :
        Machines.Calls.downs (h ++ [.down (.unit hd.requested out'.val)]) =
          Machines.Calls.downs h ++ [.unit hd.requested out'.val] := by
      simp [Machines.Calls.downs, List.filterMap_append, Machines.Calls.Ev.asDown]
    rw [hdowns] at hkept_dn
    obtain ⟨o_dn, hrd_dn⟩ := forall2_snoc_left hkept_dn
    have hsz : szD hd.requested out'.val.length := hdown hd.requested out'.val o_dn hrd_dn
    have hval_len : out'.val.length = hd.len.val := by simpa [Slice.length] using hout'_len
    rw [hval_len] at hsz
    exact ⟨hlen_b, hsz, hon, hemit, hunsent, hdef⟩
  unblocked := hm.unblocked
  wake := hm.wake
  progress := hm.progress

theorem udpResolutionReading_unit_sized
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (octets : List U8)
    (o : Udp.Host.ToIp)
    (h : Udp.Host.udpResolutionReading.down (.unit rq octets) o) :
    octets.length = rq.payload.val := by
  cases o with
  | send s => exact h.2.2.2.2.2.2.2.2.2.2.2.symm
  | portUnreachable _ => cases h
  | advise _ _ _ _ => cases h

theorem tcpReading_unit_sized
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (octets : List U8)
    (o : TcpProtoSpec.HostForm.Down)
    (h : TcpProtoSpec.HostCalls.tcpReading.down (.unit rq octets) o) :
    octets.length = rq.payload.val := by
  cases o with
  | reply _ _ _ => exact h.2.2.2.1.symm
  | conn _ _ seg =>
    cases seg with
    | segment _ _ _ _ => exact h.2.2.2.2.2.2.2.1.symm
    | negativeAdvice => cases h

/-- Initial UDP `Recoverable [] 0` with the resolution inputs retained,
extracted from `MeetsRfc` + `Rel s₀ [] []` (via `facts.Coherent` in
`(Udp.Host.formWithResolution Msg facts).Allowed []`). -/
theorem udp_resolution_recoverable_of_meetsRfc
    {S Bl Ab Rd Rf Ur Q A N K : Type}
    {m : fictionet_core.layer.Takes S Bl Ab Rf Ur fictionet_core.layer.NoUnit Rd N K}
    {api : Machines.Calls.Api S Q A}
    {facts : Udp.Host.Facts}
    {rd : Machines.Reading
      (Sum (Udp.Host.FromIp fictionet_interface_datagrams.IcmpMessage) Udp.Host.ResolutionInput)
      (Udp.Host.Up fictionet_interface_datagrams.IcmpMessage)
      Udp.Host.Call Udp.Host.ToIp
      (Machines.Calls.Took Bl N) (Machines.Calls.Told Ab A N)
      (Machines.Calls.Asked fictionet_core.layer.NoUnit Ur Q)
      (Machines.Calls.Item Rd Rf)}
    {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
    {Rel : S → List (Udp.Host.ResolutionEvent fictionet_interface_datagrams.IcmpMessage) →
      List (Machines.Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Q A N) → Prop}
    {sz : fictionet_core.layer.NoUnit → Nat → Prop} {szD : Rd → Nat → Prop}
    {s₀ : S} {al : Bool} {ev : Option (Bl → Prop)}
    (hm : Machines.Calls.MeetsRfc m api
      (Udp.Host.formWithResolution fictionet_interface_datagrams.IcmpMessage facts)
      rd bound back backUp Rel sz szD al ev)
    (hstart : Rel s₀ [] []) :
    (Udp.Host.formWithResolution fictionet_interface_datagrams.IcmpMessage facts).Recoverable [] 0 := by
  obtain ⟨q, hruns⟩ := (hm.kept hstart).allowed
  have hinit : facts.Coherent ∧ q = { udp := { host := { ports := [] } } } := by
    generalize hl : ([] : List (Udp.Host.ResolutionEvent fictionet_interface_datagrams.IcmpMessage)) = l at hruns
    cases hruns with
    | nil h0 => exact h0
    | snoc _ _ => simp at hl
  exact Machines.Rfc.Recoverable.of_finished
    (r := Udp.Host.formWithResolution fictionet_interface_datagrams.IcmpMessage facts)
    ⟨{ udp := { host := { ports := [] } } }, Machines.Rfc.Runs.nil ⟨hinit.1, rfl⟩, rfl, rfl⟩ 0

end NetTopCore
