import Library
import Table
import IpLayer.Effect.Build
import IpLayer.Effect.HostNew
import IpLayer.Effect.IcmpNew
import IpLayer.Effect.New
import IpLayer.Lemmas.Build.Loopback
import LinkLayer.Effect.Advance
import LinkLayer.Effect.NdNew
import LinkLayer.Effect.New
import LinkLayer.Inv.State.Invariant
import StackProofs.Effect.SetLoopback
import FictionetStack.Groups.Stack_configure_loop0
import StackProofs.Effect.Stack.ConfigureLoops
import StackProofs.Effect.Stack.FreshIp
import StackProofs.Effect.Stack.LinkLayer
import StackProofs.Effect.Stack.New
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.Tx.Memory
import StackProofs.Lemmas.IpLimits
import StackProofs.Top.Glue.PollNativeSetGateway4Stages

/-! Readback of `Stack::new` (for arbitrary initial millisecond clock and both
Ethernet and bare-IP media) and `Stack::set_loopback` into the underlying
`Link::new`, `Ip::new`, `Ip::configured`, and `Ip::build` constructors. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open TableProofs (ok_of_spec)

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bindOk := @Library.bind_ok_inv
private abbrev linkMem := StackEffect.Tx.linkMem
private abbrev ipMem (R MB : Usize) := StackEffect.Tx.ipMem R MB
private abbrev ArrayIp (R MB : Usize) := StackEffect.StackIp R MB
private abbrev ArrayIpHost (R MB : Usize) :=
  fictionet_layer_ip.Host (IpArena R MB)
    (Std.Array fictionet_layer_ip.Cidr4 4#usize)
    (Std.Array fictionet_layer_ip.Cidr6 4#usize)
    (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
    (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
    (Std.Array fictionet_layer_ip.reasm.Slot 4#usize)
    (Std.Array U8 R)
    (Std.Array fictionet_layer_ip.icmp.Message 4#usize)
    (Std.Array U8 MB)
    (Std.Array fictionet_layer_ip.PathMtu4 61#usize)
    (Std.Array fictionet_layer_ip.Pmtu6 61#usize)

/-- Empty slice helper for initial IP address and multicast group lists. -/
def initEmptySlice (α : Type) : Slice α :=
  Slice.from [] (by simp)

/-- Initial IP configuration used by `Stack::new` and `Stack::set_loopback`. -/
def initStackIpConfig (mtu : Usize) (loopback : Bool) : fictionet_layer_ip.Config :=
  { gateway4 := 0#u32
    gateway6 := 0#u128
    hop_limit := 64#u8
    mtu := mtu
    path_mtu_expiry_ms := (fictionet_layer_ip.PATH_MTU_EXPIRY_MS, fictionet_layer_ip.PATH_MTU_EXPIRY_MS)
    reassembly_timeout_ms := 60000#u64
    any_ip := false
    loopback }

theorem link_new_initial_fields
    (arenas : LinkLayerState.ArrayArenas) (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize) (sources : fictionet_layer_link.Sources)
    (deviceMtu : U32) (link : LinkLayerState.ArrayLink)
    (hnew : fictionet_layer_link.Link.new linkMem fictionet_layer_link.memory.Config.DEFAULT
      arenas medium address sources deviceMtu = ok (some link)) :
    link.medium = medium ∧
    link.device_mtu = deviceMtu ∧
    link.nd.link_mtu = deviceMtu ∧
    link.addresses_len = 0#usize ∧
    link.broadcasts_len = 0#usize ∧
    link.neighbours.val = List.replicate 8 fictionet_layer_link.NO_NEIGHBOUR ∧
    link.neighbours_used = 0#usize ∧
    link.nd.own_len = 0#usize ∧
    link.now = 0#u64 ∧
    link.due = core.num.U64.MAX ∧
    link.arp_due = core.num.U64.MAX := by
  match LinkEffect.link_new_to_run linkMem fictionet_layer_link.memory.Config.DEFAULT
      arenas medium address sources deviceMtu (some link) hnew with
  | .created (nbSlice := nbSlice) (nbFilled := nbFilled) (nbBack := nbBack)
      (ndCall := hnd) (nbMut := hmut) (nbFill := hfill) (fields := f) .. =>
    obtain ⟨_, ndRun⟩ := LinkEffect.nd_new_to_run linkMem sources.nd sources.dad
      arenas.own arenas.neighbours6 arenas.routers6 arenas.destinations6 deviceMtu _ hnd
    have hmutEq : (nbSlice, nbBack) = (arenas.neighbours.to_slice, LinkLayerState.arrayMutBack arenas.neighbours) := by
      rw [LinkLayerState.mem_nb_mut, LinkLayerState.array_as_mut_eq arenas.neighbours, ok.injEq] at hmut
      exact hmut.symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmutEq
    obtain ⟨nbFilled', hnbOk, _, hnbVal⟩ := ok_of_spec
      (core.slice.Slice.fill.spec fictionet_layer_link.Neighbour.Insts.CoreCloneClone
        arenas.neighbours.to_slice fictionet_layer_link.NO_NEIGHBOUR
        (LinkLayerState.nb_clone_eq fictionet_layer_link.NO_NEIGHBOUR))
    rw [hnbOk, ok.injEq] at hfill
    subst nbFilled
    simp only [Slice.length, Std.Array.val_to_slice, arenas.neighbours.property] at hnbVal
    have hnbRep : link.neighbours.val = List.replicate 8 fictionet_layer_link.NO_NEIGHBOUR := by
      rw [f.neighboursEq, LinkLayerState.arrayMutBack_val _ _ (by rw [hnbVal]; simp)]
      simpa using hnbVal
    exact ⟨f.mediumEq, f.deviceMtuEq, by rw [f.ndEq]; exact ndRun.linkMtuEq,
      f.addressesLenEq, f.broadcastsLenEq, hnbRep, f.neighboursUsedEq,
      by rw [f.ndEq]; exact ndRun.ownLenEq, f.nowEq, f.dueEq, f.arpDueEq⟩

theorem set_ipv4_broadcasts_noop_on_fresh (link : LinkLayerState.ArrayLink)
    (hblen : link.broadcasts_len = 0#usize)
    (hnb : link.neighbours.val = List.replicate 8 fictionet_layer_link.NO_NEIGHBOUR)
    (hnbu : link.neighbours_used = 0#usize)
    (harp : link.arp_due = core.num.U64.MAX)
    (broadcasts : Slice U32) (hempty : broadcasts.val = []) :
    fictionet_layer_link.Link.set_ipv4_broadcasts linkMem link broadcasts = ok link := by
  have hnoNb : fictionet_layer_link.NO_NEIGHBOUR.address = 0#u32 ∧
      fictionet_layer_link.NO_NEIGHBOUR.kept = .Empty ∧
      fictionet_layer_link.NO_NEIGHBOUR.want = .No := by
    unfold fictionet_layer_link.NO_NEIGHBOUR; exact ⟨rfl, rfl, rfl⟩
  have hlenNb : ∀ (l : LinkLayerState.ArrayLink),
      fictionet_layer_link.Link.neighbours_len linkMem l = ok 8#usize := by
    intro l
    unfold fictionet_layer_link.Link.neighbours_len
    change (do let s ← ok l.neighbours.to_slice; ok (Slice.len s)) = ok 8#usize
    simp only [Std.bind_ok, ok.injEq]
    exact UScalar.eq_of_val_eq (by simp [Slice.len, Std.Array.val_to_slice, l.neighbours.property])
  have hloop0 : fictionet_layer_link.Link.set_ipv4_broadcasts_loop0
      link.broadcasts_capacity broadcasts link.ipv4_broadcasts.to_slice 0#usize =
      ok (link.ipv4_broadcasts.to_slice, 0#usize) := by
    rw [fictionet_layer_link.Link.set_ipv4_broadcasts_loop0]
    have hlen0 : Slice.len broadcasts = 0#usize :=
      UScalar.eq_of_val_eq (by simp [Slice.len, hempty])
    rw [hlen0]; simp
  have hbackId : LinkLayerState.arrayMutBack link.ipv4_broadcasts link.ipv4_broadcasts.to_slice =
      link.ipv4_broadcasts := by
    apply Std.Array.ext
    simp [Std.Array.val_to_slice, link.ipv4_broadcasts.property]
  have hloop1 : fictionet_layer_link.Link.set_ipv4_broadcasts_loop1 linkMem
      link.medium link.receive_limit link.device_mtu link.address link.addresses link.addresses_len
      link.ipv4_broadcasts link.broadcasts_capacity 0#usize link.neighbours 0#usize
      link.neighbour_hint link.keep_ms link.unreachable_ms link.resolution_serial link.nd
      link.owed link.owed_start link.owed_len link.owed_up link.owed_up_start link.owed_up_len
      link.upward_notices link.now link.due link.arp_due link.deferred link.last_deferral
      link.prior_deferral 0#usize =
      ok (link.medium, link.receive_limit, link.device_mtu, link.address, link.addresses,
        link.addresses_len, link.ipv4_broadcasts, link.broadcasts_capacity, 0#usize,
        link.neighbours, 0#usize, link.neighbour_hint, link.keep_ms, link.unreachable_ms,
        link.resolution_serial, link.nd, link.owed, link.owed_start, link.owed_len,
        link.owed_up, link.owed_up_start, link.owed_up_len, link.upward_notices, link.now,
        link.due, link.arp_due, link.deferred, link.last_deferral, link.prior_deferral) := by
    rw [fictionet_layer_link.Link.set_ipv4_broadcasts_loop1]; simp
  have htrim : ∀ (l : LinkLayerState.ArrayLink), l.neighbours_used = 0#usize →
      fictionet_layer_link.Link.trim_neighbours linkMem l = ok l := by
    intro l hu0
    unfold fictionet_layer_link.Link.trim_neighbours
    change (do let s ← ok l.neighbours.to_slice
               let i ← fictionet_layer_link.Link.trim_neighbours_loop l.neighbours_used s
               ok { l with neighbours_used := i }) = ok l
    simp only [Std.bind_ok, hu0]
    rw [fictionet_layer_link.Link.trim_neighbours_loop]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, ok.injEq]
    cases l; simp_all
  have hloopArp : ∀ (rem : Nat) (idx : Usize), idx.val + rem = 8 →
      fictionet_layer_link.Link.next_arp_loop linkMem
        link.medium link.receive_limit link.device_mtu link.address link.addresses link.addresses_len
        link.ipv4_broadcasts link.broadcasts_capacity 0#usize link.neighbours 0#usize
        link.neighbour_hint link.keep_ms link.unreachable_ms link.resolution_serial link.nd
        link.owed link.owed_start link.owed_len link.owed_up link.owed_up_start link.owed_up_len
        link.upward_notices link.now link.due link.arp_due link.deferred link.last_deferral
        link.prior_deferral 8#usize core.num.U64.MAX idx = ok core.num.U64.MAX := by
    intro rem
    induction rem with
    | zero =>
      intro idx hsum
      have hnot : ¬ (idx < 8#usize) := by intro hlt; have : idx.val < 8 := hlt; omega
      rw [fictionet_layer_link.Link.next_arp_loop]; simp [hnot]
    | succ rem ih =>
      intro idx hsum
      have hlt8 : idx.val < 8 := by omega
      have hltU : idx < 8#usize := hlt8
      obtain ⟨n1, hn1, hn1v⟩ := ok_of_spec
        (Slice.index_usize_spec link.neighbours.to_slice idx
          (by simp [Slice.length, Std.Array.val_to_slice, link.neighbours.property]; exact hlt8))
      have hn1Eq : n1 = fictionet_layer_link.NO_NEIGHBOUR := by
        have hget : link.neighbours.val[idx.val]? = some n1 := by
          rw [List.getElem?_eq_getElem (by rw [link.neighbours.property]; exact hlt8)]
          simpa [Std.Array.val_to_slice] using hn1v.symm
        rw [hnb, List.getElem?_replicate] at hget
        simp only [hlt8, ↓reduceIte, Option.some.injEq] at hget
        exact hget.symm
      obtain ⟨idx1, hidx1, hidx1v⟩ := ok_of_spec
        (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
      have hrefNb : Std.Array.Insts.CoreConvertAsRefSlice.as_ref link.neighbours =
          ok link.neighbours.to_slice := rfl
      rw [fictionet_layer_link.Link.next_arp_loop]
      simp only [hltU, ↓reduceIte]
      rw [hrefNb, Std.bind_ok, hn1, Std.bind_ok, hn1Eq, hnoNb.2.1, hnoNb.2.2]
      simp only [Std.bind_ok, Bool.and_self, Bool.false_eq_true, ↓reduceIte, hidx1]
      exact ih idx1 (by have h1 : (1#usize : Usize).val = 1 := rfl; omega)
  unfold fictionet_layer_link.Link.set_ipv4_broadcasts fictionet_layer_link.Link.next_arp
  have hmut : linkMem.coreconvertAsMutSelf_AddressesSliceU32Inst.as_mut link.ipv4_broadcasts =
      ok (link.ipv4_broadcasts.to_slice, LinkLayerState.arrayMutBack link.ipv4_broadcasts) := rfl
  rw [hmut, Std.bind_ok]; simp only [Std.uncurry_apply_pair]
  rw [hloop0, Std.bind_ok]; simp only [Std.uncurry_apply_pair, hbackId, hnbu]
  rw [hloop1, Std.bind_ok]; simp only [Std.uncurry_apply_pair]
  rw [htrim _ rfl, Std.bind_ok, hlenNb, Std.bind_ok, hloopArp 8 0#usize rfl]
  cases link; simp_all

theorem install_routes_none_id {R MB : Usize} (h : ArrayIpHost R MB)
    (hr4 : h.routes4_len = 0#usize) (hr6 : h.routes6_len = 0#usize)
    (hl4 : h.last4 = (0#u32, none)) (hl4u : h.last4_until = core.num.U64.MAX)
    (hl6 : h.last6 = (0#u128, 0#u128, none)) (hl6u : h.last6_until = core.num.U64.MAX) :
    install_routes h fictionet_layer_ip.given.Routing.NONE = ok h := by
  unfold install_routes
  simp only [fictionet_layer_ip.Host.clear_routes4, bind_ok]
  rw [install_routes_loop0]
  simp [fictionet_layer_ip.given.Routing.NONE, fictionet_layer_ip.Host.clear_routes6]
  rw [install_routes_loop1]
  simp; cases h; simp_all

theorem ip_new_initial_fields {R MB : Usize} {limits : fictionet_layer_ip.memory.Limits}
    (mtu : Usize) (ip : ArrayIp R MB)
    (hnew : fictionet_layer_ip.Ip.new (ipMem R MB) (initStackIpConfig mtu false) limits
      (StackEffect.stackIpArenas R MB) = ok (some ip)) :
    ip.host.v4_len = 0#usize ∧ ip.host.v6_len = 0#usize ∧
    ip.host.config = initStackIpConfig mtu false ∧ ip.host.now = 0#u64 ∧
    ip.host.icmp.len = 0#usize ∧
    ip.host.routes4_len = 0#usize ∧ ip.host.routes6_len = 0#usize ∧
    ip.host.last4 = (0#u32, none) ∧ ip.host.last4_until = core.num.U64.MAX ∧
    ip.host.last6 = (0#u128, 0#u128, none) ∧ ip.host.last6_until = core.num.U64.MAX ∧
    ip.host.six.len = 0#usize ∧ ip.host.six.gateway = 0#u128 ∧
    ip.host.six.router = 0#u128 ∧ ip.host.six.changes = 0#u64 ∧ ip.host.link_mtu6 = 0#u32 := by
  cases (IpEffect.ip_new_effect (ipMem R MB) _ _ _ _).mp hnew with
  | created _ _ _ icmpNew hostNew _ hostEq _ =>
    obtain ⟨_, host⟩ := (IpEffect.host_new_effect (ipMem R MB) _ _ _ _ _ _ _ _).mp hostNew
    obtain ⟨_, owed⟩ := (IpEffect.icmp_new_effect (ipMem R MB) _ _ _ _).mp icmpNew
    rw [hostEq, host.outEq]
    simp [IpEffect.hostNewState, owed.lenEq, fictionet_layer_ip.NO_CONFIGURED6, initStackIpConfig]

theorem ip_configure6_empty_on_empty {R MB : Usize} (ip : ArrayIp R MB) (now : U64)
    (hv6 : ip.host.v6_len = 0#usize) (hicmp : ip.host.icmp.len = 0#usize)
    (hcfgGw6 : ip.host.config.gateway6 = 0#u128)
    (hl6 : ip.host.last6 = (0#u128, 0#u128, none)) (hl6u : ip.host.last6_until = core.num.U64.MAX)
    (hslen : ip.host.six.len = 0#usize) (hsgw : ip.host.six.gateway = 0#u128)
    (hsrt : ip.host.six.router = 0#u128) :
    fictionet_layer_ip.Ip.configure6 (ipMem R MB) ip now
        (initEmptySlice fictionet_layer_ip.Cidr6) 0#u128 =
      ok { ip with host := { ip.host with six := { ip.host.six with changes := core.num.U64.wrapping_add ip.host.six.changes 1#u64 } } } := by
  unfold fictionet_layer_ip.Ip.configure6
  have hcfg6Eq : fictionet_layer_ip.CONFIGURED6 = ok 8#usize := by
    unfold fictionet_layer_ip.CONFIGURED6 fictionet_layer_ip.ADDRESSES
    obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
    rw [hv, ok.injEq]; exact UScalar.eq_of_val_eq (by simpa using hvv)
  have hloop : fictionet_layer_ip.Ip.configure6_loop (initEmptySlice fictionet_layer_ip.Cidr6)
      ip.host.six ip.host.six 0#usize = ok (ip.host.six, 0#usize) := by
    rw [fictionet_layer_ip.Ip.configure6_loop]
    have hlen0 : Slice.len (initEmptySlice fictionet_layer_ip.Cidr6) = 0#usize :=
      UScalar.eq_of_val_eq (by simp [initEmptySlice, Slice.len])
    rw [hlen0, hcfg6Eq]; simp
  rw [hloop, Std.bind_ok]
  have hsixId : ({ ip.host.six with len := 0#usize, gateway := 0#u128 } :
      fictionet_layer_ip.Configured6) = ip.host.six := by
    cases h6 : ip.host.six; simp only [h6] at hslen hsgw; subst hslen; subst hsgw; rfl
  change fictionet_layer_ip.Ip.apply6 (ipMem R MB)
    { ip with host := { ip.host with six := { ip.host.six with len := 0#usize, gateway := 0#u128 } } } now = _
  rw [hsixId]
  have hv6Id : ({ ip.host with v6_len := 0#usize } : ArrayIpHost R MB) = ip.host := by
    cases h : ip.host; simp only [h] at hv6; subst hv6; rfl
  have hhold : ∀ dep : Bool, fictionet_layer_ip.Host.hold6 (ipMem R MB) ip.host dep = ok ip.host := by
    intro dep; unfold fictionet_layer_ip.Host.hold6; rw [fictionet_layer_ip.Host.hold6_loop]
    have hlt : ¬ (0#usize < ip.host.six.len) := by rw [hslen]; exact lt_irrefl _
    simp only [hlt, ↓reduceIte, Std.bind_ok]; rfl
  unfold fictionet_layer_ip.Ip.apply6
  rw [hv6Id, hhold false, Std.bind_ok, hhold true, Std.bind_ok]
  simp only [hsgw, hsrt, hicmp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  simp only [lift, Std.bind_ok, ok.injEq]
  cases ip with
  | mk hst rsm =>
    cases hst
    dsimp only at hcfgGw6 hl6 hl6u ⊢
    cases hcfg : ‹fictionet_layer_ip.Config›
    simp only [hcfg] at hcfgGw6
    subst hcfgGw6; subst hl6; subst hl6u; rfl

theorem ip_configure6_empty_on_fresh {R MB : Usize} (ip : ArrayIp R MB) (now : U64)
    (hv6 : ip.host.v6_len = 0#usize) (hicmp : ip.host.icmp.len = 0#usize)
    (hcfgGw6 : ip.host.config.gateway6 = 0#u128)
    (hl6 : ip.host.last6 = (0#u128, 0#u128, none)) (hl6u : ip.host.last6_until = core.num.U64.MAX)
    (hslen : ip.host.six.len = 0#usize) (hsgw : ip.host.six.gateway = 0#u128)
    (hsrt : ip.host.six.router = 0#u128) (hsch : ip.host.six.changes = 0#u64) :
    fictionet_layer_ip.Ip.configure6 (ipMem R MB) ip now
        (initEmptySlice fictionet_layer_ip.Cidr6) 0#u128 =
      ok { ip with host := { ip.host with six := { ip.host.six with changes := 1#u64 } } } := by
  have bump : core.num.U64.wrapping_add ip.host.six.changes 1#u64 = 1#u64 := by rw [hsch]; decide
  simpa only [bump] using ip_configure6_empty_on_empty ip now hv6 hicmp hcfgGw6 hl6 hl6u hslen hsgw hsrt

private theorem stack_copied_preserves {R MB : Usize} (s self1 : Stack R MB)
    (hc : Stack.copied s = ok self1) :
    self1.link = s.link ∧ self1.ip = s.ip ∧ self1.last_now = s.last_now ∧ self1.turn = s.turn := by
  unfold Stack.copied at hc
  iterate 8 obtain ⟨_, _, hc⟩ := bindOk hc
  rw [← Library.ok_inj hc]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact readback of `Stack::new` for arbitrary `initMs : U64` and arbitrary
medium (`Ethernet` or `Ip`). -/
theorem stack_new_initial_parts {R MB : Usize}
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize)
    (mtu : Usize) (sources : fictionet_layer_link.Sources) (initMs : U64)
    (st : Stack R MB)
    (start : Stack.new R MB medium address mtu sources initMs = ok (some st)) :
    (∃ larenas link0,
      fictionet_layer_link.memory.ArenasArraysArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.arrays =
        ok larenas ∧
      fictionet_layer_link.Link.new linkMem fictionet_layer_link.memory.Config.DEFAULT
        larenas medium address sources (UScalar.cast .U32 mtu) = ok (some link0) ∧
      st.link = LinkEffect.advancedLink link0 initMs) ∧
    st.last_now = initMs ∧
    st.turn = fictionet_core.layer.Turn.First ∧
    st.link_due = core.num.U64.MAX ∧
    st.link.due = core.num.U64.MAX ∧
    st.link.arp_due = core.num.U64.MAX ∧
    st.link.medium = medium ∧
    st.link.device_mtu = UScalar.cast .U32 mtu ∧
    st.link.nd.link_mtu = UScalar.cast .U32 mtu ∧
    (UScalar.cast .U32 mtu : U32).val = mtu.val ∧
    ∃ ip ipCfg limits,
      StackDifftest.configuredIpLimits R MB = ok limits ∧
      fictionet_layer_ip.memory.limits_valid limits mtu = ok true ∧
      fictionet_layer_ip.Ip.new (ipMem R MB) (initStackIpConfig mtu false) limits
        (StackEffect.stackIpArenas R MB) = ok (some ip) ∧
      fictionet_layer_ip.Ip.configured (ipMem R MB) ip = ok ipCfg ∧
      st.ip = { ipCfg with host := { ipCfg.host with six := { ipCfg.host.six with changes := 1#u64 } } } ∧
      st.ip.host.config = initStackIpConfig mtu false ∧
      st.ip.host.now = 0#u64 := by
  rw [StackEffect.new_eq] at start
  obtain ⟨maxMtu, hmaxMtu, start⟩ := bindOk start
  obtain ⟨maxUsize, hmaxUsize, start⟩ := bindOk start
  split at start
  · simp at start
  · rename_i hleMax
    obtain ⟨mtu32, hmtu32, start⟩ := bindOk start
    simp only [lift, ok.injEq] at hmtu32; subst hmtu32
    have hmtuCast : (UScalar.cast .U32 mtu : U32).val = mtu.val := by
      have h65535 : maxMtu = 65535#u32 := Library.ok_inj (hmaxMtu.symm.trans LinkEffect.max_device_mtu_eq)
      subst maxMtu
      simp only [lift, ok.injEq] at hmaxUsize; subst hmaxUsize
      have hmaxVal : (UScalar.cast .Usize 65535#u32 : Usize).val = 65535 := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
      have hmtuLe : mtu.val ≤ 65535 := by
        have : ¬ (mtu.val > (UScalar.cast .Usize 65535#u32 : Usize).val) := hleMax
        omega
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    obtain ⟨oLink, hll, start⟩ := bindOk start
    cases oLink with
    | none => simp at start
    | some link0 =>
      simp only at start
      obtain ⟨oIp, hipl, start⟩ := bindOk start
      cases oIp with
      | none => simp at start
      | some ip =>
        simp only at start
        obtain ⟨larenas, hlarenas, hlinkNew⟩ := StackEffect.link_layer_new hll
        obtain ⟨hlMed, hlDmtu, hlLmtu, hlAlen, hlBlen, hlNb, hlNbu, hlOwn, hlNow, hlDue, hlArp⟩ :=
          link_new_initial_fields larenas medium address sources (UScalar.cast .U32 mtu) link0 hlinkNew
        obtain ⟨limitsV, hlimV, hvalid⟩ := StackDifftest.configuredIpLimits_valid_of_ip_layer hipl
        obtain ⟨limits, config, hlimC, _, _, hcfgRead, hipNew⟩ :=
          StackDifftest.configuredIpLimits_of_ip_layer hipl
        have hlimEq : limitsV = limits := Library.ok_inj (hlimV.symm.trans hlimC)
        subst limitsV
        have hcfgEq : config = initStackIpConfig mtu false :=
          Library.ok_inj (hcfgRead.symm.trans (show fictionet_layer_ip.Config.new mtu =
            ok (initStackIpConfig mtu false) from rfl))
        subst config
        obtain ⟨hipV4, hipV6, hipCfg, hipNow, hipIcmp, hipR4, hipR6, hipL4, hipL4u,
            hipL6, hipL6u, hipSlen, hipSgw, hipSrt, hipSch, _⟩ :=
          ip_new_initial_fields mtu ip hipNew
        rw [LinkEffect.advance_eq, Std.bind_ok] at start
        set link1 := LinkEffect.advancedLink link0 initMs
        obtain ⟨⟨accepted, stackOut⟩, hconf, start⟩ := bindOk start
        have hstEq : stackOut = st := Option.some.inj (Library.ok_inj start)
        subst hstEq
        rw [fictionet_stack.Stack.configure] at hconf
        have himaxEq : fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT = ok 8#usize := by
          unfold fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT fictionet_layer_ip.ADDRESSES
          obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
          rw [hv, ok.injEq]; exact UScalar.eq_of_val_eq (by simpa using hvv)
        have hcount0 : address_count 0#usize = ok 0#usize := by
          unfold address_count; rw [himaxEq, Std.bind_ok]
          simp only [show (0#usize < 8#usize) = true by decide, ↓reduceIte]
        have hidxEmpty : ∀ {α : Type} (a : Std.Array α 8#usize),
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice α)) a { «end» := 0#usize } =
              ok (initEmptySlice α) := by
          intro α a
          obtain ⟨s0, hs0, hs0v⟩ := ok_of_spec
            (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 0#usize }
              a.to_slice (by simp [Slice.length, Std.Array.val_to_slice]))
          change core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 0#usize } a.to_slice = _
          rw [hs0]; congr 1; apply Aeneas.Std.Slice.ext; rw [hs0v.1]; simp [initEmptySlice, List.slice]
        have hvalidEmpty : fictionet_layer_ip.Ip.addrs_valid (ipMem R MB)
            (initEmptySlice fictionet_layer_ip.Cidr4) (initEmptySlice fictionet_layer_ip.Cidr6) = ok true := by
          unfold fictionet_layer_ip.Ip.addrs_valid
          have hl0 : fictionet_layer_ip.Ip.addrs_valid_loop0 (initEmptySlice fictionet_layer_ip.Cidr4)
              true 0#usize = ok true := by
            rw [fictionet_layer_ip.Ip.addrs_valid_loop0]; simp [initEmptySlice, Slice.len]
          have hl1 : fictionet_layer_ip.Ip.addrs_valid_loop1 (initEmptySlice fictionet_layer_ip.Cidr6)
              true 0#usize = ok true := by
            rw [fictionet_layer_ip.Ip.addrs_valid_loop1]; simp [initEmptySlice, Slice.len]
          rw [hl0, Std.bind_ok, hl1]
        rw [hcount0, Std.bind_ok, Std.bind_ok, hidxEmpty, Std.bind_ok, hidxEmpty, Std.bind_ok,
          hvalidEmpty, Std.bind_ok] at hconf
        simp only [↓reduceIte] at hconf
        have noRedirect := ip_new_redirect_unset hipNew
        simp only [fictionet_layer_ip.Host.take_redirect4, noRedirect, Bool.false_eq_true, ↓reduceIte,
          Std.bind_ok, Std.uncurry_apply_pair] at hconf
        have hc0 : Stack.configure_loop0 link1 = ok
            (link1.medium, link1.receive_limit, link1.device_mtu, link1.address, link1.addresses,
             link1.addresses_len, link1.ipv4_broadcasts, link1.broadcasts_capacity, link1.broadcasts_len,
             link1.neighbours, link1.neighbours_used, link1.neighbour_hint, link1.keep_ms,
             link1.unreachable_ms, link1.resolution_serial, link1.nd, link1.owed, link1.owed_start,
             link1.owed_len, link1.owed_up, link1.owed_up_start, link1.owed_up_len,
             link1.upward_notices, link1.now, link1.due, link1.arp_due, link1.deferred,
             link1.last_deferral, link1.prior_deferral) := by
          rw [StackEffect.configure_loop0_eq]; simp [link1, LinkEffect.advancedLink, hlAlen]
        obtain ⟨_, hc0Call, hconf⟩ := bindOk hconf
        rw [hc0, ok.injEq] at hc0Call
        rcases hc0Call with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hv4Id : ({ ip.host with v4_len := 0#usize } : ArrayIpHost R MB) = ip.host := by
          cases h : ip.host; simp only [h] at hipV4; subst hipV4; rfl
        have hc1 : Stack.configure_loop1
            (Std.Array.repeat 8#usize fictionet_layer_ip.NO_CIDR4) 0#usize
            ip.host link1 (Std.Array.repeat 4#usize 0#u32) 0#usize 0#usize =
            ok (ip.host, link1, Std.Array.repeat 4#usize 0#u32, 0#usize) := by
          rw [StackEffect.configure_loop1_eq]; simp
        obtain ⟨⟨host0, linkB, bcast1, bcastCount⟩, hc1Call, hconf⟩ := bindOk hconf
        rw [← noRedirect, hv4Id, hc1, ok.injEq] at hc1Call
        rcases hc1Call with ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨bcastSlice, hbcastSlice, hconf⟩ := bindOk hconf
        have hbcastEmpty : bcastSlice.val = [] := by
          obtain ⟨s0, hs0, hs0v⟩ := ok_of_spec
            (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 0#usize }
              (Std.Array.repeat 4#usize 0#u32).to_slice
              (by simp [Slice.length, Std.Array.val_to_slice]))
          change core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 0#usize } _ = _ at hbcastSlice
          rw [hs0, ok.injEq] at hbcastSlice; rw [← hbcastSlice]; simpa using hs0v.1
        obtain ⟨link2, hbcastCall, hconf⟩ := bindOk hconf
        rw [set_ipv4_broadcasts_noop_on_fresh link1 hlBlen hlNb hlNbu hlArp bcastSlice hbcastEmpty,
          ok.injEq] at hbcastCall
        subst link2
        have hc2 : Stack.configure_loop2 (Std.Array.repeat 8#usize fictionet_layer_ip.NO_CIDR6)
            initMs 0#usize link1 0#usize = ok
            (link1.medium, link1.receive_limit, link1.device_mtu, link1.address, link1.addresses,
             link1.addresses_len, link1.ipv4_broadcasts, link1.broadcasts_capacity, link1.broadcasts_len,
             link1.neighbours, link1.neighbours_used, link1.neighbour_hint, link1.keep_ms,
             link1.unreachable_ms, link1.resolution_serial, link1.nd.own, link1.nd.own_len,
             link1.nd.cache, link1.nd.routers, link1.nd.base_reachable_ms, link1.nd.reachable_ms,
             link1.nd.retrans_ms, link1.nd.cur_hop_limit, link1.nd.link_mtu, link1.nd.dad_transmits,
             link1.nd.solicitations, link1.nd.solicit_at, link1.nd.random, link1.nd.nonces,
             link1.nd.generation, link1.nd.router_told, link1.nd.router_next, link1.nd.dests,
             link1.nd.enabled, link1.nd.enabled_at, link1.nd.rs_delay, link1.nd.last_rs,
             link1.nd.ns_unheld, link1.nd.dest_next, link1.owed, link1.owed_start, link1.owed_len,
             link1.owed_up, link1.owed_up_start, link1.owed_up_len, link1.upward_notices, link1.now,
             link1.due, link1.arp_due, link1.deferred, link1.last_deferral, link1.prior_deferral) := by
          rw [StackEffect.configure_loop2_eq]; simp [link1, LinkEffect.advancedLink, hlOwn]
        obtain ⟨_, hc2Call, hconf⟩ := bindOk hconf
        rw [hc2, ok.injEq] at hc2Call
        rcases hc2Call with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hc3 : Stack.configure_loop3 (Std.Array.repeat 8#usize fictionet_layer_ip.NO_CIDR6)
            initMs 0#usize link1 0#usize = ok link1 := by
          rw [StackEffect.configure_loop3_eq]; simp
        obtain ⟨linkInstalled, hc3Call, hconf⟩ := bindOk hconf
        rw [hc3, ok.injEq] at hc3Call; subst linkInstalled
        obtain ⟨host1, hinst, hconf⟩ := bindOk hconf
        rw [install_routes_none_id ip.host hipR4 hipR6 hipL4 hipL4u hipL6 hipL6u, ok.injEq] at hinst
        subst host1
        obtain ⟨ipCfg, hipConf, hconf⟩ := bindOk hconf
        change fictionet_layer_ip.Ip.configured (ipMem R MB) ip = ok ipCfg at hipConf
        have ipCfgRead := hipConf
        unfold fictionet_layer_ip.Ip.configured at ipCfgRead
        iterate 3 obtain ⟨_, _, ipCfgRead⟩ := bindOk ipCfgRead
        have configuredEq := (Library.ok_inj ipCfgRead).symm
        have hicmpEmpty : ipCfg.host.icmp.len = 0#usize := by rw [configuredEq]; exact hipIcmp
        obtain ⟨ipGw, hipGw, hconf⟩ := bindOk hconf
        obtain ⟨gw⟩ := set_gateway4_stages hipGw
        have hkeptIcmp : gw.kept.icmp = ipCfg.host.icmp := by
          have queueEq := congrArg fictionet_layer_ip.Host.icmp gw.kept_frame
          exact queueEq
        have hrecheck := revalidate_empty_owed { ipCfg with host := gw.kept } initMs .V4
          (by change gw.kept.icmp.len = 0#usize; rw [hkeptIcmp]; exact hicmpEmpty)
        have hgwHost : ipGw.host = gw.kept := Library.ok_inj (gw.recheck.symm.trans hrecheck)
        have hunset : ipCfg.host.redirect4_set = false := by rw [configuredEq]
        obtain ⟨_, hown, htaken⟩ | ⟨hon, _, _⟩ := take_redirect4_host_readback gw.take
        rotate_left
        · rw [hunset] at hon; cases hon
        obtain keptEq | ⟨_, hr, _⟩ := keep_redirect4_host_readback gw.keep
        rotate_left
        · rw [hown] at hr; cases hr
        have hwritten : gatewayWritten ipCfg.host fictionet_layer_ip.given.Routing.NONE.gateway4 =
            ipCfg.host := by
          have h0 : fictionet_layer_ip.given.Routing.NONE.gateway4 = 0#u32 := by
            unfold fictionet_layer_ip.given.Routing.NONE; rfl
          rw [configuredEq, h0]
          unfold gatewayWritten
          cases h : ip.host; simp only [h] at hipCfg; rw [hipCfg]; rfl
        have hipGwEq : ipGw = ipCfg := by
          rw [gw.shape, hgwHost, keptEq, htaken, hwritten]
        rw [hipGwEq] at hconf
        have hcfgGw6 : ipCfg.host.config.gateway6 = 0#u128 := by
          rw [configuredEq]; change ip.host.config.gateway6 = 0#u128; rw [hipCfg]; rfl
        have hcfgNow : ipCfg.host.now = 0#u64 := by rw [configuredEq]; exact hipNow
        have hcfgC : ipCfg.host.config = initStackIpConfig mtu false := by rw [configuredEq]; exact hipCfg
        obtain ⟨ipC6, hipC6, hconf⟩ := bindOk hconf
        have hnone6 : fictionet_layer_ip.given.Routing.NONE.gateway6 = 0#u128 := by unfold fictionet_layer_ip.given.Routing.NONE; rfl
        rw [hnone6] at hipC6
        have hipC6Eq : ipC6 =
            { ipCfg with host := { ipCfg.host with six := { ipCfg.host.six with changes := 1#u64 } } } :=
          Library.ok_inj (hipC6.symm.trans (ip_configure6_empty_on_fresh ipCfg initMs
            (by rw [configuredEq]; exact hipV6) (by rw [configuredEq]; exact hipIcmp)
            hcfgGw6 (by rw [configuredEq]) (by rw [configuredEq])
            (by rw [configuredEq]; exact hipSlen) (by rw [configuredEq]; exact hipSgw)
            (by rw [configuredEq]; exact hipSrt) (by rw [configuredEq]; exact hipSch)))
        obtain ⟨self1, hcopied, hconf⟩ := bindOk hconf
        obtain ⟨hs1Link, hs1Ip, hs1Now, hs1Turn⟩ := stack_copied_preserves _ self1 hcopied
        rw [StackEffect.sync_link_due_eq] at hconf
        have hsync : stackOut.link = self1.link ∧ stackOut.ip = self1.ip ∧
            stackOut.last_now = self1.last_now ∧ stackOut.turn = self1.turn ∧
            stackOut.link_due = core.num.U64.MAX := by
          have hd1 : self1.link.due = core.num.U64.MAX := by rw [hs1Link]; exact hlDue
          have ha1 : self1.link.arp_due = core.num.U64.MAX := by rw [hs1Link]; exact hlArp
          rw [hd1, ha1] at hconf
          simp only [lt_irrefl, ↓reduceIte, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hconf
          rw [← hconf.2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨larenas, link0, hlarenas, hlinkNew, hsync.1.trans hs1Link⟩,
          hsync.2.2.1.trans hs1Now, hsync.2.2.2.1.trans hs1Turn, hsync.2.2.2.2,
          by rw [hsync.1, hs1Link]; exact hlDue,
          by rw [hsync.1, hs1Link]; exact hlArp,
          by rw [hsync.1, hs1Link]; exact hlMed,
          by rw [hsync.1, hs1Link]; exact hlDmtu,
          by rw [hsync.1, hs1Link]; exact hlLmtu,
          hmtuCast,
          ip, ipCfg, limits, hlimC, hvalid, hipNew, hipConf,
          by rw [hsync.2.1, hs1Ip, hipC6Eq],
          by rw [hsync.2.1, hs1Ip, hipC6Eq]; exact hcfgC,
          by rw [hsync.2.1, hs1Ip, hipC6Eq]; exact hcfgNow⟩

/-- Commute `Stack::set_loopback` into `stack_new_initial_parts`. -/
theorem stack_new_set_loopback_parts {R MB : Usize}
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize)
    (mtu : Usize) (sources : fictionet_layer_link.Sources) (initMs : U64) (loopback : Bool)
    {st0 st : Stack R MB}
    (start : Stack.new R MB medium address mtu sources initMs = ok (some st0))
    (setLb : Stack.set_loopback st0 loopback = ok st) :
    (∃ larenas link0,
      fictionet_layer_link.memory.ArenasArraysArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.arrays =
        ok larenas ∧
      fictionet_layer_link.Link.new linkMem fictionet_layer_link.memory.Config.DEFAULT
        larenas medium address sources (UScalar.cast .U32 mtu) = ok (some link0) ∧
      st.link = LinkEffect.advancedLink link0 initMs) ∧
    st.last_now = initMs ∧
    st.turn = fictionet_core.layer.Turn.First ∧
    st.link_due = core.num.U64.MAX ∧
    st.link.due = core.num.U64.MAX ∧
    st.link.arp_due = core.num.U64.MAX ∧
    st.link.medium = medium ∧
    st.link.device_mtu = UScalar.cast .U32 mtu ∧
    st.link.nd.link_mtu = UScalar.cast .U32 mtu ∧
    (UScalar.cast .U32 mtu : U32).val = mtu.val ∧
    ∃ ip ipCfg limits,
      StackDifftest.configuredIpLimits R MB = ok limits ∧
      fictionet_layer_ip.memory.limits_valid limits mtu = ok true ∧
      fictionet_layer_ip.Ip.new (ipMem R MB) (initStackIpConfig mtu loopback) limits
        (StackEffect.stackIpArenas R MB) = ok (some ip) ∧
      fictionet_layer_ip.Ip.configured (ipMem R MB) ip = ok ipCfg ∧
      st.ip = { ipCfg with host := { ipCfg.host with six := { ipCfg.host.six with changes := 1#u64 } } } ∧
      st.ip.host.config = initStackIpConfig mtu loopback ∧
      st.ip.host.now = 0#u64 := by
  rw [StackEffect.set_loopback_eq, ok.injEq] at setLb
  subst st
  obtain ⟨hlink, hnow, hturn, hdue, hldue, harp, hmed, hdmtu, hlmtu, hcast,
      ip, ipCfg, limits, hlim, hval, hnew, hcfg, hipEq, hcfgEq, hipNow⟩ :=
    stack_new_initial_parts medium address mtu sources initMs st0 start
  have hnewLb := IpLayerBuild.ip_new_with_loopback (ipMem R MB) (initStackIpConfig mtu false)
    limits (StackEffect.stackIpArenas R MB) ip loopback hnew
  have hcfgLb := IpLayerBuild.ip_configured_with_loopback (ipMem R MB) ip ipCfg loopback hcfg
  refine ⟨hlink, hnow, hturn, hdue, hldue, harp, hmed, hdmtu, hlmtu, hcast,
    IpLayerBuild.withLoopback ip loopback, IpLayerBuild.withLoopback ipCfg loopback,
    limits, hlim, hval, hnewLb, hcfgLb, ?_, ?_, ?_⟩
  · change IpLayerBuild.withLoopback st0.ip loopback = _
    rw [hipEq]; rfl
  · change { st0.ip.host.config with loopback } = initStackIpConfig mtu loopback
    rw [hcfgEq]; rfl
  · exact hipNow

end StackGlue.Poll
