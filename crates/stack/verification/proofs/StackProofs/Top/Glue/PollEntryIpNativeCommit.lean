import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv
import StackProofs.Top.Glue.PollEntryIpCommitNative
import StackProofs.Top.Glue.PollNativeIpAdmissionMeaning

/-! A native configuration keeps the evolved IP invariant down to an MTU of 68, at the state
the change gives. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- What a configuration leaves in the IP host, at any MTU the interface accepts. -/
abbrev IpNativePostCommit (before : stackOn! lm im) (addrs6 : Array Cidr6 8#usize) (addrs6_len : Usize)
    (routing : fictionet_layer_ip.given.Routing) (out : stackOn! lm im) : Prop :=
  IpConfiguredPostCommit before addrs6 addrs6_len routing out 68

/-- A configuration installs an address as unique only where the state before held one
reported unique. -/
theorem _root_.IpLayerTop.IpCommit.Fits.assigned_before {change : IpCommit} {gateway4 : U32} {q : Whole.State}
    (fits : change.Fits gateway4 q) (none : q.six.assigned = []) : change.six.assigned = [] := by
  by_contra some'
  obtain ⟨address, inside⟩ := List.exists_mem_of_ne_nil _ some'
  obtain ⟨entry, configured, on, _⟩ := six_assigned_mem.mp inside
  have same := fits.flags entry configured
  unfold sixFlags at same
  cases found : q.six.configured.find? fun old => decide (old.cidr.1 = entry.cidr.1) with
  | none => rw [found] at same; simp [on] at same
  | some old =>
    rw [found] at same
    have on' : old.assigned = true := by simpa [on] using (congrArg Prod.fst same).symm
    have member : old.cidr ∈ q.six.assigned :=
      six_assigned_mem.mpr ⟨old, List.mem_of_find?_eq_some found, on', rfl⟩
    rw [none] at member; cases member

/-- With no IPv6 address reported unique before a configuration, none is after it. -/
theorem commitOf_assignedFrom_nil {before out : stackOn! lm im} {gateway4 : U32} {q : Whole.State}
    (fits : (commitOf before out).Fits gateway4 q)
    (six : q.six.configured = configuredOf before.ip.host.six)
    (none : IpLayerSix.assignedFrom before.ip.host.six 0 = []) :
    IpLayerSix.assignedFrom out.ip.host.six 0 = [] := by
  have old := IpLayerReconfig.assigned_configuredOf before.ip.host.six q.six six
  rw [none, List.map_nil] at old
  have new := IpLayerReconfig.assigned_configuredOf out.ip.host.six (commitOf before out).six rfl
  rw [fits.assigned_before old] at new
  exact List.map_eq_nil_iff.mp new.symm

/-- A configuration the native host accepts, from the clock it reached, fits the state before it and keeps the
invariant at the state the rule gives. `base` is `c` but for its two gateways. Nothing is
asked of the Redirect, of the owed messages, or of the addresses before or after. -/
theorem IpNativeEvolvedInv.commit
    {before out : stackOn! lm im} {addrs4 : Array Cidr4 8#usize} {len4 : Usize}
    {addrs6 : Array Cidr6 8#usize} {len6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    {base c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State}
    (stages : NativeStackConfigureStages before addrs4 len4 addrs6 len6 routing out)
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 before.ip q)
    (aged : q.aged = before.ip.host.now.val)
    (config : c = { base with gateway4 := c.gateway4, gateway6 := c.gateway6 }) :
    let change := commitOf before out
    let q' := change.state base ⟨c.gateway4, e4, r4⟩ q
    IpNativePostCommit before addrs6 len6 routing out ∧
    change.Fits c.gateway4 q ∧
    redirOf out.ip.host = change.redirect base ⟨c.gateway4, e4, r4⟩ ∧
    IpNativeEvolvedInv { c with gateway4 := change.gateway4, gateway6 := change.gateway6 }
      change.addrs4 change.addrs6 (triedRoutes4 out.ip) (triedRoutes6 out.ip) g4 g6 out.ip q' := by
  intro change q'
  have routing4 : routing4Of before.ip = ⟨c.gateway4, e4, r4⟩ := by
    obtain ⟨s4, read, _, taken⟩ := inv.addr4
    have : s4 = before.ip.host.v4.to_slice := Result.ok_injective read.symm
    subst this
    have addrs : liveAddrs4 before.ip = e4 := by
      rw [← taken]; simp only [Array.val_to_slice, liveAddrs4]
    show (⟨before.ip.host.config.gateway4, liveAddrs4 before.ip, triedRoutes4 before.ip⟩ : IpRouting4) = _
    rw [inv.cfgEq, addrs, inv.routes4Take]
  have held : before.ip.host.redirect4_set = true → RoutedRedirect before.ip.host.config (liveAddrs4 before.ip)
      (triedRoutes4 before.ip) before.ip.host.redirect4_src before.ip.host.redirect4_dst before.ip.host.redirect4_gw
      before.ip.host.redirect4_router := by
    have addrs : liveAddrs4 before.ip = e4 := congrArg IpRouting4.addrs4 routing4
    have table : triedRoutes4 before.ip = r4 := congrArg IpRouting4.routes4 routing4
    rw [inv.cfgEq, addrs, table]
    exact inv.redirGateway
  obtain ⟨post, fits, redirect, _, owed⟩ := commit_native
    (base := base) stages inv.nativeBounds.toLiveBounds
    (by rw [inv.cfgEq]; exact config) held inv.owed inv.paths inv.six.configured inv.six.router aged
  rw [routing4] at redirect owed
  replace redirect : redirOf out.ip.host = change.redirect base ⟨c.gateway4, e4, r4⟩ := redirect
  have aux := post.aux
  have now : out.ip.host.now = before.ip.host.now := aux.stable.now
  have cfg : out.ip.host.config =
      { c with gateway4 := change.gateway4, gateway6 := change.gateway6 } := by
    show _ = { c with gateway4 := liveGateway4 out.ip, gateway6 := liveGateway6 out.ip }
    rw [post.configEq, inv.cfgEq, post.gateway4Eq, post.gateway6Eq]
  have mtu6 : (q'.cfg6 (hostOf { c with gateway4 := change.gateway4, gateway6 := change.gateway6 }
        change.addrs4 change.addrs6 g4 g6)).mtu6 = (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 := by
    dsimp only [q', IpCommit.state, Whole.State.cfg6, HostConfig.withLinkMtu6]
    cases q.linkMtu6 <;> simp [hostOf, RfcFormIpReading.ipHostOf]
  have room : change.room = min 4 before.ip.host.address_limits.2.val := by
    show min 4 out.ip.host.address_limits.2.val = _
    rw [aux.addressLimitsEq]
  have installed : ∀ e ∈ change.addrs6.held,
      e ∈ out.ip.host.six.addresses.val.take out.ip.host.six.len.val := by
    intro e inside
    have inside' : e ∈ liveAddrs6 out.ip := inside
    rw [post.addrs6Eq] at inside'
    exact IpLayerReconfig.mem_assignedFrom (List.mem_filter.mp (List.mem_of_mem_take inside')).1
  have mtu : (if change.addrs6.held = [] then 68 else 1280) ≤ c.mtu.val := by
    have old := inv.cfgOk.mtu_ge
    split
    · split at old <;> omega
    · rename_i some'
      have held := fits.held_before (by rw [room]; exact inv.six.held_assigned) some'
      rw [inv.six.held] at held
      have some6 : e6.held ≠ [] := by simpa using held
      simpa only [some6, ↓reduceIte] using old
  refine ⟨post, fits, redirect, { inv with
    cfgEq := cfg
    gateway4 := rfl
    cfgOk := { inv.cfgOk with
      mtu_ge := mtu
      addrs4_ok := post.v4Ok
      addrs6_ok := fun e inside => post.sixValid e (installed e inside) }
    pmax := {
      payload4 := by rw [post.payloadMax4, inv.cfgEq]
      payload6 := by rw [post.payloadMax6, mtu6, inv.pmax.mtu6_eq]
      mtu6_eq := by rw [mtu6, aux.hostMtu6Eq]; exact inv.pmax.mtu6_eq
      mtu6_floor := by rw [mtu6]; exact inv.pmax.mtu6_floor
      mtu6_le := by rw [mtu6]; exact inv.pmax.mtu6_le }
    addr4 := ⟨out.ip.host.v4.to_slice, rfl,
      by simpa [Array.to_slice, Slice.length] using post.bounds.v4Len,
      by simp only [Array.val_to_slice]; rfl⟩
    addr6 := ⟨out.ip.host.v6.to_slice, rfl,
      by simpa [Array.to_slice, Slice.length] using post.bounds.v6Len,
      by simp only [Array.val_to_slice]; rfl⟩
    groups4Len := by rw [aux.groups4LenEq]; exact inv.groups4Len
    groups4Take := by rw [aux.groups4Eq, aux.groups4LenEq]; exact inv.groups4Take
    groups6Len := by rw [aux.groups6LenEq]; exact inv.groups6Len
    groups6Take := by rw [aux.groups6Eq, aux.groups6LenEq]; exact inv.groups6Take
    last4 := fun _ _ h => by rw [post.last4Cleared] at h; cases h
    last4Redir := fun _ => post.last4Cleared
    redirGateway := by rw [← cfg]; exact post.redirectGateway
    routeCache := .of_cleared post.last4Cleared post.last6Cleared.1
    reasm := by rw [aux.stable.reasm]; exact inv.reasm
    owed := owed
    icmpCountHalf := post.bounds.icmpCountHalf
    icmpSizeData := by rw [aux.icmpSizeEq, aux.stable.reasm]; exact inv.icmpSizeData
    owedWire := fun f inside => by
      obtain ⟨_, old, was, -, kept⟩ := recheckAll_mem inside
      obtain ⟨bytes, tos⟩ := IpAdmissionView.recheckBoth_keeps kept
      rw [bytes, tos]
      exact inv.owedWire old was
    limit := by rw [aux.limitEq]; exact inv.limit
    limit4 := by rw [aux.limit4Eq]; exact inv.limit4
    limitLeNow := by rw [aux.limitEq, now]; exact inv.limitLeNow
    nowBelowMax := by rw [now]; exact inv.nowBelowMax
    paths := by rw [redirect, post.redirectRouter]; exact inv.paths.configured rfl
    ident4Key := by rw [aux.ident4Eq]; exact inv.ident4Key
    counts6 := by rw [aux.ident6Eq]; exact inv.counts6
    routes4Len := post.bounds.routes4Len
    routes4Take := rfl
    routes6Len := post.bounds.routes6Len
    routes6Take := rfl
    agedLe := by rw [now]; exact inv.agedLe
    slotsFrozen := by rw [aux.stable.reasm]; exact inv.slotsFrozen
    ringFrozen := by rw [aux.icmpMostEq]; exact inv.ringFrozen
    placesFrozen := by rw [aux.icmpCountEq]; exact inv.placesFrozen
    waits := (IpLayerQueue.taken_kept
      (by exact IpLayerTop.recheckAll_bytes fun _ _ _ kept => (IpAdmissionView.recheckBoth_keeps kept).1)).trans inv.waits
    dataRoom := by rw [aux.stable.reasm]; exact inv.dataRoom
    reassemblyData4 := by rw [aux.stable.reasm]; exact inv.reassemblyData4
    pmtu := by
      have kept := inv.pmtu
      simp only [Pmtu6Related, IpLayerPmtu.Pmtu6View] at kept ⊢
      rw [aux.pmtu6Eq, aux.pathMtuEntriesEq, aux.hasPmtu6Eq, aux.pmtuExpiryEq]
      exact kept
    pmtu4 := by
      have kept := inv.pmtu4
      simp only [Pmtu4Related, IpLayerPmtu.Pmtu4View] at kept ⊢
      rw [post.pmtu4Kept.1, post.pmtu4Kept.2, aux.pathMtuEntriesEq, aux.pmtuExpiryEq, aux.mtuEq]
      exact kept
    acquiring4 := by rw [aux.stable.acquiring4]; exact inv.acquiring4
    sixLen := post.bounds.sixLen
    six := {
      configured := rfl
      networks := rfl
      duplicates := rfl
      held := fits.held
      held_assigned := fits.held_assigned
      gateway := rfl
      router := rfl
      default := by
        show liveGateway6 out.ip = _
        rw [post.gateway6Eq, IpLayerReconfig.gatewayOf_eq] }
    sixValid := post.sixValid
    holdNone := by rw [aux.stable.reasm]; exact inv.holdNone }⟩

#print axioms IpCommit.Fits.assigned_before
#print axioms commitOf_assignedFrom_nil
#print axioms IpNativeEvolvedInv.commit

end StackGlue.Poll
