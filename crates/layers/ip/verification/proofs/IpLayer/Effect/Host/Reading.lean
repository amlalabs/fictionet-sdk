import IpLayer.Top.Form.HostView
import IpLayer.Lemmas.Host.RedirOf
import IpLayer.Lemmas.Wire

/-! # The reading of an IP host, field by field

`HostReads mem host view` says which part of the native host each field of `IpHostView` is. It is
the one place that does; the statements of IP's calls (`IpLayer/Top/HostView.lean`) speak of the
view alone. A host in a lawful memory has one reading. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- `view` is the reading of `host` in the memory `mem`. -/
structure HostReads (mem : Mem) (host : HostState) (view : IpHostView) : Prop where
  config : view.config = host.config
  stored : view.stored = host.now
  redirect4 : view.redirect4 = redirOf host
  router4 : view.router4 = host.redirect4_router
  addresses4 : ∃ slice, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok slice ∧
    view.addresses4 = slice.val.take host.v4_len.val
  addresses6 : ∃ slice, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok slice ∧
    view.addresses6 = ⟨slice.val.take host.v6_len.val, configuredCidrs host.six, duplicateCidrs host.six⟩
  routes4 : ∃ slice, mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref host.routes4 = ok slice ∧
    view.routes4 = slice.val.take host.routes4_len.val
  default4 : view.default4 = host.default4.val
  routes6 : ∃ slice, mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok slice ∧
    view.routes6 = slice.val.take host.routes6_len.val
  default6 : view.default6 = host.default6.val
  routeCount : view.routeCount = (host.routes4_len.val, host.routes6_len.val)
  routeRoom : view.routeRoom = (host.route_limits.1.val, host.route_limits.2.val)
  addressRoom : view.addressRoom = (host.address_limits.1.val, host.address_limits.2.val)
  configured6 : view.configured6 = host.six.len.val
  groups4 : view.groups4 = host.groups4.val.take host.groups4_len.val
  groups6 : view.groups6 = host.groups6.val.take host.groups6_len.val
  groupCount : view.groupCount = (host.groups4_len.val, host.groups6_len.val)
  errors4 : view.errors4 = (host.limit4.tokens.val, host.limit4.last.val)
  acquiring4 : view.acquiring4 = (match host.acquiring4 with | .OnLink => true | .No => false)
  lastHop6 : view.lastHop6 = (host.last6, host.last6_until)

/-- The reading of a host, from what its four tables read as. -/
theorem HostReads.of_tables {mem : Mem} {host : HostState} {addresses4 : Slice Cidr4} {addresses6 : Slice Cidr6}
    {routes4 : Slice routes.Route4} {routes6 : Slice routes.Route6}
    (read4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok addresses4)
    (read6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses6)
    (readRoutes4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref host.routes4 = ok routes4)
    (readRoutes6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok routes6) :
    HostReads mem host (tablesView host addresses4 addresses6 routes4 routes6) where
  config := rfl
  stored := rfl
  redirect4 := rfl
  router4 := rfl
  addresses4 := ⟨addresses4, read4, rfl⟩
  addresses6 := ⟨addresses6, read6, rfl⟩
  routes4 := ⟨routes4, readRoutes4, rfl⟩
  default4 := rfl
  routes6 := ⟨routes6, readRoutes6, rfl⟩
  default6 := rfl
  routeCount := rfl
  routeRoom := rfl
  addressRoom := rfl
  configured6 := rfl
  groups4 := rfl
  groups6 := rfl
  groupCount := rfl
  errors4 := rfl
  acquiring4 := rfl
  lastHop6 := rfl

/-- A host in a lawful memory has a reading. -/
theorem HostReads.exists {mem : Mem} (laws : MemLaws mem) (host : HostState) : ∃ view, HostReads mem host view := by
  obtain ⟨_, _, law4⟩ := laws.law4.fields_at host.v4
  obtain ⟨_, _, law6⟩ := laws.law6.fields_at host.v6
  obtain ⟨_, _, lawR4⟩ := laws.lawR4.fields_at host.routes4
  obtain ⟨_, _, lawR6⟩ := laws.lawR6.fields_at host.routes6
  exact ⟨_, .of_tables law4.ref_eq law6.ref_eq lawR4.ref_eq lawR6.ref_eq⟩

/-- A host has at most one reading. -/
theorem HostReads.unique {mem : Mem} {host : HostState} {view other : IpHostView}
    (first : HostReads mem host view) (second : HostReads mem host other) : view = other := by
  rcases view with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _, _, _⟩
  rcases other with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨c, s, d, r, ⟨a4, read4, is4⟩, ⟨a6, read6, is6⟩, ⟨r4, readR4, isR4⟩, d4, ⟨r6, readR6, isR6⟩, d6, n, room, places,
    six, g4, g6, joined, e, acquiring, hop⟩ := first
  obtain ⟨c', s', d', r', ⟨b4, read4', is4'⟩, ⟨b6, read6', is6'⟩, ⟨q4, readR4', isR4'⟩, d4', ⟨q6, readR6', isR6'⟩, d6', n', room',
    places', six', g4', g6', joined', e', acquiring', hop'⟩ := second
  cases Library.ok_inj (read4.symm.trans read4')
  cases Library.ok_inj (read6.symm.trans read6')
  cases Library.ok_inj (readR4.symm.trans readR4')
  cases Library.ok_inj (readR6.symm.trans readR6')
  dsimp only at *
  subst_vars
  rfl

end IpEffect
