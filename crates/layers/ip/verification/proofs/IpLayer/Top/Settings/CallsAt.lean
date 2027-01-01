import IpLayer.Effect.Settled.Calls
import IpLayer.Top.ErrorRate
import IpLayer.Top.Form.EvolvedStep
import IpLayer.Top.Multicast.ReportsAt
import IpLayer.Top.Offered
import IpLayer.Top.Rfc.Hosts
import IpLayer.Top.Routed.At

/-! # What holds of IP between two calls of a program

`Ip::new` makes a layer for which `CallsAt` holds, and after each call it holds again, for the state of the rules after the
events of that call. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_packets fictionet_layer_ip IpLayerWire IpLayerHost IpLayerId4 IpLayerSend
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}

/-- The settings of the host `h` are those of the start but for what calls changed. -/
def Hosted.SettingsOf (h : Hosted) (c₀ : Config) (st : IpEvolvedState) : Prop :=
  h.config = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := h.config.gateway6, loopback := st.q.loopback }

/-- What IP keeps from one call to the next that the state of the rules leaves open. -/
structure Carried where
  /-- The counters the IPv4 Identifications come from. -/
  ids : Whole.Ids4
  /-- The Redirect in force: source, destination, type of service and router. -/
  redirect : Option (U32 × U32 × U8 × U32)
  /-- When IP owed the ICMPv4 errors that count against their rate, each about a datagram a transport refused. -/
  errors4 : List Nat
  /-- What the last `prepare` offered, if it may still go. -/
  offered : Option (layer.Header (Frame U32))
  /-- What the layer below put off: `none` when nothing waits, and no hop when none was named. -/
  wait : Option (Option (fictionet_core.addresses.Address × layer.Retry))

/-- What IP waits with. -/
def waitOf (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Option (Option (fictionet_core.addresses.Address × layer.Retry)) :=
  if s.retry = none ∧ s.deferred_at = core.num.U64.MAX then none else some s.retry

/-- IP and the rules between two calls of a program: they agree, at one clock, on the groups and the reports still due, and on
settings that are those of the start but for what calls changed. IP has the places it was made with, `limits`, and holds the
IPv6 addresses reported unique as far as it has places. -/
structure CallsAt (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (limits : memory.Limits) (h : Hosted)
    (k : Carried) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st : IpEvolvedState) : Prop where
  at_ : RoutedAt mem c₀ h s st
  settings : h.SettingsOf c₀ st
  aged : st.q.aged = s.host.now.val
  groups4 : st.groups4 = h.groups4
  groups6 : st.groups6 = h.groups6
  reports : ReportsAt s.host st.due
  addresses : s.host.address_limits = (limits.addresses4, limits.addresses6)
  routes : s.host.route_limits = (limits.routes4, limits.routes6)
  room4 : ∃ places, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref s.host.v4 = ok places ∧
    limits.addresses4.val ≤ places.length
  room6 : ∃ places, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6 = ok places ∧
    limits.addresses6.val ≤ places.length
  rows4 : ∃ places, mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref s.host.routes4 = ok places ∧
    limits.routes4.val ≤ places.length ∧ st.routes4 = places.val.take s.host.routes4_len.val
  rows6 : ∃ places, mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref s.host.routes6 = ok places ∧
    limits.routes6.val ≤ places.length ∧ st.routes6 = places.val.take s.host.routes6_len.val
  places6 : st.places6 = limits.addresses6.val
  held : st.q.six.held = st.q.six.assigned.take limits.addresses6.val
  ids : hostIds s.host = k.ids
  redirect : redirOf s.host = k.redirect
  errors4 : ErrorsCounted s.host.limit4 st.q.aged k.errors4
  offered : ∀ head, k.offered = some head → Offered mem s.host head
  wait : k.wait = waitOf s

/-- The clock of the rules after a call at `now`: it does not go back. -/
def IpEvolvedState.clock (st : IpEvolvedState) (now : U64) : Nat := max (Machines.callNow now).val st.q.aged

/-- The time of a call, which no call takes back. -/
theorem CallsAt.clock {k : Carried} {limits : memory.Limits} (here : CallsAt mem c₀ limits h k s st) (now : U64) :
    ∃ call : U64, call.val = max (Machines.callNow now).val s.host.now.val ∧ st.clock now = call.val :=
  ⟨core.cmp.impls.OrdU64.max (Machines.callNow now) s.host.now, core.cmp.impls.OrdU64.max_val .., by
    rw [IpEvolvedState.clock, here.aged, core.cmp.impls.OrdU64.max_val]⟩

/-- The host of the rules is the one the settings, addresses and groups of `h` make. -/
theorem RoutedInv.hostConfig
    (inv : RoutedInv mem h.config h.addresses4 h.addresses6 h.routes4 h.routes6 h.groups4 h.groups6 s st.q)
    (settings : h.SettingsOf c₀ st) (addresses4 : st.addrs4 = h.addresses4) (groups4 : st.groups4 = h.groups4)
    (groups6 : st.groups6 = h.groups6) : st.hostConfig c₀ = h.host := by
  refine hostsOf_now_of (c₀ := { st.settings c₀ with gateway4 := st.gateway4, loopback := st.q.loopback }) ?_
    (by unfold GatewayOf; rw [settings])
    inv.six.held inv.six.networks inv.six.configured
    (defaultRouter_of inv.six.gateway inv.six.router inv.six.default) inv.gateway4 inv.loopback inv.timeout4
  rw [← addresses4, ← groups4, ← groups6]
  exact fun _ _ _ _ _ => rfl

/-- A call that keeps what only a configuration and the setters write, but for the reports due, leaves IP between two calls.
The default routes may be tried from other places on. -/
theorem CallsAt.after {k : Carried} {limits : memory.Limits} (here : CallsAt mem c₀ limits h k s st)
    {s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {due : List MulticastCall} {default4 default6 : Nat}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {redirect : Option (U32 × U32 × U8 × U32)} {errors4 : List Nat}
    (at_ : RoutedAt mem c₀ { h with routes4 := r4, routes6 := r6 } s' { st with q, due, default4, default6 })
    (same : IpEffect.SameSettled { s.host with reports := s'.host.reports } s'.host)
    (room6 : ∃ places, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s'.host.v6 = ok places ∧
      limits.addresses6.val ≤ places.length)
    (rate : ErrorsCounted s'.host.limit4 q.aged errors4) (reports : ReportsAt s'.host due)
    (held : q.six.held = q.six.assigned.take limits.addresses6.val) (aged : q.aged = s'.host.now.val)
    (inForce : redirOf s'.host = redirect) :
    CallsAt mem c₀ limits { h with routes4 := r4, routes6 := r6 } ⟨hostIds s'.host, redirect, errors4, none, waitOf s'⟩ s'
      { st with q, due, default4, default6 } := by
  have loopback : q.loopback = st.q.loopback := at_.inv.loopback.trans here.at_.inv.loopback.symm
  simp only [IpEffect.SameSettled, IpEffect.settled, Prod.mk.injEq] at same
  obtain ⟨same4, rows4, len4, rows6, len6, routes, addresses, -⟩ := same
  exact {
    at_, aged, reports, room6, held, errors4 := rate
    settings := by unfold Hosted.SettingsOf; rw [loopback]; exact here.settings
    groups4 := here.groups4, groups6 := here.groups6
    addresses := addresses.trans here.addresses, routes := routes.trans here.routes
    room4 := by rw [same4]; exact here.room4
    rows4 := by rw [rows4, len4]; exact here.rows4
    rows6 := by rw [rows6, len6]; exact here.rows6
    places6 := here.places6
    ids := rfl, redirect := inForce, offered := nofun, wait := rfl }

/-- So does one that changes no IPv6 address, no default route and no error counted. -/
theorem CallsAt.moved {k : Carried} {limits : memory.Limits} (here : CallsAt mem c₀ limits h k s st)
    {s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {due : List MulticastCall}
    {redirect : Option (U32 × U32 × U8 × U32)} (at_ : RoutedAt mem c₀ h s' { st with q, due })
    (same : IpEffect.SameFit { s.host with reports := s'.host.reports } s'.host) (reports : ReportsAt s'.host due)
    (six : q.six = st.q.six) (aged : q.aged = s'.host.now.val) (later : st.q.aged ≤ q.aged)
    (inForce : redirOf s'.host = redirect) :
    CallsAt mem c₀ limits h ⟨hostIds s'.host, redirect, k.errors4, none, waitOf s'⟩ s' { st with q, due } :=
  here.after at_ same.settled (by rw [show s'.host.v6 = s.host.v6 from congrArg (·.2.2) same]; exact here.room6)
    (here.errors4.kept later same.limit4) reports (by rw [six]; exact here.held) aged inForce

end IpLayerTop
