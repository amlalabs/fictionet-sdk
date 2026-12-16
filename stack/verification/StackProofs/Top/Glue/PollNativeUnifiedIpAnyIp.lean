import StackProofs.Top.Glue.PollNativeUnifiedIpSetting

/-! `Stack::set_any_ip` on the unified native IP relation: the one event `.anyIp`. The
configuration of the host changes to the new value. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerSix IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The native invariant after `any_ip` is set and the owed messages are checked again: no
other clause reads the setting. `clause` is for the clause `any_ip = false` alone. -/
theorem IpNativeEvolvedInv.with_any_ip {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s out : StackDriven.IpState R MB} {q : Whole.State} {owed : List StackBoundary.Frame} {on : Bool}
    (clause : on = false)
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (kept : out = { s with host := { s.host with
      config := { s.host.config with any_ip := on }, icmp := out.host.icmp } })
    (count : out.host.icmp.count = s.host.icmp.count) (size : out.host.icmp.size = s.host.icmp.size)
    (owes : Owes (ipMem R MB) out.host.icmp owed)
    (wire : ∀ f ∈ owed, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0) :
    IpNativeEvolvedInv { c with any_ip := on } e4 e6 r4 r6 g4 g6 out { q with owed := owed } := by
  rw [kept]
  exact {
    memLaws := inv.memLaws
    cfgEq := by show { s.host.config with any_ip := on } = _; rw [inv.cfgEq]
    cfgOk := {
      mtu_ge := inv.cfgOk.mtu_ge, mtu_le := inv.cfgOk.mtu_le, hop_limit_pos := inv.cfgOk.hop_limit_pos
      reassembly_timeout_pos := inv.cfgOk.reassembly_timeout_pos
      any_ip_off := clause
      addrs4_ok := inv.cfgOk.addrs4_ok, addrs6_ok := inv.cfgOk.addrs6_ok
      groups4_ok := inv.cfgOk.groups4_ok, groups6_ok := inv.cfgOk.groups6_ok }
    pmax := ⟨inv.pmax.payload4, inv.pmax.payload6, inv.pmax.mtu6_eq, inv.pmax.mtu6_floor, inv.pmax.mtu6_le⟩
    addr4 := inv.addr4, addr6 := inv.addr6
    groups4Len := inv.groups4Len, groups4Take := inv.groups4Take
    groups6Len := inv.groups6Len, groups6Take := inv.groups6Take
    last4 := inv.last4, last4Redir := inv.last4Redir, redirGateway := inv.redirGateway
    routeCache := ⟨inv.routeCache.last4_empty, inv.routeCache.last6_valid⟩
    reasm := by
      obtain ⟨old, timeout, entries⟩ := inv.reasm
      exact ⟨old, fun k => by rw [timeout]; cases k <;> rfl, entries⟩
    owed := owes
    icmpCountHalf := by rw [count]; exact inv.icmpCountHalf
    icmpSizeMtu := by rw [size]; exact inv.icmpSizeMtu
    icmpSizeMax := by rw [size]; exact inv.icmpSizeMax
    owedWire := wire
    limit := inv.limit, limit4 := inv.limit4, limitLeNow := inv.limitLeNow, nowBelowMax := inv.nowBelowMax
    paths := ⟨inv.paths.failed, inv.paths.learned, inv.paths.entries6, inv.paths.entries4, inv.paths.inForce⟩
    ident4Valid := inv.ident4Valid, ident4Clock := inv.ident4Clock, ident4Deadline := inv.ident4Deadline
    sent4Ids := inv.sent4Ids, heldNone := inv.heldNone
    anyIpOff := clause
    routes4Len := inv.routes4Len, routes4Take := inv.routes4Take
    routes6Len := inv.routes6Len, routes6Take := inv.routes6Take
    expiry6Min := inv.expiry6Min, expiry4Min := inv.expiry4Min, agedLe := inv.agedLe
    slotsFrozen := inv.slotsFrozen
    ringFrozen := by rw [count]; exact inv.ringFrozen
    dataRoom := inv.dataRoom, reassemblyData4 := inv.reassemblyData4
    sound := inv.sound, v4Live := inv.v4Live, pmtu := inv.pmtu
    pmtu4 := by
      obtain ⟨entries, view, estimates, floor, times⟩ := inv.pmtu4
      exact ⟨entries, view, estimates, floor, times⟩
    acquiring4 := inv.acquiring4
    sixLen := inv.sixLen
    six := ⟨inv.six.configured, inv.six.held, inv.six.held_assigned, inv.six.gateway, inv.six.router, inv.six.default⟩
    sixValid := inv.sixValid, holdNone := inv.holdNone }

/-- `set_any_ip` is the one event `.anyIp` of the relation the final trace reads. -/
theorem IpNativeUnifiedAt.any_ip_step
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor l h st} {before out : Stack R MB} {on : Bool}
    (clause : on = false) (run : Stack.set_any_ip before on = ok out)
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st) :
    let reading := anyIpReadingOf before
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor { c with any_ip := on } e4 e6 r4 r6 out.ip
      (l ++ [.evolved (.setting (.anyIp on reading))]) h (reading.state c₀ st on) := by
  intro reading
  have whole := atSt.inv.toRoutedInv
  obtain ⟨live4, live6⟩ := whole.live
  have router : liveGateway6 before.ip = c.gateway6 := by rw [← whole.cfgEq]; rfl
  have gateway : c.gateway4 = st.gateway4 := by rw [atSt.cfgBase]
  obtain ⟨kept, fits, _, owes⟩ := stack_set_any_ip_native (on := on) run
    whole.nativeBounds.toLiveBounds (by rw [whole.cfgEq]; exact atSt.cfgBase)
    (live4.trans atSt.addrs4Eq.symm) live6 (whole.routes4Take.trans atSt.routes4Eq.symm)
    (whole.routes6Take.trans atSt.routes6Eq.symm) whole.owed whole.paths gateway
    (by rw [router]; exact whole.six) atSt.aged.symm
  have now : out.ip.host.now = before.ip.host.now := by rw [kept.ip]
  have six : out.ip.host.six = before.ip.host.six := by rw [kept.ip]
  have redirect : redirOf out.ip.host = redirOf before.ip.host := by rw [kept.ip]; rfl
  have inv : IpNativeEvolvedInv { c with any_ip := on } e4 e6 r4 r6 st.groups4 st.groups6 out.ip
      (reading.state c₀ st on).q :=
    whole.with_any_ip clause kept.ip kept.count kept.size owes (fun f inside => by
      obtain ⟨old, inside, left⟩ := List.mem_filterMap.mp inside
      obtain ⟨bytes, tos⟩ := IpAdmissionView.recheckBoth_keeps left
      rw [bytes, tos]
      exact whole.owedWire old inside)
  obtain ⟨runs, history, latest⟩ := atSt.kept_setting (ev := .anyIp on reading)
    (st' := reading.state c₀ st on) ⟨fits, rfl⟩
  exact {
    cfgBase := by
      show { c with any_ip := on } = _
      rw [atSt.cfgBase]; rfl
    addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
    runs := runs, inv := IpNativeRoutedInv.toUnified inv
    noStale4 := by rw [redirect]; exact atSt.noStale4
    clean6 := atSt.clean6
    lt1280NoV6 := by rw [six]; exact atSt.lt1280NoV6
    v6_entries := atSt.v6_entries
    kept := history
    now_eq := by rw [latest, now]; exact atSt.now_eq
    aged := by rw [now]; exact atSt.aged }

#print axioms IpNativeEvolvedInv.with_any_ip
#print axioms IpNativeUnifiedAt.any_ip_step

end StackGlue.Poll
