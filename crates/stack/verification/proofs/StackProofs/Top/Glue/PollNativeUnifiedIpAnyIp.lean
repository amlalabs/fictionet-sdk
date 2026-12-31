import StackProofs.Top.Glue.PollNativeUnifiedIpSetting
import StackProofs.Top.Glue.PollEntryIpSettingNative

/-! `Stack::set_any_ip` on the unified native IP relation: the one event `.anyIp`. The
configuration of the host changes to the new value. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerSix IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The native invariant after `any_ip` is set and the owed messages are checked again: no
other clause reads the setting. -/
theorem IpNativeEvolvedInv.with_any_ip {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s out : StackDriven.IpState im} {q : Whole.State} {owed : List StackBoundary.Frame} {on : Bool}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (kept : out = { s with
      host := { s.host with config := { s.host.config with any_ip := on }, icmp := out.host.icmp }
      deferred_at := core.num.U64.MAX, retry := none })
    (count : out.host.icmp.count = s.host.icmp.count) (most : out.host.icmp.most = s.host.icmp.most)
    (size : out.host.icmp.size = s.host.icmp.size)
    (owes : Owes (ipMem im) out.host.icmp owed)
    (fewer : (owed.map (·.bytes)).Sublist (q.owed.map (·.bytes)))
    (wire : ∀ f ∈ owed, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧ IpLayerSend.OwedHeader f.bytes) :
    IpNativeEvolvedInv { c with any_ip := on } e4 e6 r4 r6 g4 g6 out { q with owed := owed } := by
  rw [kept]
  exact { inv with
    cfgEq := by show { s.host.config with any_ip := on } = _; rw [inv.cfgEq]
    cfgOk := {
    mtu_ge := inv.cfgOk.mtu_ge, mtu_le := inv.cfgOk.mtu_le, hop_limit_pos := inv.cfgOk.hop_limit_pos
    reassembly_timeout_pos := inv.cfgOk.reassembly_timeout_pos
    addrs4_ok := inv.cfgOk.addrs4_ok, addrs6_ok := inv.cfgOk.addrs6_ok
    groups4_ok := inv.cfgOk.groups4_ok, groups6_ok := inv.cfgOk.groups6_ok }
    pmax := ⟨inv.pmax.payload4, inv.pmax.payload6, inv.pmax.mtu6_eq, inv.pmax.mtu6_floor, inv.pmax.mtu6_le⟩
    routeCache := ⟨inv.routeCache.last4_empty, inv.routeCache.last6_valid⟩
    owed := owes
    icmpCountHalf := by rw [count]; exact inv.icmpCountHalf
    icmpSizeData := by rw [size]; exact inv.icmpSizeData
    owedWire := wire
    redirGateway := fun set => { inv.redirGateway set with }
    paths := ⟨inv.paths.failed, inv.paths.learned, inv.paths.entries6, inv.paths.entries4, inv.paths.inForce⟩
    ringFrozen := by rw [most]; exact inv.ringFrozen
    placesFrozen := by rw [count]; exact inv.placesFrozen
    waits := (IpLayerQueue.taken_kept fewer).trans inv.waits
    pmtu4 := by
      obtain ⟨entries, view, estimates, floor, times⟩ := inv.pmtu4
      exact ⟨entries, view, estimates, floor, times⟩
    six := ⟨inv.six.configured, inv.six.networks, inv.six.held, inv.six.held_assigned, inv.six.gateway, inv.six.router,
      inv.six.default⟩ }

/-- `set_any_ip` is the one event `.anyIp` of the relation the final trace reads. -/
theorem IpNativeUnifiedAt.any_ip_step
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor l h st} {before out : stackOn! lm im} {on : Bool}
    (run : Stack.set_any_ip lm.mem im.mem before on = ok out)
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st) :
    let reading := anyIpReadingOf before
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor { c with any_ip := on } e4 e6 r4 r6 out.ip
      (l ++ [.evolved (.setting (.anyIp on reading))]) h (reading.state c₀ st on) := by
  intro reading
  have whole := atSt.inv
  obtain ⟨live4, live6⟩ := whole.live
  have router : liveGateway6 before.ip = c.gateway6 := by
    show before.ip.host.config.gateway6 = _; rw [whole.cfgEq]
  have gateway : c.gateway4 = st.gateway4 := by rw [atSt.cfgBase]
  obtain ⟨kept, fits, _, owes⟩ := stack_set_any_ip_native (on := on) run
    whole.nativeBounds.toLiveBounds (by rw [whole.cfgEq]; exact atSt.cfgBase)
    (stored := st.timeout4) (live4.trans atSt.addrs4Eq.symm) live6 (whole.routes4Take.trans atSt.routes4Eq.symm)
    (whole.routes6Take.trans atSt.routes6Eq.symm) whole.owed whole.paths gateway
    (by rw [router]; exact whole.six) atSt.aged.symm
  have now : out.ip.host.now = before.ip.host.now := by rw [kept.ip]
  have six : out.ip.host.six = before.ip.host.six := by rw [kept.ip]
  have redirect : redirOf out.ip.host = redirOf before.ip.host := by rw [kept.ip]; rfl
  have inv : IpNativeEvolvedInv { c with any_ip := on } e4 e6 r4 r6 st.groups4 st.groups6 out.ip
      (reading.state c₀ st on).q :=
    whole.with_any_ip kept.ip kept.count kept.most kept.size owes
      (recheckAll_bytes fun _ _ _ left => (IpAdmissionView.recheckBoth_keeps left).1) (fun f inside => by
      obtain ⟨_, old, inside, -, left⟩ := recheckAll_mem inside
      obtain ⟨bytes, tos⟩ := IpAdmissionView.recheckBoth_keeps left
      rw [bytes, tos]
      exact whole.owedWire old inside)
  obtain ⟨runs, history, latest, control⟩ := atSt.kept_setting (ev := .anyIp on reading)
    (st' := reading.state c₀ st on) ⟨fits, rfl⟩
    (IpLayerId4.hostIds_idle (host' := out.ip.host) (by rw [kept.ip]) (by rw [now])) (fun _ _ same => by cases same)
  exact { atSt with
    cfgBase := by
      show { c with any_ip := on } = _
      rw [atSt.cfgBase]; rfl
    places := atSt.places.kept (by rw [kept.ip]; rfl)
    tables := .trans (by rw [kept.ip]; rfl) atSt.tables
    runs := runs, inv := inv
    noStale4 := by rw [redirect]; exact atSt.noStale4
    kept := history, control := control, passed := atSt.passed.append_log
    redirects := atSt.redirects_after fun _ => redirect.symm.trans
    hops := fun plain =>
      have old := (List.forall_mem_append.mp plain).1
      (atSt.hops old).again (view := reading.view c₀ st on) rfl (atSt.time_le (later := before.last_now)) rfl rfl rfl
        (atSt.redirects.none_ old) rfl
    reports := atSt.reports.kept (by rw [kept.ip]; rfl)
    errors := atSt.errors_after (by rw [kept.ip])
    now_eq := by rw [latest, now]; exact atSt.now_eq
    aged := by rw [now]; exact atSt.aged }

#print axioms IpNativeEvolvedInv.with_any_ip
#print axioms IpNativeUnifiedAt.any_ip_step

end StackGlue.Poll
