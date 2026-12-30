import StackProofs.Top.Glue.PollEntryIpSettingNative
import StackProofs.Top.Glue.PollNativeIpAdmissionMeaning
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import StackProofs.Top.Glue.PollPublicMulticastApplicationMembers
import IpLayer.Top.Multicast.IgmpDecode

/-! `Stack::set_any_ip` and the group calls on the evolved IP relation: each is its one
event. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The invariant after a call that changes the groups and the ring, and nothing else of
IP: the new groups are reportable, and what the ring owes is on the wire as before. -/
theorem IpEvolvedInv.with_groups {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 g4' : List U32} {g6 g6' : List U128}
    {s out : StackDriven.IpState im} {q : Whole.State} {owed : List StackBoundary.Frame}
    (inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (kept : out = { s with host := { s.host with
      groups4 := out.host.groups4, groups4_len := out.host.groups4_len
      groups6 := out.host.groups6, groups6_len := out.host.groups6_len, icmp := out.host.icmp } })
    (len4 : out.host.groups4_len.val ≤ 8) (len6 : out.host.groups6_len.val ≤ 8)
    (take4 : out.host.groups4.val.take out.host.groups4_len.val = g4')
    (take6 : out.host.groups6.val.take out.host.groups6_len.val = g6')
    (ok4 : ∀ g ∈ g4', g.val / 2 ^ 28 = 14 ∧ g ≠ 0xe0000001#u32)
    (ok6 : ∀ g ∈ g6', g.val / 2 ^ 120 = 255 ∧ 2 ≤ (g.val / 2 ^ 112) % 16 ∧
      g ≠ mld.ALL_NODES ∧ 1280 ≤ c.mtu.val)
    (count : out.host.icmp.count = s.host.icmp.count) (size : out.host.icmp.size = s.host.icmp.size)
    (owes : Owes (ipMem im) out.host.icmp owed)
    (wire : ∀ f ∈ owed, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧ IpLayerSend.OwedHeader f.bytes) :
    IpEvolvedInv c e4 e6 r4 r6 g4' g6' out { q with owed := owed } := by
  rw [kept]
  exact { inv with
    cfgOk := { inv.cfgOk with groups4_ok := ok4, groups6_ok := ok6 }
    pmax := ⟨inv.pmax.payload4, inv.pmax.payload6, inv.pmax.mtu6_eq, inv.pmax.mtu6_floor, inv.pmax.mtu6_le⟩
    groups4Len := len4, groups4Take := take4, groups6Len := len6, groups6Take := take6
    routeCache := ⟨inv.routeCache.last4_empty, inv.routeCache.last6_valid⟩
    owed := owes
    icmpCountHalf := by rw [count]; exact inv.icmpCountHalf
    icmpSizeData := by rw [size]; exact inv.icmpSizeData
    owedWire := wire
    ringFrozen := by rw [count]; exact inv.ringFrozen }

/-- One event with nothing sent, delivered or timed extends the relation's history: any
setting but the reassembly timeout, which IP answers. -/
theorem IpEvolvedAt.kept_setting {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {s : StackDriven.IpState im}
    {l : List IpEvolvedEv} {h : List IpEv} {st st' : IpEvolvedState} {ev : IpSettingEv}
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (step : IpSettingStep c₀ st ev st') (quiet : ∀ ms ok, ev ≠ .timeout ms ok) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ [.setting ev]) st' ∧
    Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ [.setting ev]) h ∧
    (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ [.setting ev]) =
      (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l := by
  have runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ [.setting ev]) st' := .snoc atSt.runs step
  have init : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.setting ev]) st' :=
    runs_any_start runs
  have above : ipEvolvedAbove c₀ (.setting ev) = [] := by
    cases ev with
    | timeout ms ok => exact absurd rfl (quiet ms ok)
    | _ => rfl
  have up : ipEvolvedUp c₀ (.setting ev) = [] := by
    cases ev with
    | timeout ms ok => exact absurd rfl (quiet ms ok)
    | _ => rfl
  refine ⟨runs, ⟨⟨_, init⟩,
      by simpa [ipEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedBelow, List.flatMap_append] using atSt.kept.below,
      by simpa [ipEvolvedRfc, Machines.Rfc.ofSteps, above, List.flatMap_append] using atSt.kept.above,
      by simpa [Machines.Rfc.madeUp, ipEvolvedRfc, Machines.Rfc.ofSteps, up, List.flatMap_append] using atSt.kept.up,
      by simpa [Machines.Rfc.madeDown, ipEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedDown, List.flatMap_append] using atSt.kept.down⟩, ?_⟩
  rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]

/-- Every group in the table after a call was there before or is one a host may report. -/
theorem _root_.IpLayerTop.MulticastCall.Tables.mem {call : MulticastCall} {mtu : Usize} {old4 new4 : List U32}
    {old6 new6 : List U128} {answer : Bool} (change : call.Tables mtu old4 old6 answer new4 new6) :
    (∀ g ∈ new4, g ∈ old4 ∨ igmpReportableGroup g.bv) ∧
    (∀ g ∈ new6, g ∈ old6 ∨ (1280 ≤ mtu.val ∧ mldReportableGroup g.bv)) := by
  have joined : ∀ {α : Type} {P : α → Prop} {group : α} {room : Nat} {old new : List α} {yes : Bool},
      GroupJoin (P group) group room old yes new → ∀ g ∈ new, g ∈ old ∨ P g := by
    intro α P group room old new yes change g inside
    cases change with
    | added yes _ _ =>
      rcases List.mem_append.mp inside with was | added
      · exact .inl was
      · exact .inr (by rw [List.mem_singleton.mp added]; exact yes)
    | _ => exact .inl inside
  have left : ∀ {α : Type} {P : Prop} {group : α} {old new : List α} {yes : Bool},
      GroupLeave P group old yes new → ∀ g ∈ new, g ∈ old := by
    intro α P group old new yes change g inside
    cases yes with
    | true => exact change.perm.mem_iff.mpr (List.mem_cons_of_mem _ inside)
    | false => cases change <;> exact inside
  cases call with
  | join4 =>
    exact ⟨joined (P := fun g : U32 => igmpReportableGroup g.bv) change.1, fun g h => .inl (change.2 ▸ h)⟩
  | leave4 => exact ⟨fun g h => .inl (left change.1 g h), fun g h => .inl (change.2 ▸ h)⟩
  | join6 =>
    exact ⟨fun g h => .inl (change.2 ▸ h),
      joined (P := fun g : U128 => 1280 ≤ mtu.val ∧ mldReportableGroup g.bv) change.1⟩
  | leave6 => exact ⟨fun g h => .inl (change.2 ▸ h), fun g h => .inl (left change.1 g h)⟩

open IpLayerTop.MulticastCall in
/-- The message of a call that changed a table fits the link: an IGMP message always does, and an MLD
message goes only where IPv6 runs. -/
theorem _root_.IpLayerTop.MulticastCall.Tables.octets_fit {call : MulticastCall} {mtu : Usize}
    {old4 new4 : List U32} {old6 new6 : List U128} (change : call.Tables mtu old4 old6 true new4 new6)
    (floor : 68 ≤ mtu.val) (held : old6 ≠ [] → 1280 ≤ mtu.val) (addrs4 : List Cidr4)
    (addrs6 : List Cidr6) : (call.octetsFrom addrs4 addrs6).length ≤ mtu.val := by
  cases call with
  | join4 | leave4 => simp only [octetsFrom, IpLayerMulticast.igmpPacket_length]; omega
  | join6 =>
    have := change.1.reportable.1
    simp only [octetsFrom, IpLayerMulticast.mldPacket_length]; omega
  | leave6 =>
    have := held (List.ne_nil_of_mem (change.1.perm.mem_iff.mpr List.mem_cons_self))
    simp only [octetsFrom, IpLayerMulticast.mldPacket_length]; omega

/-- The message of a group call is no ICMPv4 message, and one of MLD goes to a group. -/
theorem _root_.IpLayerTop.MulticastCall.owedHeader (call : MulticastCall) (addrs4 : List Cidr4) (addrs6 : List Cidr6) :
    OwedHeader (call.octetsFrom addrs4 addrs6) := by
  cases call with
  | join4 | leave4 =>
    exact ⟨fun _ icmp => by simp [MulticastCall.octetsFrom, IpLayerMulticast.igmpPacket_protocol] at icmp,
      fun six => by simp [MulticastCall.octetsFrom, IpLayerMulticast.igmpPacket_version] at six⟩
  | join6 | leave6 =>
    exact ⟨fun four => by simp [MulticastCall.octetsFrom, mldPacket, byteAt] at four, fun _ => .inr <| by
      simp [MulticastCall.octetsFrom, mldPacket, multicast6, destination6, slice, byteAt, natBytes, mldAllMldv2Routers]⟩

theorem IpEvolvedInv.multicastReady {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) : MulticastReady s q.owed := by
  have floor := inv.cfgOk.mtu_ge
  have size := inv.icmpSizeMtu
  have bounds := inv.bounds
  have mtu : s.host.config.mtu = c.mtu := by rw [inv.cfgEq]
  exact {
    groups4 := inv.groups4Len, groups6 := inv.groups6Len
    addresses4 := bounds.v4Len, addresses6 := bounds.v6Len, countHalf := inv.icmpCountHalf
    slot := by split at floor <;> omega
    slot6 := by rw [mtu]; omega
    held6 := fun some => by
      obtain ⟨g, inside⟩ := List.exists_mem_of_ne_nil _ some
      rw [mtu]; exact (inv.cfgOk.groups6_ok g (inv.groups6Take ▸ inside)).2.2.2
    owes := inv.owed }

/-- The addresses a state's relation names are the live ones. -/
theorem IpEvolvedInv.live {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) : liveAddrs4 s = e4 ∧ liveAddresses6 s = e6 := by
  obtain ⟨s4, read4, _, taken4⟩ := inv.addr4
  obtain ⟨s6, read6, _, taken6⟩ := inv.addr6
  have : s4 = s.host.v4.to_slice := Result.ok_injective read4.symm
  subst this
  have : s6 = s.host.v6.to_slice := Result.ok_injective read6.symm
  subst this
  exact ⟨by rw [← taken4]; simp only [Array.val_to_slice, liveAddrs4],
    congrArg₂ Addresses6.mk (by rw [← taken6]; simp only [Array.val_to_slice, liveAddrs6]) inv.six.networks.symm⟩

/-- A native group call is the one event `.group` of the relation, whatever it answers. -/
theorem IpEvolvedAt.group_step {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {before out : stackOn! lm im}
    {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState} {call : MulticastCall}
    {answer : Bool} (run : call.run before = ok (answer, out))
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st) :
    let change := groupCallOf call before out answer
    IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 out.ip (l ++ [.setting (.group change)]) h
      (change.state st) := by
  intro change
  obtain ⟨live4, live6⟩ := atSt.inv.live
  obtain ⟨tables, kept, count, size, ready⟩ := stack_group_call_native run atSt.inv.multicastReady
    (live4.trans atSt.addrs4Eq.symm) atSt.inv.groups4Take atSt.inv.groups6Take atSt.inv.ringFrozen
  have mtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  rw [show before.ip.host.config.mtu = c₀.mtu by rw [atSt.inv.cfgEq, mtu]] at tables
  have kept : out.ip = { before.ip with host := { before.ip.host with
      groups4 := out.ip.host.groups4, groups4_len := out.ip.host.groups4_len
      groups6 := out.ip.host.groups6, groups6_len := out.ip.host.groups6_len
      icmp := out.ip.host.icmp } } := congrArg (·.ip) kept
  have now : out.ip.host.now = before.ip.host.now := by rw [kept]
  obtain ⟨ok4, ok6⟩ := tables.mem
  have inv : IpEvolvedInv c e4 e6 r4 r6 change.groups4 change.groups6 out.ip (change.state st).q :=
    atSt.inv.with_groups kept ready.groups4 ready.groups6 rfl rfl
      (fun g inside => (ok4 g inside).elim (atSt.inv.cfgOk.groups4_ok g) fun ok =>
        ⟨ok.1, fun same => ok.2 (by rw [same]; rfl)⟩)
      (fun g inside => (ok6 g inside).elim (atSt.inv.cfgOk.groups6_ok g) fun ok =>
        ⟨by simpa [MulticastWire.v6IsMulticast] using ok.2.1, ok.2.2.2, fun same =>
          ok.2.2.1 (by rw [same]; exact IpLayerMulticast.mld_all_nodes_bv), by rw [mtu]; exact ok.1⟩)
      count size ready.owes (fun f inside => by
        have old : ∀ f ∈ st.q.owed, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧
          IpLayerSend.OwedHeader f.bytes := atSt.inv.owedWire
        rcases List.mem_append.mp inside with was | added
        · exact old f was
        · split at added
          · rename_i yes
            rw [List.mem_singleton.mp added]
            exact ⟨MulticastCall.Tables.octets_fit ((show answer = true from yes.1) ▸ tables)
              (by have := atSt.inv.cfgOk.mtu_ge; rw [← mtu]; split at this <;> omega) (fun some => by
                obtain ⟨g, inside⟩ := List.exists_mem_of_ne_nil _ some
                rw [← mtu]; exact (atSt.inv.cfgOk.groups6_ok g inside).2.2.2) st.addrs4 change.addrs6
              |>.trans (by rw [mtu]), rfl, change.call.owedHeader _ _⟩
          · cases added)
  obtain ⟨runs, history, latest⟩ := atSt.kept_setting (ev := .group change)
    (st' := change.state st) ⟨tables, by rw [atSt.inv.six.held, ← live6]; rfl,
      groupCallOf_born atSt.inv.multicastReady (live4.trans atSt.addrs4Eq.symm) atSt.inv.ringFrozen, rfl⟩
    (fun _ _ same => by cases same)
  exact { atSt with
    places := atSt.places.kept (by rw [kept]; rfl), runs := runs, inv := inv
    kept := history
    now_eq := by rw [latest, now]; exact atSt.now_eq
    aged := by rw [now]; exact atSt.aged }

/-- The invariant after `any_ip` is set and the owed messages are checked again: no other
clause reads the setting. -/
theorem IpEvolvedInv.with_any_ip {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s out : StackDriven.IpState im} {q : Whole.State} {owed : List StackBoundary.Frame} {on : Bool}
    (inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (kept : out = { s with
      host := { s.host with config := { s.host.config with any_ip := on }, icmp := out.host.icmp }
      deferred_at := core.num.U64.MAX, retry := none })
    (count : out.host.icmp.count = s.host.icmp.count) (size : out.host.icmp.size = s.host.icmp.size)
    (owes : Owes (ipMem im) out.host.icmp owed)
    (wire : ∀ f ∈ owed, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧ IpLayerSend.OwedHeader f.bytes) :
    IpEvolvedInv { c with any_ip := on } e4 e6 r4 r6 g4 g6 out { q with owed := owed } := by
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
    ringFrozen := by rw [count]; exact inv.ringFrozen
    pmtu4 := by
      obtain ⟨entries, view, estimates, floor, times⟩ := inv.pmtu4
      exact ⟨entries, view, estimates, floor, times⟩
    six := ⟨inv.six.configured, inv.six.networks, inv.six.held, inv.six.held_assigned, inv.six.gateway, inv.six.router,
      inv.six.default⟩ }

/-- `set_any_ip` is the one event `.anyIp` of the relation; the configuration of the host
changes to the new value. -/
theorem IpEvolvedAt.any_ip_step {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {before out : stackOn! lm im}
    {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState} {on : Bool}
    (run : Stack.set_any_ip lm.mem im.mem before on = ok out)
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st) :
    let reading := anyIpReadingOf before
    IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor { c with any_ip := on } e4 e6 r4 r6 out.ip
      (l ++ [.setting (.anyIp on reading)]) h (reading.state c₀ st on) := by
  intro reading
  obtain ⟨live4, live6⟩ := atSt.inv.live
  have router : liveGateway6 before.ip = c.gateway6 := by rw [← atSt.inv.cfgEq]; rfl
  have gateway : c.gateway4 = st.gateway4 := by rw [atSt.cfgBase]
  obtain ⟨kept, fits, _, owes⟩ := stack_set_any_ip_native (on := on) run atSt.inv.bounds
    (by rw [atSt.inv.cfgEq]; exact atSt.cfgBase) (stored := st.timeout4) (live4.trans atSt.addrs4Eq.symm) live6
    (atSt.inv.routes4Take.trans atSt.routes4Eq.symm) (atSt.inv.routes6Take.trans atSt.routes6Eq.symm)
    atSt.inv.owed atSt.inv.paths gateway (by rw [router]; exact atSt.inv.six) atSt.aged.symm
  have now : out.ip.host.now = before.ip.host.now := by rw [kept.ip]
  have inv : IpEvolvedInv { c with any_ip := on } e4 e6 r4 r6 st.groups4 st.groups6 out.ip
      (reading.state c₀ st on).q :=
    atSt.inv.with_any_ip kept.ip kept.count kept.size owes (fun f inside => by
      obtain ⟨_, old, inside, -, left⟩ := recheckAll_mem inside
      obtain ⟨bytes, tos⟩ := IpAdmissionView.recheckBoth_keeps left
      rw [bytes, tos]
      exact atSt.inv.owedWire old inside)
  obtain ⟨runs, history, latest⟩ := atSt.kept_setting (ev := .anyIp on reading)
    (st' := reading.state c₀ st on) ⟨fits, rfl⟩ (fun _ _ same => by cases same)
  exact {
    cfgBase := by
      show { c with any_ip := on } = _
      rw [atSt.cfgBase]; rfl
    addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq, places := atSt.places.kept (by rw [kept.ip]; rfl)
    runs := runs, inv := inv, v6_entries := atSt.v6_entries, kept := history
    now_eq := by rw [latest, now]; exact atSt.now_eq
    aged := by rw [now]; exact atSt.aged }

#print axioms IpEvolvedInv.with_any_ip
#print axioms IpEvolvedAt.group_step
#print axioms IpEvolvedAt.any_ip_step
#print axioms IpEvolvedInv.with_groups
#print axioms IpEvolvedAt.kept_setting

end StackGlue.Poll
