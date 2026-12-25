import IpLayer.Top.Runs.GroupHop4
import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import StackProofs.Top.Glue.PollEntryIpSettingEvolved
import StackProofs.Top.Glue.PollPublicMulticastApplication

/-! The calls that change a setting, on the unified native IP relation: each is its one
event, with the history as it was. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerSix IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The native invariant after a call that changes the groups and the ring, and nothing else
of IP: the new groups are reportable, and what the ring owes fits on the wire. -/
theorem IpNativeEvolvedInv.with_groups {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 g4' : List U32} {g6 g6' : List U128}
    {s out : StackDriven.IpState R MB} {q : Whole.State} {owed : List StackBoundary.Frame}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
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
    (owes : Owes (ipMem R MB) out.host.icmp owed)
    (wire : ∀ f ∈ owed, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧ (byteAt f.bytes 0 / 16 = 4 → IpLayerSend.OwedHeader4 f.bytes)) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4' g6' out { q with owed := owed } := by
  rw [kept]
  exact { inv with
    cfgOk := { inv.cfgOk with groups4_ok := ok4, groups6_ok := ok6 }
    pmax := ⟨inv.pmax.payload4, inv.pmax.payload6, inv.pmax.mtu6_eq, inv.pmax.mtu6_floor, inv.pmax.mtu6_le⟩
    groups4Len := len4, groups4Take := take4, groups6Len := len6, groups6Take := take6
    routeCache := ⟨inv.routeCache.last4_empty, inv.routeCache.last6_valid⟩
    owed := owes
    icmpCountHalf := by rw [count]; exact inv.icmpCountHalf
    icmpSizeMtu := by rw [size]; exact inv.icmpSizeMtu
    icmpSizeMax := by rw [size]; exact inv.icmpSizeMax
    owedWire := wire
    ringFrozen := by rw [count]; exact inv.ringFrozen }

/-- One event with nothing sent, delivered or timed extends the relation's history: any
setting but the reassembly timeout, which IP answers. -/
theorem IpNativeUnifiedAt.kept_setting
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st} {st' : IpEvolvedState} {ev : IpSettingEv}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (step : IpSettingStep c₀ st ev st') (quiet : ∀ ms ok, ev ≠ .timeout ms ok) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l ++ [.evolved (.setting ev)]) st' ∧
    Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      (l ++ [.evolved (.setting ev)]) h ∧
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ [.evolved (.setting ev)]) =
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest l ∧
    Controlled c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (l ++ [.evolved (.setting ev)]) st' := by
  have runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l ++ [.evolved (.setting ev)]) st' := .snoc atSt.runs ⟨step, IpEvolvedEv.noEnd4 rfl⟩
  have init : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.evolved (.setting ev)]) st' :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      runs
  have above : ipNativeRoutedAbove c₀ (.evolved (.setting ev)) = [] := by
    cases ev with
    | timeout ms ok => exact absurd rfl (quiet ms ok)
    | _ => rfl
  have up : ipNativeRoutedUp c₀ (.evolved (.setting ev)) = [] := by
    cases ev with
    | timeout ms ok => exact absurd rfl (quiet ms ok)
    | _ => rfl
  refine ⟨runs, ⟨⟨_, init⟩,
      by simpa [ipNativeRoutedRfc, Machines.Rfc.ofSteps, ipNativeRoutedBelow, ipEvolvedBelow,
          List.flatMap_append] using atSt.kept.below,
      by simpa [ipNativeRoutedRfc, Machines.Rfc.ofSteps, above,
          List.flatMap_append] using atSt.kept.above,
      by simpa [Machines.Rfc.madeUp, ipNativeRoutedRfc, Machines.Rfc.ofSteps, up,
          List.flatMap_append] using atSt.kept.up,
      by simpa [Machines.Rfc.madeDown, ipNativeRoutedRfc, Machines.Rfc.ofSteps, ipNativeRoutedDown,
          ipEvolvedDown, List.flatMap_append] using atSt.kept.down⟩, ?_, atSt.control.step ⟨step, IpEvolvedEv.noEnd4 rfl⟩⟩
  rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]

/-- The addresses the relation names are the live ones. -/
theorem IpNativeEvolvedInv.live {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) : liveAddrs4 s = e4 ∧ liveAddrs6 s = e6 := by
  obtain ⟨s4, read4, _, taken4⟩ := inv.addr4
  obtain ⟨s6, read6, _, taken6⟩ := inv.addr6
  have : s4 = s.host.v4.to_slice := Result.ok_injective read4.symm
  subst this
  have : s6 = s.host.v6.to_slice := Result.ok_injective read6.symm
  subst this
  exact ⟨by rw [← taken4]; simp only [Array.val_to_slice, liveAddrs4],
    by rw [← taken6]; simp only [Array.val_to_slice, liveAddrs6]⟩

/-- A native group call is the one event `.group`, whatever it answers, over the whole range
of link MTUs. -/
theorem IpNativeUnifiedAt.group_step
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor l h st} {before out : Stack R MB} {call : MulticastCall}
    {answer : Bool} (run : call.run before = ok (answer, out))
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st) :
    let change := groupCallOf call before out answer
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 out.ip
      (l ++ [.evolved (.setting (.group change))]) h (change.state st) := by
  intro change
  have whole := atSt.inv.toRoutedInv
  obtain ⟨live4, live6⟩ := whole.live
  obtain ⟨tables, kept, count, size, ready⟩ := stack_group_call_native run atSt.multicastReady
    (live4.trans atSt.addrs4Eq.symm) whole.groups4Take whole.groups6Take whole.ringFrozen
  have mtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  rw [show before.ip.host.config.mtu = c₀.mtu by rw [whole.cfgEq, mtu]] at tables
  have kept : out.ip = { before.ip with host := { before.ip.host with
      groups4 := out.ip.host.groups4, groups4_len := out.ip.host.groups4_len
      groups6 := out.ip.host.groups6, groups6_len := out.ip.host.groups6_len
      icmp := out.ip.host.icmp } } := congrArg (·.ip) kept
  have now : out.ip.host.now = before.ip.host.now := by rw [kept]
  have six : out.ip.host.six = before.ip.host.six := by rw [kept]
  have redirect : redirOf out.ip.host = redirOf before.ip.host := by rw [kept]; rfl
  obtain ⟨ok4, ok6⟩ := tables.mem
  have inv : IpNativeEvolvedInv c e4 e6 r4 r6 change.groups4 change.groups6 out.ip (change.state st).q :=
    whole.with_groups kept ready.groups4 ready.groups6 rfl rfl
      (fun g inside => (ok4 g inside).elim (whole.cfgOk.groups4_ok g) fun ok =>
        ⟨ok.1, fun same => ok.2 (by rw [same]; rfl)⟩)
      (fun g inside => (ok6 g inside).elim (whole.cfgOk.groups6_ok g) fun ok =>
        ⟨by simpa [MulticastWire.v6IsMulticast] using ok.2.1, ok.2.2.2, fun same =>
          ok.2.2.1 (by rw [same]; exact IpLayerMulticast.mld_all_nodes_bv), by rw [mtu]; exact ok.1⟩)
      count size ready.owes (fun f inside => by
        have old : ∀ f ∈ st.q.owed, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧
          (byteAt f.bytes 0 / 16 = 4 → IpLayerSend.OwedHeader4 f.bytes) := whole.owedWire
        rcases List.mem_append.mp inside with was | added
        · exact old f was
        · split at added
          · rename_i yes
            rw [List.mem_singleton.mp added]
            exact ⟨MulticastCall.Tables.octets_fit ((show answer = true from yes.1) ▸ tables)
              (by rw [← mtu]; exact (nativeConfigOk_mtu4_ge_68 whole.cfgOk).1) (fun some => by
                obtain ⟨g, inside⟩ := List.exists_mem_of_ne_nil _ some
                rw [← mtu]; exact (whole.cfgOk.groups6_ok g inside).2.2.2) st.addrs4 change.addrs6
              |>.trans (by rw [mtu]), rfl, change.call.owedHeader4 _ _⟩
          · cases added)
  have step : IpSettingStep c₀ st (.group change) (change.state st) := ⟨tables, by rw [whole.six.held, ← live6]; rfl,
    groupCallOf_born atSt.multicastReady (live4.trans atSt.addrs4Eq.symm) whole.ringFrozen, rfl⟩
  obtain ⟨runs, history, latest, control⟩ := atSt.kept_setting step (fun _ _ same => by cases same)
  exact { atSt with
    places := atSt.places.kept (by rw [kept]; rfl), runs := runs, inv := IpNativeRoutedInv.toUnified inv
    noStale4 := by rw [redirect]; exact atSt.noStale4
    lt1280NoV6 := by rw [six]; exact atSt.lt1280NoV6
    kept := history, control := control, left := atSt.left.append_log
    noRedirect := atSt.noRedirect_after redirect.trans
    hops := fun plain => OwedHops4.group (atSt.hops (List.forall_mem_append.mp plain).1) step
    errors := atSt.errors_after (by rw [kept])
    now_eq := by rw [latest, now]; exact atSt.now_eq
    aged := by rw [now]; exact atSt.aged }

/-- The four group calls on the relation the final trace reads: one event each, and the
history stays. -/
theorem ipNativeUnifiedRel_group {c₀ e4₀ g4 g6 six₀ ctor l h} {before out : Stack R MB}
    {call : MulticastCall} {answer : Bool}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (run : call.run before = ok (answer, out)) :
    IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor out.ip
      (l ++ [.evolved (.setting (.group (groupCallOf call before out answer)))]) h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  exact ⟨_, _, _, _, _, _, atSt.group_step run⟩

#print axioms IpNativeEvolvedInv.with_groups
#print axioms IpNativeUnifiedAt.kept_setting
#print axioms IpNativeUnifiedAt.group_step
#print axioms ipNativeUnifiedRel_group

end StackGlue.Poll
