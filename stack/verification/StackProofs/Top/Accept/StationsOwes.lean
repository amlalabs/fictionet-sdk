import StackProofs.Top.Accept.ClockedOfStands
import StackProofs.Top.Accept.FinalClock
import StackProofs.Top.Accept.StationsCall
import StackProofs.Top.Control.Hops6
import StackProofs.Top.Glue.PollNativeIpRingUnique

/-! # An IPv4 message in IP's ring has the hop the routes gave

At each step of a call that can write, a message that IP owes goes to its group, or to the hop the routes gave when it
was chosen, which is no earlier than the frame it answers came (`CallRan.owes`). With it `CallRan.station` gives the
clause `StationsRight` (`CallRan.stationsRight`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip IpLayerHost IpLayerTop IpLayerWire
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

/-- A message for a group goes to it, whatever the routes. -/
private theorem OwedRight.group {g : Program} {step : Step} {e4 : List fictionet_layer_ip.Cidr4} {f : StackBoundary.Frame}
    (group : v4Dst f.bytes / 2 ^ 28 = 14) (goes : f.nextHop = natBytes 4 (v4Dst f.bytes)) :
    OwedRight g step e4 f step.now where
  somewhere := by omega
  goes := ⟨wireDestination4 f.bytes, by rw [wireDestination4_val, goes],
    by rw [ite_eq_left (.inr (.inr (.inr group))), wireDestination4_val]⟩
  timely := .inl rfl

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

open Classical in
/-- **At each step of a call that can write**, IP's ring is a list `owed`, and an IPv4 message in it from an address of the
interface has the hop the routes gave. -/
theorem CallRan.owes (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (polls : call.isPoll = true) (ethernet : m.base.medium = .Ethernet) (plain : ∀ f ∈ g.got.map Prod.snd ++ step.read, ¬ Redirects f)
    {turn : p.TransportTurn} {dev : p.D} {part : List (PublicObservation p)} {at_ : PublicModel p}
    (starts : TurnStarts after.ifaceState turn) (first : part <+: seen) (follows : m.Follows part at_)
    (reached : PublicReached p ⟨turn.iface, dev, turn.sockets⟩ at_) {plan ready}
    (prepared : tx.Stack.prepare_lower turn.iface.stack = ok (some (.Ip plan), ready)) :
    ∃ owed, IpLayerQueue.Owes (StackEffect.Tx.ipMem p.R p.MB) ready.ip.host.icmp owed ∧
      ∀ f ∈ owed, f.nextHop.length = 4 → 20 ≤ f.bytes.length ∧
        (v4Src f.bytes ∈ (heldBy step.addressing false).map Prod.fst →
          ∃ made, OwedRight g step (liveAddrs4 turn.iface.stack.ip) f made) := by
  have stand := c.stood.stations
  have limit := c.stood.settings.held.limit
  have clock := StackAcceptJoin.clocked_of_stands c.stood.with_.standsAt call c.ran.shown
  have settings := c.settings polls starts reached
  obtain ⟨soon, ms⟩ := c.ran.shown.ms
  obtain ⟨_, planned, ip, same, -⟩ := native_prepare_lower_owed_plan_with_entry prepared
  obtain ⟨_, _, ran, -⟩ := planned.headers
  rw [ip, same] at ran
  obtain ⟨⟨_, _, _, _, _, _, atSt⟩, hostClock⟩ := reached.ipRel
  obtain ⟨_, _, es, st, ran', atEnd, quiet, -, -, accounted, times, -⟩ :=
    ipNativeUnifiedAt_prepare_spec_quiet _ atSt hostClock
  cases Library.ok_inj (ran'.symm.trans ran)
  refine ⟨_, atEnd.inv.shadowRouted.owed, fun f owed hop => ?_⟩
  have run := accounted.extends (atSt.control reached.covered)
  have four := (run.hops6 (c₀ := at_.base.ipCfg) fun start => .start start fun _ no => by cases no).owed4 owed hop
  refine ⟨four.long, fun source => ?_⟩
  -- The clock of the stack at this step is the time of the step.
  have now : Machines.callTime turn.iface.stack.last_now = msOf step.now := by
    rw [StackAcceptJoin.callTime_now reached, show turn.iface.now = after.ifaceState.now from congrArg (·.2.2) starts.apart,
      c.ran.shown.clock_after]
  have latest : (ipNativeRoutedRfc at_.base.ipCfg [] [] [] publicInitialSix).clock at_.ipLog turn.iface.stack.last_now =
      msOf step.now := by
    rw [Machines.Rfc.clock, now, Nat.max_eq_left]
    rw [← atSt.now_eq, ← now]; exact hostClock
  have more : ∀ e ∈ es, ∀ t, ipNativeRoutedTime at_.base.ipCfg e = some t → t = msOf step.now :=
    fun e here t time => (times e here t time).trans latest
  have here : ∀ frame, .below frame ∈ at_.linkEvents → ¬ Redirects frame.bytes.val := fun _ there =>
    plain _ (stand.named.came_inside c.ordered c.ran limit first follows there)
  have model := follows.base
  rcases atEnd.hops (PublicReached.takes_no_redirect reached (model ▸ ethernet) here atEnd.kept.below) f owed four with
    ⟨group, goes⟩ | ⟨t, chosen, goes⟩
  · exact ⟨_, .group group goes⟩
  have addrs : st.addrs4 = liveAddrs4 turn.iface.stack.ip := atEnd.addrs4Eq.trans atSt.inv.toRoutedInv.live.1.symm
  have gateway : turn.iface.stack.ip.host.config.gateway4 = st.gateway4 :=
    (congrArg (·.gateway4) atSt.inv.toRoutedInv.cfgEq).trans (congrArg (·.gateway4) atEnd.cfgBase)
  have routes : st.routes4 = liveRoutes4 turn.iface.stack.ip :=
    atEnd.routes4Eq.trans atSt.inv.shadowRouted.routes4Take.symm
  have by_ : t.val ≤ msOf step.now := by
    refine chosen.le (fun e inside t time => ?_) fun e inside t is => ?_ <;> rcases List.mem_append.mp inside with old | new
    · exact now ▸ reached.ip_times old time
    · exact (more e new t time).le
    · rw [follows.ipLog] at old
      have late : t.val ≤ after.ifaceState.stack.last_now.val := (List.mem_append.mp old).elim
        (fun old => (stand.clocks e old t is).trans (StackAcceptJoin.last_now_grows c.stood.with_.reached call))
        fun new => setting_clock_le c.stood.with_.reached c.low ((first.filterMap _).subset new) is
      rwa [StackAcceptJoin.last_now_eq_msOf c.there.lower.maxTime c.there.lower.timeRead, ← c.ran.shown.clock_after] at late
    · cases e with
      | evolved e =>
        cases e <;> first | exact absurd rfl ((quiet _ new).1 _) | exact absurd rfl ((quiet _ new).2 _) | cases is
      | _ => cases is
  rw [ms] at by_
  obtain ⟨hop, chose, is⟩ := goes (by
    rw [settings.held] at source
    simpa [IpEvolvedState.holds4, addrs, UScalar.eq_equiv, wireSource4_val, netsOf] using source)
  obtain ⟨own, rows, router⟩ := settings.routes
  -- What the routes gave at any clock that reads as the time the hop was chosen.
  have right (made : Int) (reads : made.toNat / 1000 = t.val) := by
    have best := (selectRoute4_ordered st.routes4 (wireDestination4 f.bytes) t).toLongestPrefixRoute4
    rw [← reads, routes, rows] at best
    rw [IpEvolvedState.hop4, addrs, routes, rows] at chose
    exact hop4_right settings.few settings.sizes (by scalar_tac) (gateway.symm.trans router) best chose
  simp only [UScalar.eq_equiv, wireSource4_val, wireDestination4_val] at right
  by_cases group : v4Dst f.bytes / 2 ^ 28 = 14
  · have straight := right (t.val * 1000 : Nat) (by omega)
    rw [ite_eq_left (.inr (.inr (.inr group)))] at straight
    exact ⟨_, .group group (by rw [is, straight])⟩
  have mtu : 34 ≤ at_.base.ipCfg.mtu.val := by
    have least := atEnd.inv.toRoutedInv.cfgOk.mtu_ge
    rw [show _ = at_.base.ipCfg.mtu from congrArg (·.mtu) atEnd.cfgBase] at least
    split at least <;> omega
  have held := stand.came_inside clock limit c.ordered c.ran c.ipTimes first follows reached ethernet (model ▸ more)
    (model ▸ atEnd.kept.below)
  obtain ⟨_, ⟨came, there, typed, rfl, since⟩, answers⟩ := (model ▸ held).chosen run mtu chosen four.version group
  have past : came.1 ≤ step.now := by
    rcases List.mem_append.mp there with old | new
    · exact (stand.past came old).trans clock.after
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp new
      exact le_rfl
  exact ⟨min step.now (max came.1 (t.val * 1000)), answers.1.2.1, ⟨hop, is, right _ (by omega)⟩,
    .inr ⟨((atEnd.inv.toRoutedInv.owedWire f owed).2.2 four.version answers.1.1).2, came, there, typed, answers, by omega, by omega⟩⟩

/-- **`CallShows.stations`** -/
theorem CallRan.stationsRight (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    StationsRight s g step := fun ethernet plain _ wrote ipv4 own =>
  have polls : call.isPoll = true := by
    cases call <;> first
      | rfl
      | rw [(run_lists (rx := []) (tx := []) c.ordered c.ran c.ordered.valid.device).2] at wrote; cases wrote
  c.station c.stood.stations.named polls ethernet plain
    (fun starts first follows reached _ _ prepared =>
      c.owes polls (c.stood.with_.holds.medium ▸ ethernet) plain starts first follows reached prepared) wrote ipv4 own

#print axioms CallRan.stationsRight

end StackAccept
