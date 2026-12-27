import IpLayer.Top.Runs.Addresses
import StackProofs.Acceptance.WholeStack
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollNetTraceStepLowerShown
import StackProofs.Top.Glue.PollPublicClockContextObservationsInstalled
import StackProofs.Top.Glue.PollPublicReachedSettingsAddressLimitConfigure
import StackProofs.Top.Glue.PollReachedTables
import StackProofs.Top.Glue.PollSetIpAddrsShown

/-! # A commit holds the addresses and routes the interface shows

`commits_asked` is `commits` of `SettingsAsked`. IP commits in `set_ip_addrs`, and in the first poll after new routes.
Both configure the stack with what the interface shows after the call, and at a reached state IP's tables have their
full size, so each address and route asked for has its place (`PublicLowerReached.commitAsked`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {R MB : Usize} {p : PublicProfile}

private theorem take_len {α : Type} (rows : Array α 8#usize) (n : Usize) :
    rows.val.take (effectiveRouteCount n 8#usize) = rows.val.take n.val := by
  have size : rows.val.length = 8 := rows.property
  exact List.take_eq_take_iff.mpr (by simp [effectiveRouteCount, size])

/-- At a reached state an accepted configuration commits what it was asked for. -/
theorem _root_.StackGlue.Poll.PublicLowerReached.commitAsked {before : p.Iface} {m : PublicModel p}
    (at_ : PublicLowerReached p before m) {asked : iface.Addressing} {out : Stack p.R p.MB} (few : asked.n4.val ≤ 4)
    (native : Stack.configure before.stack asked.v4 asked.n4 asked.v6 asked.n6 asked.routing = ok (true, out)) :
    CommitAsked asked (commitOf (clocked before.stack) out) := by
  have ⟨bounds, _, owed⟩ := ipNativeUnifiedRel_commitReadback at_.lower.ip
  have limits := at_.table_limits
  have addresses : before.stack.ip.host.address_limits.1 = 4#usize := congrArg (·.1.1) limits
  have routes : before.stack.ip.host.route_limits = (8#usize, 8#usize) := congrArg (·.2) limits
  have ran : iface.InterfaceOf.configure before asked =
      ok (true, { before with cx := { before.cx with addressing := asked }, changed := false, stack := out }) := by
    simp [iface.InterfaceOf.configure, native]
  have installed := public_configure_accepted bounds owed ran
  obtain ⟨-, -, post, -, len4, len6, routes4, routes6, -⟩ := iface_configure_accepted_readback bounds owed ran
  rw [routes] at len4 len6
  constructor
  case addrs4 =>
    refine installed.installed4.trans ?_
    rw [requested4, room4, addresses, List.take_take]
    exact congrArg (List.take · _) (Nat.min_eq_right few)
  case configured6 =>
    refine (IpLayerTop.configuredOf_cidrs _).trans ?_
    rw [installed.installed6, requested6]
  case gateway4 => exact post.gateway4Eq
  case gateway6 => exact congrArg IpLayerSend.routerOf post.sixGatewayEq
  case routes4 => exact routes4.trans (by rw [len4, take_len])
  case routes6 => exact routes6.trans (by rw [len6, take_len])
  case places6 => exact congrArg (min 4 ·.1.2.val) ((stack_configure_keeps_table_limits native).trans limits)

/-- **`commits` for one public call.** -/
theorem commits_asked {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} {step : Step} (reached : PublicReached p before m) (saw : call.Saw m next seen)
    (shown : StepOf call step) :
    ∀ change, .evolved (.commit change) ∈ PublicObservation.ipSteps seen → CommitAsked step.addressing change := by
  intro change here
  rw [← Library.ok_inj shown.addressing]
  have low := saw.lowerShown
  cases call <;> simp only [PublicCall.LowerShown] at low
  case poll | pollEgress | pollIngressSingle | pollMaintenance =>
    obtain ⟨_, low⟩ := low
    obtain ⟨-, timed, _, _, at_, due, same, -, rfl⟩ := low.commitOfRoutes change here
    obtain ⟨accepted, run⟩ := native_interface_routes_due_of_run due
    have held := at_.lower.held
    obtain ⟨rfl, -⟩ := held.routes_due at_.lower.tablesReady run
    have asked := at_.lower.commitAsked held.shown.2.four run.native
    rwa [same.trans low.addressing.symm] at asked
  case setIpAddrs cidrs answer next _ ran =>
    cases answer with
    | false => rw [(low.2.2.1 rfl).2] at here; cases here
    | true =>
      rcases low.2.2.2 rfl with ⟨-, -, none_⟩ | ⟨other, _, _, one⟩
      · rw [none_] at here; cases here
      rw [one] at here
      obtain rfl : change = _ := by simpa [commitEvents] using here
      have gives := (StackEffect.set_ip_addrs_ran ran).1
      rcases set_ip_addrs_made gives with ⟨-, no, -⟩ | ⟨_, _, _, _, _, _, _, listed, split, fits, routed, -, -⟩
      · cases no
      obtain ⟨shown, native⟩ := set_ip_addrs_shown gives listed split routed
      change CommitAsked next.cx.addressing _
      rw [shown] at other ⊢
      exact reached.lower.commitAsked fits.1 (native other)
  case setHardwareAddr | learnNeighbour4 => rw [low.1] at here; cases here
  all_goals
    rw [low.2] at here
    simp at here

#print axioms commits_asked

end StackAccept
