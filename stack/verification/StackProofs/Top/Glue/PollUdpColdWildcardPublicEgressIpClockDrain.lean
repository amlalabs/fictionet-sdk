import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressIpClockPrepare
import StackProofs.Top.Glue.PollEgressPhase

/-! # The last IPv6 route through the first lower drain of egress

Every egress begins with the link's and IP's own frames. When a static IPv6
route is installed, IP's `prepare` moves its clock to the poll clock and drops
an entry that has ended, before any transport asks for a header. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- What every lower step keeps of the last IPv6 route: the entry it started
with, or that entry read at the poll clock. -/
private structure LastRoute6Step (tick : U64) (before after : StackDriven.IpState R MB) : Prop where
  routes : after.host.routes6 = before.host.routes6
  count : after.host.routes6_len = before.host.routes6_len
  admitted : after.host.now.val ≤ callTime tick
  entry : lastRoute6 after = lastRoute6 before ∨
    lastRoute6 after = lastRoute6At tick (lastRoute6 before)

private theorem lastRoute6At_twice (tick : U64) (entry : (U128 × U128 × Option U128) × U64) :
    lastRoute6At tick (lastRoute6At tick entry) = lastRoute6At tick entry := by
  have later : ¬ core.num.U64.MAX ≤ callNow tick := not_le_of_gt (callNow_lt_u64_max tick)
  by_cases ended : entry.2 ≤ callNow tick
  · simp only [lastRoute6At, ended, ↓reduceIte, noLastRoute6, later]
  · simp only [lastRoute6At, ended, ↓reduceIte]

private theorem LastRoute6Step.same {tick : U64} {before after : StackDriven.IpState R MB}
    (admitted : after.host.now.val ≤ callTime tick)
    (same : route6Part after.host = route6Part before.host) : LastRoute6Step tick before after := by
  simp only [route6Part, Prod.mk.injEq] at same
  exact ⟨same.1, same.2.1, admitted, .inl (Prod.ext same.2.2.1 same.2.2.2)⟩

private theorem LastRoute6Step.live {tick : U64} {before after : StackDriven.IpState R MB}
    (step : LastRoute6Step tick before after) : liveRoutes6 after = liveRoutes6 before := by
  rw [liveRoutes6, liveRoutes6, step.routes, step.count]

private theorem LastRoute6Settled.step {tick : U64} {before after : StackDriven.IpState R MB}
    (settled : LastRoute6Settled tick before after) : LastRoute6Step tick before after := by
  refine ⟨settled.routes, settled.count, settled.admitted, ?_⟩
  by_cases installed : liveRoutes6 before = []
  · exact settled.idle installed
  · exact .inr (settled.entry installed)

private theorem LastRoute6Step.at_clock {tick : U64} {before after : StackDriven.IpState R MB}
    (step : LastRoute6Step tick before after) :
    lastRoute6At tick (lastRoute6 after) = lastRoute6At tick (lastRoute6 before) := by
  rcases step.entry with same | read
  · rw [same]
  · rw [read, lastRoute6At_twice]

private theorem LastRoute6Step.trans {tick : U64} {a b c : StackDriven.IpState R MB}
    (first : LastRoute6Step tick a b) (second : LastRoute6Step tick b c) : LastRoute6Step tick a c := by
  refine ⟨second.routes.trans first.routes, second.count.trans first.count, second.admitted, ?_⟩
  rcases second.entry with same | read
  · rw [same]; exact first.entry
  · exact .inr (read.trans first.at_clock)

private theorem LastRoute6Step.settled {tick : U64} {a b c : StackDriven.IpState R MB}
    (first : LastRoute6Step tick a b) (second : LastRoute6Settled tick b c) :
    LastRoute6Settled tick a c := by
  have all := first.trans second.step
  exact {
    routes := all.routes
    count := all.count
    admitted := all.admitted
    clock := fun installed => second.clock (first.live ▸ installed)
    entry := fun installed => (second.entry (first.live ▸ installed)).trans first.at_clock
    idle := fun _ => all.entry }

private theorem LastRoute6Settled.then_same {tick : U64} {a b c : StackDriven.IpState R MB}
    (first : LastRoute6Settled tick a b) (host : c.host = b.host) : LastRoute6Settled tick a c := by
  obtain ⟨routes, count, admitted, clock, entry, idle⟩ := first
  constructor <;> simp only [lastRoute6, host] <;> assumption

/-- The stack reads fresh once its entry is settled. -/
theorem LastRoute6Settled.fresh {before : StackDriven.IpState R MB} {after : Stack R MB}
    (settled : LastRoute6Settled after.last_now before after.ip) : IpLast6FreshAtPollClock after := by
  rw [ipLast6FreshAtPollClock_iff]
  intro installed
  have live : liveRoutes6 before ≠ [] := by
    rwa [liveRoutes6, settled.routes, settled.count] at installed
  refine ⟨settled.clock live, ?_⟩
  rw [settled.entry live]
  unfold lastRoute6At
  split
  · exact .inl rfl
  · rename_i lasts
    exact .inr (lt_of_eq_of_lt (callNow_val _).symm (Nat.lt_of_not_ge lasts))

/-- IP's part of a lower `prepare`: one native `prepare`, then calls that leave
its host alone except for the ICMP messages it owes. -/
private theorem prepare_ip_settled {s next : Stack R MB} {step : Option tx.IpStep}
    (admitted : s.ip.host.now.val ≤ callTime s.last_now)
    (run : tx.Stack.prepare_ip s = ok (step, next)) :
    next.last_now = s.last_now ∧ LastRoute6Settled s.last_now s.ip next.ip := by
  unfold tx.Stack.prepare_ip at run
  obtain ⟨⟨header, ip⟩, prepared, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have settled := ip_prepare_lastRoute6 admitted prepared
  cases header with
  | none => cases (Library.ok_pair_inj run).2; exact ⟨rfl, settled⟩
  | some unit =>
    obtain ⟨⟨answer, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨link, after, result⟩, branch, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, sync, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    obtain ⟨_, sameIp, sameNow⟩ := sync_link_due_frame sync
    refine ⟨sameNow, ?_⟩
    rw [sameIp]
    cases answer with
    | Now _ =>
      iterate 2 obtain ⟨_, _, branch⟩ := Library.bind_ok_inv branch
      obtain rfl := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj branch)).2).1
      exact settled
    | Later =>
      obtain ⟨⟨_, _⟩, _, branch⟩ := Library.bind_ok_inv branch
      simp only [uncurry_apply_pair] at branch
      obtain rfl := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj branch)).2).1
      exact settled
    | Never _ =>
      obtain ⟨unsent, dropped, branch⟩ := Library.bind_ok_inv branch
      obtain rfl := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj branch)).2).1
      unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at dropped
      obtain ⟨_, _, dropped⟩ := Library.bind_ok_inv dropped
      cases Library.ok_inj dropped
      obtain ⟨routes, count, admitted, clock, entry, idle⟩ := settled
      exact ⟨routes, count, admitted, clock, entry, idle⟩

private theorem deferred_for_keeps_host {s next : StackDriven.IpState R MB} {tick : U64}
    {retry : layer.Retry} (run : (ipLayer R MB).deferred_for s tick retry = ok next) :
    next.host = s.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
    (StackEffect.Tx.ipMem R MB) s tick retry = _ at run
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for at run
  obtain ⟨deferred, first, run⟩ := Library.bind_ok_inv run
  have host : deferred.host = s.host := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred at first
    obtain ⟨_, _, first⟩ := Library.bind_ok_inv first
    split at first <;> (cases Library.ok_inj first; rfl)
  obtain ⟨front, _, run⟩ := Library.bind_ok_inv run
  cases front <;> (cases Library.ok_inj run; exact host)

private theorem prepare_lower_ip_settled {s next : Stack R MB} {step : Option tx.LowerStep}
    (admitted : s.ip.host.now.val ≤ callTime s.last_now)
    (run : tx.Stack.prepare_lower_ip s = ok (step, next)) :
    next.last_now = s.last_now ∧ LastRoute6Settled s.last_now s.ip next.ip := by
  unfold tx.Stack.prepare_lower_ip at run
  obtain ⟨⟨answer, afterIp⟩, prepared, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨clock, settled⟩ := prepare_ip_settled admitted prepared
  cases answer with
  | none => cases (Library.ok_pair_inj run).2; exact ⟨clock, settled⟩
  | some plan =>
    cases plan with
    | Emit _ => cases (Library.ok_pair_inj run).2; exact ⟨clock, settled⟩
    | DrainLink retry =>
      obtain ⟨⟨frame, afterLink⟩, link, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨linkClock, linkIp, _⟩ := prepare_link_spec link
      obtain ⟨afterRetry, retried, run⟩ := Library.bind_ok_inv run
      have fields : afterRetry.last_now = afterLink.last_now ∧
          afterRetry.ip.host = afterLink.ip.host := by
        cases retry with
        | none => cases Library.ok_inj retried; exact ⟨rfl, rfl⟩
        | some choice =>
          obtain ⟨⟨waited, _⟩, wait, retried⟩ := Library.bind_ok_inv retried
          simp only [uncurry_apply_pair] at retried
          have same : waited = afterLink := by
            cases frame <;> cases choice <;>
              simp only [core.option.Option.is_none, bind_ok, ↓reduceIte, Bool.false_eq_true] at wait
            all_goals first
              | exact (Library.ok_pair_inj wait).1.symm
              | obtain ⟨_, _, wait⟩ := Library.bind_ok_inv wait
                obtain ⟨_, _, wait⟩ := Library.bind_ok_inv wait
                exact (Library.ok_pair_inj wait).1.symm
          subst waited
          obtain ⟨_, deferred, retried⟩ := Library.bind_ok_inv retried
          cases Library.ok_inj retried
          exact ⟨rfl, deferred_for_keeps_host deferred⟩
      have final : next = afterRetry := by cases frame <;> exact (Library.ok_pair_inj run).2.symm
      subst next
      exact ⟨fields.1.trans (linkClock.trans clock),
        settled.then_same (by rw [fields.2, linkIp])⟩

/-- Without IP work there is no static IPv6 route, and only IP's clock moves. -/
private theorem skipped_ip_settled {s : Stack R MB} {host : StackIpHost R MB}
    (skip : tx.Stack.needs_ip_drain s = ok false)
    (admitted : s.ip.host.now.val ≤ callTime s.last_now)
    (run : Host.path_mtu_clock (StackEffect.Tx.ipMem R MB) s.ip.host s.last_now = ok host) :
    LastRoute6Settled s.last_now s.ip { s.ip with host } := by
  have none := ipNative_liveRoutes6_nil_of_skip_prepare s skip
  have same : host = { s.ip.host with now := host.now } ∧ host.now.val ≤ callTime s.last_now := by
    rw [IpLayerPmtu.path_mtu_clock_eq] at run
    split at run
    · rw [IpLayerHost.host_tick_spec, bind_ok, uncurry_apply_pair] at run
      cases Library.ok_inj run
      split
      · exact ⟨rfl, (callNow_val _).le⟩
      · exact ⟨rfl, admitted⟩
    · cases Library.ok_inj run; exact ⟨rfl, admitted⟩
  rw [same.1]
  exact {
    routes := rfl
    count := rfl
    admitted := same.2
    clock := fun installed => (installed none).elim
    entry := fun installed => (installed none).elim
    idle := fun _ => .inl rfl }

/-- A lower `prepare`: with no frame to send IP was settled; with one, each call
kept the entry or read it at the poll clock. -/
private theorem prepare_lower_step {s next : Stack R MB} {step : Option tx.LowerStep}
    (admitted : s.ip.host.now.val ≤ callTime s.last_now)
    (run : tx.Stack.prepare_lower s = ok (step, next)) :
    next.last_now = s.last_now ∧ LastRoute6Step s.last_now s.ip next.ip ∧
      (step = none → LastRoute6Settled s.last_now s.ip next.ip) := by
  have whole : ∀ {next : Stack R MB}, next.last_now = s.last_now ∧
      LastRoute6Settled s.last_now s.ip next.ip → next.last_now = s.last_now ∧
        LastRoute6Step s.last_now s.ip next.ip ∧
        (step = none → LastRoute6Settled s.last_now s.ip next.ip) :=
    fun done => ⟨done.1, done.2.step, fun _ => done.2⟩
  unfold tx.Stack.prepare_lower at run
  obtain ⟨linkWork, _, run⟩ := Library.bind_ok_inv run
  cases linkWork with
  | true =>
    simp only [↓reduceIte] at run
    unfold tx.Stack.prepare_lower_link at run
    obtain ⟨⟨frame, afterLink⟩, link, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨clock, ip, _⟩ := prepare_link_spec link
    cases frame with
    | some _ =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨clock, .same (by rw [ip]; exact admitted) (by rw [ip]), fun none => by cases none⟩
    | none =>
      obtain ⟨ipWork, needs, run⟩ := Library.bind_ok_inv run
      have admitted' : afterLink.ip.host.now.val ≤ callTime afterLink.last_now := by rwa [ip, clock]
      cases ipWork with
      | true =>
        obtain ⟨done, settled⟩ := prepare_lower_ip_settled admitted' run
        rw [clock, ip] at settled
        exact whole ⟨done.trans clock, settled⟩
      | false =>
        obtain ⟨host, path, run⟩ := Library.bind_ok_inv run
        cases (Library.ok_pair_inj run).2
        have settled := skipped_ip_settled needs admitted' path
        rw [clock] at settled
        exact whole ⟨clock, ip ▸ settled⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨link, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨ipWork, needs, run⟩ := Library.bind_ok_inv run
    cases ipWork with
    | true => exact whole (prepare_lower_ip_settled (s := { s with link }) admitted run)
    | false =>
      obtain ⟨host, path, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2
      exact whole ⟨rfl, skipped_ip_settled (s := { s with link }) needs admitted path⟩

private theorem ip_emit_step {s next : StackDriven.IpState R MB} {now : U64} {out out' : Slice U8}
    (admitted : s.host.now.val ≤ callTime now)
    (run : (ipLayer R MB).emit s now out = ok (next, out')) : LastRoute6Step now s next := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
    (StackEffect.Tx.ipMem R MB) s now out = _ at run
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at run
  rw [IpLayerHost.host_tick_spec, bind_ok, uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).1
  refine .same ?_ ?_
  · dsimp only
    split
    · exact (callNow_val _).le
    · exact admitted
  · split <;> rfl

private theorem emit_lower_step {s next : Stack R MB} {step : tx.LowerStep} {out out' : Slice U8}
    (admitted : s.ip.host.now.val ≤ callTime s.last_now)
    (run : tx.Stack.emit_lower s step out = ok (next, out')) :
    next.last_now = s.last_now ∧ LastRoute6Step s.last_now s.ip next.ip := by
  unfold tx.Stack.emit_lower at run
  cases step with
  | Link _ =>
    unfold tx.Stack.emit_link at run; dsimp only at run
    split at run
    · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨ip, progress, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, sync, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).1
      obtain ⟨_, sameIp, sameNow⟩ := sync_link_due_frame sync
      refine ⟨sameNow, ?_⟩
      rw [sameIp]
      exact .same (by change ip.host.now.val ≤ _; rw [ip_lower_progress_keeps_now progress]; exact admitted)
        (ip_lower_progress_keeps_route6 progress)
    · cases (Library.ok_pair_inj run).1; exact ⟨rfl, .same admitted rfl⟩
  | Ip _ =>
    unfold tx.Stack.emit_ip at run; dsimp only at run
    split at run
    · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨ip, _⟩, emitted, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      iterate 2
        obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, sync, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).1
      obtain ⟨_, sameIp, sameNow⟩ := sync_link_due_frame sync
      refine ⟨sameNow, ?_⟩
      rw [sameIp]
      exact ip_emit_step admitted emitted
    · cases (Library.ok_pair_inj run).1; exact ⟨rfl, .same admitted rfl⟩

private theorem lower_step_lastRoute6 {driver : device.Device D} {now : time.Instant}
    {s next : Stack R MB} {dev nextDev : D} {went : iface.Went}
    (admitted : s.ip.host.now.val ≤ callTime s.last_now)
    (run : iface.egress.InterfaceOf.lower_step driver s now dev = ok (went, next, nextDev)) :
    next.last_now = s.last_now ∧ LastRoute6Step s.last_now s.ip next.ip ∧
      (went = .Nothing → LastRoute6Settled s.last_now s.ip next.ip) := by
  unfold iface.egress.InterfaceOf.lower_step at run
  obtain ⟨⟨plan, mid⟩, prepared, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨clock, step, quiet⟩ := prepare_lower_step admitted prepared
  cases plan with
  | none => cases Library.ok_inj run; exact ⟨clock, step, fun _ => quiet rfl⟩
  | some lower =>
    change iface.egress.InterfaceOf.lower_send driver mid now dev lower = _ at run
    unfold iface.egress.InterfaceOf.lower_send at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨room, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases room with
    | none => cases Library.ok_inj run; exact ⟨clock, step, fun other => by cases other⟩
    | some _ =>
      obtain ⟨⟨final, _⟩, emitted, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      obtain ⟨clock', step'⟩ := emit_lower_step (by rw [clock]; exact step.admitted) emitted
      rw [clock] at step'
      exact ⟨clock'.trans clock, step.trans step', fun other => by cases other⟩

/-- A lower drain that goes on to the transports has settled the entry. No
freshness of the starting stack is asked. -/
theorem lower_drain_lastRoute6 {driver : device.Device D} {now : time.Instant}
    {s out : Stack R MB} {dev outDev : D} {before after : Bool}
    (admitted : s.ip.host.now.val ≤ callTime s.last_now)
    (run : LowerDrain driver now s dev before out outDev true after) :
    out.last_now = s.last_now ∧ LastRoute6Settled s.last_now s.ip out.ip ∧
      IpLast6FreshAtPollClock out := by
  suffices ∀ {s out : Stack R MB} {dev outDev : D} {before after goes : Bool},
      LowerDrain driver now s dev before out outDev goes after → goes = true →
      s.ip.host.now.val ≤ callTime s.last_now →
      out.last_now = s.last_now ∧ LastRoute6Settled s.last_now s.ip out.ip by
    obtain ⟨clock, settled⟩ := this run rfl admitted
    exact ⟨clock, settled, (clock ▸ settled).fresh⟩
  intro s out dev outDev before after goes run
  induction run with
  | idle step =>
    intro _ admitted
    obtain ⟨clock, _, quiet⟩ := lower_step_lastRoute6 admitted step
    exact ⟨clock, quiet rfl⟩
  | retry step => exact (lower_step_not_retry driver now _ _ _ _ step).elim
  | blocked _ => intro goes; cases goes
  | sent step _ ih =>
    intro goes admitted
    obtain ⟨clock, kept, _⟩ := lower_step_lastRoute6 admitted step
    obtain ⟨clock', settled⟩ := ih goes (by rw [clock]; exact kept.admitted)
    rw [clock] at settled
    exact ⟨clock'.trans clock, kept.settled settled⟩

/-- One egress phase: the device took no frame, the overdue reassemblies ended and no transport was asked, or
the transports start from a stack whose entry is settled and fresh. -/
theorem until_blocked_run_first_turn {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp udpEmpty tcpIdle : Bool}
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {before changed resume : Bool}
    (admitted : start.ifaceState.stack.ip.host.now.val ≤ callTime start.ifaceState.stack.last_now)
    (run : UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume) :
    (resume = false ∧ ∃ stack ip dev,
        LowerDrain driver now start.ifaceState.stack start.dev before stack dev false changed ∧
        fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) stack.ip stack.last_now = ok ip ∧
        out = { start with ifaceState := { start.ifaceState with stack := { stack with ip } }, dev }) ∨
      ∃ stack dev after,
        LowerDrain driver now start.ifaceState.stack start.dev before stack dev true after ∧
        UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp)
          { start with ifaceState := { start.ifaceState with stack }, dev } after out changed resume ∧
        stack.last_now = start.ifaceState.stack.last_now ∧
        LastRoute6Settled stack.last_now start.ifaceState.stack.ip stack.ip ∧
        IpLast6FreshAtPollClock stack := by
  cases run with
  | full lower ended => exact .inl ⟨rfl, _, _, _, lower, ended, rfl⟩
  | ready lower turns =>
    obtain ⟨clock, settled, fresh⟩ := lower_drain_lastRoute6 admitted lower
    exact .inr ⟨_, _, _, lower, turns, clock, clock ▸ settled, fresh⟩

#print axioms LastRoute6Settled.fresh
#print axioms lower_drain_lastRoute6
#print axioms until_blocked_run_first_turn

end StackGlue.Poll
