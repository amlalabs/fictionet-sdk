import StackProofs.Effect.TcpQuietWake
import StackProofs.Top.Glue.PollPublicPollJoinSent
import StackProofs.Top.Glue.PollRankTcp
import StackProofs.Top.Glue.PollRankUdp
import StackProofs.Top.Glue.PollReturnsEgressDrain
import StackProofs.Top.Glue.PollReturnsSteps
import StackProofs.Top.Glue.PollReturnsSweep
import StackProofs.Effect.Time.MaxInstantMs
import StackProofs.Effect.Tx.TcpFirst

/-! # A turn of the transports returns in the egress loop

A turn of one transport is a loop of its steps. Each step that sent or gave way leaves that
transport less to do, and the other one untouched. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {b : PublicBase p} {Holds : p.D → Prop} {tick : U64}

/-- What the transports' workers prove of one step. -/
structure TransportSteps (p : PublicProfile) : Prop where
  tcp : TcpStepReturns p
  udp : UdpStepReturns p
  udpWork : UdpStepWorkFalls p
  udpPull : UdpPullWorkFalls p

noncomputable def tcpLeft (s : p.State) : Nat :=
  tcpEgressWork p.tcp.fictionet_layer_tcpmemoryMemoryInst s.sockets.tcp.host

noncomputable def udpLeft (b : PublicBase p) (tick : U64) (s : p.State) : Nat :=
  UdpLayerTop.pullWork p.udp.fictionet_layer_udpmemoryMemoryInst b.udpRows tick s.sockets.udp.udp

/-- What the transports have to do yet. -/
noncomputable def egressLeft (b : PublicBase p) (tick : U64) (s : p.State) : Nat := tcpLeft s + udpLeft b tick s

/-- UDP was asked for a datagram in `s`, gave none, and `next` has what that left of it. -/
def UdpGaveNone (s next : p.State) : Prop :=
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    p.udp.fictionet_layer_udpmemoryMemoryInst s.sockets.udp.udp s.ifaceState.stack.last_now = ok (none, next.sockets.udp.udp)

/-- No more work after a step, and less when the egress goes on, or when a step with nothing to
send did not end as `kept` says. -/
def WorkAfter (went : iface.Went) (before after : Nat) (kept : Prop) : Prop :=
  after ≤ before ∧ ((went = .Sent ∨ went = .Retry) → after < before) ∧ (went = .Nothing → kept ∨ after < before)

theorem EgressStands.tcp_live {s : p.State} {m : PublicModel p} (stands : EgressStands b Holds tick s m) :
    TcpLive p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey m.base.cookieKey
      m.base.mtu s.sockets.tcp.host := by
  obtain ⟨_, _, top, _⟩ := stands.reached.tcp.1
  have same : tcpAtMtu s.sockets.tcp.host m.base.mtu = s.sockets.tcp.host := by
    have mtu : s.sockets.tcp.host.device_mtu = m.base.mtu := stands.synced.1
    rw [← mtu]
  rw [same] at top
  exact ⟨_, _, top⟩

theorem EgressStands.tick_small {s : p.State} {m : PublicModel p} (stands : EgressStands b Holds tick s m) :
    s.ifaceState.stack.last_now.val < U64.max := by
  have := stands.reached.lower.maxTime
  have most : facade.MAX_INSTANT_MS.val < U64.max := by simp only [StackTime.max_instant_ms_eq]; scalar_tac
  scalar_tac

/-- TCP's table written around its layer. -/
theorem AtTurn.facade {s : p.State} (at_ : AtTurn b Holds tick s) {next : p.TcpTable} (host : next.host = s.sockets.tcp.host) :
    AtTurn b Holds tick (s.withTcp next) := by
  obtain ⟨m, ⟨base, reached, synced, holds, clock⟩, ready⟩ := at_
  refine ⟨m, ⟨base, PublicPollAt.tcpFacade reached host, synced.withTcp (congrArg (·.device_mtu) host), holds, clock⟩, ready⟩

theorem AtTurn.tcp_step (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) (now : time.Instant)
    {s : p.State} (at_ : AtTurn b Holds tick s) : ∃ went next,
      iface.egress.InterfaceOf.tcp_step (isIpMediumBool b.medium) p.link.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
        ok (went, EgressState.toTuple next) ∧ AtTurn b Holds tick next ∧ WorkAfter went (tcpLeft s) (tcpLeft next) (next.ifaceState.stack = s.ifaceState.stack) ∧
      next.sockets.udp = s.sockets.udp := by
  obtain ⟨m, stands, ready⟩ := at_
  have medium : s.ifaceState.stack.link.medium = b.medium := by rw [← stands.base]; exact stands.reached.lower.medium
  obtain ⟨went, next, run, kept⟩ := steps.tcp now (stands.base ▸ sends) stands.holds stands.reached stands.synced ready
  have quiet : went = .Nothing → next.ifaceState.stack = s.ifaceState.stack := fun is =>
    tcp_step_nothing_keeps_stack (is ▸ run)
  obtain ⟨_, le, lt, udp, clock⟩ := tcp_step_egressWork _ p.driver p.tcp p.udp stands.tcp_live run
  obtain ⟨after, _, follows, _, _, _, _, _, _, _, _, there, ⟨synced, ready'⟩, _⟩ :=
    public_poll_step_laws p |>.tcpStep rfl run m stands.reached stands.synced ready
  rw [medium] at run
  exact ⟨went, next, run, ⟨after, ⟨follows.base.trans stands.base, there, synced, kept, clock.trans stands.clock⟩, ready'⟩,
    ⟨le, lt, fun is => .inl (quiet is)⟩, udp⟩

theorem AtTurn.udp_step (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) (now : time.Instant)
    {s : p.State} (at_ : AtTurn b Holds tick s) : ∃ went next,
      iface.egress.InterfaceOf.udp_step (isIpMediumBool b.medium) p.link.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
        ok (went, EgressState.toTuple next) ∧ AtTurn b Holds tick next ∧
      WorkAfter went (udpLeft b tick s) (udpLeft b tick next) (next.ifaceState.stack = s.ifaceState.stack ∧ UdpGaveNone s next) ∧
      next.sockets.tcp = s.sockets.tcp := by
  obtain ⟨m, stands, ready⟩ := at_
  have medium : s.ifaceState.stack.link.medium = b.medium := by rw [← stands.base]; exact stands.reached.lower.medium
  obtain ⟨went, next, run, kept⟩ := steps.udp now (stands.base ▸ sends) stands.holds stands.reached stands.synced ready
  have quiet : went = .Nothing → next.ifaceState.stack = s.ifaceState.stack ∧ UdpGaveNone s next := fun is =>
    udp_step_nothing_keeps_stack (is ▸ run)
  obtain ⟨le, lt, tcp, clock⟩ := steps.udpWork stands.tick_small stands.reached.pollTables.udp run
  obtain ⟨after, _, follows, _, _, _, _, _, _, _, _, there, ⟨synced, ready'⟩, _⟩ :=
    public_poll_step_laws p |>.udpStep rfl run m stands.reached stands.synced ready
  rw [medium] at run
  rw [stands.clock, stands.base] at le lt
  exact ⟨went, next, run, ⟨after, ⟨follows.base.trans stands.base, there, synced, kept, clock.trans stands.clock⟩, ready'⟩,
    ⟨le, lt, fun is => .inl (quiet is)⟩, tcp⟩

private theorem WorkAfter.after_sent {went : iface.Went} {a b c : Nat} {first_ rest_ kept : Prop} (first : WorkAfter .Sent a b first_)
    (rest : WorkAfter went b c rest_) : WorkAfter went a c kept := by
  have := first.2.1 (.inl rfl)
  have := rest.1
  exact ⟨by omega, fun _ => by omega, fun _ => .inr (by omega)⟩

theorem AtTurn.wake_returns {s : p.State} (at_ : AtTurn b Holds tick s) : ∃ wake,
    fictionet_layer_tcp.Tcp.single_row_idle_wake p.tcp.fictionet_layer_tcpmemoryMemoryInst s.sockets.tcp.host = ok wake := by
  obtain ⟨m, stands, _⟩ := at_
  obtain ⟨n, count⟩ := stands.reached.pollTables.tcp.count
  obtain ⟨row, _, read, _⟩ := p.storage.tcpLayer.rows.1 s.sockets.tcp.host.rows 0#usize
  unfold fictionet_layer_tcp.Tcp.single_row_idle_wake
  simp only [Std.lift, Std.bind_ok]
  split
  · rw [show layer.Rows.count _ s.sockets.tcp.host.rows = ok n from count, Std.bind_ok]
    split
    · obtain ⟨half, halved, _⟩ := Library.ok_of_spec (U64.div_spec fictionet_layer_tcp.seq.FAR (y := 2#u64) (by simp))
      rw [halved, Std.bind_ok]
      split
      · rw [read, Std.bind_ok]
        cases row with
        | none => exact ⟨_, rfl⟩
        | some row => dsimp only; split <;> exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The loop of TCP's steps. -/
private theorem AtTurn.tcp_run (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) (now : time.Instant)
    (may : Bool) {s : p.State} (at_ : AtTurn b Holds tick s) (sent : Bool) : ∃ next final went,
      TcpTurnRun (isIpMediumBool b.medium) p.driver p.tcp p.udp now may s.ifaceState s.dev s.sockets sent next.ifaceState next.dev
        next.sockets final went ∧ AtTurn b Holds tick next ∧ WorkAfter went (tcpLeft s) (tcpLeft next) (next.ifaceState.stack = s.ifaceState.stack) ∧
      next.sockets.udp = s.sockets.udp := by
  induction left : tcpLeft s using Nat.strong_induction_on generalizing s sent with
  | _ n again =>
  subst left
  obtain ⟨went, next, step, live, work, udp⟩ := at_.tcp_step steps sends now
  by_cases was : went = .Sent
  swap
  · exact ⟨next, sent, went, .stop was step, live, work, udp⟩
  subst was
  obtain ⟨wake, idle⟩ := live.wake_returns
  have fewer := work.2.1 (.inl rfl)
  have marked := live.facade (next := { next.sockets.tcp with due_at := wake }) rfl
  by_cases none_ : wake = 0#u64
  · subst none_
    cases may with
    | true => exact ⟨next, true, .Sent, .sentYield step idle rfl, live, work, udp⟩
    | false =>
      obtain ⟨last, final, went, run, live', work', udp'⟩ := again _ fewer live true rfl
      exact ⟨last, final, went, .sentMore step idle rfl run, live', work.after_sent work', udp'.trans udp⟩
  · by_cases later : wake > next.sockets.tcp.now
    · exact ⟨next.withTcp { next.sockets.tcp with due_at := wake }, true, .Nothing, .sentIdle step idle none_ later, marked, ⟨work.1, nofun, fun _ => .inr fewer⟩, udp⟩
    · cases may with
      | true => exact ⟨next.withTcp { next.sockets.tcp with due_at := wake }, true, .Sent, .sentYieldWake step idle none_ later rfl, marked, work, udp⟩
      | false =>
        obtain ⟨last, final, went, run, live', work', udp'⟩ := again _ fewer marked true rfl
        exact ⟨last, final, went, .sentMoreWake step idle none_ later rfl run, live', work.after_sent work', udp'.trans udp⟩

/-- **A turn of TCP.** -/
theorem AtTurn.tcp_turn (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) (now : time.Instant)
    (may changed : Bool) {s : p.State} (at_ : AtTurn b Holds tick s) : ∃ went next changed',
      iface.egress.InterfaceOf.tcp_turn (isIpMediumBool b.medium) p.link.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets may
        changed = ok (went, next.ifaceState, next.dev, next.sockets, changed') ∧ AtTurn b Holds tick next ∧
      WorkAfter went (egressLeft b tick s) (egressLeft b tick next) (next.ifaceState.stack = s.ifaceState.stack) ∧
      next.sockets.udp = s.sockets.udp := by
  obtain ⟨next, final, went, run, live, work, udp⟩ := at_.tcp_run steps sends now may false
  obtain ⟨table, done⟩ : ∃ table, sockets.tcp.TcpSockets.egress_done p.tcp next.sockets.tcp (final || wentActive went) =
      ok table := by
    unfold sockets.tcp.TcpSockets.egress_done
    split
    · exact ⟨_, rfl⟩
    · obtain ⟨_, stands, _⟩ := live
      obtain ⟨wake, quiet⟩ := stands.reached.pollTables.tcp.wake_returns
      obtain ⟨n, count⟩ := stands.reached.pollTables.tcp.count
      rw [StackEffect.tcp_quiet_wake_eq, count, Std.bind_ok, quiet]
      split <;> (rw [Std.bind_ok]; exact ⟨_, rfl⟩)
  have host := (public_egress_done done).1
  refine ⟨went, next.withTcp table, _, tcp_turn_of_run run done, live.facade host, ?_, udp⟩
  have same : egressLeft b tick (next.withTcp table) = tcpLeft next + udpLeft b tick s := by
    unfold egressLeft tcpLeft udpLeft
    rw [← udp]; exact congrArg (fun h => tcpEgressWork _ h + _) host
  rw [same]
  unfold egressLeft
  exact ⟨Nat.add_le_add_right work.1 _, fun on => Nat.add_lt_add_right (work.2.1 on) _,
    fun quiet => (work.2.2 quiet).imp_right (Nat.add_lt_add_right · _)⟩

private theorem AtTurn.udp_run (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) (now : time.Instant)
    (due : Bool) {s : p.State} (at_ : AtTurn b Holds tick s) (sent : Bool) : ∃ next final went,
      UdpTurnRun (isIpMediumBool b.medium) p.driver p.tcp p.udp now due s.ifaceState s.dev s.sockets sent next.ifaceState next.dev
        next.sockets final went ∧ AtTurn b Holds tick next ∧ WorkAfter went (udpLeft b tick s) (udpLeft b tick next)
        (next.ifaceState.stack = s.ifaceState.stack ∧ UdpGaveNone s next) ∧
      next.sockets.tcp = s.sockets.tcp := by
  induction left : udpLeft b tick s using Nat.strong_induction_on generalizing s sent with
  | _ n again =>
  subst left
  obtain ⟨went, next, step, live, work, tcp⟩ := at_.udp_step steps sends now
  by_cases was : went = .Sent
  swap
  · exact ⟨next, sent, went, .stop was step, live, work, tcp⟩
  subst was
  cases due with
  | true => exact ⟨next, true, .Sent, .sentYield step rfl, live, work, tcp⟩
  | false =>
    obtain ⟨last, final, went, run, live', work', tcp'⟩ := again _ (work.2.1 (.inl rfl)) live true rfl
    exact ⟨last, final, went, .sentMore step rfl run, live', work.after_sent work', tcp'.trans tcp⟩

/-- **A turn of UDP.** -/
theorem AtTurn.udp_turn (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) (now : time.Instant)
    (due changed : Bool) {s : p.State} (at_ : AtTurn b Holds tick s) : ∃ went next changed',
      iface.egress.InterfaceOf.udp_turn (isIpMediumBool b.medium) p.link.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets due
        changed = ok (went, next.ifaceState, next.dev, next.sockets, changed') ∧ AtTurn b Holds tick next ∧
      WorkAfter went (egressLeft b tick s) (egressLeft b tick next)
        (next.ifaceState.stack = s.ifaceState.stack ∧ UdpGaveNone s next) := by
  obtain ⟨next, final, went, run, live, work, tcp⟩ := at_.udp_run steps sends now due false
  refine ⟨went, next, _, udp_turn_of_run run, live, ?_⟩
  have same : tcpLeft next = tcpLeft s := by unfold tcpLeft; rw [tcp]
  unfold egressLeft
  rw [same]
  exact ⟨Nat.add_le_add_left work.1 _, fun on => Nat.add_lt_add_left (work.2.1 on) _,
    fun quiet => (work.2.2 quiet).imp_right (Nat.add_lt_add_left · _)⟩

private theorem WorkAfter.weaken {went : iface.Went} {a b : Nat} {kept kept' : Prop} (work : WorkAfter went a b kept)
    (gives : kept → kept') : WorkAfter went a b kept' := ⟨work.1, work.2.1, fun quiet => (work.2.2 quiet).imp_left gives⟩

private theorem WorkAfter.trans {went : iface.Went} {a b c : Nat} {first_ rest_ kept : Prop}
    (first : WorkAfter .Nothing a b first_) (rest : WorkAfter went b c rest_) (both : first_ → rest_ → kept) :
    WorkAfter went a c kept := by
  refine ⟨rest.1.trans first.1, fun on => Nat.lt_of_lt_of_le (rest.2.1 on) first.1, fun quiet => ?_⟩
  rcases first.2.2 rfl with same | less
  · exact (rest.2.2 quiet).imp (both same) (Nat.lt_of_lt_of_le · first.1)
  · exact .inr (Nat.lt_of_le_of_lt rest.1 less)

/-- **A turn of both**, in the order the stack has it. One that ends with nothing to send and no less
to do kept the stack, and UDP gave no datagram if it was asked. -/
theorem AtTurn.turn (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) (now : time.Instant)
    (due may changed : Bool) {s : p.State} (at_ : AtTurn b Holds tick s) : ∃ went next changed',
      iface.egress.InterfaceOf.turn (isIpMediumBool b.medium) p.link.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets (due, may)
        changed = ok (went, next.ifaceState, next.dev, next.sockets, changed') ∧ AtTurn b Holds tick next ∧
      WorkAfter went (egressLeft b tick s) (egressLeft b tick next) (next.ifaceState.stack = s.ifaceState.stack ∧ (may = true → UdpGaveNone s next)) := by
  have still {kept : Prop} (is : kept) : WorkAfter .Nothing (egressLeft b tick s) (egressLeft b tick s) kept :=
    ⟨Nat.le_refl _, nofun, fun _ => .inl is⟩
  unfold iface.egress.InterfaceOf.turn
  simp only [Std.uncurry_apply_pair]
  obtain ⟨first, order⟩ : ∃ first, tx.Stack.tcp_first p.link.mem s.ifaceState.stack = ok first := by
    simp only [StackEffect.Tx.tcp_first_eq]; cases s.ifaceState.stack.turn <;> exact ⟨_, rfl⟩
  rw [order, Std.bind_ok]
  cases first with
  | true =>
    obtain ⟨went, mid, ch, half, live, work, same⟩ : ∃ went mid ch, (if due then do
          let (first, i, d, set, ch) ← iface.egress.InterfaceOf.tcp_turn (isIpMediumBool b.medium) p.link.mem p.driver p.tcp p.udp
            s.ifaceState now s.dev s.sockets may changed
          ok (i, d, set, ch, first)
        else ok (s.ifaceState, s.dev, s.sockets, changed, .Nothing)) =
          ok (EgressState.ifaceState mid, mid.dev, mid.sockets, ch, went) ∧ AtTurn b Holds tick mid ∧
        WorkAfter went (egressLeft b tick s) (egressLeft b tick mid) (mid.ifaceState.stack = s.ifaceState.stack) ∧
        mid.sockets.udp = s.sockets.udp := by
      cases due with
      | false => exact ⟨.Nothing, s, changed, rfl, at_, still rfl, rfl⟩
      | true =>
        obtain ⟨went, mid, ch, run, live, work, same⟩ := at_.tcp_turn steps sends now may changed
        exact ⟨went, mid, ch, by simp only [↓reduceIte, run, Std.bind_ok, Std.uncurry_apply_pair], live, work, same⟩
    simp only [↓reduceIte, half, Std.bind_ok, Std.uncurry_apply_pair]
    cases went with
    | Nothing =>
      cases may with
      | false => exact ⟨_, _, _, rfl, live, work.weaken fun kept => ⟨kept, nofun⟩⟩
      | true =>
        obtain ⟨went, next, ch', run, live', work'⟩ := live.udp_turn steps sends now false ch
        exact ⟨went, next, ch', run, live', work.trans work' fun kept ⟨kept', none_⟩ =>
          ⟨kept'.trans kept, fun _ => by unfold UdpGaveNone at none_ ⊢; rw [← same, ← kept]; exact none_⟩⟩
    | Sent | Retry | Full => exact ⟨_, _, _, rfl, live, work.1, work.2.1, nofun⟩
  | false =>
    obtain ⟨went, mid, ch, half, live, work⟩ : ∃ went mid ch, (if may then do
          let (first, i, d, set, ch) ← iface.egress.InterfaceOf.udp_turn (isIpMediumBool b.medium) p.link.mem p.driver p.tcp p.udp
            s.ifaceState now s.dev s.sockets due changed
          ok (i, d, set, ch, first)
        else ok (s.ifaceState, s.dev, s.sockets, changed, .Nothing)) =
          ok (EgressState.ifaceState mid, mid.dev, mid.sockets, ch, went) ∧ AtTurn b Holds tick mid ∧
        WorkAfter went (egressLeft b tick s) (egressLeft b tick mid)
          (mid.ifaceState.stack = s.ifaceState.stack ∧ (may = true → UdpGaveNone s mid)) := by
      cases may with
      | false => exact ⟨.Nothing, s, changed, rfl, at_, still ⟨rfl, nofun⟩⟩
      | true =>
        obtain ⟨went, mid, ch, run, live, work⟩ := at_.udp_turn steps sends now due changed
        exact ⟨went, mid, ch, by simp only [↓reduceIte, run, Std.bind_ok, Std.uncurry_apply_pair], live,
          work.weaken fun ⟨kept, none_⟩ => ⟨kept, fun _ => none_⟩⟩
    simp only [Bool.false_eq_true, ↓reduceIte, half, Std.bind_ok, Std.uncurry_apply_pair]
    cases went with
    | Nothing =>
      cases due with
      | false => exact ⟨_, _, _, rfl, live, work⟩
      | true =>
        obtain ⟨went, next, ch', run, live', work', same⟩ := live.tcp_turn steps sends now false ch
        exact ⟨went, next, ch', run, live', work.trans work' fun ⟨kept, none_⟩ kept' =>
          ⟨kept'.trans kept, fun asked => by unfold UdpGaveNone at none_ ⊢; rw [same]; exact none_ asked⟩⟩
    | Sent | Retry | Full => exact ⟨_, _, _, rfl, live, work⟩

#print axioms AtTurn.turn

end StackGlue.Poll
