import StackProofs.Top.Glue.PollPublicPollJoinSent
import StackProofs.Top.Glue.PollRankIpKept
import StackProofs.Top.Glue.PollRankTcp
import StackProofs.Top.Glue.PollRankUdp
import StackProofs.Top.Glue.PollReturnsEgressStands
import StackProofs.Top.Glue.PollReturnsSteps
import StackProofs.Top.Glue.PollReturnsSweep
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Top.Glue.TransportStepFullLink

/-! # A turn of the transports returns in the egress loop

A turn of one transport is a loop of its steps. Each step that sent or gave way leaves that transport less to do, and the
other one untouched. A packet that stays inside the host may give both more to do, but a poll takes in only so many
(`egressLeft`). A message that IP owes the host itself may do so too, and then IP owes one fewer. -/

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

abbrev EgressLeft : Type := ℕ ×ₗ ℕ ×ₗ ℕ

/-- What is left to do: the packets that may yet stay inside in this poll, then what IP has, then what the transports
have. -/
noncomputable def egressLeft (tick : U64) (s : p.State) : EgressLeft :=
  toLex (iface.egress.LOCAL_TURN_LIMIT.val - s.ifaceState.local_turns.val,
    toLex (ipLeft s.ifaceState.stack, tcpLeft s + udpWork p tick s.sockets.udp))

section Left

variable {s next : p.State}

/-- A packet that stayed inside leaves less, whatever it gave the transports. -/
theorem egressLeft_inside {went : iface.Went}
    (inside : StackEffect.Iface.InsideTurn went s.ifaceState next.ifaceState) :
    egressLeft tick next < egressLeft tick s := by
  have room : s.ifaceState.local_turns.val < iface.egress.LOCAL_TURN_LIMIT.val := inside.room
  have counted := inside.counted
  exact Prod.Lex.toLex_lt_toLex.mpr (.inl (by dsimp only; omega))

/-- So does a message fewer that IP owes. -/
theorem egressLeft_ip (turns : next.ifaceState.local_turns = s.ifaceState.local_turns)
    (ip : ipLeft next.ifaceState.stack < ipLeft s.ifaceState.stack) : egressLeft tick next < egressLeft tick s :=
  Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨by rw [turns], Prod.Lex.toLex_lt_toLex.mpr (.inl ip)⟩)

theorem egressLeft_le (turns : next.ifaceState.local_turns = s.ifaceState.local_turns)
    (ip : ipLeft next.ifaceState.stack ≤ ipLeft s.ifaceState.stack)
    (le : tcpLeft next + udpWork p tick next.sockets.udp ≤ tcpLeft s + udpWork p tick s.sockets.udp) :
    egressLeft tick next ≤ egressLeft tick s :=
  Prod.Lex.toLex_le_toLex.mpr (.inr ⟨by rw [turns], Prod.Lex.toLex_mono ⟨ip, le⟩⟩)

theorem egressLeft_lt (turns : next.ifaceState.local_turns = s.ifaceState.local_turns)
    (ip : ipLeft next.ifaceState.stack ≤ ipLeft s.ifaceState.stack)
    (lt : tcpLeft next + udpWork p tick next.sockets.udp < tcpLeft s + udpWork p tick s.sockets.udp) :
    egressLeft tick next < egressLeft tick s :=
  Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨by rw [turns], Prod.Lex.toLex_strictMono (Prod.mk_lt_mk.mpr (.inr ⟨ip, lt⟩))⟩)

end Left

/-- UDP was asked for a datagram in `s`, gave none, or one for the host itself while IP is pressed, and `next` has what that
left of it. -/
def UdpGaveNone (s next : p.State) : Prop := ∃ offered,
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
    p.udp.fictionet_layer_udpmemoryMemoryInst s.sockets.udp.udp s.ifaceState.stack.last_now =
      ok (offered, next.sockets.udp.udp) ∧ (offered = none ∨ Pressed s.ifaceState.stack)

/-- UDP gave no datagram where it was asked, and is as it was where it was not. -/
def UdpEmptied (s next : p.State) : Bool → Prop
  | true => UdpGaveNone s next
  | false => next.sockets.udp = s.sockets.udp

/-- A mark that something was sent was there before, or less is left to do. -/
def MarksLess (tick : U64) (before after : Bool) (s next : p.State) : Prop :=
  after = true → before = true ∨ egressLeft tick next < egressLeft tick s

private theorem MarksLess.or {before final : Bool} {s next : p.State} (marks : MarksLess tick false final s next) :
    MarksLess tick before (before || final) s next := fun is =>
  ((Bool.or_eq_true ..).mp is).imp_right fun is => (marks is).resolve_left nofun

private theorem MarksLess.trans {before half after : Bool} {s mid next : p.State} (first : MarksLess tick before half s mid)
    (rest : MarksLess tick half after mid next) (le : egressLeft tick mid ≤ egressLeft tick s)
    (le' : egressLeft tick next ≤ egressLeft tick mid) : MarksLess tick before after s next := fun is =>
  (rest is).elim (fun was => (first was).imp_right le'.trans_lt) fun less => .inr (less.trans_le le)

/-- IP and the clock stay as they are. -/
def IpStays (s next : p.State) : Prop :=
  next.ifaceState.stack.ip = s.ifaceState.stack.ip ∧ next.ifaceState.stack.last_now = s.ifaceState.stack.last_now

/-- No more work after a step, and less when the egress goes on, when a step with nothing to send did not end as `kept`
says, or when one that found no room did not leave IP as it was. -/
def WorkAfter (tick : U64) (went : iface.Went) (s next : p.State) (kept : Prop) : Prop :=
  egressLeft tick next ≤ egressLeft tick s ∧
    ((went = .Sent ∨ went = .Retry) → egressLeft tick next < egressLeft tick s) ∧
    (went = .Nothing → kept ∨ egressLeft tick next < egressLeft tick s) ∧
    (went = .Full → IpStays s next ∨ egressLeft tick next < egressLeft tick s)

theorem EgressStands.tcp_live {s : p.State} {m : PublicModel p} (stands : EgressStands b Holds tick s m) :
    TcpLive p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer (m.base.tcpCfg.after m.tcpLog) m.base.tcpKey
      m.base.cookieKey m.base.mtu s.sockets.tcp.host := by
  obtain ⟨_, _, top, _⟩ := stands.reached.tcp.1
  have same : tcpAtMtu s.sockets.tcp.host m.base.mtu = s.sockets.tcp.host := by
    have mtu : s.sockets.tcp.host.device_mtu = m.base.mtu := stands.synced
    rw [← mtu]
  rw [same] at top
  exact ⟨_, _, top⟩

/-- TCP's table written around its layer. -/
theorem AtTurn.facade {s : p.State} (at_ : AtTurn b Holds tick s) {next : p.TcpTable} (host : next.host = s.sockets.tcp.host) :
    AtTurn b Holds tick (s.withTcp next) := by
  obtain ⟨m, ⟨base, reached, synced, holds, clock⟩, ready⟩ := at_
  refine ⟨m, ⟨base, PublicPollAt.tcpFacade reached host, synced.withTcp (congrArg (·.device_mtu) host), holds, clock⟩,
      { ready with }⟩

theorem AtTurn.tcp_step (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) (now : fictionet_core.Time)
    {s : p.State} (at_ : AtTurn b Holds tick s) : ∃ went next,
      iface.egress.InterfaceOf.tcp_step (isIpMediumBool b.medium) p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
        ok (went, EgressState.toTuple next) ∧ AtTurn b Holds tick next ∧
      WorkAfter tick went s next
        (next.ifaceState.stack = s.ifaceState.stack ∧ next.sockets.udp = s.sockets.udp) := by
  obtain ⟨m, stands, ready⟩ := at_
  have medium : s.ifaceState.stack.link.medium = b.medium := by rw [← stands.base]; exact stands.reached.lower.medium
  obtain ⟨went, next, run, kept⟩ := steps.tcp now (stands.base ▸ sends) stands.holds stands.reached stands.synced ready
  have quiet : went = .Nothing → next.ifaceState.stack = s.ifaceState.stack := fun is =>
    tcp_step_nothing_keeps_stack (is ▸ run)
  have full : went = .Full → IpStays s next := fun is => have ⟨clock, ip, _⟩ := tcp_step_full_link (is ▸ run); ⟨ip, clock⟩
  obtain ⟨clock, moved⟩ := tcp_step_egressWork _ p.driver p.tcp p.udp stands.tcp_live run
  have work : WorkAfter tick went s next
      (next.ifaceState.stack = s.ifaceState.stack ∧ next.sockets.udp = s.sockets.udp) := by
    have within (inside : StackEffect.Iface.InsideTurn went s.ifaceState next.ifaceState) :
        WorkAfter tick went s next (next.ifaceState.stack = s.ifaceState.stack ∧ next.sockets.udp = s.sockets.udp) :=
      have less := egressLeft_inside inside
      ⟨less.le, fun _ => less, fun _ => .inr less, fun _ => .inr less⟩
    rcases tcp_step_ip_left run with inside | ip
    · exact within inside
    rcases moved with inside | ⟨turns, udp, le, lt⟩
    · exact within inside
    · have same : udpWork p tick next.sockets.udp = udpWork p tick s.sockets.udp := by rw [udp]
      exact ⟨egressLeft_le turns ip (Nat.add_le_add le same.le),
        fun on => egressLeft_lt turns ip (Nat.add_lt_add_of_lt_of_le (lt on) same.le), fun is => .inl ⟨quiet is, udp⟩, fun is => .inl (full is)⟩
  obtain ⟨after, _, follows, _, _, _, _, _, _, _, _, there, ⟨synced, ready'⟩, -⟩ :=
    public_poll_step_laws p |>.tcpStep rfl run m stands.reached stands.synced ready
  rw [medium] at run
  exact ⟨went, next, run, ⟨after, ⟨follows.base.trans stands.base, there, synced, kept, clock.trans stands.clock⟩, ready'⟩,
    work⟩

theorem AtTurn.udp_step (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) (now : fictionet_core.Time)
    {s : p.State} (at_ : AtTurn b Holds tick s) : ∃ went next,
      iface.egress.InterfaceOf.udp_step (isIpMediumBool b.medium) p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
        ok (went, EgressState.toTuple next) ∧ AtTurn b Holds tick next ∧
      WorkAfter tick went s next
        (next.ifaceState.stack = s.ifaceState.stack ∧ UdpGaveNone s next) := by
  obtain ⟨m, stands, ready⟩ := at_
  have medium : s.ifaceState.stack.link.medium = b.medium := by rw [← stands.base]; exact stands.reached.lower.medium
  obtain ⟨went, next, run, kept⟩ := steps.udp now (stands.base ▸ sends) stands.holds stands.reached stands.synced ready
  have quiet : went = .Nothing → next.ifaceState.stack = s.ifaceState.stack ∧ UdpGaveNone s next := fun is => by
    obtain ⟨same, -, _, _, offered, sockets, why⟩ := udp_step_nothing_inv (is ▸ run)
    exact ⟨congrArg (·.stack) same, _, sockets ▸ offered, why⟩
  have full : went = .Full → IpStays s next := fun is => have ⟨clock, ip, _⟩ := udp_step_full_link (is ▸ run); ⟨ip, clock⟩
  obtain ⟨clock, moved⟩ := steps.udpWork stands.reached.lower.time_small stands.reached.pollTables.udp run
  rw [stands.clock] at moved
  have work : WorkAfter tick went s next
      (next.ifaceState.stack = s.ifaceState.stack ∧ UdpGaveNone s next) := by
    have within (inside : StackEffect.Iface.InsideTurn went s.ifaceState next.ifaceState) :
        WorkAfter tick went s next (next.ifaceState.stack = s.ifaceState.stack ∧ UdpGaveNone s next) :=
      have less := egressLeft_inside inside
      ⟨less.le, fun _ => less, fun _ => .inr less, fun _ => .inr less⟩
    rcases udp_step_ip_left run with inside | ip
    · exact within inside
    rcases moved with inside | ⟨turns, tcp, le, lt⟩
    · exact within inside
    · have same : tcpLeft next = tcpLeft s := by unfold tcpLeft; rw [tcp]
      exact ⟨egressLeft_le turns ip (same ▸ Nat.add_le_add_left le _),
        fun on => egressLeft_lt turns ip (same ▸ Nat.add_lt_add_left (lt on) _), fun is => .inl (quiet is), fun is => .inl (full is)⟩
  obtain ⟨after, _, follows, _, _, _, _, _, _, _, _, there, ⟨synced, ready'⟩, -⟩ :=
    public_poll_step_laws p |>.udpStep rfl run m stands.reached stands.synced ready
  rw [medium] at run
  exact ⟨went, next, run, ⟨after, ⟨follows.base.trans stands.base, there, synced, kept, clock.trans stands.clock⟩, ready'⟩,
    work⟩

private theorem WorkAfter.after_sent {went : iface.Went} {s mid next : p.State} {first_ rest_ kept : Prop}
    (first : WorkAfter tick .Sent s mid first_) (rest : WorkAfter tick went mid next rest_) :
    WorkAfter tick went s next kept :=
  have less := rest.1.trans_lt (first.2.1 (.inl rfl))
  ⟨less.le, fun _ => less, fun _ => .inr less, fun _ => .inr less⟩

theorem AtTurn.wake_returns {s : p.State} (at_ : AtTurn b Holds tick s) : ∃ wake,
    fictionet_layer_tcp.Tcp.idle_wake p.tcp.fictionet_layer_tcpmemoryMemoryInst s.sockets.tcp.host = ok wake := by
  obtain ⟨m, stands, _⟩ := at_
  obtain ⟨n, count⟩ := stands.reached.pollTables.tcp.count
  exact (TcpTop.idle_wake_eq_wake p.storage.tcpLayer.rows count).imp fun _ => And.left

/-- The loop of TCP's steps. -/
private theorem AtTurn.tcp_run (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) (now : fictionet_core.Time)
    (may : Bool) {s : p.State} (at_ : AtTurn b Holds tick s) (sent : Bool) : ∃ next final went,
      TcpTurnRun (isIpMediumBool b.medium) p.driver p.tcp p.udp now may s.ifaceState s.dev s.sockets sent next.ifaceState next.dev
        next.sockets final went ∧ AtTurn b Holds tick next ∧
      WorkAfter tick went s next
        (next.ifaceState.stack = s.ifaceState.stack ∧ next.sockets.udp = s.sockets.udp) ∧
      MarksLess tick sent final s next := by
  induction left : egressLeft tick s using WellFoundedLT.induction generalizing s sent with
  | _ n again =>
  subst left
  obtain ⟨went, next, step, live, work⟩ := at_.tcp_step steps sends now
  by_cases was : went = .Sent
  swap
  · exact ⟨next, sent, went, .stop was step, live, work, .inl⟩
  subst was
  obtain ⟨wake, idle⟩ := live.wake_returns
  have fewer := work.2.1 (.inl rfl)
  have marked := live.facade (next := { next.sockets.tcp with due_at := wake }) rfl
  by_cases later : wake > next.sockets.tcp.now
  · exact ⟨next.withTcp { next.sockets.tcp with due_at := wake }, true, .Nothing, .sentIdle step idle later, marked,
      ⟨work.1, nofun, fun _ => .inr fewer, nofun⟩, fun _ => .inr fewer⟩
  · cases may with
    | true => exact ⟨next.withTcp { next.sockets.tcp with due_at := wake }, true, .Sent,
        .sentYield step idle later rfl, marked, work, fun _ => .inr fewer⟩
    | false =>
      obtain ⟨last, final, went, run, live', work', -⟩ := again _ fewer marked true rfl
      exact ⟨last, final, went, .sentMore step idle later rfl run, live', work.after_sent work',
        fun _ => .inr (work'.1.trans_lt fewer)⟩

/-- **A turn of TCP.** -/
theorem AtTurn.tcp_turn (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) (now : fictionet_core.Time)
    (may changed : Bool) {s : p.State} (at_ : AtTurn b Holds tick s) : ∃ went next changed',
      iface.egress.InterfaceOf.tcp_turn (isIpMediumBool b.medium) p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets may
        changed = ok (went, next.ifaceState, next.dev, next.sockets, changed') ∧ AtTurn b Holds tick next ∧
      WorkAfter tick went s next
        (next.ifaceState.stack = s.ifaceState.stack ∧ next.sockets.udp = s.sockets.udp) ∧
      MarksLess tick changed changed' s next := by
  obtain ⟨next, final, went, run, live, work, marks⟩ := at_.tcp_run steps sends now may false
  obtain ⟨table, done⟩ : ∃ table, sockets.tcp.TcpSockets.egress_done p.tcp next.sockets.tcp (final || wentActive went) =
      ok table := by
    unfold sockets.tcp.TcpSockets.egress_done
    split
    · exact ⟨_, rfl⟩
    · obtain ⟨wake, idle⟩ := live.wake_returns
      rw [idle, Std.bind_ok]
      exact ⟨_, rfl⟩
  have host := (public_egress_done done).1
  refine ⟨went, next.withTcp table, _, tcp_turn_of_run run done,
    live.facade host, ?_⟩
  have same : egressLeft tick (next.withTcp table) =
      egressLeft tick next := by unfold egressLeft tcpLeft; rw [host]
  have marks := marks.or (before := changed)
  unfold WorkAfter MarksLess at *
  rw [same]
  exact ⟨work, marks⟩

private theorem AtTurn.udp_run (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) (now : fictionet_core.Time)
    (due : Bool) {s : p.State} (at_ : AtTurn b Holds tick s) (sent : Bool) : ∃ next final went,
      UdpTurnRun (isIpMediumBool b.medium) p.driver p.tcp p.udp now due s.ifaceState s.dev s.sockets sent next.ifaceState next.dev
        next.sockets final went ∧ AtTurn b Holds tick next ∧
      WorkAfter tick went s next
        (next.ifaceState.stack = s.ifaceState.stack ∧ UdpGaveNone s next) ∧
      MarksLess tick sent final s next := by
  induction left : egressLeft tick s using WellFoundedLT.induction generalizing s sent with
  | _ n again =>
  subst left
  obtain ⟨went, next, step, live, work⟩ := at_.udp_step steps sends now
  by_cases was : went = .Sent
  swap
  · exact ⟨next, sent, went, .stop was step, live, work, .inl⟩
  subst was
  have fewer := work.2.1 (.inl rfl)
  cases due with
  | true => exact ⟨next, true, .Sent, .sentYield step rfl, live, work, fun _ => .inr fewer⟩
  | false =>
    obtain ⟨last, final, went, run, live', work', -⟩ := again _ fewer live true rfl
    exact ⟨last, final, went, .sentMore step rfl run, live', work.after_sent work', fun _ => .inr (work'.1.trans_lt fewer)⟩

/-- **A turn of UDP.** -/
theorem AtTurn.udp_turn (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) (now : fictionet_core.Time)
    (due changed : Bool) {s : p.State} (at_ : AtTurn b Holds tick s) : ∃ went next changed',
      iface.egress.InterfaceOf.udp_turn (isIpMediumBool b.medium) p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets due
        changed = ok (went, next.ifaceState, next.dev, next.sockets, changed') ∧ AtTurn b Holds tick next ∧
      WorkAfter tick went s next
        (next.ifaceState.stack = s.ifaceState.stack ∧ UdpGaveNone s next) ∧
      MarksLess tick changed changed' s next := by
  obtain ⟨next, final, went, run, live, work, marks⟩ := at_.udp_run steps sends now due false
  exact ⟨went, next, _, udp_turn_of_run run, live, work,
      marks.or⟩

private theorem WorkAfter.trans {went : iface.Went} {s mid next : p.State} {first_ rest_ kept : Prop}
    (first : WorkAfter tick .Nothing s mid first_) (rest : WorkAfter tick went mid next rest_)
    (stack : first_ → mid.ifaceState.stack = s.ifaceState.stack) (both : first_ → rest_ → kept) :
    WorkAfter tick went s next kept := by
  refine ⟨rest.1.trans first.1, fun on => (rest.2.1 on).trans_le first.1, ?_⟩
  rcases first.2.2.1 rfl with same | less
  · refine ⟨fun quiet => (rest.2.2.1 quiet).imp (both same) (·.trans_le first.1),
      fun full => (rest.2.2.2 full).imp (fun stays => ?_) (·.trans_le first.1)⟩
    unfold IpStays at stays ⊢
    rwa [stack same] at stays
  · exact ⟨fun _ => .inr (rest.1.trans_lt less), fun _ => .inr (rest.1.trans_lt less)⟩

/-- **A turn of both**, in the order the stack has it: the loop's, or the one between two frames of the layers below, which
gives one packet (`one`). One that ends with nothing to send and no less to do kept the stack, and UDP gave no datagram if
it was asked. -/
theorem AtTurn.turn (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) (now : fictionet_core.Time)
    (one due may changed : Bool) (fresh : (one && changed) = false) {s : p.State} (at_ : AtTurn b Holds tick s) :
    ∃ went next changed',
      iface.egress.InterfaceOf.turn (isIpMediumBool b.medium) one p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev
        s.sockets (due, may) changed = ok (went, next.ifaceState, next.dev, next.sockets, changed') ∧ AtTurn b Holds tick next ∧
      WorkAfter tick went s next (next.ifaceState.stack = s.ifaceState.stack ∧ UdpEmptied s next may) ∧
      MarksLess tick changed changed' s next := by
  have still {kept : Prop} (is : kept) : WorkAfter tick .Nothing s s kept :=
    ⟨le_rfl, nofun, fun _ => .inl is, nofun⟩
  cases order : s.ifaceState.stack.turn with
  | First =>
    rw [turn_tcp_first (tcpFirst := order)]
    obtain ⟨went, mid, ch, half, live, work, marks⟩ : ∃ went mid ch, (if due then
          iface.egress.InterfaceOf.tcp_turn (isIpMediumBool b.medium) p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now
            s.dev s.sockets (one || may) changed
        else ok (.Nothing, s.ifaceState, s.dev, s.sockets, changed)) =
          ok (went, EgressState.ifaceState mid, mid.dev, mid.sockets, ch) ∧ AtTurn b Holds tick mid ∧
        WorkAfter tick went s mid (mid.ifaceState.stack = s.ifaceState.stack ∧ mid.sockets.udp = s.sockets.udp) ∧
        MarksLess tick changed ch s mid := by
      cases due with
      | false => exact ⟨.Nothing, s, changed, rfl, at_, still ⟨rfl, rfl⟩, .inl⟩
      | true => exact at_.tcp_turn steps sends now (one || may) changed
    rw [half, Std.bind_ok]
    cases went with
    | Nothing =>
      cases asks : !(one && ch) && may with
      | false =>
        refine ⟨_, _, _, by simp only [uncurry_apply_pair, asks]; rfl, live, ?_, marks⟩
        cases may with
        | false => exact work
        | true =>
          have both : one = true ∧ ch = true := by simpa using asks
          have less := (marks both.2).resolve_left fun was => by simp [both.1, was] at fresh
          exact ⟨less.le, fun _ => less, fun _ => .inr less, nofun⟩
      | true =>
        obtain ⟨-, rfl⟩ := (Bool.and_eq_true ..).mp asks
        obtain ⟨went, next, ch', run, live', work', marks'⟩ := live.udp_turn steps sends now one ch
        exact ⟨went, next, ch', by simp only [uncurry_apply_pair, asks]; exact run, live',
          work.trans work' (·.1) fun ⟨kept, same⟩ ⟨kept', none_⟩ =>
            ⟨kept'.trans kept, by unfold UdpEmptied UdpGaveNone at *; rw [← same, ← kept]; exact none_⟩,
          marks.trans marks' work.1 work'.1⟩
    | Sent | Retry | Full => exact ⟨_, _, _, rfl, live, ⟨work.1, work.2.1, nofun, work.2.2.2⟩, marks⟩
  | Second =>
    rw [turn_udp_first (udpFirst := order)]
    obtain ⟨went, mid, ch, half, live, work, marks⟩ : ∃ went mid ch, (if may then
          iface.egress.InterfaceOf.udp_turn (isIpMediumBool b.medium) p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now
            s.dev s.sockets (one || due) changed
        else ok (.Nothing, s.ifaceState, s.dev, s.sockets, changed)) =
          ok (went, EgressState.ifaceState mid, mid.dev, mid.sockets, ch) ∧ AtTurn b Holds tick mid ∧
        WorkAfter tick went s mid (mid.ifaceState.stack = s.ifaceState.stack ∧ UdpEmptied s mid may) ∧
        MarksLess tick changed ch s mid := by
      cases may with
      | false => exact ⟨.Nothing, s, changed, rfl, at_, still ⟨rfl, rfl⟩, .inl⟩
      | true => exact at_.udp_turn steps sends now (one || due) changed
    rw [half, Std.bind_ok]
    cases went with
    | Nothing =>
      cases due with
      | false => exact ⟨_, _, _, rfl, live, work, marks⟩
      | true =>
        obtain ⟨went, next, ch', run, live', work', marks'⟩ := live.tcp_turn steps sends now one ch
        exact ⟨went, next, ch', run, live', work.trans work' (·.1) fun ⟨kept, none_⟩ ⟨kept', same⟩ =>
          ⟨kept'.trans kept, by cases may <;> (unfold UdpEmptied UdpGaveNone at *; rw [same]; exact none_)⟩,
          marks.trans marks' work.1 work'.1⟩
    | Sent | Retry | Full => exact ⟨_, _, _, rfl, live, work, marks⟩

#print axioms AtTurn.turn

end StackGlue.Poll
