import StackProofs.Effect.Sockets.RoomsEnded
import StackProofs.Effect.Stack.DrainLinkUpLoop
import StackProofs.Top.Glue.PollReceiveLoopFrame
import StackProofs.Top.Glue.PollReceivePrepPull
import StackProofs.Top.Glue.SocketSync

/-! # A fact about the TCP table, through the parts of a poll before egress

`TcpPhaseFrame` asks a fact to be kept by the writes to the TCP table before
egress. The theorems here carry any such fact through the sync, an arrival and
the pull phase.

A poll writes the TCP entries in three places only: it pulls the layer's reports,
it sweeps the leaving sockets, and it forgets the rooms given. `TcpEntriesFrame` asks
a fact to be kept by these three and by everything that leaves the entries and the told
buffer sizes as they are, so it is a `TcpPhaseFrame` too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- `b` has the entries of `a`, and tells the same buffer sizes. -/
structure TcpEntriesSame (b a : TcpSocks) : Prop where
  entries : b.entries = a.entries
  receive : b.receive_bytes = a.receive_bytes
  send : b.send_bytes = a.send_bytes

@[refl] theorem TcpEntriesSame.refl (a : TcpSocks) : TcpEntriesSame a a := ⟨rfl, rfl, rfl⟩

theorem TcpEntriesSame.trans {a b c : TcpSocks} (last : TcpEntriesSame c b) (first : TcpEntriesSame b a) :
    TcpEntriesSame c a :=
  ⟨last.entries.trans first.entries, last.receive.trans first.receive, last.send.trans first.send⟩

/-- `I` reads the entries and the told buffer sizes only, and the native writers a poll runs keep it. -/
structure TcpEntriesFrame (tcp : sockets.TcpMemory TM TE B G C O) (I : TcpSocks → Prop) : Prop where
  same : ∀ {a b : TcpSocks}, I a → TcpEntriesSame b a → I b
  reports : ∀ {a b : TcpSocks} {now : U64} {more : Bool},
    sockets.tcp.TcpSockets.pull_reports tcp a now = ok (more, b) → I a → I b
  sweep : ∀ {a b : TcpSocks} {now : U64} {freed : Bool},
    sockets.tcp.TcpSockets.sweep_leaving tcp a now = ok (freed, b) → I a → I b
  forgot : ∀ {a : TcpSocks} {entries : TE}, StackEffect.RoomsForgot tcp a { a with entries } → I a → I { a with entries }

local notation "tcpLearned" => fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLearnsTooBig.learned
local notation "tcpFailedV6" =>
  fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6

/-- `I` is kept by every write to the TCP table before egress. The writes that change what the host owes
also mark the table due. -/
structure TcpPhaseFrame (tcp : sockets.TcpMemory TM TE B G C O) (I : TcpSocks → Prop) : Prop where
  same : ∀ {a b : TcpSocks}, I a → TcpEntriesSame b a → b.host = a.host → b.due_at = a.due_at → I b
  marked : ∀ {a b : TcpSocks}, I a → TcpEntriesSame b a → b.due_at = 0#u64 → I b
  learned : ∀ {a : TcpSocks} {lesson host}, I a →
    tcpLearned tcp.fictionet_layer_tcpmemoryMemoryInst a.host = ok (lesson, host) → I { a with host }
  failed : ∀ {a : TcpSocks} {now hop : U64} {host}, I a →
    tcpFailedV6 tcp.fictionet_layer_tcpmemoryMemoryInst a.host now hop = ok host → I { a with host }
  reports : ∀ {a b : TcpSocks} {now : U64} {more : Bool},
    sockets.tcp.TcpSockets.pull_reports tcp a now = ok (more, b) → I a → I b

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {I : sockets.tcp.TcpSockets TM TE B G C O → Prop}

theorem TcpEntriesFrame.phase (frame : TcpEntriesFrame tcp I) : TcpPhaseFrame tcp I where
  same start entries _ _ := frame.same start entries
  marked start entries _ := frame.same start entries
  learned start _ := frame.same start ⟨rfl, rfl, rfl⟩
  failed start _ := frame.same start ⟨rfl, rfl, rfl⟩
  reports := frame.reports

namespace TcpPhaseFrame

private theorem unblocked_cold_marks {ss after : Socks}
    (run : sockets.upper.SocketSet.unblocked_cold tcp udp ss = ok after) :
    TcpEntriesSame after.tcp ss.tcp ∧ after.tcp.due_at = 0#u64 := by
  unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input at run
  rw [Std.bind_ok] at run
  pop run; pop run
  cases Library.ok_inj run
  exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

theorem unblocked_cold (frame : TcpPhaseFrame tcp I) {ss after : Socks}
    (run : sockets.upper.SocketSet.unblocked_cold tcp udp ss = ok after) (start : I ss.tcp) : I after.tcp :=
  frame.marked start (unblocked_cold_marks run).1 (unblocked_cold_marks run).2

theorem sync_sockets_slow (frame : TcpPhaseFrame tcp I) {s : iface.InterfaceOf R MB} {ss after : Socks}
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok after) (start : I ss.tcp) : I after.tcp := by
  obtain ⟨_, _, _, _, _, _, sync⟩ := sync_sockets_slow_iff.1 run
  obtain ⟨entries, due⟩ := unblocked_cold_marks sync.unblocked
  exact frame.marked start ⟨entries.entries, entries.receive, entries.send⟩ due

theorem sync_sockets (frame : TcpPhaseFrame tcp I) {s : iface.InterfaceOf R MB} {ss after : Socks}
    (run : iface.InterfaceOf.sync_sockets tcp udp s ss = ok after) (start : I ss.tcp) : I after.tcp := by
  unfold iface.InterfaceOf.sync_sockets at run
  pop run; pop run
  split at run
  · exact frame.sync_sockets_slow run start
  · cases Library.ok_inj run; exact start

theorem refresh_ipv4_bootstrap_tcp {ss next : Socks} {active : Bool}
    (run : sockets.upper.SocketSet.refresh_ipv4_bootstrap tcp udp ss = ok (active, next)) : next.tcp = ss.tcp := by
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at run
  pop run; pop run
  cases (Library.ok_pair_inj run).2
  rfl

theorem prepare_sockets_bootstrap (frame : TcpPhaseFrame tcp I) {s : iface.InterfaceOf R MB} {ss next : Socks}
    {active : Bool} (run : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp s ss = ok (active, next))
    (start : I ss.tcp) : I next.tcp := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap at run
  simp only [StackEffect.config_gen_eq] at run
  rw [Std.bind_ok] at run
  obtain ⟨needs, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨mid, synced, run⟩ := Library.bind_ok_inv run
  have step : I mid.tcp := by
    cases needs with
    | false => cases Library.ok_inj synced; exact start
    | true => exact frame.sync_sockets_slow synced start
  rw [refresh_ipv4_bootstrap_tcp run]; exact step

theorem arrive (frame : TcpPhaseFrame tcp I) {ss after : Socks} {tick : U64} {record answer}
    (run : (socketUpper tcp udp).arrive ss tick record = ok (answer, after)) (start : I ss.tcp) : I after.tcp := by
  have cold : ∀ {u1 : Socks} {rec1 ans1},
      sockets.upper.SocketSet.arrive_udp_cold tcp udp ss tick rec1 = ok (ans1, u1) → u1.tcp = ss.tcp := by
    intro u1 rec1 ans1 run
    unfold sockets.upper.SocketSet.arrive_udp_cold at run
    obtain ⟨⟨a, u⟩, _, run⟩ := Library.bind_ok_inv run
    cases a with
    | Done | Held | Refused => cases (Library.ok_pair_inj run).2; rfl
    | Up rep =>
      cases rep <;> try (cases (Library.ok_pair_inj run).2; rfl)
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2
      rfl
  change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp ss tick record = ok (answer, after) at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive at run
  pop run; split at run
  · unfold sockets.tcp.TcpSockets.mark_input at run
    rw [Std.bind_ok] at run
    pop run
    obtain ⟨⟨a, host⟩, _, run⟩ := Library.bind_ok_inv run
    cases a <;> (cases (Library.ok_pair_inj run).2; exact frame.marked start ⟨rfl, rfl, rfl⟩ rfl)
  · split at run
    · cases record with
      | ProbeDue => rw [cold run]; exact start
      | Upward r =>
        cases r with
        | Error _ _ => rw [cold run]; exact start
        | Transport _ _ =>
          unfold sockets.upper.SocketSet.arrive_udp at run
          obtain ⟨⟨_, acquiring⟩, _, run⟩ := Library.bind_ok_inv run
          cases acquiring with
          | true => rw [cold run]; exact start
          | false =>
            obtain ⟨⟨a, u⟩, _, run⟩ := Library.bind_ok_inv run
            cases a <;> (cases (Library.ok_pair_inj run).2; exact start)
    · cases (Library.ok_pair_inj run).2; exact start

theorem unblocked (frame : TcpPhaseFrame tcp I) {ss after : Socks}
    (run : (socketUpper tcp udp).unblocked ss = ok after) (start : I ss.tcp) : I after.tcp :=
  frame.unblocked_cold (udp := udp) run start

theorem too_big_taken (frame : TcpPhaseFrame tcp I) {ss after : Socks} {lesson}
    (run : (socketUpper tcp udp).too_big_taken ss = ok (lesson, after)) (start : I ss.tcp) : I after.tcp := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken tcp udp ss = ok (lesson, after) at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken at run
  obtain ⟨⟨first, host⟩, read, run⟩ := Library.bind_ok_inv run
  cases first with
  | some => cases (Library.ok_pair_inj run).2; exact frame.learned start read
  | none =>
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2; exact frame.learned start read

theorem failed_v6 (frame : TcpPhaseFrame tcp I) {ss after : Socks} {now hop : U64}
    (run : (socketUpper tcp udp).failed_v6 ss now hop = ok after) (start : I ss.tcp) : I after.tcp := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 tcp udp ss now hop = ok after at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 sockets.upper.SocketSet.report_failed_v6 at run
  obtain ⟨host, failed, run⟩ := Library.bind_ok_inv run
  pop run
  obtain ⟨out, _, run⟩ := Library.bind_ok_inv run
  have shape : after.tcp = { ss.tcp with host } := by
    rcases out with ⟨i, t1, i1, i2, i3, i4, t2, i5, i6, o, i7, a, i8, i9, bm, o1, t3, i10, i11, i12, i13, i14, b⟩
    exact congrArg sockets.SocketSet.tcp (Library.ok_inj run).symm
  rw [shape]
  exact frame.failed start failed

private theorem error_taken (frame : TcpPhaseFrame tcp I) {i i' : StackDriven.IpState R MB} {tick} {b a : Socks}
    (run : _root_.fictionet_stack.error_taken (socketUpper tcp udp) i b tick = ok (i', a)) (start : I b.tcp) :
    I a.tcp := by
  unfold _root_.fictionet_stack.error_taken at run
  obtain ⟨⟨lesson, m⟩, read, run⟩ := Library.bind_ok_inv run
  have step := frame.too_big_taken read start
  cases lesson with
  | none => cases (Library.ok_pair_inj run).2; exact step
  | some => pop run; cases (Library.ok_pair_inj run).2; exact step

private theorem deliver_ip_held (frame : TcpPhaseFrame tcp I) {i i' : StackDriven.IpState R MB} {tick}
    {b a : Socks} (run : _root_.fictionet_stack.deliver_ip_held (socketUpper tcp udp) i b tick = ok (i', a))
    (start : I b.tcp) : I a.tcp := by
  unfold _root_.fictionet_stack.deliver_ip_held at run
  obtain ⟨held, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨mid, _⟩, handed, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, read, run⟩ := Library.bind_ok_inv run
  pop run; cases (Library.ok_pair_inj run).2
  refine frame.error_taken read ?_
  cases held with
  | none => cases (Library.ok_pair_inj handed).1; exact start
  | some =>
    obtain ⟨⟨_, _⟩, arrived, handed⟩ := Library.bind_ok_inv handed
    pop handed; cases (Library.ok_pair_inj handed).1
    exact frame.arrive arrived start

private theorem deliver_ip_packet (frame : TcpPhaseFrame tcp I) {i i' : StackDriven.IpState R MB} {tick p answer}
    {b a : Socks}
    (run : _root_.fictionet_stack.deliver_ip_packet (socketUpper tcp udp) i b tick p = ok (answer, i', a))
    (start : I b.tcp) : I a.tcp := by
  unfold _root_.fictionet_stack.deliver_ip_packet at run
  obtain ⟨⟨act, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases act with
  | Done =>
    obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
    cases (Prod.mk.inj (Library.ok_pair_inj run).2).2
    exact frame.unblocked told start
  | Up =>
    obtain ⟨isErr, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, arrived, run⟩ := Library.bind_ok_inv run
    pop run
    have step := frame.arrive arrived start
    cases isErr with
    | false => cases (Prod.mk.inj (Library.ok_pair_inj run).2).2; exact step
    | true =>
      obtain ⟨⟨_, _⟩, read, run⟩ := Library.bind_ok_inv run
      cases (Prod.mk.inj (Library.ok_pair_inj run).2).2
      exact frame.error_taken read step
  | Held =>
    obtain ⟨⟨_, _⟩, held, run⟩ := Library.bind_ok_inv run
    cases (Prod.mk.inj (Library.ok_pair_inj run).2).2
    exact frame.deliver_ip_held held start
  | Refused => cases (Prod.mk.inj (Library.ok_pair_inj run).2).2; exact start

theorem deliver_frame (frame : TcpPhaseFrame tcp I) {st st' : Stack R MB} {ss after : Socks} {octets}
    (run : Stack.deliver_frame (socketUpper tcp udp) st ss octets = ok (st', after)) (start : I ss.tcp) :
    I after.tcp := by
  unfold Stack.deliver_frame at run
  obtain ⟨⟨a, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
  pop run; cases (Library.ok_pair_inj run).2
  cases a with
  | Done =>
    unfold Stack.link_took at step
    pop step; obtain ⟨_, told, step⟩ := Library.bind_ok_inv step
    cases (Library.ok_pair_inj step).2
    exact frame.unblocked told start
  | Up =>
    obtain ⟨⟨o, _, mid⟩, delivered, step⟩ := Library.bind_ok_inv step
    have first := frame.deliver_ip_packet delivered start
    cases o with
    | none => cases (Library.ok_pair_inj step).2; exact first
    | some =>
      unfold Stack.ip_refused at step
      pop step; obtain ⟨_, told, step⟩ := Library.bind_ok_inv step
      cases (Library.ok_pair_inj step).2
      exact frame.unblocked told first
  | Held =>
    obtain ⟨_, told, step⟩ := Library.bind_ok_inv step
    cases (Library.ok_pair_inj step).2
    exact frame.unblocked told start
  | Refused => cases (Library.ok_pair_inj step).2; exact start

/-- A packet handed up, and the refusal it may get, in the fused deliveries. -/
private theorem packet_taken (frame : TcpPhaseFrame tcp I) {i i' : StackDriven.IpState R MB} {tick p answer}
    {st : Stack R MB} {b mid : Socks} {out : Stack R MB × Socks}
    (run : _root_.fictionet_stack.deliver_ip_packet (socketUpper tcp udp) i b tick p = ok (answer, i', mid))
    (told : (match (generalizing := false) answer with
      | none => ok (st, mid)
      | some why => Stack.ip_refused (socketUpper tcp udp) st mid tick why) = ok out) (start : I b.tcp) :
    I out.2.tcp := by
  have first := TcpPhaseFrame.deliver_ip_packet frame run start
  cases answer with
  | none => cases Library.ok_inj told; exact first
  | some =>
    unfold Stack.ip_refused at told
    pop told; obtain ⟨_, told', told⟩ := Library.bind_ok_inv told
    cases Library.ok_inj told
    exact frame.unblocked told' first

/-- The delivery of a bare IP link, on any link. -/
theorem deliver_frame_ip (frame : TcpPhaseFrame tcp I) {st st' : Stack R MB} {ss after : Socks} {octets}
    (run : Stack.deliver_frame_ip (socketUpper tcp udp) st ss octets = ok (st', after)) (start : I ss.tcp) :
    I after.tcp := by
  unfold Stack.deliver_frame_ip Stack.deliver_frame_slow at run
  pop run
  split at run
  · exact frame.deliver_frame run start
  · pop run
    split at run
    · pop run; pop run
      split at run
      · obtain ⟨⟨_, _, _⟩, delivered, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨_, _⟩, told, run⟩ := Library.bind_ok_inv run
        pop run; cases (Library.ok_pair_inj run).2
        exact frame.packet_taken delivered told start
      · exact frame.deliver_frame run start
    · exact frame.deliver_frame run start

/-- The delivery of an Ethernet link, on any link. -/
theorem deliver_frame_eth (frame : TcpPhaseFrame tcp I) {st st' : Stack R MB} {ss after : Socks} {octets}
    (run : Stack.deliver_frame_eth (socketUpper tcp udp) st ss octets = ok (st', after)) (start : I ss.tcp) :
    I after.tcp := by
  unfold Stack.deliver_frame_eth Stack.deliver_frame_slow at run
  dsimp only at run
  split at run
  · split at run
    · pop run
      split at run
      · iterate 20 pop run
        split at run
        · pop run; pop run
          obtain ⟨⟨_, _, _⟩, delivered, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨_, _⟩, told, run⟩ := Library.bind_ok_inv run
          pop run; cases (Library.ok_pair_inj run).2
          exact frame.packet_taken delivered told start
        · exact frame.deliver_frame run start
      · exact frame.deliver_frame run start
    · exact frame.deliver_frame run start
  · exact frame.deliver_frame run start

theorem pull_transports (frame : TcpPhaseFrame tcp I) {ss after : Socks} {now : U64}
    (run : sockets.upper.SocketSet.pull_transports tcp udp ss now = ok after) (start : I ss.tcp) : I after.tcp := by
  unfold sockets.upper.SocketSet.pull_transports at run
  obtain ⟨⟨_, mid⟩, pull, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨marked, mark, run⟩ := Library.bind_ok_inv run
  have step : I marked := by
    split at mark <;> cases Library.ok_inj mark
    · exact frame.same (frame.reports pull start) ⟨rfl, rfl, rfl⟩ rfl rfl
    · exact frame.reports pull start
  obtain ⟨quiet, _, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Library.ok_inj run; exact step
  · obtain ⟨_, _, _, rfl⟩ := StackEffect.pull_transports_udp run
    exact step

theorem pull_phase (frame : TcpPhaseFrame tcp I) {s s' : iface.InterfaceOf R MB} {ss after : Socks} {udpEmpty : Bool}
    (run : iface.InterfaceOf.pull_phase tcp udp s ss = ok (udpEmpty, s', after)) (start : I ss.tcp) :
    I after.tcp := by
  have drain : ∀ {first ip out tick} {b : Socks},
      StackEffect.DrainRun (R := R) (MB := MB) (socketUpper tcp udp) tick first ip b out →
      I b.tcp → I out.2.2.tcp := by
    intro first ip out tick b run
    induction run with
    | stop => exact id
    | taken _ told _ ih => exact fun h => ih (frame.unblocked told h)
    | @up _ _ _ _ _ _ _ _ _ failure _ _ _ _ handed told _ ih =>
      refine fun h => ih (frame.unblocked told ?_)
      cases failure with
      | none => cases Library.ok_inj handed; exact h
      | some _ => exact frame.failed_v6 handed h
  have maintain : ∀ {changed} {st : Stack R MB} {mid : Socks},
      Stack.poll_maintenance_now (socketUpper tcp udp) s.stack ss = ok (changed, st, mid) → I mid.tcp := by
    intro changed st mid run
    rw [poll_maintenance_now_eq] at run
    obtain ⟨⟨lower, first⟩, branch, run⟩ := Library.bind_ok_inv run
    obtain ⟨second, pull, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    have eq := Library.ok_inj run
    simp only [Prod.mk.injEq] at eq
    obtain ⟨_, rfl, rfl⟩ := eq
    refine frame.pull_transports (udp := udp) pull ?_
    split at branch
    · unfold Stack.drain_link_up at branch
      obtain ⟨⟨l, i, last⟩, drained, branch⟩ := Library.bind_ok_inv branch
      pop branch
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj branch
      exact drain ((StackEffect.drain_link_up_loop_iff (socketUpper tcp udp) s.stack.link s.stack.ip ss
        s.stack.last_now (l, i, _)).1 drained) start
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj branch; exact start
  have native := run
  unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨changed, stack, mid⟩, maintained, _⟩ := Library.bind_ok_inv native
  have kept := maintain maintained
  rw [pull_phase_eq tcp udp s ss maintained] at run
  cases changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨_, rfl, rfl⟩ := run; exact kept
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨needs, -, run⟩ := Library.bind_ok_inv run
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, rfl, rfl⟩ := run; exact kept
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨ss2, synced, run⟩ := Library.bind_ok_inv run
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, rfl, rfl⟩ := run
      exact frame.sync_sockets_slow synced kept

end TcpPhaseFrame

theorem TcpEntriesFrame.unblocked (frame : TcpEntriesFrame tcp I) {ss after : Socks}
    (run : (socketUpper tcp udp).unblocked ss = ok after) (start : I ss.tcp) : I after.tcp :=
  frame.phase.unblocked (udp := udp) run start

theorem TcpEntriesFrame.sync_sockets (frame : TcpEntriesFrame tcp I) {s : iface.InterfaceOf R MB} {ss after : Socks}
    (run : iface.InterfaceOf.sync_sockets tcp udp s ss = ok after) (start : I ss.tcp) : I after.tcp :=
  frame.phase.sync_sockets run start

namespace TcpEntriesFrame

theorem unblocked_cold (frame : TcpEntriesFrame tcp I) {ss after : Socks}
    (run : sockets.upper.SocketSet.unblocked_cold tcp udp ss = ok after) (start : I ss.tcp) : I after.tcp :=
  frame.phase.unblocked_cold run start

theorem sync_sockets_slow (frame : TcpEntriesFrame tcp I) {s : iface.InterfaceOf R MB} {ss after : Socks}
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok after) (start : I ss.tcp) : I after.tcp :=
  frame.phase.sync_sockets_slow run start

theorem refresh_ipv4_bootstrap (frame : TcpEntriesFrame tcp I) {ss next : Socks} {active : Bool}
    (run : sockets.upper.SocketSet.refresh_ipv4_bootstrap tcp udp ss = ok (active, next)) (start : I ss.tcp) :
    I next.tcp :=
  frame.same start ((TcpPhaseFrame.refresh_ipv4_bootstrap_tcp run) ▸ .refl _)

theorem prepare_sockets_bootstrap (frame : TcpEntriesFrame tcp I) {s : iface.InterfaceOf R MB} {ss next : Socks}
    {active : Bool} (run : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp s ss = ok (active, next))
    (start : I ss.tcp) : I next.tcp :=
  frame.phase.prepare_sockets_bootstrap run start

theorem arrive (frame : TcpEntriesFrame tcp I) {ss after : Socks} {tick : U64} {record answer}
    (run : (socketUpper tcp udp).arrive ss tick record = ok (answer, after)) (start : I ss.tcp) : I after.tcp :=
  frame.phase.arrive run start

theorem too_big_taken (frame : TcpEntriesFrame tcp I) {ss after : Socks} {lesson}
    (run : (socketUpper tcp udp).too_big_taken ss = ok (lesson, after)) (start : I ss.tcp) : I after.tcp :=
  frame.phase.too_big_taken run start

theorem failed_v6 (frame : TcpEntriesFrame tcp I) {ss after : Socks} {now hop : U64}
    (run : (socketUpper tcp udp).failed_v6 ss now hop = ok after) (start : I ss.tcp) : I after.tcp :=
  frame.phase.failed_v6 run start

theorem deliver_frame (frame : TcpEntriesFrame tcp I) {st st' : Stack R MB} {ss after : Socks} {octets}
    (run : Stack.deliver_frame (socketUpper tcp udp) st ss octets = ok (st', after)) (start : I ss.tcp) :
    I after.tcp :=
  frame.phase.deliver_frame run start

theorem deliver_frame_ip (frame : TcpEntriesFrame tcp I) {st st' : Stack R MB} {ss after : Socks} {octets}
    (run : Stack.deliver_frame_ip (socketUpper tcp udp) st ss octets = ok (st', after)) (start : I ss.tcp) :
    I after.tcp :=
  frame.phase.deliver_frame_ip run start

theorem deliver_frame_eth (frame : TcpEntriesFrame tcp I) {st st' : Stack R MB} {ss after : Socks} {octets}
    (run : Stack.deliver_frame_eth (socketUpper tcp udp) st ss octets = ok (st', after)) (start : I ss.tcp) :
    I after.tcp :=
  frame.phase.deliver_frame_eth run start

theorem pull_transports (frame : TcpEntriesFrame tcp I) {ss after : Socks} {now : U64}
    (run : sockets.upper.SocketSet.pull_transports tcp udp ss now = ok after) (start : I ss.tcp) : I after.tcp :=
  frame.phase.pull_transports run start

theorem pull_phase (frame : TcpEntriesFrame tcp I) {s s' : iface.InterfaceOf R MB} {ss after : Socks} {udpEmpty : Bool}
    (run : iface.InterfaceOf.pull_phase tcp udp s ss = ok (udpEmpty, s', after)) (start : I ss.tcp) :
    I after.tcp :=
  frame.phase.pull_phase run start

end TcpEntriesFrame

#print axioms TcpEntriesFrame.deliver_frame_eth
#print axioms TcpEntriesFrame.pull_phase

end StackGlue.Poll
