import FictionetStack.Groups.sockets_SocketSet_release_tcp
import FictionetStack.Groups.sockets_SocketSet_remove_tcp
import StackProofs.Acceptance.PublicCall
import StackProofs.Top.Glue.PollPublicNetListenerCases
import StackProofs.Top.Glue.PollPublicTcpLifecycleClosedOps

/-! # A call on a listener is made of calls on its sockets

What `listen`, `accept`, `close_listener`, `abort_listener` and `set_listener_options` do to the socket set is a run of calls
on one socket, each a public call of its own, and of writes of which socket comes next in the list (`ListenerSteps`). So
what each of these steps keeps, a call on a listener keeps. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type} (tcp : sockets.TcpMemory TM TE B G C O)
  (udp : sockets.UdpMemory UM UE U P Rows Addr)

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Table" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Listening" => sockets.listener.Listening

/-- One step of a call on a listener. `known` holds of the handles it is made with. -/
inductive ListenerStep (known : sockets.TcpHandle → Prop) (ss : Socks) : Socks → Prop where
  | next {h : sockets.TcpHandle} {next : Option sockets.TcpHandle} {table : Table} (names : ∀ k, next = some k → known k)
      (ran : sockets.tcp_calls.TcpSockets.set_next tcp ss.tcp h next = ok table) :
      ListenerStep known ss { ss with tcp := table }
  | add {after : Socks} {buffers answer} (ran : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (answer, after)) :
      ListenerStep known ss after
  | setOptions {h : sockets.TcpHandle} {options answer} {table : Table} (names : known h)
      (ran : sockets.tcp.TcpSockets.set_options tcp ss.tcp h options = ok (answer, table)) :
      ListenerStep known ss { ss with tcp := table }
  | listen {h : sockets.TcpHandle} {at_ answer} {table : Table} (names : known h)
      (ran : sockets.tcp_calls.TcpSockets.listen tcp ss.tcp h at_ = ok (answer, table)) :
      ListenerStep known ss { ss with tcp := table }
  | release {after : Socks} {h : sockets.TcpHandle} (names : known h)
      (ran : sockets.SocketSet.release_tcp tcp udp ss h = ok (.Ok (), after)) : ListenerStep known ss after
  | remove {after : Socks} {h : sockets.TcpHandle} (names : known h)
      (ran : sockets.SocketSet.remove_tcp tcp udp ss h = ok (.Ok (), after)) : ListenerStep known ss after

/-- Such steps, one after the other. -/
abbrev ListenerSteps (known : sockets.TcpHandle → Prop) : Socks → Socks → Prop :=
  Relation.ReflTransGen (ListenerStep tcp udp known)

/-- `known` holds of every handle a call on a listener meets while `I` holds of the socket set, and its steps keep `I`. -/
structure ListenerNames (known : sockets.TcpHandle → Prop) (I : Socks → Prop) : Prop where
  step : ∀ {ss ss' : Socks}, ListenerStep tcp udp known ss ss' → I ss → I ss'
  added : ∀ {ss ss' : Socks} {buffers h}, I ss → sockets.SocketSet.add_tcp tcp udp ss buffers = ok (.Ok h, ss') → known h
  follows : ∀ {ss : Socks} {h k : sockets.TcpHandle}, I ss →
    sockets.tcp_calls.TcpSockets.next_of tcp ss.tcp h = ok (some k) → known k

variable {tcp udp}

/-- Nothing need be known of them. -/
theorem ListenerNames.any : ListenerNames tcp udp (fun _ => True) fun _ => True := ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩

/-- To write which socket comes next touches the entries of the table alone. -/
theorem set_next_only {table after : Table} {h : sockets.TcpHandle} {next : Option sockets.TcpHandle}
    (run : sockets.tcp_calls.TcpSockets.set_next tcp table h next = ok after) :
    after = { table with entries := after.entries } := by
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases Library.ok_inj run; rfl
  | Ok _ =>
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨entry, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases entry <;> cases Library.ok_inj run <;> rfl

theorem release_tcp_of_row {ss : Socks} {h : sockets.TcpHandle} {row : Usize} {table : Table}
    (here : sockets.tcp.TcpSockets.row_of tcp ss.tcp h = ok (.Ok row))
    (run : sockets.tcp.TcpSockets.release tcp ss.tcp row = ok table) :
    sockets.SocketSet.release_tcp tcp udp ss h = ok (.Ok (), { ss with tcp := table }) := by
  simp only [sockets.SocketSet.release_tcp, here, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, run]

theorem remove_tcp_of_row {ss : Socks} {h : sockets.TcpHandle} {row : Usize} {table : Table}
    (here : sockets.tcp.TcpSockets.row_of tcp ss.tcp h = ok (.Ok row))
    (run : sockets.tcp.TcpSockets.remove tcp ss.tcp row = ok table) :
    sockets.SocketSet.remove_tcp tcp udp ss h = ok (.Ok (), { ss with tcp := table }) := by
  simp only [sockets.SocketSet.remove_tcp, here, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, run]

namespace ListenerNames

variable {known : sockets.TcpHandle → Prop} {I : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → Prop}

theorem steps (names : ListenerNames tcp udp known I) {ss ss' : Socks} (steps : ListenerSteps tcp udp known ss ss')
    (start : I ss) : I ss' := by
  induction steps with
  | refl => exact start
  | tail _ step ih => exact names.step step ih

theorem fresh (names : ListenerNames tcp udp known I) {ss ss' : Socks} {listener : Listening}
    {fresh : Option sockets.TcpHandle} (run : ListenFreshRun tcp udp ss listener fresh ss') (start : I ss) :
    ListenerSteps tcp udp known ss ss' ∧ ∀ h, fresh = some h → known h := by
  cases run with
  | noName => exact ⟨.refl, nofun⟩
  | full _ add => exact ⟨.single (.add add), nofun⟩
  | @listening _ ss1 ts _ _ _ _ add set listen =>
    have known := names.added start add
    exact ⟨((Relation.ReflTransGen.single (.add add)).tail (.setOptions known set)).tail
      (.listen (ss := { ss1 with tcp := ts }) known listen), fun _ is => Option.some.inj is ▸ known⟩

theorem linked {ss : Socks} {next last : Option sockets.TcpHandle} {table : Table}
    (linked : LinkedAfter tcp ss.tcp next last table) (after : ∀ k, next = some k → known k) :
    ListenerSteps tcp udp known ss { ss with tcp := table } := by
  cases linked with
  | first => exact .refl
  | after run => exact .single (.next after run)

theorem fill (names : ListenerNames tcp udp known I) {ss ss' : Socks} {listener kept : Listening}
    (run : FillRun tcp udp ss listener ss' kept) (start : I ss) :
    ListenerSteps tcp udp known ss ss' ∧ ((∀ h, listener.first = some h → known h) → ∀ h, kept.first = some h → known h) := by
  induction run with
  | whole => exact ⟨.refl, id⟩
  | refused _ fresh => exact ⟨(names.fresh fresh start).1, id⟩
  | @socket _ _ _ _ listener _ _ _ _ fresh link _ _ ih =>
    obtain ⟨added, new⟩ := names.fresh fresh start
    have mid := added.trans (linked link new)
    obtain ⟨more, kept⟩ := ih (names.steps mid start)
    refine ⟨mid.trans more, fun first => kept ?_⟩
    cases listener.last with
    | none => exact new
    | some _ => exact first

/-- A fill that ends short of the backlog ends with a fresh socket that it does not get. -/
theorem fill_short (names : ListenerNames tcp udp known I) {ss ss' : Socks} {listener kept : Listening}
    (run : FillRun tcp udp ss listener ss' kept) (start : I ss) (short : kept.held < listener.backlog) :
    ∃ mid asked, ListenerSteps tcp udp known ss mid ∧ asked.buffers = listener.buffers ∧
      ListenFreshRun tcp udp mid asked none ss' := by
  induction run with
  | whole enough => exact (enough short).elim
  | refused _ fresh => exact ⟨_, _, .refl, rfl, fresh⟩
  | socket _ fresh link _ _ ih =>
    obtain ⟨added, new⟩ := names.fresh fresh start
    have mid := added.trans (linked link new)
    obtain ⟨_, asked, more, buffers, last⟩ := ih (names.steps mid start) short
    exact ⟨_, asked, mid.trans more, buffers, last⟩

theorem made (names : ListenerNames tcp udp known I) {ss ss' : Socks} {at_ : sockets.ListenEndpoint}
    {before here : Option sockets.TcpHandle} {left : Usize} {refused : Bool} {answer}
    (run : MadeRun tcp udp at_ ss before here left refused answer ss') (start : I ss) (first : ∀ h, here = some h → known h) :
    ListenerSteps tcp udp known ss ss' := by
  induction run with
  | end_ | stale | made => exact .refl
  | waits _ _ _ follows _ ih => exact ih start fun _ is => names.follows start (is ▸ follows)
  | again _ _ _ listen follows _ ih =>
    have step := ListenerStep.listen (udp := udp) (first _ rfl) listen
    have mid := names.step step start
    exact .head step (ih mid fun _ is => names.follows mid (is ▸ follows))

theorem unlink (names : ListenerNames tcp udp known I) {ss ss' : Socks} {listener less : Listening}
    {before : Option sockets.TcpHandle} {h : sockets.TcpHandle} (run : UnlinkRun tcp ss listener before h ss' less)
    (start : I ss) : ListenerSteps tcp udp known ss ss' := by
  obtain @⟨_, alone, _, _, follows, ends, link, _⟩ := run
  exact .head (.next (next := none) nofun ends)
    (linked (ss := { ss with tcp := alone }) link fun _ is => names.follows start (is ▸ follows))

theorem accept (names : ListenerNames tcp udp known I) {ss ss' : Socks} {listener kept : Listening} {answer}
    (run : AcceptRun tcp udp ss listener answer ss' kept) (start : I ss) (first : ∀ h, listener.first = some h → known h) :
    ListenerSteps tcp udp known ss ss' := by
  cases run with
  | refused made => exact names.made made start first
  | none made fill =>
    have mid := names.made made start first
    exact mid.trans (names.fill fill (names.steps mid start)).1
  | client made unlink fill =>
    have mid := names.made made start first
    have without := mid.trans (names.unlink unlink (names.steps mid start))
    exact without.trans (names.fill fill (names.steps without start)).1

theorem give_up (names : ListenerNames tcp udp known I) {ss ss' : Socks} {gently : Bool} {here : Option sockets.TcpHandle}
    {left : Usize} {answer} (run : GiveUpRun tcp gently ss here left answer ss') (start : I ss)
    (first : ∀ h, here = some h → known h) : ListenerSteps tcp udp known ss ss' := by
  have next {ss mid : Socks} {h : sockets.TcpHandle} {next : Option sockets.TcpHandle} (start : I ss)
      (step : ListenerStep tcp udp known ss mid) (follows : sockets.tcp_calls.TcpSockets.next_of tcp ss.tcp h = ok next)
      (more : I mid → (∀ h, next = some h → known h) → ListenerSteps tcp udp known mid ss') :
      ListenerSteps tcp udp known ss ss' :=
    .head step (more (names.step step start) fun _ is => names.follows start (is ▸ follows))
  induction run with
  | end_ | stale => exact .refl
  | release _ _ stands follows run _ ih =>
    exact next start (.release (first _ rfl) (release_tcp_of_row stands.row run)) follows (ih · · next)
  | remove _ row _ follows run _ ih =>
    exact next start (.remove (first _ rfl) (remove_tcp_of_row row run)) follows (ih · · next)

theorem opened (names : ListenerNames tcp udp known I) {ss ss' : Socks} {at_ : sockets.ListenEndpoint} {backlog : Usize}
    {buffers : sockets.layout.TcpBuffers} {options : sockets.tcp.TcpOptions} {answer}
    (run : OpenRun tcp udp ss at_ backlog buffers options answer ss') (start : I ss) :
    ListenerSteps tcp udp known ss ss' := by
  cases run with
  | invalid | port => exact .refl
  | opened _ _ _ _ fill => exact (names.fill fill start).1
  | full _ _ _ _ fill _ back =>
    obtain ⟨mid, first⟩ := names.fill fill start
    exact mid.trans (names.give_up back (names.steps mid start) (first nofun))

theorem set_each (names : ListenerNames tcp udp known I) (ss : Socks) {table table' : Table}
    {options : sockets.tcp.TcpOptions} {here : Option sockets.TcpHandle} {left : Usize} {answer}
    (run : SetEachRun tcp options table here left answer table') (start : I { ss with tcp := table })
    (first : ∀ h, here = some h → known h) :
    ListenerSteps tcp udp known { ss with tcp := table } { ss with tcp := table' } := by
  induction run with
  | invalid | end_ => exact .refl
  | @refused table _ _ _ _ _ set => exact .single (.setOptions (ss := { ss with tcp := table }) (first _ rfl) set)
  | @set table _ _ _ _ _ _ _ _ set follows _ ih =>
    have step := ListenerStep.setOptions (udp := udp) (ss := { ss with tcp := table }) (first _ rfl) set
    have mid := names.step step start
    exact .head step (ih mid fun _ is => names.follows mid (is ▸ follows))

end ListenerNames

/-- Such steps leave the UDP sockets. -/
theorem ListenerSteps.udp_kept {known : sockets.TcpHandle → Prop} {ss ss' : Socks}
    (steps : ListenerSteps tcp udp known ss ss') : ss'.udp = ss.udp := by
  induction steps with
  | refl => rfl
  | tail _ step ih =>
    cases step with
    | add ran => exact (socketSet_add_tcp_keeps_udp ran).trans ih
    | release _ ran => exact (socketSet_release_tcp_keeps_udp ran).trans ih
    | remove _ ran => exact (socketSet_remove_tcp_keeps_udp ran).trans ih
    | next | setOptions | listen => exact ih

/-- The calls on a listener. -/
def PublicCall.onListener {p : PublicProfile} {before after : p.State} : PublicCall p before after → Bool
  | .openListener .. | .accept .. | .closeListener .. | .abortListener .. | .setListenerOptions .. => true
  | _ => false

/-- A call on a listener changes the socket set alone, by such steps. -/
theorem PublicCall.listener_steps {p : PublicProfile} {before after : p.State} (call : PublicCall p before after)
    (on : call.onListener = true) {known : sockets.TcpHandle → Prop} {I : p.Sockets → Prop}
    (names : ListenerNames p.tcp p.udp known I) (start : I before.sockets) (tagged : ∀ h, h.tag ≠ 0#u64 → known h) :
    ListenerSteps p.tcp p.udp known before.sockets after.sockets ∧ after = before.withSockets after.sockets := by
  cases call with
  | openListener _ _ _ _ _ _ ran => exact ⟨names.opened (listen_run ran) start, rfl⟩
  | accept _ minted _ _ _ ran => exact ⟨names.accept (accept_run ran) start fun h is => tagged h (minted.first h is), rfl⟩
  | closeListener _ minted _ _ ran | abortListener _ minted _ _ ran =>
    exact ⟨names.give_up (give_up_run ran) start fun h is => tagged h (minted.first h is), rfl⟩
  | setListenerOptions listener minted _ _ _ _ ran =>
    obtain ⟨⟨_, _, _⟩, ran, is⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj is
    obtain ⟨⟨_, _, _⟩, ran, is⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj is
    obtain ⟨⟨_, _, _⟩, ran, is⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj is
    exact ⟨names.set_each before.sockets (set_listener_options_run ran).1 start fun h is => tagged h (minted.first h is), rfl⟩
  | _ => cases on

end StackGlue.Poll
