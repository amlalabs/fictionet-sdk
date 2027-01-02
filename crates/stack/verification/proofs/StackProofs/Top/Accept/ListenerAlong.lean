import StackProofs.Top.Accept.FinalOne
import StackProofs.Top.Accept.ListenerCallRows
import StackProofs.Top.Accept.ListenerLinked
import StackProofs.Top.Accept.ListenerPlaces
import StackProofs.Top.Accept.ListenerRecords
import StackProofs.Top.Accept.ListenNoSet
import StackProofs.Top.Accept.OpenedSince
import StackProofs.Top.Accept.ReportsNamed

/-! # The calls on the sockets of a listener, one after the other

A call on a listener is made of calls on one socket, each of which has its law (`FinalOne.lean`), and of writes of which socket
comes next. `ListenerAlong` is what stands between two of them: `g` is what the program knows by then but for what TCP reported,
and `more` what came on record since the call began, of TCP alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {i : p.Iface} {ss ss' : p.Sockets} {began g told : Program}
  {r more later : Records} {step part : Step}

/-- The step has the time and the addresses of the interface. -/
structure AtInterface (i : p.Iface) (step : Step) : Prop where
  now : ∃ clock, iface.InterfaceOf.impl.now p.link.mem p.ip.mem i = ok clock ∧ step.now = clock.micros.val
  addressing : iface.InterfaceOf.addressing p.link.mem p.ip.mem i = ok step.addressing

theorem StepOf.atInterface {before after : p.State} {call : PublicCall p before after} (shown : StepOf call step) :
    AtInterface after.ifaceState step :=
  let ⟨clock, read, is, _⟩ := shown.device
  ⟨⟨clock, read, is⟩, shown.addressing⟩

theorem Program.heard_at_interface (one : AtInterface i step) (two : AtInterface i part) (tcpNow : Nat) :
    g.heard more part tcpNow = g.heard more step tcpNow := by
  obtain ⟨⟨_, clock, now⟩, addressing⟩ := one
  obtain ⟨⟨_, clock', now'⟩, addressing'⟩ := two
  cases Library.ok_inj (clock.symm.trans clock')
  have same := Library.ok_inj (addressing.symm.trans addressing')
  simp only [Program.heard, now, now', same]

/-- What stands within a call on a listener that `began` at the records `r`. -/
structure ListenerAlong (s : Settings) (n : Nat) (i : p.Iface) (began : Program) (r : Records) (step : Step)
    (ss : p.Sockets) (g : Program) (more : Records) : Prop where
  stands : Stands codeOffsets s n i ss (g.heard more step began.tcpNow) (r.and more)
  hold : RecordsHold codeOffsets s (r.and more)
  onlyTcp : more.OnlyTcp
  calls : CallsOnly more
  clock : OnClock (tcpRules codeOffsets s) r.tcpLog more.tcpLog began.tcpNow

/-- What a call on one socket of a listener told of it: `later` came in the call, after `more`. -/
structure ListenerTells (s : Settings) (r more later : Records) (part : Step) (g told : Program) : Prop where
  one : ofListener part.call = true
  tells : TellsTcp codeOffsets s (r.and (more.and later)) part (userCalls later.tcpEvents) g told part.call
  memory : MemoryTold s later.tcpLog told part.call
  places : MakesTcpPlace s (r.and more) later g told part.call
  rows : ∃ new, TcpRowsGiven g told new
  opened : ∀ call nm, .opened call nm ∈ userCalls later.tcpEvents → OpenedSince (r.and (more.and later)) (r.and more) nm
  refused : ∀ h at_ e, part.call = .tcpListen h at_ (.Err e) → ∀ nm, NoSetOn nm (userCalls later.tcpEvents)
  /-- Only calls of TCP came on record. A SET was on the socket of the call. -/
  events : ∃ asked : List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer),
    later.tcpEvents = TcpTop.callEvents asked ∧ ∀ c ∈ asked, ∀ nm setting data, c.1 = .inl (.Set nm setting, data) →
      ∃ h ∈ g.tcps, setsOn part.call = some h ∧ nm.row = .cast .Usize h.row

theorem CallsOnly.and (first : CallsOnly more) (then_ : CallsOnly later) : CallsOnly (more.and later) :=
  fun x here => (List.mem_append.mp here).elim (first x) (then_ x)

/-- Such a call is on one socket, sends and receives no frame, and does not set TCP's clock. -/
private theorem of_one_socket {before after : p.State} {call : PublicCall p before after}
    (one : ofListener (shownBy call) = true) :
    call.onListener = false ∧ setsTcpClock (shownBy call) = false ∧ ∀ {clock read refused wrote},
      OnTheDevice call clock read refused wrote → read = [] ∧ wrote = [] := by
  cases call <;> first | exact ⟨rfl, rfl, fun on => ⟨on.1, on.2.2⟩⟩ | cases one

theorem Records.and_and : (r.and more).and later = r.and (more.and later) := by
  simp [Records.and, List.append_assoc]

/-- **One call on a socket more.** -/
theorem ListenerAlong.call {D : Type} {driver : device.Device D} {device left : D}
    (along : ListenerAlong s n i began r step ss g more)
    (call : PublicCall (p.on driver) ⟨i, device, ss⟩ ⟨i, left, ss'⟩) (one : ofListener (shownBy call) = true)
    (at_ : AtInterface i step) : ∃ part later told, StepOf call part ∧ ListenerTells s r more later part g told ∧
      ListenerAlong s n i began r step ss' told (more.and later) := by
  obtain ⟨single, still, noFrame⟩ := of_one_socket one
  obtain ⟨_, _, _, _, _, _, part, told, c, tells, placed⟩ := along.stands.call_ran call single
  have shown := c.ran.shown
  have shows := c.callShows (c.recordsTold tells) tells
  obtain ⟨dev, _, -⟩ := along.stands
  have after_ := c.stands single tells placed dev
  have opened {call nm} := openedSince_of_opened (call := call) (nm := nm) c.stood.with_.reached c.there
    c.ordered.valid.follows c.stood.with_.records c.records
  have onlyTcp := c.onlyTcp (by rw [shown.said]; exact one)
  have memory := c.memoryTold tells
  rw [← shown.said] at one still
  obtain ⟨asked, has, events⟩ := c.tcpCalls one
  have sets : ∀ c ∈ asked, ∀ nm setting data, c.1 = .inl (.Set nm setting, data) →
      ∃ h ∈ g.tcps, setsOn part.call = some h ∧ nm.row = .cast .Usize h.row := fun _ here _ _ _ set => by
    obtain ⟨h, minted, on, row⟩ := listenerCall_sets (shown.said ▸ one) has here set
    obtain ⟨_, _, -, -, held, -⟩ := c.stood.with_.program.tcp_row minted row
    exact ⟨h, held, by rw [shown.said, on], tcp_row_of_slot row⟩
  obtain ⟨_, -, -, on⟩ := shown.device
  have quiet := noFrame on
  -- A connection that opened now has no report from before.
  obtain ⟨told, before, rfl⟩ := tells.1.unheard one fun h _ nm said named => by
    have opened := tells.1
    rw [said] at opened
    obtain ⟨-, _, _, ⟨_, _, is, -⟩, -, rfl, -⟩ := opened
    obtain rfl : _ = nm := by simpa [Program.opened, put] using named
    have new := fresh_name c.stood.with_.reached c.there c.ordered.valid.follows c.stood.with_.records
      (is ▸ List.mem_append_right _ List.mem_cons_self)
    have none_ := no_report_unnamed c.stood.with_.reached c.stood.with_.records new
    exact (List.append_eq_nil_iff.mp ((reportsOn_append ..).symm.trans none_)).2
  rw [Program.after_heard (.inl (by rw [one]; rfl)) quiet.1 quiet.2 (by rw [onlyTcp]), Program.heard_at_interface at_
    ⟨shown.atInterface.now, shown.atInterface.addressing⟩, Program.heard_twice, CallRan.tcpNow, still, Records.and_and] at after_
  obtain ⟨new, given⟩ := tells.tcpRows.opened
  refine ⟨part, _, told, shown, ⟨one, Records.and_and ▸ before, memory, shows.tcpPlaces, ⟨new, given.rows, given.taken⟩,
    fun _ _ => Records.and_and ▸ opened, fun _ _ _ is => c.unset_of_refused (shown.said.symm.trans is),
    asked, events, sets⟩, ⟨after_,
    Records.and_and ▸ c.recordsTold tells, along.onlyTcp.and onlyTcp, along.calls.and (shows.calls still), along.clock.and ?_⟩⟩
  have clock := shows.tcp
  rw [still] at clock
  exact clock

/-- **One write more** of which socket comes next. -/
theorem ListenerAlong.linked (along : ListenerAlong s n i began r step ss g more) {h : sockets.TcpHandle}
    {next : Option sockets.TcpHandle} {table : p.TcpTable} (tagged : ∀ k, next = some k → k.tag ≠ 0#u64)
    (ran : sockets.tcp_calls.TcpSockets.set_next p.tcp ss.tcp h next = ok table) :
    ListenerAlong s n i began r step { ss with tcp := table } { g with follows := put g.follows h next } more :=
  { along with stands := along.stands.linked tagged ran }

end StackAccept
