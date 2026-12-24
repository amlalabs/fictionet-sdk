import StackProofs.Top.Accept.KeepsNoHostCall
import StackProofs.Top.Accept.KeepsTcpUnopened
import StackProofs.Top.Accept.NoHostCalls
import StackProofs.Top.Accept.TcpFreshRow
import StackProofs.Top.Glue.PollTcpTableRanAccept

/-! # The step law for `accept`

`keepsProgram_accept_none`: it answered `Ok none`, whichever way it went. `keepsProgram_accept_handover`: it handed a
stream over, and the listener goes on on a fresh row or on none. `keepsProgram_accept_relisten_refused`: its CLOSED row
had nothing to hand over, and `listen` on it was refused. For an unknown row see `KeepsTcpRefused`.

NOT PROVED: `accept` whose fresh row was refused (`listenRefused`, `optionsRefused`), #1459. The row was added and removed
again, so its generation went up. Where `accept` answers `Err`, the ledger counts no use of the row and `tcpRows` is false.
Where it hands a stream over, the text of its answer (`NextRow`) is false of the code, so there is no ledger to keep.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}
  {listener kept : sockets.listener.Listening} {minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64}
  {fresh : sockets.TcpHandle}

/-- `accept` that asked for a fresh row, and has it in LISTEN or found no place. `takes`: what it told of the row. -/
private theorem keeps_accept_fresh {answer : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError}
    {row : Option sockets.TcpHandle} {next : p.Sockets}
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener =
      ok (answer, next, { listener with row }))
    (arm : ListenFreshRun p.tcp p.udp before.sockets listener.«local» listener.options (.Ok row) next)
    (asks : tcpAcceptCalls p.tcp p.udp before.sockets listener =
      tcpListenFreshCalls p.tcp p.udp before.sockets listener.«local» listener.options)
    (takes : ∀ {g told : Program} {r : Records} {step : Step} {calls : List UserCall}, TellsTcp codeOffsets s r step
      calls g told (.tcpAccept listener answer { listener with row }) →
        NextRow calls g told s r listener { listener with row }) :
    KeepsProgram codeOffsets s
      (PublicCall.accept (p := p) (before := before) listener minted answer next { listener with row } ran) := by
  intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
  have told_ := tells.1
  rw [shown.said] at told_
  cases arm with
  | full add =>
    have none_ : tcpAcceptCalls p.tcp p.udp before.sockets listener = ok [] := by
      simp only [asks, tcpListenFreshCalls, add, Std.bind_ok]
    obtain ⟨rfl, rfl⟩ := saw.of_no_call (by exact none_)
    obtain rfl := no_items read rfl
    obtain ⟨-, -, rfl, -⟩ := (takes told_).resolve_right fun ⟨_, is, _⟩ => nomatch is
    obtain ⟨udp, now, table⟩ := TcpTableOf.not_added stands.program add
    refine stands.keeps_tcp (calls := []) (steps := []) (by exact none_) shown tells clock udp now (.refl _) ?_
    change TcpTableOf _ _ _ (Program.reported _ []) (r.and {})
    rwa [Program.reported_nothing, Records.and_nothing]
  | @listening fresh added table _ add set listen =>
    obtain ⟨calls, named, made, -⟩ := public_tcp_accept_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
      (timed := true) p.storage.tcpLayer.rows ran
    obtain ⟨steps, rfl, seen_⟩ := saw_tcp_records saw named read
    rw [seen_] at tells told_ ⊢
    obtain ⟨mintedRow, -, -, unnamed, udp, live, -, of_⟩ := fresh_row stands.program stands.reached.tcpLive add set
    have listened := fresh_row_calls stands.program stands.reached.tcpLive add set listen (asks.symm.trans named)
    obtain ⟨_, is, -, -, _, _, once, -, toldIs, runs⟩ := (takes told_).resolve_left fun is => nomatch is.1
    obtain rfl := Option.some.inj is
    refine stands.keeps_listening (mid := { added with tcp := table }) reached (by exact named) made shown tells clock udp { Program.SameUdp.refl g with } of_ ?_
      live mintedRow listen listened (toldIs.trans ?_) once runs
    · constructor <;> intro k ne <;> simp_all [Program.withoutTcp, put]
    · have twice {A : Type} (f : sockets.TcpHandle → A) (a b : A) : put (put f fresh a) fresh b = put f fresh b := by
        funext; simp only [put]; split <;> rfl
      simp [Program.opened, Program.withoutTcp, twice, unnamed]

/-- `accept` answering `Ok none`, whichever way it went. -/
theorem keepsProgram_accept_none (listener kept : sockets.listener.Listening)
    (minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64) (next : p.Sockets)
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener = ok (.Ok none, next, kept)) :
    KeepsProgram codeOffsets s
      (PublicCall.accept (p := p) (before := before) listener minted (.Ok none) next kept ran) := by
  cases accept_run ran with
  | unarmed row arm =>
    exact keeps_accept_fresh ran arm (by simp only [tcpAcceptCalls, row]) fun told => by
      have told := told.2.2
      rwa [row] at told
  | pending row status waits =>
    refine keepsProgram_no_call rfl (accept_pending_no_call row status waits ran) fun program told => ?_
    have told := told.2.2
    rw [row] at told
    obtain ⟨-, ⟨-, rfl, -⟩ | ⟨_, _, ⟨_, _, is, -⟩, -⟩⟩ := told
    · exact program
    · simp at is
  | @relisten h _ _ row status closed nothing listen =>
    intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
    obtain ⟨calls, named, made, -⟩ := public_tcp_accept_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
      (timed := true) p.storage.tcpLayer.rows ran
    obtain ⟨steps, rfl, seen_⟩ := saw_tcp_records saw named read
    rw [seen_] at tells ⊢
    have listened := (tcpAcceptCalls_relisten row status closed nothing).symm.trans named
    have told_ := tells.1
    rw [shown.said] at told_
    have told_ := told_.2.2
    rw [row] at told_
    obtain ⟨-, ⟨silent, -⟩ | ⟨_, _, once, -, toldIs, runs⟩⟩ := told_
    · obtain ⟨-, ⟨es, entries, -⟩, -⟩ := stands.program.tcpPlaces
      obtain ⟨-, -, -, -, slot, nm, bound, _, pre, post, -, -, -, -, -, -, -, -, split, -⟩ :=
        public_tcp_listen_ok_entries p.storage.tcpEntries listen listened entries
      have opened := mem_userCalls_open (pre := pre) (post := post) (nm := nm)
        (call := .OpenPassive slot listener.«local».port bound) rfl
      rw [← split] at opened
      rw [show userCalls (tcpHostEvents calls) = [] from silent] at opened
      cases opened
    · exact stands.keeps_listening reached (by exact named) made shown tells clock rfl (.refl g) stands.program.tcpTable
        (.refl _ _) stands.reached.tcpLive (minted h row) listen listened toldIs once runs

/-- `accept` that handed a stream over, where the fresh row was not refused. -/
theorem keepsProgram_accept_handover {h : sockets.TcpHandle} {st : sockets.tcp.TcpStatus}
    {fresh : Option sockets.TcpHandle} {next : p.Sockets} (row : listener.row = some h)
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp h = ok (.Ok st))
    (state : st.state ≠ .Listen ∧ st.state ≠ .SynReceived)
    (closed : st.state = .Closed →
      sockets.listener.SocketSet.nothing_to_hand_over p.tcp p.udp before.sockets h = ok false)
    (arm : ListenFreshRun p.tcp p.udp before.sockets listener.«local» listener.options (.Ok fresh) next)
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener =
      ok (.Ok (some h), next, { listener with row := fresh })) :
    KeepsProgram codeOffsets s (PublicCall.accept (p := p) (before := before) listener minted (.Ok (some h)) next
      { listener with row := fresh } ran) :=
  keeps_accept_fresh ran arm (tcpAcceptCalls_handover row status state closed) fun told => told.2.2.2.1

/-- `accept` whose CLOSED row had nothing to hand over, and `listen` on it was refused. -/
theorem keepsProgram_accept_relisten_refused {h : sockets.TcpHandle} {st : sockets.tcp.TcpStatus} {ts : p.TcpTable}
    {e : sockets.tcp.ListenError} {refusal : sockets.listener.AcceptError} (row : listener.row = some h)
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp h = ok (.Ok st)) (closed : st.state = .Closed)
    (nothing : sockets.listener.SocketSet.nothing_to_hand_over p.tcp p.udp before.sockets h = ok true)
    (listen : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp h listener.«local» = ok (.Err e, ts))
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener =
      ok (.Err refusal, { before.sockets with tcp := ts }, listener)) :
    KeepsProgram codeOffsets s
      (PublicCall.accept (p := p) (before := before) listener minted (.Err refusal) _ _ ran) := by
  intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
  obtain ⟨calls, named, made, -⟩ := public_tcp_accept_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (timed := true) p.storage.tcpLayer.rows ran
  obtain ⟨steps, rfl, seen_⟩ := saw_tcp_records saw named read
  rw [seen_] at tells ⊢
  obtain ⟨_, _, entries, left, unopened⟩ := public_tcp_listen_err_calls p.storage.tcpEntries listen
    ((tcpAcceptCalls_relisten row status closed nothing).symm.trans named)
  have told_ := tells.1
  rw [shown.said] at told_
  exact stands.keeps_unopened reached (by exact named) made shown tells clock told_.2.1 rfl entries left fun c mem =>
    (unopened c mem).imp fun _ => And.right

#print axioms keepsProgram_accept_none
#print axioms keepsProgram_accept_handover
#print axioms keepsProgram_accept_relisten_refused

end StackAccept
