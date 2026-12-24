import StackProofs.Top.Accept.KeepsNoHostCall
import StackProofs.Top.Accept.KeepsTcpRan
import StackProofs.Top.Accept.NoHostCalls
import StackProofs.Top.Accept.TcpAdded
import StackProofs.Top.Glue.PollTcpTableRanAccept
import StackProofs.Top.Glue.PollTcpTableRanSettings

/-! # The step law for `accept` answering `Ok`

`keepsProgram_accept_none`: `accept` answering `Ok none`, whichever way it went. `keepsProgram_accept_handover`: it
handed a stream over, and the listener goes on on a fresh row or on none.

NOT PROVED: `accept` that hands a stream over and whose fresh row was refused (`listenRefused`, `optionsRefused`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}
  {listener kept : sockets.listener.Listening} {minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64}
  {fresh : sockets.TcpHandle}

/-- The table and its ledger after `accept` added the row `fresh` and gave it the options of the listener. The row has
no connection, so no SET was made. -/
private theorem fresh_row {options : sockets.tcp.TcpOptions} {added : p.Sockets} {table : p.TcpTable}
    (program : ProgramOf o s before g r)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (.Ok fresh, added))
    (set : sockets.tcp.TcpSockets.set_options p.tcp added.tcp fresh options = ok (.Ok (), table)) :
    fresh.tag ≠ 0#u64 ∧ g.nm fresh = none ∧ added.udp = before.sockets.udp ∧
      tcpSetOptionsCalls p.tcp added.tcp fresh options = ok [] ∧
      TcpTableOf o s { added with tcp := table } { g.withoutTcp fresh with
        tcps := fresh :: g.tcps, tcpRows := fresh.row :: g.tcpRows
        options := put (g.withoutTcp fresh).options fresh options } r := by
  obtain ⟨new, -, -, udp, -, of_⟩ := TcpTableOf.added program add
  have held : fresh ∈ fresh :: g.tcps := List.mem_cons_self ..
  obtain ⟨_, minted, -⟩ := (of_.tcps fresh).mp held
  obtain ⟨calls, named, made⟩ := public_tcp_set_options_calls (laws := p.storage.tcpLayer) (mtu := 0#u32)
    (opens := fun _ => False) (timed := true) set
  obtain ⟨old, settings, written, taken, sets⟩ := tcp_options_written minted set named
  have was := of_.tcp fresh old written.was
  have unnamed : (g.withoutTcp fresh).nm fresh = none := by simp [Program.withoutTcp, put]
  obtain rfl : calls = [] := List.eq_nil_iff_forall_not_mem.2 fun c mem => by
    obtain ⟨_, _, _, opened, -⟩ := sets c mem
    have nm := unnamed.symm.trans was.nm
    rw [opened] at nm
    cases nm
  refine ⟨minted, program.unheld fresh new, udp, named, ?_⟩
  rw [← Program.reported_nothing { g.withoutTcp fresh with .. }]
  refine of_.written written (of_.tcpPlaces.ran made (List.forall_mem_nil _) (written.places of_.tcpPlaces)) ?_ rfl
    of_.tcpOnce
    { kept := fun _ => ⟨written.was.2.2, was.with_options written.epoch taken⟩
      gone := fun not_ => (not_ held).elim
      unreported := fun _ _ => rfl
      over := of_.over fresh _
      shown := of_.shown fresh
      runs := fun _ has => nomatch unnamed.symm.trans has }
    (List.append_nil _).symm (List.forall_mem_nil _) (fun k nm _ => of_.over k nm) fun k _ => of_.shown k
  constructor <;> intro k ne <;> simp_all [put]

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
    obtain ⟨rfl, rfl⟩ := saw.of_no_call none_
    obtain rfl := no_items read rfl
    obtain ⟨-, -, rfl, -⟩ := (takes told_).resolve_right fun ⟨_, is, _⟩ => nomatch is
    obtain ⟨udp, now, table⟩ := TcpTableOf.not_added stands.program add
    refine stands.keeps_tcp (calls := []) (steps := []) none_ shown tells clock udp now (.refl _) ?_
    change TcpTableOf _ _ _ (Program.reported _ []) (r.and {})
    rwa [Program.reported_nothing, Records.and_nothing]
  | @listening fresh added table _ add set listen =>
    obtain ⟨calls, named, made, -⟩ := public_tcp_accept_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
      (timed := true) p.storage.tcpLayer.rows ran
    obtain ⟨steps, rfl, seen_⟩ := saw_tcp_records saw named read
    rw [seen_] at tells told_ ⊢
    obtain ⟨mintedRow, unnamed, udp, noSets, of_⟩ := fresh_row stands.program add set
    have listened : tcpListenCalls p.tcp table fresh listener.«local» = ok calls := by
      rw [asks] at named
      simp only [tcpListenFreshCalls, add, noSets, set, listen, Std.bind_ok] at named
      obtain ⟨_, listened, is⟩ := Library.bind_ok_inv named
      cases Library.ok_inj is
      exact listened
    obtain ⟨_, is, -, -, _, _, once, -, toldIs, runs⟩ := (takes told_).resolve_left fun is => nomatch is.1
    obtain rfl := Option.some.inj is
    refine stands.keeps_listening reached named made shown tells clock udp { Program.SameUdp.refl g with } of_ ?_
      mintedRow listen listened (toldIs.trans ?_) once runs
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
    have listened : tcpListenCalls p.tcp before.sockets.tcp h listener.«local» = ok calls := by
      simpa only [PublicCall.TcpCallsOf, tcpAcceptCalls, row, status, closed, tcpAcceptWay, nothing, Std.bind_ok,
        ↓reduceIte] using named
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
    · exact stands.keeps_listening reached named made shown tells clock rfl (.refl g) stands.program.tcpTable
        (.refl _ _) (minted h row) listen listened toldIs once runs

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

#print axioms keepsProgram_accept_none
#print axioms keepsProgram_accept_handover

end StackAccept
