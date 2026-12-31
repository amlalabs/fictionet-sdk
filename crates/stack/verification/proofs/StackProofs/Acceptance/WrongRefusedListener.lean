import StackProofs.Acceptance.OpensElsewhere
import StackProofs.Top.Accept.ListenerList

/-! # What a refused call on a listener of several sockets leaves

`refused_opens_nothing` is for one place at a time. A `listen` for more of them has some listen before it finds that it can't have
all, and an `accept` that is refused for one socket may have had another listen again. So there are OPENs on TCP's log, and each is
passive.

* `refused_listener_leaves_nothing`: of a refused `listen` each is given up in the same call, and the program has the sockets it
  had.
* `refused_accept_keeps_listening`: of a refused `accept` each is of a socket that is still the listener's.

TCP gives IP nothing to send in either call. A stack that keeps one of these OPENs and tells the program nothing of it is
refused
(`left_listening_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project project_append subLog_hostLog_append)

set_option autoImplicit false

namespace StackAccept

variable {o : Offsets} {s : Settings} {steps : List Step} {r more now : Records} {g told g' : Program} {step : Step}
  {calls : List UserCall} {listener kept : sockets.listener.Listening} {list : List sockets.TcpHandle}
  {nm : fictionet_interface_streams.tcp.TcpName}

/-- The connection `nm` was opened in the calls, and later in them its user ended it, as with an ABORT. -/
def OpenedAndEnded (o : Offsets) (s : Settings) (r : Records) (calls : List UserCall)
    (nm : fictionet_interface_streams.tcp.TcpName) : Prop :=
  ∃ opening ending rest call, calls = opening ++ ending ++ rest ∧ .opened call nm ∈ opening ∧
    Ends o s r ending (some nm) .aborted

/-- A fill leaves the sockets that the program had, and each OPEN of it is of a new one. -/
private theorem Fills.new_opens (fills : Fills o s r step calls g listener g' kept) :
    (∀ h ∈ g.tcps, h ∈ g'.tcps ∧ g'.nm h = g.nm h) ∧
      ∀ call nm, .opened call nm ∈ calls → ∃ h ∈ g'.tcps, h ∉ g.tcps ∧ g'.nm h = some nm := by
  induction fills with
  | @socket _ _ _ _ _ _ _ h _ _ _ _ _ _ add options listen _ ih =>
    obtain ⟨-, fresh, -, -, _, -, rfl⟩ := add
    obtain ⟨-, rfl, -, sets, -⟩ := options
    obtain ⟨-, _, new, once, -, rfl, -⟩ := listen
    obtain ⟨had, opens⟩ := ih
    refine ⟨fun k has => ?_, fun call nm opened => ?_⟩
    · obtain ⟨has', named⟩ := had k (List.mem_cons_of_mem _ has)
      have ne : k ≠ h := fun is => fresh (is ▸ has)
      exact ⟨has', by simpa [Program.joined, Program.opened, Program.withoutTcp, put, ne] using named⟩
    · rcases List.mem_append.mp opened with here | later
      · rcases List.mem_append.mp here with set | here
        · obtain ⟨_, _, ⟨⟩, -⟩ | ⟨_, _, ⟨⟩⟩ := sets _ set
        · obtain ⟨has, named⟩ := had h List.mem_cons_self
          obtain rfl := (once.eq_of_mem here).2
          exact ⟨h, has, fresh, by simpa [Program.joined, Program.opened, put] using named⟩
      · obtain ⟨k, has, other, named⟩ := opens call nm later
        exact ⟨k, has, fun is => other (List.mem_cons_of_mem _ is), named⟩
  | _ => exact ⟨fun _ has => ⟨has, rfl⟩, fun _ _ opened => nomatch opened⟩

/-- The user ended the connection of each socket that was given up. -/
private theorem GivesUp.ended {answer} (gives : GivesUp o s r step false now calls g list g' answer) (all : answer = .Ok ())
    {h : sockets.TcpHandle} (inside : h ∈ list) (named : g.nm h = some nm) :
    ∃ before ending rest, calls = before ++ ending ++ rest ∧ Ends o s r ending (some nm) .aborted := by
  induction gives with
  | all => cases inside
  | unknown => cases all
  | release is => exact nomatch is.1
  | @remove _ _ _ k _ ending calls _ _ gives _ ih =>
    obtain ⟨-, ends, rfl⟩ := gives
    by_cases is : h = k
    · subst is
      exact ⟨[], ending, calls, rfl, named ▸ ends⟩
    · obtain ⟨before, ends, rest, rfl, was⟩ := ih all ((List.mem_cons.mp inside).resolve_left is)
        (by simpa [Program.withoutTcp, put, is] using named)
      exact ⟨ending ++ before, ends, rest, by simp only [List.append_assoc], was⟩

/-- A passive OPEN on TCP's log is the first of its connection, which was not on record before. -/
private theorem RecordsHold.listen_is_new (after : RecordsHold o s (r.and more)) {id t : Nat} {pair opens} {here}
    (inside : ⟨pair, opens, .entry (.user t (.openPassive here))⟩ ∈ subLog id (toHostLog (project more.tcpLog)))
    (is : id = tcpNameId nm) : tcpNameId nm ∉ names (toHostLog (project r.tcpLog)) := by
  subst is
  have joined := subLog_hostLog_append (tcpNameId nm) (project r.tcpLog) (project more.tcpLog)
  rw [← project_append] at joined
  have named : tcpNameId nm ∈ names (toHostLog (project (r.and more).tcpLog)) :=
    mem_names_of_conn_mem (Uniq.mem_subLog (joined ▸ List.mem_append_right _ inside))
  obtain ⟨_, _, _, -, reads, -⟩ := after.read nm named
  obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp inside
  have first := Uniq.passiveFirst_of_hostRules reads.2 (tcpNameId nm) (_ + j) _ t here
    (joined ▸ (List.getElem?_append_right (Nat.le_add_right _ _)).trans (by rwa [Nat.add_sub_cancel_left])) rfl
  exact fun was => subLog_ne_nil _ was (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_add_eq_zero_right first))

/-- Each connection that a refused `listen` opened is one that its user ended in the same call. -/
private theorem OpensListener.opens_ended {at_ backlog buffers options why call}
    (opens : OpensListener o s r step calls g g' at_ backlog buffers options (.Err why)) (opened : .opened call nm ∈ calls) :
    OpenedAndEnded o s r calls nm := by
  cases why with
  | Full =>
    obtain ⟨-, -, opening, ending, _, _, rfl, fills, -, -, gives⟩ := opens
    replace opened := (List.mem_append.mp opened).resolve_right gives.opens_nothing
    obtain ⟨h, has, fresh, on⟩ := fills.new_opens.2 _ _ opened
    obtain ⟨new, list, all, -⟩ := fills.on_list (list := []) ⟨rfl, rfl, rfl, nofun, .nil, nofun⟩
    rw [all] at has
    obtain ⟨first, ends, rest, rfl, was⟩ := gives.ended rfl
      (list.sockets ▸ List.mem_reverse.mp ((List.mem_append.mp has).resolve_right fresh)) on
    exact ⟨opening ++ first, ends, rest, call, by simp only [List.append_assoc], List.mem_append_left _ opened, was⟩
  | _ => rw [opens.2.1] at opened; cases opened

/-- A stack whose refused `listen` for several places leaves the first of its OPENs in LISTEN: the record of the call has that OPEN
alone, and the connection is not over and was not ended by its user. -/
theorem left_listening_refuted {at_ backlog buffers options call}
    (stays : ¬ ConnectionNow o s r nm fun _ log => ended (proj (entries log)) = true ∨ userEnded log = true) :
    ¬ OpensListener o s r step [.opened call nm] g g' at_ backlog buffers options (.Err .Full) := by
  intro opens
  obtain ⟨opening, ending, rest, _, is, inside, ends⟩ := opens.opens_ended (List.mem_singleton_self _)
  obtain ⟨-, rfl, -⟩ : opening.length = 1 ∧ ending = [] ∧ rest = [] := by
    have := List.length_pos_of_mem inside
    have := congrArg List.length is
    simp only [List.length_append, List.length_singleton] at this
    exact ⟨by omega, List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
  obtain ⟨⟨⟩⟩ | ⟨-, over⟩ := ends
  exact stays over

/-- `accept` leaves the program its sockets, and which one comes after which. -/
private theorem PassesOver.leaves {at_ : sockets.ListenEndpoint} {ready : Bool}
    (passes : PassesOver o s r step now at_ calls g list g' ready) : g'.tcps = g.tcps ∧ g'.follows = g.follows := by
  induction passes with
  | none => exact ⟨rfl, rfl⟩
  | waits _ _ _ ih => exact ih
  | @again _ _ _ _ _ _ _ _ answer _ _ listen _ ih =>
    cases answer with
    | Ok => obtain ⟨-, _, _, -, -, rfl, -⟩ := listen; exact ih
    | Err => obtain ⟨-, -, rfl⟩ := listen; exact ih

/-- A connection that the records before `accept` don't have stays that of its socket, and one opened in it is of a socket that was
passed over. -/
private theorem PassesOver.kept_open {at_ : sockets.ListenEndpoint} {ready : Bool}
    (passes : PassesOver o s r step now at_ calls g list g' ready)
    (new : tcpNameId nm ∉ names (toHostLog (project now.tcpLog))) :
    (∀ h, g.nm h = some nm → g'.nm h = some nm) ∧
      ∀ call, .opened call nm ∈ calls → ∃ h ∈ list, g'.nm h = some nm := by
  induction passes with
  | none => exact ⟨fun _ is => is, fun _ opened => nomatch opened⟩
  | waits _ _ _ ih => exact ⟨ih.1, fun call opened => (ih.2 call opened).imp fun _ => .imp_left (.tail _)⟩
  | @again g _ _ k _ _ _ _ answer closed _ listen _ ih =>
    obtain ⟨stays, opens⟩ := ih
    have still {h} (is : g.nm h = some nm) (same : h = k) : False := by
      subst same
      rw [TcpStateNow, is] at closed
      exact new closed.choose_spec.choose_spec.choose_spec.1
    cases answer with
    | Ok =>
      obtain ⟨-, _, _, once, -, rfl, -⟩ := listen
      refine ⟨fun h is => stays h (by simpa [Program.opened, put, show h ≠ k from still is] using is), fun call opened => ?_⟩
      rcases List.mem_append.mp opened with here | later
      · obtain rfl := (once.eq_of_mem here).2
        exact ⟨k, List.mem_cons_self, stays k (by simp [Program.opened, put])⟩
      · exact (opens call later).imp fun _ => .imp_left (.tail _)
    | Err =>
      obtain ⟨around, -, rfl⟩ := listen
      exact ⟨stays, fun call opened =>
        (opens call ((List.mem_append.mp opened).resolve_left fun here => around _ here)).imp fun _ => .imp_left (.tail _)⟩

/-- An OPEN on the log of a call that listens is passive, and the program was answered with its name. -/
private theorem Replay.listen_told (before : Replay o s steps g r) (after : RecordsHold o s (r.and more)) {clock : Nat}
    (shown : CallShows o s g told r more step clock) (tells : Tells o s r more g told step)
    {at_ : sockets.ListenEndpoint} (on : ListensOn at_ step.call) {id t pair opens} {user : TcpProtoSpec.UserCall}
    (inside : ⟨pair, opens, .entry (.user t user)⟩ ∈ subLog id (toHostLog (project more.tcpLog)))
    (isOpen : (Ev.entry (.user t user) : Ev fictionet_interface_datagrams.IcmpMessage).isOpen = true) :
    (∃ here, user = .openPassive here) ∧ ∃ nm call, id = tcpNameId nm ∧ .opened call nm ∈ userCalls more.tcpEvents := by
  obtain ⟨_, _, nm, opened, named, reads⟩ := before.open_told after shown.calls tells inside isOpen
  refine ⟨?_, nm, _, named, opened⟩
  obtain ⟨_, _, _, _, _, _, call, -⟩ | ⟨_, -, -, _, _, rfl, -⟩ := tells.opens opened
  · rw [call] at on; exact on.elim
  · cases user <;> first | exact ⟨_, rfl⟩ | (cases opens <;> cases reads)

/-- Only calls and answers pass between the program and TCP. -/
private theorem CallShows.sends_nothing {clock : Nat} (shown : CallShows o s g told r more step clock)
    (sets : setsTcpClock step.call = false) (sent) : .down sent ∉ more.tcpEvents := fun there => by
  obtain ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩ := shown.calls sets _ there

/-- **A refused `listen` leaves nothing behind**, for as many places as it was asked. Each OPEN that it put on TCP's log is passive,
and is given up in the same call; the program has the sockets it had; and TCP gave IP nothing to send. -/
theorem refused_listener_leaves_nothing (before : Replay o s steps g r) (after : RecordsHold o s (r.and more)) {clock : Nat}
    (shown : CallShows o s g told r more step clock) (tells : Tells o s r more g told step) {at_ backlog buffers options why}
    (refused : step.call = .listenerOpen at_ backlog buffers options (.Err why)) :
    told.tcps = g.tcps ∧ (∀ sent, .down sent ∉ more.tcpEvents) ∧
      ∀ {id t pair opens} {user : TcpProtoSpec.UserCall},
        ⟨pair, opens, .entry (.user t user)⟩ ∈ subLog id (toHostLog (project more.tcpLog)) →
        (Ev.entry (.user t user) : Ev fictionet_interface_datagrams.IcmpMessage).isOpen = true →
        (∃ here, user = .openPassive here) ∧
          ∃ nm, id = tcpNameId nm ∧ OpenedAndEnded o s (r.and more) (userCalls more.tcpEvents) nm := by
  refine ⟨?_, shown.sends_nothing (by rw [refused]; rfl), fun inside isOpen => ?_⟩
  all_goals
    have tcp := tells.1.1
    rw [refused] at tcp
  · cases why with
    | Full => obtain ⟨-, -, _, _, _, _, -, -, -, same, -⟩ := tcp; exact same
    | _ => rw [tcp.2.2]
  · obtain ⟨passive, nm, call, named, opened⟩ :=
      before.listen_told after shown tells (at_ := at_) (by rw [refused]; rfl) inside isOpen
    exact ⟨passive, nm, named, tcp.opens_ended opened⟩

/-- **A refused `accept` keeps what listens again.** The listener has the sockets it had, and so has the program; each OPEN on TCP's
log is passive, and its connection is that of a socket of the listener; and TCP gave IP nothing to send. -/
theorem refused_accept_keeps_listening (before : Replay o s steps g r) (after : RecordsHold o s (r.and more)) {clock : Nat}
    (shown : CallShows o s g told r more step clock) (tells : Tells o s r more g told step) {why}
    (refused : step.call = .tcpAccept listener (.Err why) kept) :
    kept = listener ∧ told.tcps = g.tcps ∧ told.socketsOf listener = g.socketsOf listener ∧
      (∀ sent, .down sent ∉ more.tcpEvents) ∧
      ∀ {id t pair opens} {user : TcpProtoSpec.UserCall},
        ⟨pair, opens, .entry (.user t user)⟩ ∈ subLog id (toHostLog (project more.tcpLog)) →
        (Ev.entry (.user t user) : Ev fictionet_interface_datagrams.IcmpMessage).isOpen = true →
        (∃ here, user = .openPassive here) ∧
          ∃ nm, id = tcpNameId nm ∧ ∃ h ∈ told.socketsOf listener, told.nm h = some nm := by
  have tcp := tells.1.1
  rw [refused] at tcp
  obtain ⟨passed, rest, first, last, middle, ready, sockets, is, passes, ends⟩ := tcp
  obtain ⟨rfl, rfl, rfl⟩ : last = [] ∧ told = middle ∧ kept = listener := by
    cases why with
    | InvalidHandle => exact ends.2
    | InvalidState => exact ends.2.2
  have left := passes.leaves
  have same : told.socketsOf kept = g.socketsOf kept := Program.socketsFrom_congr left.1 left.2
  refine ⟨rfl, left.1, same, shown.sends_nothing (by rw [refused]; rfl), fun inside isOpen => ?_⟩
  obtain ⟨⟨here, rfl⟩, nm, call, named, opened⟩ :=
    before.listen_told after shown tells (at_ := kept.«local») (by rw [refused]; rfl) inside isOpen
  rw [is, List.append_nil] at opened
  obtain ⟨h, there, on⟩ := (passes.kept_open (after.listen_is_new inside named)).2 call opened
  exact ⟨⟨here, rfl⟩, nm, named, h, by rw [same, sockets]; exact List.mem_append_left _ there, on⟩

end StackAccept
