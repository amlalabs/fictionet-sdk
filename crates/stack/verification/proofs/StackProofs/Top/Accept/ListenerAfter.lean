import StackProofs.Top.Accept.ProgramOfFrame
import StackProofs.Top.Accept.TellsOne

/-! # What the calls on a listener's sockets told, one after the other

A call on a listener is made of calls on its sockets, and after each of them the state stands as after any public call, for
the program that `Program.after` gives. The text of the call has one `Program.after`, at its end, and what each of its parts
told continues the one before. `TellsTcp.unheard` goes from the first to the second: what such a part told a program that
heard TCP's reports by then, it told the program before them, and to hear those reports after it comes to the same.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- A call on one socket, of those that a call on a listener makes. -/
def ofListener : ProgramCall → Bool
  | .tcpAdd .. | .tcpOptions .. | .tcpListen .. | .tcpRelease .. | .tcpRemove .. => true
  | _ => false

variable {o : Offsets} {s : Settings} {g told : Program} {r more later : Records} {step part : Step} {calls : List UserCall}

/-- The program after a call in which `more` came, no frame passed and only TCP's sockets had a part. `at_` is the step. -/
noncomputable def Program.heard (g : Program) (more : Records) (at_ : Step) (tcpNow : Nat) : Program :=
  { g.reported more.tcpEvents with
    settledAt := none, idle := false, addrs := heldBy at_.addressing, now := at_.now, tcpNow }

/-- So it is after a call on one of those sockets, on a listener, or one that sets the receive limit there is. -/
theorem Program.after_heard (on : (ofListener step.call || onListener step.call) = true ∨ step.call = .receiveLimit g.limit)
    (read : step.read = [])
    (wrote : step.wrote = []) (quiet : more.udpLog = []) (tcpNow : Nat) :
    g.after o s step r more tcpNow = g.heard more step tcpNow := by
  have none_ : ∀ d, ¬ AnswerCame s g step d := by
    rintro d ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, came, _⟩
    rw [read] at came
    cases came
  have udp h : ((g.port h).bind fun at_ => (errorsOn s.mtu.val at_.1 (passedIn more.udpLog)).getLast?).orElse
      (fun _ => g.udpError h) = g.udpError h := by
    rw [quiet]
    cases g.port h <;> rfl
  unfold Program.after Program.heard Program.reported
  simp only [read, wrote, List.map_nil, List.append_nil, no_reset_unread read, no_octets_unread read, none_, udp, and_false,
    exists_false, ite_false]
  rcases on with on | on
  · cases call : step.call <;> rw [call] at on <;> first | rfl | cases on
  · rw [on]
    rfl

theorem reportsOn_append (nm : fictionet_interface_streams.tcp.TcpName) (a b : List TcpLayerTopJoin.LayerEvSettle) :
    reportsOn nm (a ++ b) = reportsOn nm a ++ reportsOn nm b := by
  simp [reportsOn, List.filterMap_append]

/-- To hear some reports and then others is to hear them all, at the time of the last. -/
theorem Program.heard_twice (tcpNow last : Nat) :
    (g.heard more part tcpNow).heard later step last = g.heard (more.and later) step last := by
  have icmp h : ((g.nm h).bind fun nm => ((reportsOn nm later.tcpEvents).filterMap icmpOf).getLast?).orElse
      (fun _ => ((g.nm h).bind fun nm => ((reportsOn nm more.tcpEvents).filterMap icmpOf).getLast?).orElse fun _ => g.icmp h) =
      ((g.nm h).bind fun nm => ((reportsOn nm (more.tcpEvents ++ later.tcpEvents)).filterMap icmpOf).getLast?).orElse
        fun _ => g.icmp h := by
    cases g.nm h with
    | none => rfl
    | some nm =>
      simp only [Option.bind_some, reportsOn_append, List.filterMap_append, List.getLast?_append]
      cases ((reportsOn nm later.tcpEvents).filterMap icmpOf).getLast? <;> rfl
  have abandoned h : g.abandoned h + ((g.nm h).elim 0 fun nm => ((reportsOn nm more.tcpEvents).map abandonedOf).sum) +
      ((g.nm h).elim 0 fun nm => ((reportsOn nm later.tcpEvents).map abandonedOf).sum) =
      g.abandoned h + ((g.nm h).elim 0 fun nm => ((reportsOn nm (more.tcpEvents ++ later.tcpEvents)).map abandonedOf).sum) := by
    cases g.nm h with
    | none => rfl
    | some nm => simp only [Option.elim_some, reportsOn_append, List.map_append, List.sum_append, Nat.add_assoc]
  unfold Program.heard Program.reported
  simp only [icmp, abandoned, Records.and]

/-- A socket has no place for the same reasons after TCP's reports. -/
private theorem NoTcpPlace.unheard {denied : Denied → Prop} {buffers : sockets.layout.TcpBuffers} {tcpNow : Nat}
    (no : NoTcpPlace s r (g.heard more part tcpNow) denied buffers) : NoTcpPlace s r g denied buffers := by
  cases no with
  | taken all stays => exact .taken all stays
  | memory atOpen places asked no => exact .memory atOpen places asked no
  | misfit no => exact .misfit no

/-- And a LISTEN is refused for the same ones. -/
private theorem ListenRefused.unheard {h : sockets.TcpHandle} {at_ : sockets.ListenEndpoint} {e : sockets.tcp.ListenError}
    {tcpNow : Nat} (no : ListenRefused o s r (g.heard more part tcpNow) h at_ e) : ListenRefused o s r g h at_ e := by
  cases no with
  | handle unknown => exact .handle unknown
  | port zero => exact .port zero
  | busy has => exact .busy has
  | reset full => exact .reset full
  | names used => exact .names used

/-- A program that differs from the one before at `h` alone, where nothing came of TCP, heard the same. -/
private theorem Program.heard_at {tcpNow : Nat} {told : Program} (h : sockets.TcpHandle)
    (other : ∀ k ≠ h, told.nm k = g.nm k) (quiet : ∀ nm, told.nm h = some nm → reportsOn nm more.tcpEvents = [])
    (icmp : told.icmp = put g.icmp h none) (abandoned : told.abandoned = put g.abandoned h 0) :
    told.heard more part tcpNow = { told with
      icmp := put (g.heard more part tcpNow).icmp h none, abandoned := put (g.heard more part tcpNow).abandoned h 0
      settledAt := none, idle := false, addrs := heldBy part.addressing, now := part.now, tcpNow } := by
  unfold Program.heard Program.reported
  simp only [icmp, abandoned]
  congr 1 <;> funext k <;> by_cases same : k = h
  · subst same
    cases named : told.nm k with
    | none => simp [put]
    | some nm => simp [put, quiet nm named]
  · simp [put, same, other k same]
  · subst same
    cases named : told.nm k with
    | none => simp [put]
    | some nm => simp [put, quiet nm named]
  · simp [put, same, other k same]

/-- **What a call on one socket told after the reports in `more`, it told before them.** `fresh`: none of them is on the
connection that the call opened. -/
theorem TellsTcp.unheard (one : ofListener step.call = true) {tcpNow : Nat}
    (tells : TellsTcp o s r step calls (g.heard more part tcpNow) told step.call)
    (fresh : ∀ h at_ nm, step.call = .tcpListen h at_ (.Ok ()) → told.nm h = some nm → reportsOn nm more.tcpEvents = []) :
    ∃ told', TellsTcp o s r step calls g told' step.call ∧ told = told'.heard more part tcpNow := by
  generalize step.call = call at one tells fresh ⊢
  cases call with
  | tcpAdd buffers answer =>
    cases answer with
    | Ok h =>
      obtain ⟨none_, new, apart, here, memory, held, rfl⟩ := tells
      refine ⟨_, ⟨none_, new, apart, here, memory, held, rfl⟩, ?_⟩
      refine Eq.symm (Eq.trans (Program.heard_at (g := g) h (fun k ne => ?_) (fun nm named => ?_) rfl rfl) rfl)
      · simp [Program.withoutTcp, put, ne]
      · simp [Program.withoutTcp, put] at named
    | Err _ => exact ⟨g, ⟨tells.1, rfl, tells.2.2.unheard⟩, tells.2.1⟩
  | tcpListen h at_ answer =>
    cases answer with
    | Ok _ =>
      obtain ⟨held, call, nm, opens, listens, rfl, runs⟩ := tells
      refine ⟨_, ⟨held, call, nm, opens, listens, rfl, runs⟩, ?_⟩
      refine Eq.symm (Eq.trans (Program.heard_at (g := g) h (fun k ne => ?_) (fun nm' named => ?_) rfl rfl) rfl)
      · simp [Program.opened, put, ne]
      · exact fresh h at_ nm' rfl named
    | Err _ => exact ⟨g, ⟨tells.1, tells.2.1.unheard, rfl⟩, tells.2.2⟩
  | tcpOptions h asked answer =>
    cases answer with
    | Ok _ =>
      obtain ⟨held, rfl, rest⟩ := tells
      exact ⟨_, ⟨held, rfl, rest⟩, rfl⟩
    | Err _ => exact ⟨g, ⟨tells.1, rfl, tells.2.2⟩, tells.2.1⟩
  | tcpRelease h answer | tcpRemove h answer =>
    cases answer with
    | Ok _ =>
      first
      | obtain ⟨held, rfl, ends⟩ := tells
        refine ⟨_, ⟨held, rfl, ends⟩, ?_⟩
      | obtain ⟨held, ends, rfl⟩ := tells
        refine ⟨_, ⟨held, ends, rfl⟩, ?_⟩
      refine Eq.symm (Eq.trans (Program.heard_at (g := g) h (fun k ne => ?_) (fun nm named => ?_) rfl rfl) rfl)
      · simp [Program.withoutTcp, put, ne]
      · simp [Program.withoutTcp, put] at named
    | Err _ => exact ⟨g, ⟨tells.1, tells.2.1, rfl⟩, tells.2.2⟩
  | _ => cases one

end StackAccept
