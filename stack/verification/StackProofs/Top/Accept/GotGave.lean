import StackProofs.Top.Accept.ProgramOf
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.ToldGave

/-! # The frames the program got and the octets it gave, beside the records

`ProgramOf` says nothing of `Program.got` and `Program.gave`. `GotGaveOf g r` does: every frame that came
to Link on record is one the program got, and the octets given on a socket are those TCP took on its
connection since the OPEN that named it (`sentOn`).

`GotGaveOf.step` carries it over every call of `Replay.next`. From outside it takes the clause
`CallShows.frames` of the call, that names of sockets stay apart in the ledger after it (`NamesApart`, which
`ProgramOf.names_apart` gives from the native tables), and that an `accept` knew its socket
(`AcceptKnown`). No fact about how TCP chooses names is needed.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The frames that came to Link on record, in order. -/
def cameIn (events : List LinkEv) : List (List U8) :=
  (framesPassed events).filterMap fun
    | .came frame => some frame
    | .went _ => none

theorem cameIn_append (a b : List LinkEv) : cameIn (a ++ b) = cameIn a ++ cameIn b := by
  unfold cameIn framesPassed
  rw [List.filterMap_append, List.filterMap_append]

/-- By `CallShows.frames` the frames that came in a call are those it read within the receive limit. -/
theorem cameIn_of_frames {events : List LinkEv} {read wrote : List (List U8)} {limit : Nat}
    (frames : framesPassed events = (read.filter (·.length ≤ limit)).map .came ++ wrote.map .went) :
    cameIn events = read.filter (·.length ≤ limit) := by
  unfold cameIn
  rw [frames, List.filterMap_append, List.filterMap_map, List.filterMap_map]
  simp

/-- No two sockets have the same connection. -/
def NamesApart (g : Program) : Prop :=
  ∀ h k nm, g.nm h = some nm → g.nm k = some nm → h = k

/-- What the ledger says the program got and gave is on record. -/
structure GotGaveOf (g : Program) (r : Records) : Prop where
  /-- Every frame that came to Link is one the program got. -/
  got : ∀ frame ∈ cameIn r.linkEvents, frame ∈ g.got.map Prod.snd
  /-- What was given on a socket is what TCP took on its connection. -/
  gave : ∀ h nm, g.nm h = some nm → g.gave h = sentOn nm r.tcpEvents
  /-- Only a socket the program has has a connection. -/
  gone : ∀ h nm, g.nm h = some nm → h ∈ g.tcps
  /-- TCP answered every call of its user. -/
  answered : ∀ q, UserCall.unanswered q ∉ userCalls r.tcpEvents

/-- It holds at the start of a replay. -/
theorem GotGaveOf.start (limit : Usize) (started : Int) : GotGaveOf { limit := limit, now := started } {} where
  got _ mem := by cases mem
  gave _ _ named := nomatch named
  gone _ _ named := nomatch named
  answered _ mem := by cases mem

variable {p : PublicProfile} {o : Offsets} {s : Settings}

/-- The native tables keep the names of the program's sockets apart: a name has the row of its socket, and
two sockets of the program have different rows. -/
theorem ProgramOf.names_apart {state : p.State} {g : Program} {r : Records} (program : ProgramOf o s state g r)
    (gone : ∀ h nm, g.nm h = some nm → h ∈ g.tcps) : NamesApart g := by
  intro h k nm first second
  obtain ⟨e, named⟩ := (program.tcps h).mp (gone h nm first)
  obtain ⟨e', named'⟩ := (program.tcps k).mp (gone k nm second)
  have one := (program.tcp h e named).nm
  have two := (program.tcp k e' named').nm
  rw [first] at one
  rw [second] at two
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp one.symm
  obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp two.symm
  have rows : h.row = k.row := by
    have := congrArg (fun nm : TcpName => nm.row.val) same
    simp only [handleRow_val] at this
    exact UScalar.eq_of_val_eq this.symm
  obtain ⟨_, ⟨es, read, here⟩, tag⟩ := named
  obtain ⟨_, ⟨es', read', here'⟩, tag'⟩ := named'
  cases Library.ok_inj (read.symm.trans read')
  rw [rows, here'] at here
  cases here
  cases h; cases k
  dsimp only at rows tag tag'
  rw [rows, ← tag, ← tag']

/-- **`GotGaveOf` goes on over every call.** -/
theorem GotGaveOf.step {g told : Program} {r more : Records} {step : Step} {tcpNow : Nat} (before : GotGaveOf g r)
    (frames : framesPassed more.linkEvents =
      (step.read.filter (·.length ≤ g.limit.val)).map .came ++ step.wrote.map .went)
    (tells : Tells o s (r.and more) more g told step) (known : AcceptKnown g step.call) (apart : NamesApart g)
    (apart' : (∀ h nm, told.nm h = some nm → h ∈ told.tcps) → NamesApart told) :
    GotGaveOf (told.after o s step (r.and more) more tcpNow) (r.and more) := by
  obtain ⟨moves, got⟩ := tells.toldGave known
  have answered : ∀ q, UserCall.unanswered q ∉ userCalls (r.and more).tcpEvents := by
    intro q mem
    change _ ∈ userCalls (r.tcpEvents ++ more.tcpEvents) at mem
    rw [userCalls_append_answered _ _ before.answered] at mem
    exact (List.mem_append.mp mem).elim (before.answered q) (moves.answered q)
  have on (nm : TcpName) : sentOn nm (r.and more).tcpEvents =
      (userCalls more.tcpEvents).foldl (givenBy nm) (sentOn nm r.tcpEvents) :=
    sentOn_append nm r.tcpEvents more.tcpEvents before.answered
  have gone : ∀ h nm, told.nm h = some nm → h ∈ told.tcps := by
    intro k n named
    cases moves with
    | quiet _ nm _ tcps => rw [nm] at named; exact tcps k (before.gone k n named)
    | sent _ _ _ _ _ nm _ tcps => rw [nm] at named; exact tcps k (before.gone k n named)
    | opened h _ _ _ nm _ has tcps =>
      by_cases eq : k = h
      · rw [eq]; exact has
      · rw [nm, put, ite_eq_right eq] at named; exact tcps k (before.gone k n named)
    | gone h _ nm _ tcps =>
      by_cases eq : k = h
      · rw [nm, put, ite_eq_left eq] at named; cases named
      · rw [nm, put, ite_eq_right eq] at named; exact tcps k (before.gone k n named) eq
  refine ⟨?_, ?_, gone, answered⟩
  · intro frame mem
    change frame ∈ (told.got ++ step.read.map (step.now, ·)).map Prod.snd
    change frame ∈ cameIn (r.linkEvents ++ more.linkEvents) at mem
    rw [cameIn_append, cameIn_of_frames frames] at mem
    rw [got, List.map_append, List.map_map]
    rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_append_left _ (before.got frame mem)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨frame, (List.mem_filter.mp mem).1, rfl⟩)
  · intro k n named
    change told.nm k = some n at named
    change told.gave k = _
    rw [on n]
    cases moves with
    | quiet quiet nm gave =>
      rw [nm] at named
      rw [gave, given_quiet n quiet]; exact before.gave k n named
    | opened h call n' opens nm gave =>
      by_cases eq : k = h
      · rw [nm, put, ite_eq_left eq] at named
        cases named
        rw [gave, put, ite_eq_left eq, given_opens opens]
      · have other : n' ≠ n := by
          rintro rfl
          exact eq (apart' gone k h n' named (by rw [nm, put, ite_eq_left rfl]))
        rw [nm, put, ite_eq_right eq] at named
        rw [gave, put, ite_eq_right eq, given_opens_other opens other]; exact before.gave k n named
    | gone h quiet nm gave =>
      by_cases eq : k = h
      · rw [nm, put, ite_eq_left eq] at named; cases named
      · rw [nm, put, ite_eq_right eq] at named
        rw [gave, put, ite_eq_right eq, given_quiet n quiet]; exact before.gave k n named
    | sent h n' octets has sends nm gave =>
      rw [nm] at named
      by_cases eq : k = h
      · subst eq
        cases has.symm.trans named
        rw [gave, put, ite_eq_left rfl, given_sends sends, before.gave k _ named]
      · have other : n' ≠ n := by rintro rfl; exact eq (apart k h n' named has)
        rw [gave, put, ite_eq_right eq, given_sends_other sends other]; exact before.gave k n named

/-- No frame came to a program that got none. -/
theorem GotGaveOf.none_came {g : Program} {r more : Records} {step : Step} (gg : GotGaveOf g r)
    (frames : framesPassed more.linkEvents =
      (step.read.filter (·.length ≤ g.limit.val)).map .came ++ step.wrote.map .went)
    (none_ : g.got.map Prod.snd ++ step.read = []) : cameIn (r.and more).linkEvents = [] := by
  obtain ⟨none_, read⟩ := List.append_eq_nil_iff.mp none_
  change cameIn (r.linkEvents ++ more.linkEvents) = []
  rw [cameIn_append, cameIn_of_frames frames, read, List.filter_nil, List.append_nil]
  exact List.eq_nil_iff_forall_not_mem.mpr fun frame mem => by
    have := gg.got frame mem
    rw [none_] at this; cases this

#print axioms ProgramOf.names_apart
#print axioms GotGaveOf.step
#print axioms GotGaveOf.none_came

end StackAccept
