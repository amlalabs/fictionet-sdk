import StackProofs.Acceptance.WholeStack

/-! # The calls of a trace, one after the other, make a replay

`StepsOf` reads a trace from its first call, and `Replay` grows at its last. A law for one call, from
a state that stands at what the program knows and at the records so far, gives the steps of the
whole trace and their replay. `Stands` is that standing; the law says it holds again after the call.

Nothing here says that a call has such a law: that is every other clause of the statement. -/

open fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The law of one call: its step, what came on record in it, what the program was told and TCP's
time after it, with every clause `Replay.next` asks of them, and the state stands again. -/
def CallReplays (o : Offsets) (s : Settings) {p : PublicProfile} (shows : Shows p)
    (Stands : p.State → Program → Records → Prop) : Prop :=
  ∀ {before after : p.State} (call : PublicCall p before after) {g : Program} {r : Records}, Stands before g r →
    ∃ step more told tcpNow, shows _ _ call step ∧ RecordsHold o s (r.and more) ∧
      CallShows o s g r more step tcpNow ∧ Tells o s (r.and more) more g told step ∧
      (sends step.call = true → PollDoes o s (told.after o s step (r.and more) more tcpNow) r more step) ∧
      Stands after (told.after o s step (r.and more) more tcpNow) (r.and more)

/-- A trace from a state that stands at a replay has its steps, and the replay goes on through them. -/
theorem Replay.through {o : Offsets} {s : Settings} {p : PublicProfile} {shows : Shows p}
    {Stands : p.State → Program → Records → Prop} (law : CallReplays o s shows Stands)
    {initial final : p.State} (calls : PublicTrace p initial final) {done : List Step} {g : Program} {r : Records}
    (before : Replay o s done g r) (stands : Stands initial g r) :
    ∃ steps last records, StepsOf shows calls steps ∧ Replay o s (done ++ steps) last records ∧
      Stands final last records := by
  induction calls generalizing done g r with
  | nil state => exact ⟨[], g, r, .nil state, by rw [List.append_nil]; exact before, stands⟩
  | cons call rest ih =>
    obtain ⟨step, more, told, tcpNow, shown, hold, callShows, tells, does, there⟩ := law call stands
    obtain ⟨steps, last, records, listed, replay, stood⟩ :=
      ih (Replay.next before step more told tcpNow hold callShows tells does) there
    exact ⟨step :: steps, last, records, .cons shown listed, by rw [List.append_cons]; exact replay, stood⟩

/-- The steps of a trace from the start are allowed, when the made state stands at nothing on record. -/
theorem Allowed.of_calls {o : Offsets} {s : Settings} {p : PublicProfile} {shows : Shows p}
    {Stands : p.State → Program → Records → Prop} (law : CallReplays o s shows Stands)
    {initial final : p.State} (calls : PublicTrace p initial final)
    (stands : Stands initial { limit := s.receiveLimit, now := s.started } {}) :
    ∃ steps, StepsOf shows calls steps ∧ Allowed o s steps := by
  obtain ⟨steps, last, records, listed, replay, _⟩ := Replay.through law calls .nil stands
  exact ⟨steps, listed, last, records, by simpa using replay⟩

#print axioms Replay.through
#print axioms Allowed.of_calls

end StackAccept
