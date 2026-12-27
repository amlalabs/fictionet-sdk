import StackProofs.Acceptance.Tells

/-! # What a call sets on a dial whose answer the program knows

Nothing: new options take the answer away (`Program.answered`), and the SETs around an OPEN are on its own connection. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

variable {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step}

/-- The limits stay, or one handle got a limit and lost its answer. -/
private def LimitMoved (g told : Program) : Prop :=
  told.timeout = g.timeout ∨ ∃ h limit, told.timeout = put g.timeout h limit ∧ told.answered = put g.answered h none

private theorem limit_moved (tells : Tells o s r more g told step) : LimitMoved g told := by
  obtain ⟨tt, tu, ti⟩ := tells
  have relisted {before row listener} (again : Relisted (userCalls more.tcpEvents) before told r row listener) :
      LimitMoved before told := by
    obtain ⟨_, _, -, -, rfl, -⟩ := again
    exact .inr ⟨_, _, rfl, rfl⟩
  generalize step.call = call at tt tu ti
  cases call <;> try exact (ti rfl) ▸ .inl rfl
  case tcpAccept listener answer kept =>
    rcases answer with (_ | _) | _ <;> grind [TellsTcp, NextRow, LimitMoved]
  case tcpClose h answer => cases answer <;> grind [TellsTcp, Program.ending, LimitMoved]
  all_goals
    rename_i answer
    rcases answer with answer | answer
    all_goals
      simp only [TellsTcp, TellsUdp] at tt tu
      grind [Program.opened, Program.withoutTcp, Program.withoutUdp, Program.ending, LimitMoved]

theorem Tells.known_timeout (tells : Tells o s r more g told step) {h : sockets.TcpHandle} {window : Nat}
    (answered : told.answered h = some window) : told.timeout h = g.timeout h := by
  obtain same | ⟨k, limit, set, gone⟩ := limit_moved tells
  · rw [same]
  · rw [gone] at answered
    rw [set]
    grind [put]

/-- A SET is on a connection that the call opened, or on one of a socket of which no answer is known. -/
theorem Tells.set_unknown (tells : Tells o s r more g told step) {nm : fictionet_interface_streams.tcp.TcpName}
    {setting : fictionet_interface_streams.tcp.TcpSetting} (set : .set nm setting ∈ userCalls more.tcpEvents) :
    (∃ call, .opened call nm ∈ userCalls more.tcpEvents) ∨ ∃ h, g.nm h = some nm ∧ told.answered h = none := by
  obtain ⟨tt, tu, ti⟩ := tells
  generalize userCalls more.tcpEvents = calls at *
  have none_ {old} : ¬ ∀ c ∈ calls, AroundOpen old none c := fun all => nomatch all _ set
  have ends {some_ nm'} (set : .set nm setting ∈ some_) : ¬ Ends o s r some_ nm' .aborted := by
    cases nm' <;> grind [Ends, Refusals]
  have opened {old call nm'} (once : OpensOnce calls old call nm') : ∃ call, .opened call nm ∈ calls := by
    obtain ⟨before, after, rfl, all⟩ := once
    have : nm' = nm := Option.some.inj (show AroundOpen old (some nm') (.set nm setting) from all _ (by simpa using set))
    exact ⟨call, by simp [this]⟩
  have relisted {before row listener} (again : Relisted calls before told r row listener) :
      ∃ call, .opened call nm ∈ calls := by
    obtain ⟨_, _, once, -⟩ := again
    exact opened once
  generalize step.call = call at tt tu ti
  cases call <;> try exact absurd set (by simp only [TellsTcp] at tt; simp [tt])
  case tcpAccept listener answer kept =>
    rcases answer with (_ | _) | _ <;> first | exact absurd tt.1 none_ | grind [TellsTcp, NextRow, Refusals]
  case tcpClose h answer => cases answer <;> grind [TellsTcp, Refusals]
  case tcpOptions h asked answer =>
    rcases answer with _ | _
    · obtain ⟨-, rfl, -, sets, -⟩ := tt
      rcases sets _ set with ⟨_, _, ⟨rfl, rfl⟩, named⟩ | ⟨_, _, no⟩
      · exact .inr ⟨h, named, by simp [put]⟩
      · cases no
    · exact absurd set (by simp [tt.1])
  all_goals
    rename_i answer
    rcases answer with answer | answer
    all_goals
      simp only [TellsTcp] at tt
      first | exact absurd tt.1 none_ | grind [Refusals, SendsOf, ReceivesOf]

end StackAccept
