import StackProofs.Top.Accept.TcpCallsBridge

/-! # The calls of a program that open

`Tells.opens`: `connect` opens actively, to the remote it was given, `listen` and `accept` open passively, and no other call opens.
-/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

variable {o : Offsets} {s : Settings} {r more : Records} {g told : Program}

/-- `call` is no OPEN that gave a name. -/
private def NoOpen (call : UserCall) : Prop := ∀ asks nm, call ≠ .opened asks nm

private theorem AroundOpen.no_open {old new : Option fictionet_interface_streams.tcp.TcpName} {call : UserCall}
    (around : AroundOpen old new call) : NoOpen call := by
  rintro _ _ rfl; exact around

private theorem Refusals.no_open {calls : List UserCall} (refused : Refusals calls) : ∀ c ∈ calls, NoOpen c := by
  intro c inside _ _ is
  obtain ⟨_, _, rfl⟩ := refused c inside
  cases is

private theorem Ends.no_open {calls : List UserCall} {nm : Option fictionet_interface_streams.tcp.TcpName}
    (ends_ : Ends o s r calls nm .aborted) : ∀ c ∈ calls, NoOpen c := by
  unfold Ends at ends_
  split at ends_
  · exact ends_.no_open
  · rcases ends_ with rfl | ⟨refused, -⟩
    · simp [NoOpen]
    · exact refused.no_open

private theorem SendsOf.no_open {calls : List UserCall} {nm octets} (sends : SendsOf calls nm octets) :
    ∀ c ∈ calls, NoOpen c := by
  obtain ⟨_, rfl, -⟩ := sends; simp [NoOpen]

private theorem ReceivesOf.no_open {calls : List UserCall} {nm octets} (receives : ReceivesOf calls nm octets) :
    ∀ c ∈ calls, NoOpen c := by
  obtain ⟨_, rfl, -⟩ := receives; simp [NoOpen]

/-- `call` is `listen` or `accept`. -/
def Listens (call : ProgramCall) : Prop :=
  (∃ h at_ answer, call = .tcpListen h at_ answer) ∨ ∃ listener answer kept, call = .tcpAccept listener answer kept

private theorem OpensOnce.listens {calls : List UserCall} {old call nm at_ asks nm'} (once : OpensOnce calls old call nm)
    (listens : ListensAt at_ call) (opened : .opened asks nm' ∈ calls) : ∃ at_, ListensAt at_ asks :=
  ⟨at_, (once.eq_of_mem opened).1 ▸ listens⟩

private theorem NextRow.listens {calls : List UserCall} {listener kept asks nm} (next : NextRow calls g told s r listener kept)
    (opened : .opened asks nm ∈ calls) : ∃ at_, ListensAt at_ asks := by
  rcases next with ⟨-, refused, -⟩ | ⟨_, -, -, -, _, _, once, listens, -⟩
  · exact (refused.no_open _ opened _ _ rfl).elim
  · exact once.listens listens opened

/-- **Only `connect` opens actively, to the remote it was given, and only `listen` and `accept` open passively.** -/
theorem Tells.opens {step : Step} (tells : Tells o s r more g told step) {asks nm}
    (opened : .opened asks nm ∈ userCalls more.tcpEvents) :
    (∃ h remote from_ row la lp, step.call = .tcpConnect h remote from_ (.Ok ()) ∧
      asks = .OpenActive row la lp remote.address remote.port) ∨ Listens step.call ∧ ∃ at_, ListensAt at_ asks := by
  obtain ⟨tcp, -, -⟩ := tells
  have none_ (no : ∀ c ∈ userCalls more.tcpEvents, NoOpen c) {P : Prop} : P := (no _ opened _ _ rfl).elim
  generalize step.call = call at tcp ⊢
  cases call
  case tcpConnect _ _ _ answer =>
    rcases answer with ⟨⟨⟩⟩ | _
    · obtain ⟨-, _, _, _, _, once, -, -, ⟨_, rfl⟩, -⟩ := tcp
      exact .inl ⟨_, _, _, _, _, _, rfl, (once.eq_of_mem opened).1.symm⟩
    · exact none_ fun c inside => (tcp.1 c inside).no_open
  case tcpAccept listener answer _ =>
    refine .inr ⟨.inr ⟨_, _, _, rfl⟩, ?_⟩
    rcases answer with (_ | _) | _
    · obtain ⟨-, -, next⟩ := tcp
      split at next
      · exact next.listens opened
      · rcases next.2 with ⟨no, -⟩ | ⟨_, _, once, listens, -⟩
        · rw [no] at opened; cases opened
        · exact once.listens listens opened
    · exact tcp.2.2.2.1.listens opened
    · exact none_ fun c inside => (tcp.1 c inside).no_open
  case tcpListen _ _ answer =>
    refine .inr ⟨.inl ⟨_, _, _, rfl⟩, ?_⟩
    rcases answer with ⟨⟨⟩⟩ | _
    · obtain ⟨-, _, _, once, listens, -⟩ := tcp
      exact once.listens listens opened
    · exact none_ fun c inside => (tcp.1 c inside).no_open
  case other | routesApplied =>
    change userCalls more.tcpEvents = [] at tcp
    rw [tcp] at opened; cases opened
  all_goals
    refine none_ ?_
    rename_i answer
    cases answer <;> dsimp only [TellsTcp] at tcp <;>
      grind [NoOpen, → Refusals.no_open, → Ends.no_open, → SendsOf.no_open, → ReceivesOf.no_open]

end StackAccept
