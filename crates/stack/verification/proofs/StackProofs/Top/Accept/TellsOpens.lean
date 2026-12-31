import StackProofs.Top.Accept.TcpCallsBridge
import StackProofs.Top.Accept.TellsOne

/-! # The calls of a program that open

`Tells.opens`: `connect` opens actively, to the remote it was given, `listen` and `accept` open passively, on the end they were
given, and no other call opens.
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

private theorem OpensOnce.listens {calls : List UserCall} {old call nm at_ asks nm'} (once : OpensOnce calls old call nm)
    (listens : ListensAt at_ call) (opened : .opened asks nm' ∈ calls) : ListensAt at_ asks :=
  (once.eq_of_mem opened).1 ▸ listens

/-- Of the calls on one socket, only `connect` opens actively, to the remote it was given, and only `listen` passively, on the end
it was given. -/
theorem TellsTcp.opens {step : Step} {calls : List UserCall} {call : ProgramCall} (tcp : TellsTcp o s r step calls g told call)
    {asks nm} (opened : .opened asks nm ∈ calls) :
    (∃ h remote from_ row la lp, call = .tcpConnect h remote from_ (.Ok ()) ∧
      asks = .OpenActive row la lp remote.address remote.port) ∨
      ∃ h at_, call = .tcpListen h at_ (.Ok ()) ∧ ListensAt at_ asks := by
  have none_ (no : ∀ c ∈ calls, NoOpen c) {P : Prop} : P := (no _ opened _ _ rfl).elim
  cases call
  case tcpConnect _ _ _ answer =>
    rcases answer with ⟨⟨⟩⟩ | _
    · obtain ⟨-, _, _, _, _, once, -, -, -, ⟨_, rfl⟩, -⟩ := tcp
      exact .inl ⟨_, _, _, _, _, _, rfl, (once.eq_of_mem opened).1.symm⟩
    · exact none_ fun c inside => (tcp.1 c inside).no_open
  case tcpListen _ _ answer =>
    rcases answer with ⟨⟨⟩⟩ | _
    · obtain ⟨-, _, _, once, listens, -⟩ := tcp
      exact .inr ⟨_, _, rfl, once.listens listens opened⟩
    · exact none_ fun c inside => (tcp.1 c inside).no_open
  case other | routesApplied | listenerOpen | tcpAccept | listenerClose | listenerOptions =>
    change calls = [] at tcp
    rw [tcp] at opened; cases opened
  all_goals
    refine none_ ?_
    rename_i answer
    cases answer <;> dsimp only [TellsTcp] at tcp <;>
      grind [NoOpen, → Refusals.no_open, → Ends.no_open, → SendsOf.no_open, → ReceivesOf.no_open]

theorem Fills.opens_there {step : Step} {calls : List UserCall} {g' : Program} {listener kept : sockets.listener.Listening}
    (fills : Fills o s r step calls g listener g' kept) {asks nm} (opened : .opened asks nm ∈ calls) :
    ListensAt listener.«local» asks := by
  induction fills with
  | whole | place | names => cases opened
  | socket _ _ _ options listen _ ih =>
    rcases List.mem_append.mp opened with now_ | later
    · rcases List.mem_append.mp now_ with set | here
      · obtain ⟨_, _, _, _, _, _, ⟨⟩, -⟩ | ⟨_, _, ⟨⟩, -⟩ := TellsTcp.opens options set
      · obtain ⟨_, _, _, _, _, _, ⟨⟩, -⟩ | ⟨_, _, ⟨⟩, at_⟩ := TellsTcp.opens listen here
        exact at_
    · exact ih later

theorem PassesOver.opens_there {step : Step} {calls : List UserCall} {now : Records} {at_ : sockets.ListenEndpoint}
    {left : Program} {list : List sockets.TcpHandle} {ready : Bool}
    (passes : PassesOver o s r step now at_ calls g list left ready) {asks nm} (opened : .opened asks nm ∈ calls) :
    ListensAt at_ asks := by
  induction passes with
  | none => cases opened
  | waits _ _ _ ih => exact ih opened
  | again _ _ listen _ ih =>
    rcases List.mem_append.mp opened with here | later
    · obtain ⟨_, _, _, _, _, _, ⟨⟩, -⟩ | ⟨_, _, ⟨⟩, at_⟩ := TellsTcp.opens listen here
      exact at_
    · exact ih later

theorem GivesUp.opens_nothing {step : Step} {gently : Bool} {now : Records} {calls : List UserCall}
    {list : List sockets.TcpHandle} {left : Program} {answer}
    (gives : GivesUp o s r step gently now calls g list left answer) {asks nm} : .opened asks nm ∉ calls := by
  intro opened
  induction gives with
  | all | unknown => cases opened
  | release _ gives _ ih | remove _ gives _ ih =>
    rcases List.mem_append.mp opened with here | later
    · obtain ⟨_, _, _, _, _, _, ⟨⟩, -⟩ | ⟨_, _, ⟨⟩, -⟩ := TellsTcp.opens gives here
    · exact ih later

theorem SetsAll.opens_nothing {step : Step} {asked : sockets.tcp.TcpOptions} {calls : List UserCall}
    {list : List sockets.TcpHandle} {left : Program} {answer}
    (sets : SetsAll o s r step asked calls g list left answer) {asks nm} : .opened asks nm ∉ calls := by
  intro opened
  induction sets with
  | all | refused => cases opened
  | one sets _ ih =>
    rcases List.mem_append.mp opened with here | later
    · obtain ⟨_, _, _, _, _, _, ⟨⟩, -⟩ | ⟨_, _, ⟨⟩, -⟩ := TellsTcp.opens sets here
    · exact ih later

/-- `call` waits for connections on `at_`. -/
def ListensOn (at_ : sockets.ListenEndpoint) : ProgramCall → Prop
  | .tcpListen _ on _ | .listenerOpen on .. => on = at_
  | .tcpAccept listener .. => listener.«local» = at_
  | _ => False

/-- **Only `connect` opens actively, to the remote it was given, and only `listen` and `accept` open passively, on the end they were
given.** -/
theorem Tells.opens {step : Step} (tells : Tells o s r more g told step) {asks nm}
    (opened : .opened asks nm ∈ userCalls more.tcpEvents) :
    (∃ h remote from_ row la lp, step.call = .tcpConnect h remote from_ (.Ok ()) ∧
      asks = .OpenActive row la lp remote.address remote.port) ∨ ∃ at_, ListensOn at_ step.call ∧ ListensAt at_ asks := by
  cases on : onListener step.call with
  | false =>
    exact (TellsTcp.opens (tells.1.one on).1 opened).imp_right fun ⟨_, _, is, at_⟩ => ⟨_, is ▸ rfl, at_⟩
  | true =>
  have tcp := tells.1.1
  generalize step.call = call at tcp on ⊢
  cases call
  case tcpAccept listener answer _ =>
    obtain ⟨_, _, _, _, _, _, -, is, passes, last⟩ := tcp
    refine .inr ⟨_, rfl, ?_⟩
    rcases List.mem_append.mp (is ▸ opened) with first | later
    · exact passes.opens_there first
    · rcases answer with (_ | _) | (_ | _)
      · exact Fills.opens_there last.2.2 later
      · obtain ⟨-, -, -, _, -, fills⟩ := last
        exact fills.opens_there later
      all_goals simp [last.2.1, last.2.2.1] at later
  case listenerOpen answer =>
    refine .inr ⟨_, rfl, ?_⟩
    rcases answer with _ | (_ | _ | _)
    · exact Fills.opens_there tcp.2.2.2 opened
    · obtain ⟨-, -, _, _, _, _, is, fills, -, -, gives⟩ := tcp
      rcases List.mem_append.mp (is ▸ opened) with first | later
      · exact fills.opens_there first
      · exact (gives.opens_nothing later).elim
    all_goals rw [tcp.2.1] at opened; cases opened
  case listenerClose => exact (GivesUp.opens_nothing tcp opened).elim
  case listenerOptions => exact (SetsAll.opens_nothing tcp.1 opened).elim
  all_goals cases on

end StackAccept
