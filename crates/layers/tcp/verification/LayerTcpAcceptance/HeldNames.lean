import LayerTcpAcceptance.SettleAnswers
import RfcFormTcpR3FourTuple
import RfcFormTcpHost.Facts1

/-! # A name the application holds is not denied

An OPEN returns a "local connection name" (RFC 9293 3.9.1.1), and the application holds it until it
gives it up. Till then a RECEIVE on it is answered by its connection, so that no octet and no end is
lost behind "connection does not exist". The form's clause `HostReceiveRefusedOk` says which names the
host may deny. Its old text (`oldText`) counts any later name of the row that the log has an event on,
also one that no OPEN returned; one timer event of the host's own then lets it deny a live connection.

To prove: `DeniesTheRest HostReceiveRefusedOk` and `ReleaseDenies`, the same of every log the release
theorem allows. That no call but RECEIVE is denied either is in `CallAnswers`. -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

section Clause

variable {Message : Type}

/-- An OPEN returned the name `nm`. -/
def Returned (pre : List (CallsEv Message)) (nm : Nat) : Prop :=
  ∃ x ∈ subLog nm (toHostLog pre), x.ev.isOpen = true

/-- The application holds `nm` after `pre`: an OPEN returned it, the application did not abort or
release it, and no later OPEN returned a name of its row. -/
def Holds (pre : List (CallsEv Message)) (nm : Nat) : Prop :=
  Returned pre nm ∧ ¬ RecordGivenUp (subLog nm (toHostLog pre)) ∧
    ∀ later, Returned pre later → nameRow later = nameRow nm → later ≤ nm

/-- Every RECEIVE the host refuses without asking a connection is told "connection does not exist",
and is on a name that was settled (`settled`) or that the application does not hold. -/
def Denials (log : List (CallsEv Message)) (settled : Nat → Nat → Prop) : Prop :=
  ∀ i t nm why, log[i]? = some (.hostRefused t (.call nm .receive) why) →
    why = .connectionDoesNotExist ∧ (settled i nm ∨ ¬ Holds (log.take i) nm)

end Clause

/-- At every point of the log each name with an event was returned by an OPEN or given up. -/
def AllReturned {Message : Type} (log : List (CallsEv Message)) : Prop :=
  ∀ i, ∀ nm ∈ names (toHostLog (log.take i)),
    Returned (log.take i) nm ∨ RecordGivenUp (subLog nm (toHostLog (log.take i)))

/-- The clause `text` of the form says no less than `Denials`, on every log. It says no more where each
name was returned; it may forbid to deny a name that has events though no OPEN returned it. -/
def DeniesTheRest
    (text : ∀ {Message : Type}, List (CallsEv Message) → (Nat → Nat → Prop) → Prop) : Prop :=
  ∀ {Message : Type} (log : List (CallsEv Message)) (settled : Nat → Nat → Prop),
    (text log settled → Denials log settled) ∧
      (AllReturned log → Denials log settled → text log settled)

/-- Every log the release theorem allows denies no name the application holds. -/
def ReleaseDenies : Prop :=
  ∀ (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (deviceMtu : U32) (l : List TcpSettleEv),
    (settleForm config key cookieKey deviceMtu).Allowed l → Denials (project l) (SettledBefore l)

/-! ## The old text -/

/-- The clause as it was: it counts names that no OPEN returned, so a live name could be denied. -/
def oldText {Message : Type} (log : List (CallsEv Message)) (settled : Nat → Nat → Prop) : Prop :=
  ∀ i t nm why, log[i]? = some (.hostRefused t (.call nm .receive) why) →
    why = .connectionDoesNotExist ∧
      (settled i nm ∨ (nm ∈ names (toHostLog (log.take i)) →
        RecordGivenUp (subLog nm (toHostLog (log.take i))) ∨
          ∃ nm' ∈ names (toHostLog (log.take i)), nameRow nm' = nameRow nm ∧ nm < nm'))

open R3Witnesses

/-- Two OPENs of one row, which returned the names 1 and 2; both sent their SYN. -/
private def opened : List (CallsEv Unit) := r3c9PosLog.map .host

/-- A retransmission timer of the name 3 of the row, which no OPEN returned. -/
private def unopened : CallsEv Unit := .host (.conn 3 ⟨none, none, .entry (.timerExpired 3)⟩)

/-- A host that denies `nm` after `pre`. -/
private def denied (pre : List (CallsEv Unit)) (nm : Nat) : List (CallsEv Unit) :=
  pre ++ [.hostRefused 3 (.call nm .receive) .connectionDoesNotExist]

private def never : Nat → Nat → Prop := fun _ _ => False

private theorem returned_two (pre : List (CallsEv Unit)) : Returned (opened ++ pre) 2 :=
  ⟨evOpenActive p2 2, by simp [opened, r3c9PosLog, toHostLog, subLog], rfl⟩

/-- What denying `nm` at the end of `pre` asks for. -/
private theorem denied_last {pre : List (CallsEv Unit)} {nm : Nat} {settled : Nat → Nat → Prop}
    (ok : Denials (denied pre nm) settled) : settled pre.length nm ∨ ¬ Holds pre nm := by
  have last := (ok pre.length 3 nm .connectionDoesNotExist (by simp [denied])).2
  rwa [denied, List.take_left] at last

private theorem holds_two {more : List (CallsEv Unit)} (quiet : more = [] ∨ more = [unopened]) :
    Holds (opened ++ more) 2 := by
  refine ⟨returned_two _, ?_, ?_⟩
  · rintro ⟨before, x, after, split, ⟨e, is, gives⟩, -⟩
    have inside : x ∈ subLog 2 (toHostLog (opened ++ more)) := by rw [split]; simp
    rcases quiet with rfl | rfl <;>
      simp only [opened, unopened, r3c9PosLog, toHostLog, subLog, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.append_nil] at inside <;>
      fin_cases inside <;> cases is <;> cases gives
  · rintro later ⟨x, inside, opens⟩ -
    by_contra above
    have big : 2 < later := by omega
    have one : ¬ 1 = later := by omega
    have two : ¬ 2 = later := by omega
    rcases quiet with rfl | rfl <;>
      simp [opened, unopened, r3c9PosLog, toHostLog, subLog, one, two] at inside
    obtain ⟨-, rfl⟩ := inside
    cases opens

/-- The live name 2 is denied: refused, also after the event on a name no OPEN returned. -/
theorem live_name_denied_refused :
    ¬ Denials (denied opened 2) never ∧ ¬ Denials (denied (opened ++ [unopened]) 2) never := by
  constructor <;> intro ok <;> rcases denied_last ok with no | no
  · exact no
  · exact no (by simpa using holds_two (.inl rfl))
  · exact no
  · exact no (holds_two (.inr rfl))

/-- The old text lets a host deny the live name 2, so it does not meet the statement. -/
theorem old_text_refused : ¬ DeniesTheRest oldText := by
  intro claim
  refine live_name_denied_refused.2 ((claim (denied (opened ++ [unopened]) 2) never).1 ?_)
  intro i t nm why found
  match i with
  | 0 | 1 | 2 | 3 | 4 => cases found
  | 5 =>
    cases found
    exact ⟨rfl, .inr fun _ => .inr ⟨3, by decide, rfl, by decide⟩⟩
  | i + 6 => cases found

/-- A text that forbids every denial. -/
def noDenials {Message : Type} (log : List (CallsEv Message)) (_ : Nat → Nat → Prop) : Prop :=
  ∀ (i t nm : Nat) (why : CallError), log[i]? ≠ some (.hostRefused t (.call nm .receive) why)

/-- It is not the statement either: a name that never was may be denied. -/
theorem no_denials_refused : ¬ DeniesTheRest noDenials := by
  intro claim
  refine (claim (denied ([] : List (CallsEv Unit)) 7) never).2 ?_ ?_ 0 3 7 .connectionDoesNotExist rfl
  · intro i nm inside
    match i with
    | 0 => cases inside
    | i + 1 => simp [denied, toHostLog, names] at inside
  intro i t nm why found
  match i with
  | 0 => cases found; exact ⟨rfl, .inr fun ⟨⟨_, inside, _⟩, _⟩ => nomatch inside⟩
  | i + 1 => cases found

/-! ## The denials that are right -/

private theorem denied_ok {nm : Nat} {settled : Nat → Nat → Prop}
    (right : settled 4 nm ∨ ¬ Holds opened nm) : Denials (denied opened nm) settled := by
  intro i t nm' why found
  match i with
  | 0 | 1 | 2 | 3 => cases found
  | 4 => cases found; exact ⟨rfl, right⟩
  | i + 5 => cases found

/-- A name no OPEN returned, one whose row the application opened again, and one that was settled. -/
theorem right_denials : Denials (denied opened 7) never ∧ Denials (denied opened 1) never ∧
    Denials (denied opened 2) (fun i nm => i = 4 ∧ nm = 2) := by
  refine ⟨denied_ok (.inr ?_), denied_ok (.inr ?_), denied_ok (.inl ⟨rfl, rfl⟩)⟩
  · rintro ⟨⟨_, inside, _⟩, -⟩
    simp [opened, r3c9PosLog, toHostLog, subLog] at inside
  · intro held
    exact absurd (held.2.2 2 (by simpa using returned_two []) rfl) (by decide)

/-- The application releases 2; then 2 may be denied. -/
theorem released_name_denied :
    Denials (denied (opened ++ [.release 3 2 true]) 2) never := by
  intro i t nm why found
  match i with
  | 0 | 1 | 2 | 3 | 4 => cases found
  | 5 =>
    cases found
    refine ⟨rfl, .inr fun held => held.2.1 ?_⟩
    exact ⟨[evOpenActive p2 2, evSyn2], ⟨none, none, .entry (.user 3 .release)⟩,
      [⟨none, none, .entry (.user 3 .close)⟩], rfl, ⟨_, rfl, rfl⟩, fun y member => by
        obtain rfl := List.mem_singleton.mp member; rfl⟩
  | i + 6 => cases found

end TcpLayerAcceptance
