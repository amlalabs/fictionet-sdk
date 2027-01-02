import RfcFormTcpCalls.LastRules
import RfcFormTcpHeldEveryReading
import RfcFormTcpHost.Facts1
import RfcFormTcpUniqOwnExt
import RfcFormTcpReading
import LayerRfc.Calls

/-! # The names a log gives, and what gives them up

What the rule on a refused RECEIVE (`HostCalls.NameGivenUp`, read over the names an OPEN gave as `NameGone`) reads of a log, over the
events a step adds: a name is given only by an answer that names it, and a name given up
stays given up until an OPEN gives it again. -/

open Aeneas Aeneas.Std Result
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopJoin

section log

variable {Message : Type}

/-- `HostCalls.NameGivenUp` over the names an OPEN gave. -/
def NameGone (pre : List (CallsEv Message)) (nm : Nat) : Prop :=
  NameGiven pre nm → RecordGivenUp (subLog nm (toHostLog pre)) ∨
    ∃ nm', NameGiven pre nm' ∧ nameRow nm' = nameRow nm ∧ nm < nm'

/-- What an event of the log puts on the host's record is there. -/
theorem _root_.TcpTop.toHostLog_mem {log : List (CallsEv Message)} {e : CallsEv Message} {x : HostEv Message}
    (there : e ∈ log) (gives : x ∈ toHostLog [e]) : x ∈ toHostLog log := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem there
  rw [← List.singleton_append, toHostLog_append, toHostLog_append]
  exact List.mem_append_right _ (List.mem_append_left _ gives)

variable {l es : List (CallsEv Message)} {nm : Nat}

theorem subLog_hostLog_append (nm : Nat) (l es : List (CallsEv Message)) :
    subLog nm (toHostLog (l ++ es)) = subLog nm (toHostLog l) ++ subLog nm (toHostLog es) := by
  rw [toHostLog_append, Uniq.subLog_append]

theorem nameGiven_append : NameGiven (l ++ es) nm ↔ NameGiven l nm ∨ NameGiven es nm := by
  simp only [NameGiven, subLog_hostLog_append, List.mem_append, or_and_right, exists_or]

theorem not_nameGiven_nil : ¬ NameGiven ([] : List (CallsEv Message)) nm := by
  rintro ⟨_, member, _⟩
  cases member

theorem recordGivenUp_append (gone : RecordGivenUp (subLog nm (toHostLog l)))
    (quiet : ¬ NameGiven es nm) : RecordGivenUp (subLog nm (toHostLog (l ++ es))) := by
  obtain ⟨before, x, after, split, discards, closed⟩ := gone
  refine ⟨before, x, after ++ subLog nm (toHostLog es), ?_, discards, fun y member => ?_⟩
  · rw [subLog_hostLog_append, split, List.append_assoc, List.cons_append]
  · rcases List.mem_append.mp member with old | new
    · exact closed y old
    · cases opened : y.ev.isOpen with
      | false => rfl
      | true => exact (quiet ⟨y, new, opened⟩).elim

/-- A name given up stays given up while no OPEN gives it. -/
theorem nameGone_append (gone : NameGone l nm) (quiet : ¬ NameGiven es nm) :
    NameGone (l ++ es) nm := by
  intro given
  rcases gone ((nameGiven_append.mp given).resolve_right quiet) with record | ⟨later, named, row, after⟩
  · exact .inl (recordGivenUp_append record quiet)
  · exact .inr ⟨later, nameGiven_append.mpr (.inl named), row, after⟩

/-- An event the application gives the record up with, and no OPEN of it beside. -/
theorem recordGivenUp_of_mem {x : Tagged Message} (member : x ∈ subLog nm (toHostLog es))
    (discards : ∃ e, x.ev = .entry e ∧ Entry.discards e = true) (quiet : ¬ NameGiven es nm) :
    RecordGivenUp (subLog nm (toHostLog (l ++ es))) := by
  obtain ⟨before, after, split⟩ := List.append_of_mem member
  refine ⟨subLog nm (toHostLog l) ++ before, x, after, ?_, discards, fun y later => ?_⟩
  · rw [subLog_hostLog_append, split, List.append_assoc]
  · cases opened : y.ev.isOpen with
    | false => rfl
    | true => exact (quiet ⟨y, by rw [split]; simp [later], opened⟩).elim

theorem mem_subLog_hostLog {x : Tagged Message} (member : x ∈ subLog nm (toHostLog es)) :
    ∃ e ∈ es, x ∈ subLog nm (toHostLog [e]) := by
  induction es with
  | nil => cases member
  | cons e rest ih =>
    rw [show e :: rest = [e] ++ rest from rfl, subLog_hostLog_append] at member
    rcases List.mem_append.mp member with head | tail
    · exact ⟨e, List.mem_cons_self .., head⟩
    · obtain ⟨found, inside, at_⟩ := ih tail
      exact ⟨found, List.mem_cons_of_mem _ inside, at_⟩

/-- An OPEN of a record is an event of its own. -/
theorem host_of_open {x : Tagged Message} (member : x ∈ subLog nm (toHostLog es)) (opened : x.ev.isOpen = true) :
    .host (.conn nm x) ∈ es := by
  obtain ⟨e, inside, at_⟩ := mem_subLog_hostLog member
  suffices same : e = .host (.conn nm x) from same ▸ inside
  cases e with
  | host he =>
    cases he with
    | conn n y =>
      simp only [toHostLog, subLog] at at_
      split at at_
      · rename_i same
        rw [List.mem_singleton.mp at_, same]
      · cases at_
    | _ => simp [toHostLog, subLog] at at_
  | release t n closes =>
    cases closes <;> simp only [toHostLog, subLog, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      List.cons_append] at at_ <;> split at at_ <;> simp_all [Ev.isOpen]
    rcases at_ with rfl | rfl <;> cases opened
  | pathLimited n pair t limit tx more lost =>
    cases lost <;> simp only [toHostLog, subLog, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      List.cons_append] at at_ <;> split at at_ <;> simp_all [Ev.isOpen]
    all_goals rcases at_ with rfl | rfl | rfl <;> cases opened
  | unsentSeg _ _ _ _ _ lost =>
    cases lost
    · cases at_
    · simp only [toHostLog, subLog, ↓reduceIte, List.cons_append, List.nil_append] at at_
      split at at_ <;> simp_all [Ev.isOpen]
  | _ =>
    simp only [toHostLog, subLog] at at_
    first
      | cases at_
      | (split at at_ <;> simp_all [Ev.isOpen]; done)
      | (split at at_
         · simp only [List.mem_cons, List.not_mem_nil, or_false] at at_
           rcases at_ with rfl | rfl | rfl <;> cases opened
         · cases at_)

/-- A name is given with the answer that names it. -/
theorem named_of_nameGiven (given : NameGiven es nm) : Up.named nm ∈ es.flatMap CallsEv.up := by
  obtain ⟨x, member, opened⟩ := given
  exact List.mem_flatMap.mpr ⟨_, host_of_open member opened, by simp [CallsEv.up, HostEv.up, Tagged.up, opened]⟩

/-- The answer that names a connection gives the name. -/
theorem nameGiven_of_named (named : Up.named nm ∈ es.flatMap CallsEv.up) : NameGiven es nm := by
  obtain ⟨e, inside, at_⟩ := List.mem_flatMap.mp named
  have one : NameGiven [e] nm := by
    cases e with
    | host he =>
      cases he with
      | conn n x =>
        simp only [CallsEv.up, HostEv.up, Tagged.up, List.mem_append, List.mem_map] at at_
        rcases at_ with opens | ⟨_, _, same⟩
        · split at opens
          · rename_i opened
            obtain rfl := Up.named.inj (List.mem_singleton.mp opens)
            exact ⟨x, by simp [toHostLog, subLog], opened⟩
          · cases opens
        · cases same
      | refused _ _ _ _ => simp [CallsEv.up, HostEv.up] at at_
      | _ => cases at_
    | hostRefused _ ask _ => cases ask <;> simp [CallsEv.up] at at_
    | _ => simp [CallsEv.up] at at_
  obtain ⟨before, after, rfl⟩ := List.append_of_mem inside
  rw [show e :: after = [e] ++ after from rfl]
  exact nameGiven_append.mpr (.inr (nameGiven_append.mpr (.inl one)))

theorem mem_names_of_nameGiven (given : NameGiven l nm) : nm ∈ names (toHostLog l) := by
  obtain ⟨x, member, _⟩ := given
  exact mem_names_of_conn_mem (Uniq.mem_subLog member)

/-- What the program asks is an OPEN. -/
def asksOpen : Above → Bool
  | .opens _ (.openActive ..) | .opens _ (.openPassive _) => true
  | .call _ (.openActive ..) | .call _ (.openPassive _) => true
  | _ => false

/-- A name is given to an OPEN the program made. -/
theorem asked_of_nameGiven (given : NameGiven es nm) : ∃ a ∈ es.flatMap CallsEv.above, asksOpen a = true := by
  obtain ⟨⟨pair, opens, ev⟩, member, opened⟩ := given
  have here := host_of_open member opened
  suffices one : ∃ a ∈ Tagged.above nm ⟨pair, opens, ev⟩, asksOpen a = true from
    one.imp fun _ ⟨asks, is⟩ => ⟨List.mem_flatMap.mpr ⟨_, here, asks⟩, is⟩
  cases ev with
  | entry y =>
    cases y with
    | user t c =>
      cases c <;> first
        | (cases opens <;> simp [Tagged.above, TcpProtoSpec.Ev.above, UserCall.toAsk, asksOpen]; done)
        | cases opened
    | _ => cases opened
  | _ => cases opened

/-- A connection is given up by a call of the program, unless it ended for want of resources. -/
theorem asked_of_givenUp (gone : RecordGivenUp (subLog nm (toHostLog es)))
    (unreclaimed : ∀ x t, .conn nm x ∈ toHostLog es → x.ev ≠ .entry (.reclaimed t)) :
    ∃ a, a ∈ es.flatMap CallsEv.above := by
  obtain ⟨before, ⟨pair, opens, ev⟩, after, split, ⟨y, rfl, discards⟩, -⟩ := gone
  have member : (⟨pair, opens, .entry y⟩ : Tagged Message) ∈ subLog nm (toHostLog es) := by simp [split]
  obtain ⟨e, inside, at_⟩ := mem_subLog_hostLog member
  suffices some_ : ∃ a, a ∈ CallsEv.above e from some_.imp fun _ asks => List.mem_flatMap.mpr ⟨e, inside, asks⟩
  cases y with
  | reclaimed t => exact (unreclaimed _ t (Uniq.mem_subLog member) rfl).elim
  | user t c =>
    have here := Uniq.mem_subLog at_
    cases e with
    | host e =>
      obtain rfl := List.mem_singleton.mp here
      cases opens <;> exact ⟨_, .head _⟩
    | abortOwe | release => exact ⟨_, .head _⟩
    | _ => simp [toHostLog] at here
  | _ => cases discards

/-- A RELEASE the program makes and that is not refused is on the record. -/
theorem released_of_above (asked : Above.call nm .release ∈ es.flatMap CallsEv.above)
    (taken : ∀ n why, Up.user n (.refused why) ∉ es.flatMap CallsEv.up) :
    ∃ x ∈ subLog nm (toHostLog es), ∃ t, x.ev = .entry (.user t .release) := by
  obtain ⟨e, inside, at_⟩ := List.mem_flatMap.mp asked
  have unrefused : ∀ n why, Up.user n (.refused why) ∉ CallsEv.up e :=
    fun n why member => taken n why (List.mem_flatMap.mpr ⟨e, inside, member⟩)
  suffices one : ∃ x ∈ subLog nm (toHostLog [e]), ∃ t, x.ev = .entry (.user t .release) by
    obtain ⟨x, member, gone⟩ := one
    obtain ⟨before, after, rfl⟩ := List.append_of_mem inside
    refine ⟨x, ?_, gone⟩
    rw [show e :: after = [e] ++ after from rfl, subLog_hostLog_append, subLog_hostLog_append]
    exact List.mem_append_right _ (List.mem_append_left _ member)
  cases e with
  | host he =>
    cases he with
    | conn n x =>
      obtain ⟨pair, opens, ev⟩ := x
      simp only [CallsEv.above, HostEv.above, Tagged.above, List.mem_map] at at_
      obtain ⟨ask, member, same⟩ := at_
      cases opens with
      | some o => cases same
      | none =>
        injection same with sameName sameAsk
        subst sameName sameAsk
        cases ev with
        | entry y =>
          cases y with
          | user t c =>
            obtain asks := List.mem_singleton.mp member
            cases c <;> try cases asks
            exact ⟨⟨pair, none, .entry (.user t .release)⟩, by simp [toHostLog, subLog], t, rfl⟩
          | refused t c why =>
            exact (unrefused n why (by
              simp [CallsEv.up, HostEv.up, Tagged.up, TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen])).elim
          | _ => cases member
        | _ => cases member
    | refused t w la why => simp [CallsEv.above, HostEv.above] at at_
    | _ => cases at_
  | release t n closes =>
    obtain rfl : nm = n := by simpa [CallsEv.above] using at_
    exact ⟨⟨none, none, .entry (.user t .release)⟩, by simp [toHostLog, subLog], t, rfl⟩
  | hostRefused t ask why =>
    obtain rfl := List.mem_singleton.mp at_
    exact (unrefused nm why (List.mem_singleton.mpr rfl)).elim
  | _ => simp [CallsEv.above] at at_

/-- What gives a record up is an ABORT or a RELEASE the program made and that was taken, or the host's
abort for resources. -/
theorem called_of_discards {x : Tagged Message} (member : x ∈ subLog nm (toHostLog es)) {y : Entry Message}
    (is : x.ev = .entry y) (gives : Entry.discards y = true) (kept : ∀ t, y ≠ .reclaimed t) :
    Up.user nm .taken ∈ es.flatMap CallsEv.up ∧ ∃ t c, y = .user t c ∧ (c = .abort ∨ c = .release) ∧
      (Above.call nm c.toAsk ∈ es.flatMap CallsEv.above ∨
        ∃ o, Above.opens o c.toAsk ∈ es.flatMap CallsEv.above) := by
  obtain ⟨e, inside, at_⟩ := mem_subLog_hostLog member
  suffices one : Up.user nm .taken ∈ CallsEv.up e ∧ ∃ t c, y = .user t c ∧ (c = .abort ∨ c = .release) ∧
      (Above.call nm c.toAsk ∈ CallsEv.above e ∨ ∃ o, Above.opens o c.toAsk ∈ CallsEv.above e) by
    obtain ⟨up, t, c, same, which, asked⟩ := one
    exact ⟨List.mem_flatMap.mpr ⟨e, inside, up⟩, t, c, same, which,
      asked.imp (fun a => List.mem_flatMap.mpr ⟨e, inside, a⟩)
        fun ⟨o, a⟩ => ⟨o, List.mem_flatMap.mpr ⟨e, inside, a⟩⟩⟩
  obtain ⟨pair, opens, ev⟩ := x
  obtain rfl : ev = .entry y := is
  obtain ⟨t, c, rfl, which⟩ : ∃ t c, y = .user t c ∧ (c = .abort ∨ c = .release) := by
    cases y with
    | user t c => cases c <;> first | (cases gives; done) | exact ⟨t, _, rfl, by simp⟩
    | reclaimed t => exact (kept t rfl).elim
    | _ => cases gives
  cases e with
  | host he =>
    cases he with
    | conn n z =>
      simp only [toHostLog, subLog] at at_
      split at at_
      · rename_i same
        obtain rfl := List.mem_singleton.mp at_
        subst same
        refine ⟨?_, t, c, rfl, which, ?_⟩
        · rcases which with rfl | rfl <;> simp [CallsEv.up, HostEv.up, Tagged.up, TcpProtoSpec.Ev.up, Ev.isOpen]
        · cases opens <;> simp [CallsEv.above, HostEv.above, Tagged.above, TcpProtoSpec.Ev.above]
      · cases at_
    | _ => simp [toHostLog, subLog] at at_
  | release t' n closes =>
    obtain rfl : n = nm := by
      by_contra other
      cases closes <;> simp [toHostLog, subLog, other] at at_
    refine ⟨by simp [CallsEv.up], t, c, rfl, which, .inl ?_⟩
    rcases which with rfl | rfl
    · cases closes <;> simp [toHostLog, subLog] at at_
    · simp [CallsEv.above, UserCall.toAsk]
  | abortOwe t' n p tx more =>
    obtain rfl : n = nm := by
      by_contra other
      simp [toHostLog, subLog, other] at at_
    refine ⟨by simp [CallsEv.up], t, c, rfl, which, .inl ?_⟩
    rcases which with rfl | rfl
    · simp [CallsEv.above, UserCall.toAsk]
    · simp [toHostLog, subLog] at at_
  | pathLimited n p t' limit tx more lost =>
    cases lost <;> simp only [toHostLog, subLog, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      List.cons_append] at at_ <;> split at at_ <;> simp at at_
  | unsentSeg _ _ _ _ _ lost =>
    cases lost
    · cases at_
    · simp only [toHostLog, subLog, ↓reduceIte, List.cons_append, List.nil_append] at at_
      split at at_ <;> simp at at_
  | _ =>
    simp only [toHostLog, subLog] at at_
    first
      | cases at_
      | (split at at_ <;> simp at at_)

end log

#print axioms released_of_above
#print axioms named_of_nameGiven

end TcpLayerTopJoin
