import StackProofs.Top.Accept.TcpUnits
import StackProofs.Top.Accept.TcpOnClock
import StackProofs.Top.Glue.PollNetTraceStepRowAt

/-! # A segment that IP took is of a step of TCP

IP was given no unit between the steps of a call, and TCP's units are those of its own steps. So the event of TCP's log that
wrote a segment came in a step of TCP that gave IP a unit (`wrote_in_step`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open TcpLayerTopJoin (TcpSettleEv tcpReadingWithSettle)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {m next : PublicModel p} {seen : List (PublicObservation p)} {a b : p.State}

/-- The event handed IP a segment that IP took. -/
def Wrote (m : PublicModel p) (e : TcpSettleEv) : Prop :=
  m.tcpRules.down e ≠ [] ∧ (m.tcpRules.below e).any isRefusal = false

theorem Wrote.of_base {e : TcpSettleEv} (wrote : Wrote m e) (base : next.base = m.base) : Wrote next e := by
  unfold Wrote PublicModel.tcpRules at *
  rwa [base]

/-- What a record handed down reads as the outputs of a log, and each has the mark of the event that made its output. -/
private theorem marked {A E D B : Type} {R : A → D → Prop} {mark : A → B} {f : E → List D} {q : E → B} {l : List E}
    {units : List A} (read : List.Forall₂ R units (l.flatMap f))
    (same : units.map mark = l.flatMap fun e => (f e).map fun _ => q e) :
    List.Forall₂ (fun a made => R a made.2 ∧ mark a = q made.1) units (l.flatMap fun e => (f e).map (e, ·)) := by
  have outs : l.flatMap f = (l.flatMap fun e => (f e).map (e, ·)).map Prod.snd := by simp [List.map_flatMap]
  have marks : (l.flatMap fun e => (f e).map fun _ => q e) = (l.flatMap fun e => (f e).map (e, ·)).map (q ·.1) := by
    simp [List.map_flatMap, Function.comp_def]
  rw [outs, List.forall₂_map_right_iff] at read
  refine List.forall₂_iff_get.mpr ⟨read.length_eq, fun i first second => ⟨read.get first second, ?_⟩⟩
  exact (List.getElem_map _).symm.trans ((List.getElem_of_eq (same.trans marks) (by simpa using first)).trans (List.getElem_map _))

/-- A segment that IP took is a unit that TCP gave IP. -/
theorem Wrote.unit {e : TcpSettleEv} (wrote : Wrote m e) (start : PublicReached p a m) (end_ : PublicReached p b next)
    (follows : m.Follows seen next) (here : e ∈ PublicObservation.tcpSteps seen) {d} (handed : d ∈ m.tcpRules.down e) :
    ∃ request octets, .unit request octets ∈ downs (PublicObservation.tcps seen) ∧
      tcpReadingWithSettle.down (.unit request octets) d := by
  have first := start.tcp.2.2.1
  have all := end_.tcp.2.2.1
  have down := end_.crossed.tcp
  unfold RefusedOnRecord at first all
  rw [follows.base, follows.tcpLog, follows.tcpEvents] at all down
  rw [downs_append, List.map_append, List.flatMap_append, first, List.append_cancel_left_eq] at all
  obtain ⟨item, there, reads, mark⟩ := LinkMtu.forall₂_mem_left (marked (start.crossed.tcp.step down).2.2.2 all).flip
    (List.mem_flatMap.mpr ⟨e, here, List.mem_map_of_mem handed⟩)
  cases item with
  | unit request octets => exact ⟨_, _, there, reads⟩
  | request => exact absurd (mark.trans wrote.2) nofun
  | _ => exact reads.elim

/-- Where TCP gave IP no unit, it wrote none. -/
theorem wrote_none (start : PublicReached p a m) (end_ : PublicReached p b next) (follows : m.Follows seen next)
    (units : writtenUnitsDown next.tcpEvents = writtenUnitsDown m.tcpEvents) {e : TcpSettleEv}
    (here : e ∈ PublicObservation.tcpSteps seen) : ¬ Wrote m e := by
  intro wrote
  obtain ⟨_, handed⟩ := List.exists_mem_of_ne_nil _ wrote.1
  obtain ⟨_, _, there, -⟩ := wrote.unit start end_ follows here handed
  rw [follows.tcpEvents, writtenUnitsDown_append, List.append_right_eq_self] at units
  exact absurd (mem_writtenUnits.mpr there) (by rw [units]; exact List.not_mem_nil)

/-- What a step of TCP that gave IP a unit left, around the event `e` of the log. -/
structure WroteIn (m : PublicModel p) (done : List TcpSettleEv) (e : TcpSettleEv) (row : PublicStepRow p)
    (first during : List (PublicObservation p)) : Prop where
  stands : row.Stands
  before : m.Follows first row.before
  follows : row.before.Follows during row.after
  gave : ∃ turn, row.step.kind = .tcp turn ∧ ipCallsUnits row.step.calls ≠ []
  at_ : ∃ inside after, done = PublicObservation.tcpSteps first ++ inside ∧ PublicObservation.tcpSteps during = inside ++ e :: after

/-- An element of two lists in a row is of the first or of the second. -/
theorem split_cons {α : Type} {xs ys done later : List α} {e : α} (same : xs ++ ys = done ++ e :: later) :
    (∃ after, xs = done ++ e :: after) ∨ ∃ after, done = xs ++ after ∧ ys = after ++ e :: later := by
  rcases List.append_eq_append_iff.mp same with ⟨c, rfl, rest⟩ | ⟨c, rfl, rest⟩
  · exact .inr ⟨c, rfl, rest⟩
  · cases c with
    | nil => exact .inr ⟨[], by simp, rest.symm⟩
    | cons => cases rest; exact .inl ⟨_, rfl⟩

private theorem steps_append (x y : List (PublicObservation p)) :
    PublicObservation.tcpSteps (x ++ y) = PublicObservation.tcpSteps x ++ PublicObservation.tcpSteps y := List.filterMap_append

theorem wrote_in_step {rows : List (PublicStepRow p)} {m₀ : PublicModel p} {pre : List (PublicObservation p)}
    (made : PublicStepRows p rows m seen next)
    (start : PublicReached p a m₀) (end_ : PublicReached p b next) (from_ : m₀.Follows pre m)
    (still : m.transportUnits = m₀.transportUnits)
    {done later : List TcpSettleEv} {e : TcpSettleEv}
    (at_ : PublicObservation.tcpSteps (pre ++ seen) = done ++ e :: later) (wrote : Wrote m₀ e) :
    ∃ row ∈ rows, ∃ first during rest, WroteIn m₀ done e row first during ∧ row.after.Follows rest next := by
  have tcp {a b} {m n : PublicModel p} (one : PublicReached p a m) (two : PublicReached p b n)
      (same : n.transportUnits = m.transportUnits) :
      writtenUnitsDown n.tcpEvents = writtenUnitsDown m.tcpEvents := by
    rw [tcp_units one.crossed, tcp_units two.crossed, same]
  induction made generalizing m₀ pre a done with
  | done follows _ _ _ units =>
    exact (wrote_none start end_ (from_.trans follows) (tcp start end_ (units.units.trans still)) (at_ ▸ by simp) wrote).elim
  | @step row _ _ _ until_ during later' follows made stands _ _ _ _ units _ ih =>
    cases kind : row.step.kind.turn with
    | none =>
      have ⟨row, inside, _, _, _, found⟩ := ih (done := done) start end_ (from_.trans (follows.trans made))
          ((stands.unasked kind).units.trans (units.units.trans still))
        (by simpa only [List.append_assoc] using at_) wrote
      exact ⟨row, .tail _ inside, _, _, _, found⟩
    | some turn =>
      obtain ⟨_, before⟩ := stands.starts turn (IpStepKind.states_of_turn kind)
      obtain ⟨-, -, -, _, after⟩ := stands.transport turn kind
      have base_ := (from_.trans follows).base
      replace at_ : PublicObservation.tcpSteps (pre ++ until_) ++ (PublicObservation.tcpSteps during ++
          PublicObservation.tcpSteps later') = done ++ e :: later := by simpa only [steps_append, List.append_assoc] using at_
      obtain ⟨_, is⟩ | ⟨done, rfl, its⟩ := split_cons at_
      · exact (wrote_none start before (from_.trans follows) (tcp start before (units.units.trans still)) (is ▸ by simp) wrote).elim
      obtain ⟨_, is⟩ | ⟨done, rfl, left⟩ := split_cons its
      · refine ⟨row, .head _, _, during, _, ⟨stands, from_.trans follows, made, ?_, _, _, rfl, is⟩, PublicStepRows.follows ‹_›⟩
        have none_ := stands.tcp turn kind
        by_contra no
        refine wrote_none before after made (none_.trans ?_) (is ▸ by simp) (e := e) ?_
        · cases is_ : row.step.kind with
          | tcp turn => exact List.append_right_eq_self.mpr (not_not.mp fun some_ => no ⟨turn, is_, some_⟩)
          | _ => exact List.append_nil _
        · exact wrote.of_base base_
      · obtain ⟨row', inside, first, part, rest, found, last⟩ := ih after end_ (pre := []) (.refl _) rfl left
            (wrote.of_base (made.base.trans base_))
        exact ⟨row', .tail _ inside, _, part, rest,
          ⟨found.stands, (from_.trans follows).trans (made.trans found.before), found.follows, found.gave, by
            obtain ⟨inside, last, rfl, is⟩ := found.at_
            exact ⟨inside, last, by simp only [steps_append, List.append_assoc], is⟩⟩, last⟩

end StackAccept
