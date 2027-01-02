import StackProofs.Top.Accept.MessagesAt

/-! # The plain frames that a poll reads

`receive_answers`: the receive loop leaves the answers to the frames it read behind the messages that IP owed, in their
order, one for each frame that surely has a hop back and none for a frame that has none. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerHost IpLayerTop
open RfcFormIpReading (ipWire)
open StackEffect.Tx (ipMem)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {g : Program} {clock : Int} {held : List (Nat × Nat)} {most : Nat}

open Classical in
/-- `more` are the answers to the packets `asked` among the frames `read`, in order. -/
structure AnswersTo (g : Program) (held : List (Nat × Nat)) (clock : Int) (read asked : List (List U8))
    (more : List StackBoundary.Frame) : Prop where
  answers : List.Forall₂ OwedFor asked more
  all : (read.filter fun f => HasHop g held clock f).Sublist asked
  sole : asked.Sublist (read.filter fun f => MayHaveHop g held clock f)

private theorem Adds.cons {f : List U8} {read asked : List (List U8)} {owed owed' more : List StackBoundary.Frame}
    (one : Adds g held clock f owed owed') (rest : AnswersTo g held clock read asked more) :
    ∃ asked' more', AnswersTo g held clock (f :: read) asked' more' ∧ owed' ++ more = owed ++ more' := by
  classical
  rcases one with ⟨a, rfl, answers, may⟩ | ⟨rfl, none_⟩
  · refine ⟨f :: asked, a :: more, ⟨.cons answers rest.answers, ?_, ?_⟩, by simp⟩
    · by_cases has : HasHop g held clock f
      · simpa [List.filter_cons, has] using rest.all.cons_cons f
      · simpa [List.filter_cons, has] using rest.all.cons f
    · simpa [List.filter_cons, may] using rest.sole.cons_cons f
  · refine ⟨asked, more, ⟨rest.answers, by simpa [List.filter_cons, none_] using rest.all, ?_⟩, rfl⟩
    by_cases may : MayHaveHop g held clock f
    · simpa [List.filter_cons, may] using rest.sole.cons f
    · simpa [List.filter_cons, may] using rest.sole

theorem receive_answers {now : fictionet_core.Time} {isIp acquiring marked : Bool}
    {s : p.Iface} {dev : p.D} {set : p.Sockets} {result : Bool × p.Iface × p.D × p.Sockets}
    (run : ReceiveLoopRun isIp acquiring p.driver p.tcp p.udp now s dev set marked result) {m : PublicModel p}
    (medium : acquiring = false → isIp = true) {past : List (List U8)} {owed : List StackBoundary.Frame} {own : Bool}
    (at_ : AnsweringAt g clock held most past owed own ⟨s, dev, set⟩ m)
    {frames : List (Slice U8)} (trace : RxDeviceTrace p.driver now dev frames result.2.2.1)
    (plain : ∀ f ∈ frames, AsksAnswer g held most f.val)
    (errors : ∀ f ∈ frames, ¬ PlainEcho held most f.val → ((past ++ frames.map (·.val)).filter notEcho).length ≤ 10)
    (room : owed.length + frames.length ≤ 4) :
    ∃ asked more next, AnswersTo g held clock (frames.map (·.val)) asked more ∧
      AnsweringAt g clock held most (past ++ frames.map (·.val)) (owed ++ more) own ⟨result.2.1, result.2.2.1, result.2.2.2⟩ next := by
  induction run generalizing m past owed frames with
  | stop none_ =>
    cases trace with
    | none same =>
      cases Library.ok_inj (none_.symm.trans same)
      exact ⟨[], [], m, ⟨.nil, .slnil, .slnil⟩, by simpa using at_.device⟩
    | frame some_ => cases (Library.ok_pair_inj (none_.symm.trans some_)).1
  | @step s _ d _ d₂ set set₂ _ frame result taken delivered released _ ih =>
    cases trace with
    | none none_ => cases (Library.ok_pair_inj (none_.symm.trans taken)).1
    | frame some_ released' trace =>
    obtain ⟨same, rfl⟩ := Library.ok_pair_inj (taken.symm.trans some_)
    cases same
    cases Library.ok_inj (released.symm.trans released')
    rw [deliver_branch_eq isIp acquiring p.tcp p.udp s.stack set frame fun plain =>
      ⟨fun _ => at_.medium, fun no => by rw [medium plain] at no; cases no⟩] at delivered
    simp only [List.map_cons, List.length_cons] at errors room ⊢
    obtain ⟨owed', _, at_', adds⟩ := at_.frame (by omega) (plain _ (List.mem_cons_self ..))
      (fun other => le_trans (((List.Sublist.refl past).append (List.singleton_sublist.mpr (List.mem_cons_self ..))).filter _).length_le
        (errors _ (List.mem_cons_self ..) other)) taken delivered released
    have size : owed'.length ≤ owed.length + 1 := by rcases adds with ⟨a, rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    obtain ⟨asked, more, next, answers, after⟩ := ih at_' trace
      (fun f member => plain f (List.mem_cons_of_mem _ member))
      (fun f member => by simpa using errors f (List.mem_cons_of_mem _ member)) (by omega)
    obtain ⟨asked', more', answers', same⟩ := adds.cons answers
    exact ⟨asked', more', next, answers', by simpa [same] using after⟩

#print axioms receive_answers

end StackAccept
