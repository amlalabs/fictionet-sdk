import StackProofs.Top.Glue.PollControlEnds
import StackProofs.Top.Glue.PollNativeDefaultHops4
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Refused

/-! # A datagram the transport refused, over IPv4

`RoutedV4Returned.control`: when IP hands an IPv4 datagram to the transport and the transport hands it
back, at once or after IP held it, the call that takes it back only adds events that are explained,
each with its message on its own path. With no message about the datagram there is one of the reasons
of `QuietRefusal4`, the limit on the rate of errors being that of the errors the whole record owes.

Not here: the events of the arrival itself (`Arrive4`). -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_core fictionet_stack fictionet_layer_ip IpLayerWire IpLayerHost
open IpLayerTop StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ : Config} {st : IpEvolvedState}

/-- The errors the record owes are those the limit counts. -/
theorem errors4_eq (log : List IpNativeRoutedEv) : errors4 log = errorTimes4 log := by
  refine congrArg (List.filterMap · log) (funext fun e => ?_)
  cases e with
  | evolved e =>
    cases e <;> first
      | rfl
      | (rename_i ev; cases ev <;> first | rfl | (rename_i owe; cases owe <;> rfl))
      | (rename_i ev _ _ _; cases ev <;> first | rfl | (rename_i owe; cases owe <;> rfl))
      | (rename_i ev _ _ _ _; cases ev <;> first | rfl | (rename_i owe; cases owe <;> rfl))
  | _ => rfl

private theorem takenFor4_none {at_ : U64} {p : List UInt8} (none_ : (st.takenFor4 at_ p).v4 = none) :
    st.takenFor4 at_ p = {} := by
  unfold IpEvolvedState.takenFor4 at none_ ⊢
  split_ifs at none_ ⊢ <;> rfl

private theorem wholeEvent_arrivalEv4 {ev : Whole.Ev} {at_ : U64} {address : TakenAddress} {sg4 : Option U32} :
    wholeEvent (arrivalEv4 ev at_ address sg4) = some ev := by
  unfold arrivalEv4
  split <;> rfl

/-- The event that takes a refused datagram back is explained by the answer the host gives. -/
theorem refused4_explained {past : List Nat} {at_ : U64} {p : List UInt8} {link : StackBoundary.LinkCast}
    {why : HandBack} {ev : Whole.Ev} {q' : Whole.State} (said : BackSaid4 c₀ st past at_ p link why ev q') :
    let e := arrivalEv4 ev at_ (st.takenFor4 at_ p) none
    Explained c₀ past st e ∧ RoutedOwn c₀ st { st with q := q' } e ∧ Arrived c₀ st e ∧ Answered4 c₀ st e { st with q := q' } := by
  intro e
  have is_ : wholeEvent e = some ev := wholeEvent_arrivalEv4
  have address : takenIn e = st.takenFor4 at_ p := by
    unfold e arrivalEv4
    split
    · rfl
    · contradiction
    · rename_i named _; exact (takenFor4_none named).symm
  have outside : insideOnly e = false := arrivalEv4_outside
  have sees := seenBy_of_outside outside
  cases said with
  | lost version due =>
    refine ⟨?_, fun _ more added f inside => ?_, by unfold Arrived; rw [is_]; trivial, .other fun _ known => ?_⟩
    · simp only [Explained, is_, sees, outside, Bool.false_eq_true, ↓reduceIte, LossDue]
      rw [ite_eq_right (by unfold StackAccept.version; omega)]
      rintro t same quiet
      obtain rfl := UScalar.eq_of_val_eq same
      exact due (noErrorBack4_of_quiet quiet)
    · rw [List.append_right_eq_self.mp added.symm] at inside
      cases inside
    · cases is_.symm.trans known; exact id
  | @owes owe answer =>
  have time : ipNativeRoutedTime c₀ e = some at_.val := (arrivalEv4_reads _ _ _ _).2.2.2.2.trans rfl
  have routed : ∀ more, st.q.owed ++ owe = st.q.owed ++ more → ∀ f ∈ more, byteAt f.bytes 0 / 16 = 4 ∧
      (takenIn e).OnlySelf4 f.bytes ∧ OrderedFirstHopWithStatic (hostConfigTaking (st.hostConfig c₀) (takenIn e)) st.tried4
          st.routes6 st.q.paths at_.val
        (Whole.key4 f.bytes) f.nextHop := by
    rintro more added
    obtain rfl : owe = more := List.append_cancel_left added
    rw [address]
    exact fun f inside => (answer.routed f inside).imp_right (.imp_right orderedFirstHop_tried6.mp)
  refine ⟨?_, fun _ more added f inside => ⟨at_.val, .inr time, ?_⟩, ?_, fun _ _ known => ?_,
    fun _ known _ => ?_, fun _ known _ f inside _ => ?_⟩
  · simp only [Explained, is_, sees, outside, Bool.false_eq_true, ↓reduceIte]
    refine ⟨answer.version, fun none_ => ⟨at_, rfl, ?_⟩⟩
    rcases answer.silent none_ with forbidden | gone | group | limit | ring | noHop
    · exact .forbidden forbidden
    · exact .gone gone
    · exact .groupFrame group
    · exact .limit limit
    · exact .ring ring
    · exact .noHop fun ⟨hop, first⟩ => noHop ⟨hop, orderedFirstHop_tried6.mpr first⟩
  · obtain ⟨four, -, first⟩ := routed more added f inside
    rw [ite_eq_right (by unfold version; omega)]
    exact ⟨_, .inl (sees _).symm, first⟩
  · simp only [Arrived, is_, IpLayerAcceptance.Runs.Told6]
  · cases (rule_of_wholeEvent is_).symm.trans known; trivial
  · cases is_.symm.trans known; rfl
  · cases is_.symm.trans known; exact ⟨_, time, by rw [sees]; exact (routed _ rfl f inside).2.imp_right orderedFirstHop_tried6.mpr⟩

variable {start : IpEvolvedState → Prop} {l es : List IpNativeRoutedEv}

section

variable {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s' : StackDriven.IpState im} {limit : icmp.Limit} {before : Whole.Ids4} {t : Nat}
  {q q' : Whole.State} {above : List Whole.FromTransport} {up : List Whole.Up}

/-- So the call that takes a delivery back, or lets a held one go, keeps every event explained. -/
theorem RoutedV4Returned.control
    (returned : RoutedV4Returned c₀ c e4 e6 r4 r6 g4 g6 st limit before t q above up s' es q')
    (counted : ErrorsCounted limit before.now (errors4 l))
    (came : ∀ p link why, .handBack p link why ∈ above → (∀ e ∈ l, e.partInside = false) →
      SenderCame4 (l.flatMap (ipNativeRoutedBelow c₀)) p)
    (run : AccountedLog c₀ start l { st with q := q }) :
    AccountedLog c₀ start (l ++ es) { st with q := q' } := by
  by_cases refused : ∃ p link why, .handBack p link why ∈ above
  · obtain ⟨p, link, why, shown⟩ := refused
    obtain ⟨pre, at_, ev, tail, q1, q2, e, is_, split, first, step, rest, quietPre, quietTail, said⟩ :=
      returned.answered _ counted p link why shown
    subst split
    have run1 := first.control quietPre run
    have past : errors4 (l ++ pre) = errors4 l := by
      rw [errors4_eq, errors4_eq, errorTimes4_append, errorTimes4_none (runs_step_imp And.left first) (List.Subset.refl _)
        (fun p link why shown => by
          obtain ⟨x, inside, reads⟩ := List.mem_flatMap.mp shown
          exact quietPre x inside p link why reads), List.append_nil]
    have accounted := refused4_explained said
    subst is_
    obtain ⟨p₀, ⟨link₀, input⟩, same₀⟩ := came p link why shown run.whole
    have run2 := run1.next step ⟨by rw [past]; exact accounted.1, accounted.2.1, accounted.2.2.1, accounted.2.2.2,
      fun _ _ _ _ _ _ is_ => by
        obtain rfl := Option.some.inj (wholeEvent_arrivalEv4.symm.trans is_)
        cases said
        exact ⟨p₀, ⟨link₀, by rw [List.flatMap_append]; exact List.mem_append_left _ input⟩, same₀⟩,
      .of_whole wholeEvent_arrivalEv4 (by cases said <;> rfl) (by unfold arrivalEv4; split <;> rfl)⟩
    have run3 := rest.control quietTail run2
    rw [List.append_assoc, List.append_assoc] at run3
    exact run3
  · refine returned.suffix.answered.control (fun e inside p link why shown => refused ⟨p, link, why, ?_⟩) run
    rw [← returned.obs.above]
    exact List.mem_flatMap.mpr ⟨e, inside, shown⟩

/-- And with no Redirect it keeps `DefaultHops4`. -/
theorem RoutedV4Returned.hops4
    (returned : RoutedV4Returned c₀ c e4 e6 r4 r6 g4 g6 st limit before t q above up s' es q') {past : List Nat}
    (counted : ErrorsCounted limit before.now past) (fits : ∀ e ∈ es, FitsClock c₀ e)
    (hops : DefaultHops4 c₀ l { st with q := q }) : DefaultHops4 c₀ (l ++ es) { st with q := q' } := by
  have plain := takesNoRedirect_of_below returned.suffix.answered.outside returned.obs.below
  by_cases refused : ∃ p link why, .handBack p link why ∈ above
  · obtain ⟨p, link, why, shown⟩ := refused
    obtain ⟨pre, at_, ev, tail, q1, q2, e, is_, rfl, first, step, rest, quietPre, quietTail, said⟩ :=
      returned.answered _ counted p link why shown
    obtain ⟨plainPre, plainTail⟩ := List.forall_mem_append.mp plain
    obtain ⟨plainHere, plainTail⟩ := List.forall_mem_cons.mp plainTail
    obtain ⟨fitsPre, fitsTail⟩ := List.forall_mem_append.mp fits
    obtain ⟨fitsHere, fitsTail⟩ := List.forall_mem_cons.mp fitsTail
    have ruled : HostRuled e := .inl ⟨_, by rw [is_]; unfold arrivalEv4; split <;> rfl, by cases said <;> exact id⟩
    have answered := (refused4_explained said).2.2.2
    rw [← is_] at answered
    simpa only [List.append_assoc, List.singleton_append] using
      rest.hops4 quietTail plainTail fitsTail
        ((first.hops4 quietPre plainPre fitsPre hops).next step ruled answered
          (fun inside => by rw [is_] at inside; exact absurd inside (by rw [arrivalEv4_outside]; exact Bool.false_ne_true)) plainHere fitsHere)
  · refine returned.suffix.answered.hops4 (fun e inside p link why shown => refused ⟨p, link, why, ?_⟩) plain fits hops
    rw [← returned.obs.above]
    exact List.mem_flatMap.mpr ⟨e, inside, shown⟩

end

end StackGlue.Poll
