import StackProofs.Top.Control.Arrive4
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Refused

/-! # A datagram the transport refused, over IPv4

`RoutedV4Returned.control`: when IP hands an IPv4 datagram to the transport and the transport hands it
back, at once or after IP held it, the call that takes it back only adds events that are explained,
each with its message on its own path. With no message about the datagram there is one of the reasons
of `QuietRefusal4`, the limit on the rate of errors being that of the errors the whole record owes.

Not here: the events of the arrival itself (`Arrive4`). -/

open Aeneas Aeneas.Std Result
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_core fictionet_stack fictionet_layer_ip IpLayerWire IpLayerHost
open IpLayerTop StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ : Config} {st : IpEvolvedState}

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
      | (rename_i ev _ _ _ _ _; cases ev <;> first | rfl | (rename_i owe; cases owe <;> rfl))
  | _ => rfl

/-- The IPv6 table is no part of the answer. -/
theorem RefusalAnswer4.with_six {past : List Nat} {at_ : U64} {p : List UInt8} {link : StackBoundary.LinkCast}
    {owe : List StackBoundary.Frame} (answer : RefusalAnswer4 c₀ st past at_ p link owe) (real : Whole.Six)
    (held : real.held = st.q.six.held) (router : real.defaultRouter = st.q.six.defaultRouter) :
    RefusalAnswer4 c₀ { st with q := { st.q with six := real } } past at_ p link owe := by
  have host := IpEvolvedState.hostConfig_withSix c₀ st real held router
  refine ⟨answer.version, ?_, ?_, answer.from_⟩
  · rw [host]; exact answer.silent
  · rw [host]; exact answer.routed

private theorem takenFor4_none {at_ : U64} {p : List UInt8} (none_ : (st.takenFor4 at_ p).v4 = none) :
    st.takenFor4 at_ p = {} := by
  unfold IpEvolvedState.takenFor4 at none_ ⊢
  split_ifs at none_ ⊢ <;> rfl

/-- The event that takes a refused datagram back is explained by the answer the host gives. -/
theorem refused4_explained {past : List Nat} {at_ : U64} {p : List UInt8} {link : StackBoundary.LinkCast}
    {why : HandBack} {owe : List StackBoundary.Frame} (answer : RefusalAnswer4 c₀ st past at_ p link owe) :
    let e := arrivalEv4 (.handBack4 at_.val p link why owe) at_ (st.takenFor4 at_ p) none
    Explained c₀ past st e ∧ RoutedOwn c₀ st { st with q := { st.q with owed := st.q.owed ++ owe } } e ∧
      Arrived c₀ st e := by
  intro e
  have is_ : wholeEvent e = some (.handBack4 at_.val p link why owe) := by
    unfold e arrivalEv4
    split <;> rfl
  have address : takenIn e = st.takenFor4 at_ p := by
    unfold e arrivalEv4
    split
    · rfl
    · contradiction
    · rename_i named _; exact (takenFor4_none named).symm
  have time : ipNativeRoutedTime c₀ e = some at_.val := (arrivalEv4_reads _ _ _ _).2.2.2.2.trans rfl
  refine ⟨?_, fun _ more added f inside => ⟨at_.val, .inr time, ?_⟩, ?_⟩
  · simp only [Explained, is_]
    refine ⟨answer.version, fun none_ => ⟨at_, rfl, ?_⟩⟩
    rcases answer.silent none_ with forbidden | gone | group | limit | ring | noHop
    · exact .forbidden forbidden
    · exact .gone gone
    · exact .groupFrame group
    · exact .limit limit
    · exact .ring ring
    · exact .noHop noHop
  · obtain rfl : owe = more := List.append_cancel_left added
    obtain ⟨four, first⟩ := answer.routed f inside
    rw [address, ite_eq_right (by unfold version; omega)]
    exact first
  · simp only [Arrived, is_, IpLayerAcceptance.Runs.Told6]

variable {start : IpEvolvedState → Prop} {l es : List IpNativeRoutedEv}

section

variable {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s' : StackDriven.IpState R MB} {limit : icmp.Limit} {before t : Nat}
  {q q' : Whole.State} {above : List Whole.FromTransport} {up : List Whole.Up}

/-- So the call that takes a delivery back, or lets a held one go, keeps every event explained. -/
theorem RoutedV4Returned.control
    (returned : RoutedV4Returned c₀ c e4 e6 r4 r6 g4 g6 st limit before t q above up s' es q')
    (counted : ErrorsCounted limit before (errors4 l)) (real : Whole.Six) (held : real.held = q.six.held)
    (router : real.defaultRouter = q.six.defaultRouter)
    (run : ControlRun c₀ start l { st with q := { q with six := real } }) :
    ControlRun c₀ start (l ++ es) { st with q := { q' with six := real } } := by
  by_cases refused : ∃ p link why, .handBack p link why ∈ above
  · obtain ⟨p, link, why, shown⟩ := refused
    obtain ⟨pre, at_, owe, tail, q1, e, is_, split, first, step, rest, quietPre, quietTail, answer⟩ :=
      returned.answered _ counted p link why shown
    subst split
    have keeps := List.forall_mem_append.mp returned.suffix.keepsSix
    have keepsTail := List.forall_mem_cons.mp keeps.2
    obtain ⟨same, run1⟩ := RunsAnswered4.control (st := { st with q := q }) first keeps.1 quietPre real held router run
    have held1 : real.held = q1.six.held := held.trans (congrArg Whole.Six.held same.symm)
    have router1 : real.defaultRouter = q1.six.defaultRouter := router.trans (congrArg Whole.Six.defaultRouter same.symm)
    obtain ⟨_, stepReal⟩ := ipNativeRoutedStep_lift_six keepsTail.1 held1 router1 step
    have past : errors4 (l ++ pre) = errors4 l := by
      rw [errors4_eq, errors4_eq, errorTimes4_append, errorTimes4_none (runs_step_imp And.left first) (List.Subset.refl _)
        (fun p link why shown => by
          obtain ⟨x, inside, reads⟩ := List.mem_flatMap.mp shown
          exact quietPre x inside p link why reads), List.append_nil]
    obtain ⟨explained, routed, arrived⟩ := refused4_explained (why := why)
      (answer.with_six (st := { st with q := q1 }) real held1 router1)
    subst is_
    have run2 := run1.next stepReal (by rw [past]; exact explained) routed arrived
    obtain ⟨_, run3⟩ := RunsAnswered4.control (st := { st with q := { q1 with owed := q1.owed ++ owe } }) rest
      keepsTail.2 quietTail real held1 router1 run2
    rw [List.append_assoc, List.append_assoc] at run3
    exact run3
  · refine (RunsAnswered4.control (st := { st with q := q }) returned.suffix.answered returned.suffix.keepsSix
      (fun e inside p link why shown => refused ⟨p, link, why, ?_⟩) real held router run).2
    rw [← returned.obs.above]
    exact List.mem_flatMap.mpr ⟨e, inside, shown⟩

end

#print axioms refused4_explained
#print axioms RoutedV4Returned.control

end StackGlue.Poll
