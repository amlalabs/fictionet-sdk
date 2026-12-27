import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Rfc.AcquisitionCompletionSteps

/-! Native IP arrival and held continuations with the extended call history. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open Machines Machines.Calls FictionetSpec.Ip.Host IpLayerHost RfcFormIpReading

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
variable {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
variable {ct : Whole.State → Prop} {s held : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
variable {l events : List Whole.Ev} {h : List IpEvWithCompletion}

private theorem readRefusal_not_setter (prior : List IpEv)
    (why : fictionet_core.layer.PairRefusal IpLayerUp
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8)))) :
    ¬ SetterInput (ipReading.above (ups prior) (.refusal why)) := by
  cases why with
  | Neither up =>
    cases up with
    | Upward delivered => cases delivered <;> simp [ipReading]
    | ProbeDue _ _ => simp [ipReading]
  | Refused _ => simp [ipReading]

/-- What may follow a held arrival, with the unit answers of the setters in the history. -/
theorem ipRelWithCompletion_replay_held
    {record : fictionet_interface_packets.ToIp (Slice U8)} {now : U64}
    (live : IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct s l h)
    (old : HeldThen (ipCompletionNativeLayer mem) (Whole.wholeAnyIds4 hosts ipChoices)
      ipBackUp (IpRelHosts mem hosts c₀ e4 g4 g6 ct) held (l ++ events)
      (h.filterMap forgetIpUnitEvent ++ [.below record]) now) :
    HeldThen (ipCompletionNativeLayer mem) (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices))
      ipBackUp (IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct) held (l ++ events)
      (h ++ [.below record]) now := by
  constructor
  · obtain ⟨next, extra, ran, reached, atTime, onTime⟩ := old.drop
    rw [List.append_assoc, List.append_assoc] at reached
    have replay := ipRelWithCompletion_replay live reached (by simp [tookAbove, ipReading])
    refine ⟨next, extra, ran, ?_, ?_, ?_⟩
    · rw [List.append_assoc, List.append_assoc]
      exact replay
    · rw [ipRfcWithCompletion_clock]
      exact atTime
    · rw [ipRfcWithCompletion_clock]
      exact onTime
  · obtain ⟨answer, read, continuations⟩ := old.held
    refine ⟨answer, read, ?_⟩
    intro x isSome
    obtain ⟨⟨next, extra, ran, reached, atTime, onTime⟩, refuse⟩ := continuations x isSome
    rw [List.append_assoc, List.append_assoc] at reached
    have replay := ipRelWithCompletion_replay live reached (by simp [tookAbove])
    constructor
    · refine ⟨next, extra, ran, ?_, ?_, ?_⟩
      · rw [List.append_assoc, List.append_assoc]
        exact replay
      · rw [ipRfcWithCompletion_clock]
        exact atTime
      · rw [ipRfcWithCompletion_clock]
        exact onTime
    · intro why back
      obtain ⟨k, ranRefusal, next', extra', ran', reached', atTime', onTime'⟩ := refuse why back
      rw [List.append_assoc, List.append_assoc] at reached'
      have replay' := ipRelWithCompletion_replay live reached' (by
        intro x member
        simp only [List.cons_append, List.nil_append, tookAbove, List.mem_singleton] at member
        subst member
        exact readRefusal_not_setter _ why)
      refine ⟨k, ranRefusal, next', extra', ran', ?_, ?_, ?_⟩
      · rw [List.append_assoc, List.append_assoc]
        exact replay'
      · rw [ipRfcWithCompletion_clock]
        exact atTime'
      · rw [ipRfcWithCompletion_clock]
        exact onTime'

theorem ipRelWithCompletion_arrive
    (configured : HostsOf hosts c₀ e4 g4 g6)
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8))
    (live : IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct s l h) :
    let m := ipCompletionNativeLayer mem
    let r := ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)
    let Rel := IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct
    ∃ a next, m.arrive s now b = ok (a, next) ∧ Hands ipBack b a ∧
      ((∃ es, (a ≠ .Held → Rel next (l ++ es) (h ++ .below b :: answer a)) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
        (a = .Held → HeldThen m r ipBackUp Rel next (l ++ es) (h ++ [.below b]) now) ∧
        ∀ x, a = .Up x → ∀ why, ipBackUp why x →
          ∃ after es', m.refused next now why = ok after ∧
            Rel after (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
       (a = .Done ∧ (OwesPrepare m s now ∨ HeldBack m s now) ∧
        r.controlOnly l (ipReadingWithCompletion.below (downs h) (.record b)) ∧
        ∃ es, Rel next (l ++ es) (h ++ [.offered b]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now))) := by
  obtain ⟨a, next, ran, hands, result⟩ :=
    (ip_meets_rfc_aux mem hosts c₀ e4 g4 g6 configured).arrive now b live.1
  refine ⟨a, next, ran, hands, ?_⟩
  rcases result with ⟨es, related, atTime, onTime, hold, refuse⟩ |
    ⟨done, owes, control, es, related, atTime, onTime⟩
  · left
    refine ⟨es, ?_, ?_, ?_, fun isHeld => ipRelWithCompletion_replay_held live (hold isHeld), ?_⟩
    · intro notHeld
      have extended := ipRelWithCompletion_replay live (related notHeld)
        (by cases a <;> simp [answer, tookAbove])
      cases a <;> exact extended
    · rw [ipRfcWithCompletion_clock]
      exact atTime
    · rw [ipRfcWithCompletion_clock]
      exact onTime
    · intro x isUp why back
      obtain ⟨after, es', ranRefusal, reached, atRefusal, onRefusal⟩ := refuse x isUp why back
      rw [List.append_assoc] at reached
      have reached' : IpRelHosts mem hosts c₀ e4 g4 g6 ct after (l ++ (es ++ es'))
          (h.filterMap forgetIpUnitEvent ++ [.below b, .up (.record x), .above (.refusal why)]) := by
        simpa only [isUp, answer, List.cons_append, List.nil_append, List.append_assoc] using reached
      have extended := ipRelWithCompletion_replay live reached' (by
        intro x member
        simp only [tookAbove, List.append_nil, List.nil_append, List.mem_singleton] at member
        subst member
        exact readRefusal_not_setter _ why)
      change IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct after (l ++ (es ++ es'))
        (h ++ [.below b, .up (.record x), .above (.refusal why)]) at extended
      refine ⟨after, es', ranRefusal, ?_, ?_, ?_⟩
      · rw [List.append_assoc]
        simpa only [isUp, answer, List.cons_append, List.nil_append, List.append_assoc] using extended
      · rw [ipRfcWithCompletion_clock]
        exact atRefusal
      · rw [ipRfcWithCompletion_clock]
        exact onRefusal
  · right
    refine ⟨done, owes, ?_, es, ipRelWithCompletion_replay live related (by simp [tookAbove]), ?_, ?_⟩
    · rw [forgetIpUnitEvent_downs] at control
      exact control
    · rw [ipRfcWithCompletion_clock]
      exact atTime
    · rw [ipRfcWithCompletion_clock]
      exact onTime

end IpLayerTop
