import IpLayer.Top.Runs.AnyStart
import IpLayer.Top.Runs.Answered4
import IpLayer.Top.Runs.GroupHop4
import IpLayer.Top.Runs.OwedTime
import StackProofs.Top.Glue.PollControlRunSteps

/-! # Each IPv4 message for one station answers a packet that came

`AccountedLog.answers`: of a record in which every event is accounted for, an ICMP message that an event makes answers a
packet that came with that event or before. The error about a datagram that a transport handed back is one, since IP
handed that datagram up from such a packet (`Returned4`). -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host
open fictionet_layer_ip IpLayerTop StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {start : IpEvolvedState → Prop} {log : List IpNativeRoutedEv} {st : IpEvolvedState}

/-- What comes before an event of the record is such a record, and the event is accounted for there. -/
theorem AccountedLog.split (run : AccountedLog c₀ start log st) {before after : List IpNativeRoutedEv}
    {e : IpNativeRoutedEv} (is_ : log = before ++ e :: after) :
    ∃ a b, AccountedLog c₀ start before a ∧ IpNativeRoutedStep c₀ a e b ∧ Accounted c₀ before a e b := by
  induction run generalizing after with
  | nil => simp at is_
  | @next done _ _ last run step accounted ih =>
    rcases List.eq_nil_or_concat after with rfl | ⟨after, _, rfl⟩
    · obtain ⟨rfl, same⟩ := List.append_inj' is_ rfl
      cases same
      exact ⟨_, _, run, step, accounted⟩
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at is_
      exact ih (List.append_inj' is_ rfl).1

/-- It is a run of IP's rules. -/
theorem AccountedLog.runs (run : AccountedLog c₀ start log st) :
    Machines.Rfc.Runs start (IpNativeRoutedStep c₀) log st := by
  induction run with
  | nil made => exact .nil made
  | next _ step _ ih => exact .snoc ih step

theorem AccountedLog.answers {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {ctor : Whole.State → Prop} (run : AccountedLog c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) log st)
    (mtu : 34 ≤ c₀.mtu.val) {before after : List IpNativeRoutedEv} {e : IpNativeRoutedEv}
    (is_ : log = before ++ e :: after) (outside : insideOnly e = false) {f : StackBoundary.Frame} (made : f ∈ owedMade e)
    (version : byteAt f.bytes 0 / 16 = 4) (station : v4Dst f.bytes / 2 ^ 28 ≠ 14) :
    (∃ t, ipNativeRoutedTime c₀ e = some t) ∧
      ∃ p, Came4 ((before ++ [e]).flatMap (ipNativeRoutedBelow c₀)) p ∧ Answers4 p f.bytes := by
  obtain ⟨a, b, earlier, step, -, -, -, answered, returned, -⟩ := run.split is_
  have called : ∀ change, e ≠ .evolved (.setting (.group change)) := by
    rintro change rfl
    exact station (IpSettingStep.group_hop4 step.1 made version).1
  have runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ before a :=
    runs_any_start earlier.runs
  refine ⟨owedMade_timed made called, ?_⟩
  rcases ipNativeRoutedStep_answers4 (ipNativeRoutedRuns_began4_below runs earlier.whole) step answered.block mtu made called
    (by omega) with came | ⟨now, p, link, why, owe, _, rule, -, reports⟩
  · rw [List.flatMap_append, List.flatMap_singleton]
    cases e with
    | inHost => cases outside
    | _ => exact came
  · have whole : wholeEvent e = some (.handBack4 now p link why owe) := by
      cases e with
      | evolved e => cases e <;> cases rule <;> rfl
      | inHost => cases rule; rfl
      | _ => cases rule
    obtain ⟨p₀, ⟨link, came⟩, source, identification⟩ := returned outside _ p _ _ _ whole
    exact ⟨p₀, ⟨link, by rw [List.flatMap_append]; exact List.mem_append_left _ came⟩,
      reports.answers source.symm identification.symm⟩

#print axioms AccountedLog.answers

end StackGlue.Poll
