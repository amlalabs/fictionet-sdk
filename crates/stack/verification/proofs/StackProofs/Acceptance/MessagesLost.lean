import StackProofs.Acceptance.LostStep
import StackProofs.Acceptance.WholeStack

/-! # A message of IP is lost only when the memory refused the octets for it

`ProgramMeetsRfc` asks this of each call on a memory that keeps a record of what it refuses, or never grows (`CallShows.lost`,
`StepOf.messagesRefused`), so it refuses these wrong stacks:

* `without_asking`: one that loses a message while its memory refused nothing in the call;
* `on_an_old_refusal`: one that loses a second message on one refusal. One from an earlier call excuses none at all
  (`without_asking`);
* `asks_too_much`: one that asks for more than the answer to a packet may need, and loses it when that is refused;
* `time_exceeded_with_room`: one that loses the Time Exceeded of a reassembly though fewer messages are owed than have octets kept
  for them.

On memory that never grows no message is lost (`none_on_fixed_memory`), nor on one that grows and refuses nothing
(`without_asking`). There each step of the call is one by the rules of a host that never loses a message (`no_refusal_no_loss`). -/

open Aeneas Aeneas.Std
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open IpLayerTop StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {step : Step}
  {o : Offsets} {s : Settings} {g told : Program} {r more : Records} {tcpNow : Nat}
  (of : StepOf call step) (shown : CallShows o s g told r more step tcpNow) (recorded : p.ip.Recorded)
include of shown

section recorded
include recorded

/-- The requests of the messages that a call loses are the ones its memory refused, in order. -/
theorem one_for_one : p.ip.refused after.ifaceState.stack.ip =
    p.ip.refused before.ifaceState.stack.ip ++ more.ipLog.filterMap refusalOf := by
  have gains := of.messagesRefused
  split at gains
  · rename_i no is
    rw [gains.2, shown.lost no is]
  · exact absurd recorded gains

theorem without_asking (same : p.ip.refused after.ifaceState.stack.ip = p.ip.refused before.ifaceState.stack.ip) :
    ∀ e ∈ more.ipLog, refusalOf e = none :=
  List.filterMap_eq_nil_iff.mp (List.append_right_eq_self.mp ((one_for_one of shown recorded).symm.trans same))

/-- A call in which the memory refused nothing, whether it grows or not, is judged by the rules of a host whose memory never
grows. -/
theorem no_refusal_no_loss (same : p.ip.refused after.ifaceState.stack.ip = p.ip.refused before.ifaceState.stack.ip) :
    ∀ e ∈ more.ipLog, ∀ ev, wholeEvent e = some ev → ∀ {H : Hosts} {ch : Choices} {q q' : State},
      HostStep H ch q ev q' ↔ HostStep { H with grows₀ := False } ch q ev q' := by
  rintro e there ev is H ch q q'
  refine HostStep.without_loss fun lost no eq => ?_
  have none_ := without_asking of shown recorded same e there
  simp [refusalOf, is, eq, Ev.refusal] at none_

theorem on_an_old_refusal {no : Machines.Storage.Refusal}
    (one : p.ip.refused after.ifaceState.stack.ip = p.ip.refused before.ifaceState.stack.ip ++ [no])
    (two : 2 ≤ (more.ipLog.filterMap refusalOf).length) : False := by
  rw [← List.append_cancel_left (one.symm.trans (one_for_one of shown recorded))] at two
  simp at two

end recorded

theorem none_on_fixed_memory (fixed : p.ip.grows = false) : ∀ e ∈ more.ipLog, refusalOf e = none := by
  have never : Machines.Storage.NeverGrows (.ok p.ip.grows) := congrArg _ fixed
  exact without_asking of shown never.recorded ((never.refusals _).trans (never.refusals _).symm)

omit of shown

variable {c₀ : fictionet_layer_ip.Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {no : Machines.Storage.Refusal}
  (made : IpNativeRoutedStep c₀ st e st')
include made

theorem asks_too_much {b : Below} (lost : wholeEvent e = some (.refused (.answer b) no))
    (much : ¬ st.q.MayAsk (st.q.kept + (b.octets + 48)) no) : False :=
  have ⟨_, _, loses⟩ := IpNativeRoutedStep.loses made lost
  much loses.2.2.1

theorem time_exceeded_with_room {now : Nat} {k : Key} (lost : wholeEvent e = some (.refused (.ended now k) no))
    (room : st.q.messages < st.q.slots) : False :=
  have ⟨_, _, loses⟩ := IpNativeRoutedStep.loses made lost
  absurd loses.1 (Nat.not_le.mpr room)

end StackAccept
