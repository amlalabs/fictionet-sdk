import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Accept.LinkLog
import StackProofs.Top.Glue.PollConfiguredEvolvingLinkPacks

/-! # The stack's link keeps the log that the rules of the whole stack read

`configuredLinkLogRelForMedium` is what the stack keeps of its link. Every setting in its log was made by a setter
(`bySetters_of_kept`), and from the link's clock on its log is finished by the link alone or it is too late
(`configured_settled`). The link's own calls that give or take an address (`LinkCall`) are not made by the stack:
`quiet` says so of what crossed. -/

open Machines Machines.Rfc Machines.Calls LinkLayerForm StackGlue.Poll

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

variable {c : _root_.Link.Calls.Config} {mtu : Aeneas.Std.U32} {medium : fictionet_layer_link.Medium}
  {s : lm.State} {l : List LinkConfigEv} {h : List PollLinkEv} {t : Nat} {ahead : Prop}

/-- No call of the link's API that gives or takes an address crossed. -/
def NoAddressCall (h : List PollLinkEv) : Prop :=
  ∀ a ∈ tookAbove _root_.Link.Calls.linkReading [] h, (∀ asked, a ≠ .address4 asked) ∧ ∀ asked, a ≠ .request asked

theorem bySetters_of_kept (kept : Kept (linkConfigRfc c) _root_.Link.Calls.linkReading l h) (quiet : NoAddressCall h) :
    BySetters l := by
  intro e member
  have crossed : ∀ a ∈ (_root_.Link.Calls.rfc c).above e, a ∈ tookAbove _root_.Link.Calls.linkReading [] h := by
    intro a there
    rw [← kept.above]
    exact List.mem_flatMap.mpr ⟨_, member, there⟩
  cases e with
  | address4 asked => exact absurd rfl ((quiet _ (crossed _ (List.mem_singleton_self _))).1 asked)
  | request _ asked _ _ => exact absurd rfl ((quiet _ (crossed _ (List.mem_singleton_self _))).2 asked)
  | _ => rfl

theorem configured_kept (rel : configuredLinkLogRelForMedium c mtu medium ahead s l h) :
    Kept (linkConfigRfc c) _root_.Link.Calls.linkReading l h := by
  unfold configuredLinkLogRelForMedium at rel
  split at rel
  · exact (bareIpLog_logsOwn c).kept rel.1
  · split at rel
    · exact (linkConfigRel_logsOwn c).kept rel.1
    · exact (disabledV6EthConfigRel_logsOwn c).kept rel.1

/-- From the link's clock on, its log is finished by the link alone, or it is too late. -/
theorem configured_settled (rel : configuredLinkLogRelForMedium c mtu medium ahead s l h) (le : s.now.val ≤ t) :
    ∃ cs, Runs (fun x => x = linkConfigInit c) (LinkConfigStep c) l cs ∧ (Finishes c cs t ∨ TooLate c cs t) := by
  unfold configuredLinkLogRelForMedium at rel
  split at rel
  · obtain ⟨⟨cs, body⟩, -⟩ := rel; exact ⟨cs, body.runs, .inl (bareConfig_finishes body.inv t)⟩
  · split at rel
    · obtain ⟨⟨cs, body⟩, -⟩ := rel; exact ⟨cs, body.runs, body.finishes_or_late le⟩
    · obtain ⟨⟨cs, body⟩, -⟩ := rel; exact ⟨cs, body.runs, .inl (disabledV6EthConfig_finishes body.inv t)⟩

#print axioms bySetters_of_kept
#print axioms configured_settled

end StackAccept
