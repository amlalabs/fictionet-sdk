import StackProofs.Top.Glue.LoopQuietRow
import StackProofs.Top.Glue.PollNetTraceStepRowAt

/-! # The rows of a poll, parted where its egress loop starts and where it first has nothing more to send -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A reached state does not read the device. -/
private theorem PublicReached.any_dev {face : p.Iface} {set : p.Sockets} {dev dev' : p.D} {m : PublicModel p}
    (reached : PublicReached p ⟨face, dev, set⟩ m) : PublicReached p ⟨face, dev', set⟩ m :=
  { reached with }

/-- **The parts of a poll**: up to `begun`, where the steps `egress` of its loop start, from there to `mid`, where the
lookups have a turn, and the rest. -/
theorem PublicStepRows.quiet_parts {rows : List (PublicStepRow p)} {m next : PublicModel p} {seen : List (PublicObservation p)}
    {first egress : List (IpStepMade p.ip p.TransportTurn)} {begun mid : p.State}
    (made : PublicStepRows p rows m seen next) (listed : rows.map (·.step) = first ++ egress)
    (none_ : ∀ step ∈ first, step.kind.states = none)
    (unread : ∀ step ∈ egress, ∀ octets turn, step.kind ≠ .frame octets turn) (settle : SettleFirst begun egress)
    (lookups : LookupsRow mid egress) :
    ∃ mb mm received quiet rest, seen = received ++ (quiet ++ rest) ∧ m.Follows received mb ∧ mb.Follows quiet mm ∧
      mm.Follows rest next ∧ PublicObservation.Unread (quiet ++ rest) ∧ PublicReached p begun mb ∧ PublicReached p mid mm ∧
      LinkPlaced m mb.linkLog := by
  obtain ⟨_, _, rfl⟩ := settle
  obtain ⟨_, _, rfl, rfl, tail⟩ := List.map_eq_append_iff.mp listed
  obtain ⟨_, _, _, _, _, same⟩ := lookups
  obtain ⟨_, _, parted, -, again⟩ := List.map_eq_append_iff.mp (tail.trans same)
  obtain ⟨_, _, rfl, turned, -⟩ := List.map_eq_cons_iff.mp again
  rw [← tail] at unread
  obtain ⟨_, _, rfl, settled, -⟩ := List.map_eq_cons_iff.mp tail
  obtain ⟨_, _, rfl, before, starts, made, placed⟩ := made.from_row
  have unread := made.unread fun _ here => unread _ (List.mem_map_of_mem here)
  rw [parted] at made
  obtain ⟨_, _, rfl, between, starts', made, -⟩ := made.from_row
  have ⟨_, begun⟩ := starts.starts _ (congrArg (·.kind.states) settled)
  have ⟨_, mid⟩ := starts'.starts _ (congrArg (·.kind.states) turned)
  exact ⟨_, _, _, _, _, rfl, before, between, made.follows, unread, begun.any_dev, mid.any_dev,
    placed fun _ here => none_ _ (List.mem_map_of_mem here)⟩

#print axioms PublicStepRows.quiet_parts

end StackGlue.Poll
