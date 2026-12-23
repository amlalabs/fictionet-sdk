import RfcFormTcpHeldRebuilt

/-! # A record its application did not give up

Under every reading: when the application did not give the record up (`RecordGivenUp`), none of its
connection logs holds the ABORT, the RELEASE or the abort for resources that would (`Entry.discards`).
After such an event the record would need a second OPEN, and an OPEN is a record's first event. -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

variable {Secret Message : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl : List (Tagged Message)} {zs : List (Inc Message)}
  {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}

/-- An OPEN is the first event of its record. -/
theorem open_at_start (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (openFirst : OpenFirst tl)
    (passiveFirst : PassiveFirst tl) {i : Nat} {x : Tagged Message} (at_ : tl[i]? = some x)
    (isOpen : x.ev.isOpen = true) : i = 0 := by
  obtain ⟨c, -, tag⟩ := reads.2.2.2.2.2.2.2.1 i x at_
  have fits := tag.2.2.2
  cases is : x.ev with
  | entry e =>
    cases e with
    | user t call =>
      cases call with
      | openActive la b r =>
        cases names : x.opens with
        | none => rw [names, is] at fits; simp [OpensOk, Ev.openCall] at fits
        | some opens => exact openFirst i x t la b r opens at_ is names
      | openPassive la => exact passiveFirst i x t la at_ is
      | _ => rw [is] at isOpen; simp [Ev.isOpen] at isOpen
    | _ => rw [is] at isOpen; simp [Ev.isOpen] at isOpen
  | _ => rw [is] at isOpen; simp [Ev.isOpen] at isOpen

/-- No connection log of a record that was not given up holds an event that gives it up. -/
theorem no_discards (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (openFirst : OpenFirst tl)
    (passiveFirst : PassiveFirst tl) (kept : ¬ RecordGivenUp tl) {z : Inc Message} (member : z ∈ zs) :
    (entries z.log).any Entry.discards = false := by
  by_contra some_
  obtain ⟨e, inEntries, discards⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false some_)
  obtain ⟨k, atZ⟩ := List.mem_iff_getElem?.mp member
  have inLog : Ev.entry e ∈ z.log := by
    refine entry_mem (fun t bytes why is => ?_) (fun rebuilt => ?_) inEntries
    · subst is; cases discards
    · rcases rebuilt_segment_of_reads reads atZ rebuilt with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases discards
  rcases events_of_tl reads k z atZ _ inLog with inRecord | ⟨_, _, is⟩
  swap
  · cases is; cases discards
  obtain ⟨x, inside, is⟩ := List.mem_map.mp inRecord
  obtain ⟨before, after, rfl⟩ := List.append_of_mem inside
  refine kept ⟨before, x, after, rfl, ⟨e, is, discards⟩, fun y later => ?_⟩
  by_contra open_
  obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp later
  have at_ : (before ++ x :: after)[before.length + (j + 1)]? = some y := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_cons_succ, atJ]
  have := open_at_start reads openFirst passiveFirst at_ (Bool.eq_true_of_not_eq_false open_)
  omega

end Uniq
end HostCalls
end TcpProtoSpec
