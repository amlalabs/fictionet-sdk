import LinkLayer.Top.NotLearned
import LinkLayer.Top.Waits

/-! # What the rules' record shows of a lookup that waits

While a lookup waits (`Waits4`), the record of the same Link says why (`WaitRecorded`): a request for the address has no
answer yet; or none went out for it, and the address, or eight others, had one in the last second. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerForm

set_option autoImplicit false

namespace LinkLayerTop

/-- The rules' state at a lookup of `address` that waits past `now`. Each of the eight others was asked no more than
three times since its last failure, and no failure of it is in force. -/
def WaitRecorded (q : _root_.Link.Calls.State) (address : _root_.Link.Bytes) (now : Nat) : Prop :=
  (∃ at_, (address, at_) ∈ q.arp.unanswered) ∨
    (∀ entry ∈ q.arp.table, entry.1.spa ≠ address) ∧
      let asked := (q.arp.asked.filter fun x => now < x.2 + 1000).map Prod.fst
      (address ∈ asked ∨ 8 ≤ (asked.filter fun a => a ≠ address ∧
        (q.arp.unanswered.filter fun x =>
          decide (x.1 = a ∧ ((q.failed4.find? (·.1 == a)).map Prod.snd).getD 0 ≤ x.2)).length ≤ 3 ∧
        ¬ q.failed4.any fun x => x.1 = a ∧ now < x.2).eraseDups.length)

variable {c c₀ : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State} {address : U32} {t target : U64}
  {l : List LinkConfigEv} {h : LinkCrossed} {row : Neighbour}

/-- A row that rests past `t` was asked for less than a second before: the failure its place remembers is over by then. -/
private theorem asked_lately (inv : StateInv c s q) (hold : s.unreachable_ms.val ≤ 3000) (member : row ∈ s.neighbours.val)
    (rests : t.val < restsUntil row) : ∃ last : U64, row.asked = .At last ∧ t.val < last.val + 1000 := by
  have ready (young : t.val < whenReady row.asked 1000) : ∃ last : U64, row.asked = .At last ∧ t.val < last.val + 1000 := by
    cases asked : row.asked with
    | Never => rw [asked] at young; exact absurd young (Nat.not_lt_zero _)
    | At last => rw [asked] at young; exact ⟨last, rfl, young.trans_le (Nat.min_le_right _ _)⟩
  unfold restsUntil arpRetryAt at rests
  split at rests
  · rename_i open_
    split at rests
    · rename_i three
      obtain ⟨last, history⟩ := ((inv.nb_arp_attempts row member open_).2 (by omega)).2
      have ends := (inv.nb_hold_ends row member).2 open_ (by omega) last history.asked
      rw [three] at ends
      rcases lt_max_iff.mp rests with young | held
      · exact ready young
      · exact ⟨last, history.asked, by omega⟩
    · exact ready rests
  · exact ready rests

private theorem recorded (inv : StateInv c s q) (hold : c.unreachableMs ≤ 3000) (late : s.now.val ≤ t.val)
    (table : ∀ entry ∈ q.arp.table, ArpEntryHasRow s entry) (requests : ArpRequestsRecorded s q)
    (waits : Waits4 s address t) : WaitRecorded q (bytes4 address) t.val := by
  have lately {row} (member : row ∈ s.neighbours.val) (rests : t.val < restsUntil row) :
      bytes4 row.address ∈ (q.arp.asked.filter fun x => t.val < x.2 + 1000).map Prod.fst := by
    obtain ⟨last, asked, young⟩ := asked_lately inv (inv.unreachable_eq ▸ hold) member rests
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨requests row member last asked, decide_eq_true young⟩, rfl⟩
  rcases waits with ⟨row, member, open_, rfl, rests⟩ | all
  · by_cases sent : 0 < row.sent.val
    · obtain ⟨_, history⟩ := ((inv.nb_arp_attempts row member open_).2 sent).2
      exact .inl ⟨_, history.on_record⟩
    · refine .inr ⟨fun entry there same => ?_, .inl (lately member rests)⟩
      obtain ⟨pair, inside, kept, -, named⟩ := table entry there
      obtain rfl := inv.row_unique inside member (by rw [kept]; nofun) (isPending_ne_empty open_) (bytes4_inj (named.trans same))
      exact isPending_ne_resolved open_ kept
  · have used : ∀ row ∈ s.neighbours.val, row.kept ≠ .Empty := fun row member empty => by
      obtain ⟨_, asked, -⟩ := asked_lately inv (inv.unreachable_eq ▸ hold) member (all row member).2
      rw [(inv.nb_empty_cleared row member empty).1] at asked
      cases asked
    refine .inr ⟨no_pair_of_no_row (fun row member => (all row member).1) table, .inr ?_⟩
    have eight : 8 = ((LinkLearn.rows s).map fun row => bytes4 row.address).length := by
      rw [List.length_map]
      exact (LinkLayerArp.nb_len_8 s).symm
    rw [eight]
    refine (List.Nodup.subperm (distinct_used_addresses inv.nb_nodup used) fun a found => ?_).length_le
    obtain ⟨row, member, rfl⟩ := List.mem_map.mp found
    obtain ⟨other, rests⟩ := all row member
    refine List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨lately member rests, decide_eq_true ⟨?_, ?_, fun failed => ?_⟩⟩)
    · exact fun same => other (used row member) (bytes4_inj same)
    · rcases inv.row_counts member (used row member) with none_ | counts
      · exact (congrArg List.length none_).trans_le (Nat.zero_le _)
      · exact counts.enough.trans (inv.nb_arp_attempts row member (by rw [counts.unresolved]; rfl)).1
    · obtain ⟨⟨_, expiry⟩, there, force⟩ := List.any_eq_true.mp failed
      obtain ⟨rfl, force⟩ := of_decide_eq_true force
      exact absurd (inv.nb_unfailed row member (used row member) expiry there) (by omega)

/-- While a lookup of an Ethernet link waits, its record shows why. -/
theorem _root_.LinkLayerForm.LinkClockRel.wait_recorded (rel : LinkClockRel c₀ s target l h)
    (hold : c₀.unreachableMs ≤ 3000) (late : target.val ≤ t.val) (record : LinkArpRecord c₀ { s with now := target } l)
    (waits : Waits4 s address t) :
    ∃ cs, Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧ WaitRecorded cs.state (bytes4 address) t.val := by
  obtain ⟨cs, -, there⟩ := rel
  exact ⟨cs, there.runs, recorded there.inv hold late (record.1.read there.runs) (record.2.read there.runs) waits⟩

/-- The same of a link without IPv6. -/
theorem _root_.LinkLayerForm.DisabledV6EthClockRel.wait_recorded (rel : DisabledV6EthClockRel c₀ s target l h)
    (hold : c₀.unreachableMs ≤ 3000) (late : target.val ≤ t.val) (record : LinkArpRecord c₀ { s with now := target } l)
    (waits : Waits4 s address t) :
    ∃ cs, Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧ WaitRecorded cs.state (bytes4 address) t.val := by
  obtain ⟨cs, there⟩ := rel.at_target
  have shown := recorded there.inv.shadow hold late (record.1.read there.runs) (record.2.read there.runs) waits
  exact ⟨cs, there.runs, shown⟩

#print axioms LinkLayerForm.LinkClockRel.wait_recorded
#print axioms LinkLayerForm.DisabledV6EthClockRel.wait_recorded

end LinkLayerTop
