import LinkLayer.Effect.FailDueArp
import LinkLayer.Inv.State.Ring

/-! # The ARP failure pass, run twice at one instant

`Link::fail_due_arp` fails each spent resolution (three requests sent, the
last one `RETRY_MS` ago) whose notice the owed-up ring has room for. A link
reserves a place in that ring for every live resolution
(`ResolutionCapacity`), so the pass never meets a full ring with a spent
row: after it no row is spent (`no_spent_of_fail`), and a second pass at
the same instant changes nothing (`fail_due_arp_stalled`). The pass writes
only the neighbour table and the owed-up ring (`ArpFailureScan.frame`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

/-- No resolution is spent at `now`: the ARP failure pass has nothing to
fail. -/
def NoSpent (s : lm.State) (now : U64) : Prop :=
  ∀ row ∈ s.neighbours.val, ¬ ArpFailureDue row now

/-- The scan writes only the neighbour table and the owed-up ring. -/
theorem _root_.LinkLayerState.ArpFailureScan.frame {now : U64} {i : Nat} {s final : lm.State} {failed : List U32}
    (scan : ArpFailureScan now i s final failed) :
    final = { s with
      neighbours := final.neighbours, owed_up := final.owed_up, owed_up_len := final.owed_up_len } := by
  induction scan with
  | done s => rfl
  | skip _ _ _ ih => exact ih
  | expire step _ ih =>
    exact ih.trans (by conv_lhs => rw [step.fields])

/-- The scan leaves the places of the notices. -/
theorem _root_.LinkLayerState.ArpFailureScan.up_places {now : U64} {i : Nat} {s final : lm.State} {failed : List U32}
    (scan : ArpFailureScan now i s final failed) : final.owed_up.val.length = s.owed_up.val.length := by
  induction scan with
  | done _ => rfl
  | skip _ _ _ ih => exact ih
  | expire step _ ih => exact ih.trans step.places

/-- The scan only queues notices. -/
theorem _root_.LinkLayerState.ArpFailureScan.len_le {now : U64} {i : Nat} {s final : lm.State} {failed : List U32}
    (scan : ArpFailureScan now i s final failed) : s.owed_up_len.val ≤ final.owed_up_len.val := by
  induction scan with
  | done s => exact le_refl _
  | skip _ _ _ ih => exact ih
  | expire step _ ih => rw [step.length] at ih; omega

/-- The notices a scan queues are the addresses it fails, in order. -/
theorem _root_.LinkLayerState.ArpFailureScan.ring {now : U64} {i : Nat} {s final : lm.State} {failed : List U32}
    (scan : ArpFailureScan now i s final failed) :
    ringElems final.owed_up.val final.owed_up_start.val final.owed_up_len.val final.owed_up.val.length =
      ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val s.owed_up.val.length ++
        failed.map OwedUp.Unreachable4 := by
  induction scan with
  | done _ => simp
  | skip _ _ _ ih => exact ih
  | expire step _ ih =>
    rw [ih, step.queue, List.append_assoc]; rfl

/-- The scan from `i` leaves the rows before `i` as they are. -/
theorem _root_.LinkLayerState.ArpFailureScan.rows_before {now : U64} {i : Nat} {s final : lm.State} {failed : List U32}
    (scan : ArpFailureScan now i s final failed) :
    ∀ j < i, final.neighbours.val[j]? = s.neighbours.val[j]? := by
  induction scan with
  | done s => intro j _; rfl
  | skip _ _ _ ih => intro j hj; exact ih j (by omega)
  | @expire index s updated final row failed step _ ih =>
    intro j hj
    rw [ih j (by omega), step.neighbours, List.getElem?_set_ne (by omega)]

/-- A row the scan from `i` left spent was skipped for a full ring. -/
theorem _root_.LinkLayerState.ArpFailureScan.spent {now : U64} {i : Nat} {s final : lm.State} {failed : List U32}
    (scan : ArpFailureScan now i s final failed) :
    ∀ j, i ≤ j → ∀ row, final.neighbours.val[j]? = some row → ArpFailureDue row now →
      final.owed_up.val.length ≤ final.owed_up_len.val := by
  induction scan with
  | done s =>
    intro j hj row entry _
    rw [List.getElem?_eq_none (by omega)] at entry
    cases entry
  | @skip index s final r failed entry blocked rest ih =>
    intro j hj row entry' due
    by_cases at_i : j = index
    · subst at_i
      rw [rest.rows_before j (by omega), entry] at entry'
      cases entry'
      rcases blocked with full | notDue
      · have := rest.len_le
        have := rest.places
        omega
      · exact absurd due notDue
    · exact ih j (by omega) row entry' due
  | @expire index s updated final r failed step rest ih =>
    intro j hj row entry' due
    by_cases at_i : j = index
    · subst at_i
      have inside : j < s.neighbours.val.length := (List.getElem?_eq_some_iff.mp step.entry).1
      rw [rest.rows_before j (by omega), step.neighbours, List.getElem?_set_self inside] at entry'
      cases entry'
      have kept := due.1
      simp [LinkEffect.failedRow, LinkEffect.emptiedRow] at kept
    · exact ih j (by omega) row entry' due

/-- **After the ARP failure pass no resolution is spent**, when the link it
leaves has room reserved for every live resolution. -/
theorem no_spent_of_fail {s final : lm.State} {now : U64}
    (start : s.owed_up_start.val < s.owed_up.val.length) (length : s.owed_up_len.val ≤ s.owed_up.val.length)
    (run : Link.fail_due_arp lm.mem s now = ok final) (cap : ResolutionCapacity final) :
    NoSpent final now := by
  obtain ⟨final', failed, run', scan⟩ := fail_due_arp_read s now start length
  rw [run, ok.injEq] at run'
  subst run'
  intro row mem due
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
  have full := scan.spent j (Nat.zero_le _) _ (List.getElem?_eq_getElem hj) due
  have room := cap.room_for_arp mem due.1
  omega

/-- **The ARP failure pass, run where no resolution is spent, changes
nothing.** -/
theorem fail_rest {s : lm.State} {now : U64} (none : NoSpent s now) :
    Link.fail_due_arp lm.mem s now = ok s :=
  fail_due_arp_stalled s now (Or.inr none)

/-- What the ARP failure pass writes: the neighbour table and the owed-up
ring, the latter only growing and with as many places. -/
theorem fail_frame {s final : lm.State} {now : U64}
    (start : s.owed_up_start.val < s.owed_up.val.length) (length : s.owed_up_len.val ≤ s.owed_up.val.length)
    (run : Link.fail_due_arp lm.mem s now = ok final) :
    final = { s with
      neighbours := final.neighbours, owed_up := final.owed_up, owed_up_len := final.owed_up_len } ∧
      s.owed_up_len.val ≤ final.owed_up_len.val ∧ final.owed_up.val.length = s.owed_up.val.length := by
  obtain ⟨final', failed, run', scan⟩ := fail_due_arp_read s now start length
  rw [run, ok.injEq] at run'
  subst run'
  exact ⟨scan.frame, scan.len_le, scan.up_places⟩

end LinkDriven
