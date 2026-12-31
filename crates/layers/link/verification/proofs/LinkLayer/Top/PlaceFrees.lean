import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.ForgetNeighbourHint
import LinkLayer.Effect.Resolve4
import LinkLayer.Inv.State.Invariant
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.NextArp
import LinkLayer.Lemmas.Arp.Place
import LinkLayer.Lemmas.Arp.RefusedLookup
import LinkLayer.Lemmas.OwesFailure
import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Inv.State.Ring

/-! # When Link asks for an address its full ARP table has no place for

`resolve4_full_in_time`: a lookup with no place leaves Link's ARP timer at or before the end of the second after
the last request of every row, or IP is still owed the failure of that address. So the timer is due when the first
of the table's places comes free.

`resolve4_again_in_time`: a lookup of an address asked for in the last second leaves the timer at or before the end
of the second after that address's last request, or Link has a notice to hand up at once.

`crowded_full`: as many other addresses as there are places, asked for in the last second on the log of the rules, keep all the
places, and the table gives a lookup none.

NOT PROVED here: that the last request of a row is one in the log. The invariant puts a request of the last
second on a row whose own time is that late or later (`StateInv.asked_bound`), so `resolve4_crowded_in_time`
speaks of the rows' own times. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The table gives a lookup no place: Link's ARP timer is at or before the time at which a second has passed
since the last request of each row, and the failure its place remembers is over, or IP is still owed the failure
of that address. -/
theorem resolve4_full_in_time {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {a b : lm.State}
    {address : U32} (inv : StateInv c a q) (ran : Link.resolve4 lm.mem a a.now address = ok b)
    (single : Link.arp_group4 lm.mem a address = ok false) (warm : Link.failed4 lm.mem a a.now address = ok false)
    (addressed : 0 < a.addresses_len.val) (lacks : Link.place_of lm.mem a address = ok a.neighbours.to_slice.len)
    (full : Link.place_for lm.mem a a.now .Ours = ok a.neighbours.to_slice.len)
    (noDue : ∀ m ∈ a.neighbours.val, ¬ ArpFailureDue m a.now)
    {n : Neighbour} (row : n ∈ a.neighbours.val) {last : U64} (asked : n.asked = .At last) :
    Link.owes_failure lm.mem a (.V4 (core.num.U32.to_be_bytes address)) = ok true ∨
      b.arp_due.val ≤ activeAt (max (min U64.max (last.val + 1000)) n.failed.until.val) := by
  have ready : whenReady n.asked 1000 = min U64.max (last.val + 1000) := by rw [asked]; rfl
  have hsame : ∀ {s1}, Resolve4Due lm.mem a a.now s1 → s1 = a := fun due => by
    cases due with
    | skip => rfl
    | fail _ r =>
      obtain ⟨_, failed, run, scan⟩ := fail_due_arp_read a a.now inv.owed_up_start_lt inv.owed_up_len_le
      obtain rfl := Library.ok_inj (run.symm.trans r)
      cases failed with
      | nil => exact scan.nil_eq
      | cons _ _ =>
        have hnil : ∀ i (s1 s2 : lm.State) fs, ArpFailureScan a.now i s1 s2 fs → (∀ m ∈ s1.neighbours.val, ¬ ArpFailureDue m a.now) → fs = [] := by
          intro i s1 s2 fs hsc hno
          induction hsc with
          | done => rfl
          | skip _ _ _ ih => exact ih hno
          | expire upd _ _ => exact absurd upd.due (hno _ (List.mem_of_getElem? upd.entry))
        cases hnil _ _ _ _ scan noDue
  cases (resolve4_effect lm.mem a a.now address b).mp ran with
  | group group => exact absurd (Library.ok_inj (single.symm.trans group)) Bool.false_ne_true
  | failed _ failed due =>
    obtain rfl := (hsame due).symm
    cases failed with
    | cooling failed => exact absurd (Library.ok_inj (warm.symm.trans failed)) Bool.false_ne_true
    | owed _ owes => exact .inl owes
  | unaddressed _ _ none_ due => obtain rfl := (hsame due).symm; rw [none_] at addressed; exact absurd addressed (by simp)
  | held _ _ _ len place has _ due =>
    obtain rfl := (hsame due).symm
    obtain rfl := Library.ok_inj ((neighbours_len_eq a).symm.trans len)
    exact absurd (Library.ok_inj (place.symm.trans lacks)) has
  | taken _ _ _ len place spot _ due =>
    obtain rfl := (hsame due).symm
    obtain rfl := Library.ok_inj ((neighbours_len_eq a).symm.trans len)
    cases spot with
    | fresh _ offered room => exact absurd (Library.ok_inj (offered.symm.trans full)) room
    | own has _ => exact absurd (Library.ok_inj (place.symm.trans lacks)) has
  | @full _ _ count at_ freed next _ _ _ _ _ _ _ freedAt nextArp ask due =>
    obtain rfl := (hsame due).symm
    right
    obtain ⟨_, post⟩ := ask_at_spec { a with arp_due := next } freed
    obtain rfl := Library.ok_inj (post.run.symm.trans ask)
    have due := post.due_eq
    by_cases open_ : isPending n.kept
    · obtain ⟨_, nextRun, -, some_⟩ := next_arp_spec a
      obtain rfl := Library.ok_inj (nextRun.symm.trans nextArp)
      have below := (some_ addressed).below n row open_ (inv.nb_arp_unresolved_wanted n row open_)
      rw [arpRetryAt, ready] at below
      refine due ▸ Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans below ?_)
      unfold activeAt
      split <;> omega
    · obtain ⟨_, freedRun, least, -⟩ := freed_at_spec a
      obtain rfl := Library.ok_inj (freedRun.symm.trans freedAt)
      have below := least n row
      rw [arpFreeAt, ite_eq_right open_, ready] at below
      refine due ▸ Nat.le_trans (Nat.min_le_left _ _) ?_
      unfold activeAt
      omega

/-- As many other addresses as there are places, asked for in the last second, keep every place: each row asked in the last second, and
the table has no place for the lookup of `address`. -/
theorem crowded_full {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {a : lm.State} {address : U32}
    (inv : StateInv c a q) {others : List (List UInt8)} (distinct : others.Nodup) (crowd : a.neighbours.val.length ≤ others.length)
    (other : bytes4 address ∉ others)
    (asked : ∀ o ∈ others, ∃ at_, (o, at_) ∈ q.arp.asked ∧ a.now.val < at_ + 1000) :
    Link.place_of lm.mem a address = ok a.neighbours.to_slice.len ∧ Link.place_for lm.mem a a.now .Ours = ok a.neighbours.to_slice.len ∧
      ∀ n ∈ a.neighbours.val, bytes4 n.address ∈ others ∧
        ∃ last : U64, n.asked = .At last ∧ a.now.val < last.val + 1000 := by
  have onRow : ∀ o ∈ others, ∃ n ∈ a.neighbours.val, bytes4 n.address = o ∧
      n.kept ≠ .Empty ∧ ∃ last : U64, n.asked = .At last ∧ a.now.val < last.val + 1000 := by
    intro o member
    obtain ⟨at_, recorded, recent⟩ := asked o member
    rcases inv.asked_bound _ recorded with ⟨n, row, used, named, last, own, le⟩ | old
    · exact ⟨n, row, named, used, last, own, by simp only at le; omega⟩
    · simp only at old; omega
  have same : others.Perm (a.neighbours.val.map fun n => bytes4 n.address) := by
    refine (distinct.subperm fun o member => ?_).perm_of_length_le ?_
    · obtain ⟨n, row, named, -⟩ := onRow o member
      exact List.mem_map.mpr ⟨n, row, named⟩
    · rw [List.length_map]; exact crowd
  have once := same.nodup_iff.mp distinct
  have rows : ∀ n ∈ a.neighbours.val, bytes4 n.address ∈ others ∧ n.kept ≠ .Empty ∧
      ∃ last : U64, n.asked = .At last ∧ a.now.val < last.val + 1000 := by
    intro n row
    have named := same.mem_iff.mpr (List.mem_map.mpr ⟨n, row, rfl⟩)
    obtain ⟨m, there, alike, used, recent⟩ := onRow _ named
    obtain rfl : m = n := List.inj_on_of_nodup_map once there row alike
    exact ⟨named, used, recent⟩
  refine ⟨?_, ?_, fun n row => ⟨(rows n row).1, (rows n row).2.2⟩⟩
  · obtain ⟨idx, post⟩ := place_of_spec a address inv.nb_nodup inv.nb_used_bound inv.nb_hint_valid
    have out : ¬ idx.val < a.neighbours.val.length := fun inside => by
      obtain ⟨n, here, -, named⟩ := post.found inside
      exact other (named ▸ (rows n (List.mem_of_getElem? here)).1)
    have := post.idx_le
    obtain rfl : idx = a.neighbours.to_slice.len := by scalar_tac
    exact post.run
  · obtain ⟨r, post⟩ := place_for_spec a a.now .Ours
    have out : ¬ r.val < a.neighbours.val.length := fun inside => by
      obtain ⟨n, here, gives⟩ := post.found inside
      obtain ⟨-, used, last, own, recent⟩ := rows n (List.mem_of_getElem? here)
      have young : spacedNow n.asked a.now = false := by
        rw [Bool.eq_false_iff]
        intro old
        have := (spacedNow_iff n.asked a.now).mp old
        rw [own] at this
        simp only at this
        omega
      rcases gives with (empty | reusable) | way | way
      · exact used empty
      · have := reusable.2.2
        rw [own] at this
        simp only [retry_ms_eq] at this
        have : last.val + 1000 ≤ a.now.val := this
        omega
      · unfold givesWay at way; simp [young] at way
      · have way := way.2
        unfold givesWay at way; simp [young] at way
    have := post.le
    obtain rfl : r = a.neighbours.to_slice.len := by scalar_tac
    exact post.run

/-- While other addresses asked for in the last second keep every place, a lookup leaves Link's ARP timer at
or before the time at which the first of them may give its place away: a second after its last request, once the
failure its place remembers is over, or IP is still owed the failure of that address. -/
theorem resolve4_crowded_in_time {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {a b : lm.State}
    {address : U32} (inv : StateInv c a q) (ran : Link.resolve4 lm.mem a a.now address = ok b)
    (single : Link.arp_group4 lm.mem a address = ok false) (warm : Link.failed4 lm.mem a a.now address = ok false)
    (addressed : 0 < a.addresses_len.val) {others : List (List UInt8)} (distinct : others.Nodup)
    (crowd : a.neighbours.val.length ≤ others.length) (other : bytes4 address ∉ others)
    (asked : ∀ o ∈ others, ∃ at_, (o, at_) ∈ q.arp.asked ∧ a.now.val < at_ + 1000) :
    Link.owes_failure lm.mem a (.V4 (core.num.U32.to_be_bytes address)) = ok true ∨
      ∀ n ∈ a.neighbours.val, ∃ last : U64, n.asked = .At last ∧ a.now.val < last.val + 1000 ∧
        b.arp_due.val ≤ activeAt (max (min U64.max (last.val + 1000)) n.failed.until.val) := by
  by_cases owed : Link.owes_failure lm.mem a (.V4 (core.num.U32.to_be_bytes address)) = ok true
  · exact .inl owed
  · right
    obtain ⟨lacks, full, rows⟩ := crowded_full inv distinct crowd other asked
    have noDue : ∀ m ∈ a.neighbours.val, ¬ ArpFailureDue m a.now := by
      intro m row due
      obtain ⟨-, last, own, recent⟩ := rows m row
      have hsp := due.2.2.1
      rw [spaced_eq, ok.injEq] at hsp
      have := (spacedNow_iff m.asked a.now).mp hsp
      rw [own] at this
      simp only at this
      omega
    intro n row
    obtain ⟨-, last, own, recent⟩ := rows n row
    exact ⟨last, own, recent,
      (resolve4_full_in_time inv ran single warm addressed lacks full noDue row own).resolve_left owed⟩

/-- When the row of a place is ready to ask again. -/
private theorem ready_at_reads {s : lm.State} {place : Usize} {ready : U64} (run : Link.ready_at lm.mem s place = ok ready)
    (row : Neighbour) (here : s.neighbours.val[place.val]? = some row) : ready.val = whenReady row.asked 1000 := by
  obtain ⟨_, ran, value⟩ := ready_at_spec s place (List.getElem?_eq_some_iff.mp here).1
  obtain rfl := Library.ok_inj (ran.symm.trans run)
  exact value row here

/-- A lookup of an address asked for in the last second, whose link address Link does not hold: Link's ARP timer is
at or before the end of the second after the last request of its row. Or Link has no credit for a new round, and
then it has a notice to hand up. -/
theorem resolve4_again_in_time {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {a b : lm.State}
    {address : U32} (inv : StateInv c a q) (ran : Link.resolve4 lm.mem a a.now address = ok b)
    (single : Link.arp_group4 lm.mem a address = ok false) (warm : Link.failed4 lm.mem a a.now address = ok false)
    (addressed : 0 < a.addresses_len.val)
    (unheld : ∀ n ∈ a.neighbours.val, n.address = address → ¬ (n.kept = .Resolved ∧ a.now.val < n.until.val))
    {at_ : Nat} (recorded : (bytes4 address, at_) ∈ q.arp.asked) (recent : a.now.val < at_ + 1000) :
    0 < b.owed_up_len.val ∨ ∃ n ∈ a.neighbours.val, n.address = address ∧ ∃ last : U64, n.asked = .At last ∧
      at_ ≤ last.val ∧ b.arp_due.val ≤ activeAt (min U64.max (last.val + 1000)) := by
  obtain ⟨m, row, used, named, last, own, le⟩ : ∃ m ∈ a.neighbours.val, m.kept ≠ .Empty ∧ m.address = address ∧
      ∃ last : U64, m.asked = .At last ∧ at_ ≤ last.val := by
    rcases inv.asked_bound _ recorded with ⟨n, row, used, named, last, own, le⟩ | old
    · exact ⟨n, row, used, bytes4_inj named, last, own, le⟩
    · simp only at old; omega
  obtain ⟨idx, found⟩ := place_of_spec a address inv.nb_nodup inv.nb_used_bound inv.nb_hint_valid
  have inside : idx.val < a.neighbours.val.length := by
    by_contra out
    obtain ⟨j, bound, here⟩ := List.getElem_of_mem row
    have small : j < a.neighbours.val.length := bound
    exact found.none_before j (by omega) m (by rw [List.getElem?_eq_getElem bound, here]) used named
  obtain ⟨n, here, busy, alike⟩ := found.found inside
  obtain rfl : n = m := by
    obtain ⟨j, bound, there⟩ := List.getElem_of_mem row
    have small : j < a.neighbours.val.length := bound
    by_contra differ
    refine inv.nb_nodup idx.val j inside small (fun same => differ ?_) n m here
      (by rw [List.getElem?_eq_getElem bound, there]) busy used (alike.trans named.symm)
    subst same
    rw [List.getElem?_eq_getElem bound, there] at here
    exact (Option.some.inj here).symm
  have has : idx ≠ a.neighbours.to_slice.len := fun same => by rw [same, nb_slice_len] at inside; exact lt_irrefl _ inside
  have hdueCases : ∀ {s1}, Resolve4Due lm.mem a a.now s1 → 0 < s1.owed_up_len.val ∨ s1 = a := fun due => by
    cases due with
    | skip => exact .inr rfl
    | fail _ r =>
      obtain ⟨_, failed, run, scan⟩ := fail_due_arp_read a a.now inv.owed_up_start_lt inv.owed_up_len_le
      obtain rfl := Library.ok_inj (run.symm.trans r)
      have queued := scan.len_eq
      cases failed with
      | nil => exact .inr scan.nil_eq
      | cons _ _ => exact .inl (by simp only [List.length_cons] at queued; omega)
  cases (resolve4_effect lm.mem a a.now address b).mp ran with
  | group group => exact absurd (Library.ok_inj (single.symm.trans group)) Bool.false_ne_true
  | failed _ failed due =>
    rcases hdueCases due with hpos | hEq
    · exact .inl hpos
    · obtain rfl := hEq.symm
      cases failed with
      | cooling failed => exact absurd (Library.ok_inj (warm.symm.trans failed)) Bool.false_ne_true
      | owed _ owes => exact .inl (LinkLayerOwesFailure.owes_failure_waits owes)
  | unaddressed _ _ none_ due =>
    rcases hdueCases due with hpos | hEq
    · exact .inl hpos
    · obtain rfl := hEq.symm; rw [none_] at addressed; exact absurd addressed (by simp)
  | held _ _ _ len place _ held due =>
    rcases hdueCases due with hpos | hEq
    · exact .inl hpos
    · obtain rfl := hEq.symm
      obtain rfl := Library.ok_inj (found.run.symm.trans place)
      rw [held_eq_spec, here] at held
      exact absurd (by simpa using Library.ok_inj held) (unheld n row alike)
  | full _ _ _ len place lacks _ _ _ ask due =>
    rcases hdueCases due with hpos | hEq
    · obtain ⟨_, post⟩ := ask_at_spec _ _
      obtain rfl := Library.ok_inj (post.run.symm.trans ask)
      exact .inl (by rw [post.frame]; exact hpos)
    · obtain rfl := hEq.symm
      obtain rfl := Library.ok_inj (len.symm.trans (neighbours_len_eq a))
      exact absurd ((Library.ok_inj (found.run.symm.trans place)).trans lacks) has
  | @taken s1 _ count at' p _ _ _ len place spot tail due =>
    rcases hdueCases due with hpos | hEq
    · refine .inl ?_
      cases tail with
      | noCredit => exact hpos
      | write _ _ _ _ forget _ _ _ ask =>
        rw [forget_neighbour_hint_eq, ok.injEq] at forget
        subst forget
        obtain ⟨_, post⟩ := ask_at_spec _ _
        obtain rfl := Library.ok_inj (post.run.symm.trans ask)
        rw [post.frame]
        exact hpos
    · obtain rfl := hEq.symm
      obtain rfl := Library.ok_inj (len.symm.trans (neighbours_len_eq a))
      obtain rfl := Library.ok_inj (found.run.symm.trans place)
      cases spot with
      | fresh lacks _ _ => exact absurd lacks has
      | own _ _ =>
        cases tail with
        | noCredit asRef read settled denied =>
          exact .inl (refused_lookup_owes inv.owed_up_len_le inv.notice_places.room (.own ‹_› ‹_›) asRef read settled denied)
        | @write rows rowsMut before n' back put used1 ready s1' _ asRef read _ _ forget asMut write readyAt ask =>
          right
          refine ⟨n, row, alike, last, own, le, ?_⟩
          rw [forget_neighbour_hint_eq, ok.injEq] at forget
          subst forget
          change lm.mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut a.neighbours = ok (rowsMut, back) at asMut
          rw [mem_nb_mut, ok.injEq, Prod.mk.injEq] at asMut
          obtain ⟨rfl, rfl⟩ := asMut
          obtain ⟨bound, there, wrote⟩ := nb_index_mut_bounds a.neighbours idx n' put write
          obtain rfl : n' = n := Option.some.inj (there.symm.trans here)
          have value := ready_at_reads readyAt (lookupRow idx a.neighbours.to_slice.len (pendingAt idx a.neighbours.to_slice.len before) address n')
            (by change (a.neighbours.back _).val[idx.val]? = _
                rw [wrote, List.getElem?_set_self bound])
          have kept : (lookupRow idx a.neighbours.to_slice.len (pendingAt idx a.neighbours.to_slice.len before) address n').asked = n'.asked := by
            change (roundRow _ (startRow _ _ _ _)).asked = _
            rw [roundRow_asked, startRow, ite_eq_right has]
          rw [kept, own] at value
          obtain ⟨_, post⟩ := ask_at_spec _ ready
          obtain rfl := Library.ok_inj (post.run.symm.trans ask)
          rw [post.due_eq, value]
          exact Nat.min_le_left _ _

end LinkLayerTop
