import LinkLayer.Top.Waits

/-! # No row for an address, and no place for one

`NoPlaceUntil link address t`: at `t` a lookup of `address` found the table full. So it finds it until Link's ARP timer
goes, for the timer is set to the first time a row gives its place away or is asked for again. Only an ARP packet ends
that earlier (`noPlaceKeeper`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b : lm.State} {address : U32} {now t u : U64}

/-- No row is for `address`, and until the ARP timer goes each row stays as it is. -/
structure NoPlace (link : lm.State) (address : U32) : Prop where
  timed : link.arp_due.val < U64.max
  others : ∀ n ∈ link.neighbours.val, n.kept ≠ .Empty → n.address ≠ address
  rests : ∀ n ∈ link.neighbours.val, link.arp_due.val ≤ restsUntil n
  ready : ∀ n ∈ link.neighbours.val, restsUntil n ≤ whenReady n.asked 1000
  wanted : ∀ n ∈ link.neighbours.val, isPending n.kept → n.want = .Yes

private theorem rests_until_free (n : Neighbour) : restsUntil n ≤ arpFreeAt n := by
  have : whenReady n.asked 1000 ≤ U64.max := by cases n.asked <;> simp [whenReady]
  unfold restsUntil arpFreeAt arpRetryAt
  split
  · split <;> omega
  · exact le_rfl

/-- A lookup finds the table as full, and sets the timer to no later than any row rests. -/
private theorem NoPlace.resolve4 {other : U32} (none_ : NoPlace a address)
    (table : LinkCoherent a ∧ Distinct a) (cleared : EmptyCleared a.neighbours) (le : now.val ≤ t.val) (early : t.val < a.arp_due.val)
    (ran : Link.resolve4 lm.mem a now other = ok b) : t.val < b.arp_due.val ∧ NoPlace b address := by
  obtain ⟨timed, others, rests, ready, wanted⟩ := none_
  rcases lookup_wrote table cleared le ran with rfl | ⟨s1, due, wrote⟩
  · exact ⟨early, timed, others, rests, ready, wanted⟩
  · have hs1 : s1 = a := by
      cases due with
      | skip => rfl
      | fail hge _ => exact absurd hge (by scalar_tac)
    obtain rfl := hs1.symm
    cases wrote with
    | same same => exact same ▸ ⟨early, timed, others, rests, ready, wanted⟩
    | full addressed freedAt nextArp rows due =>
      obtain ⟨freed, freedRun, least, free⟩ := freed_at_spec a
      obtain rfl := Library.ok_inj (freedRun.symm.trans freedAt)
      obtain ⟨_, nextRun, -, next⟩ := next_arp_spec a
      obtain rfl := Library.ok_inj (nextRun.symm.trans nextArp)
      have ⟨below, reached⟩ := next addressed
      have free : a.arp_due.val ≤ freed.val := by
        rcases free with ⟨-, never⟩ | ⟨n, member, first⟩
        · omega
        · exact first ▸ (rests n member).trans (rests_until_free n)
      have top : t.val < U64.max - 1 := by omega
      unfold activeAt at due below reached
      have open_rests {n : Neighbour} (open_ : isPending n.kept) : restsUntil n = arpRetryAt n := ite_eq_left open_
      refine ⟨due ▸ lt_min (lt_min (early.trans_le free) top) ?_, by omega, rows ▸ others, fun n member => ?_,
        rows ▸ ready, rows ▸ wanted⟩
      · rcases reached with never | ⟨n, member, open_, -, value⟩
        · omega
        · exact value ▸ lt_min (early.trans_le (open_rests open_ ▸ rests n member)) top
      · rw [rows] at member
        by_cases open_ : isPending n.kept
        · rw [due, open_rests open_]
          exact (min_le_right _ _).trans ((below n member open_ (wanted n member open_)).trans (min_le_left _ _))
        · have least := least n member
          rw [arpFreeAt, ite_eq_right open_] at least
          rw [due, restsUntil, ite_eq_right open_]
          exact ((min_le_left _ _).trans (min_le_left _ _)).trans least
    | @row _ old row here wrote same asks due =>
      have member := List.mem_of_getElem? here
      obtain ⟨used, -, named, as_long⟩ := same (early.trans_le (rests old member))
      have asked := asks.2 (early.trans_le (rests old member))
      have after := (rests old member).trans (ready old member)
      rw [asked] at due
      unfold activeAt at due
      have each {P : Neighbour → Prop} (kept : ∀ n ∈ a.neighbours.val, P n) (one : P row) : ∀ n ∈ b.neighbours.val, P n := by
        rw [wrote]
        exact fun n member => (List.mem_or_eq_of_mem_set member).elim (kept n) (· ▸ one)
      exact ⟨by omega, by omega, each others fun _ => named ▸ others old member used,
        each (fun n member => by have := rests n member; omega) (by have := rests old member; omega),
        each ready (as_long ▸ asked ▸ ready old member), each wanted fun _ => asks.1⟩

/-- What it is kept with: the table in order, and the timer past `t` while the clock is not. -/
structure NoPlaceUntil (link : lm.State) (address : U32) (t : U64) : Prop where
  table : LinkCoherent link ∧ Distinct link
  cleared : EmptyCleared link.neighbours
  lacks : link.now.val ≤ t.val → t.val < link.arp_due.val ∧ NoPlace link address

/-- As long as the timer has not gone. -/
theorem NoPlaceUntil.later (none_ : NoPlaceUntil a address t) (clock : a.now.val ≤ t.val) (early : u.val < a.arp_due.val) :
    NoPlaceUntil a address u :=
  ⟨none_.table, none_.cleared, fun _ => ⟨early, (none_.lacks clock).2⟩⟩

theorem NoPlaceUntil.waits (none_ : NoPlaceUntil a address t) (clock : a.now.val ≤ t.val) : Waits4 a address t :=
  have ⟨early, none_⟩ := none_.lacks clock
  .inr fun n member => ⟨none_.others n member, early.trans_le (none_.rests n member)⟩

theorem NoPlace.of_rows (none_ : NoPlace a address) (rows : b.neighbours = a.neighbours)
    (timer : b.arp_due = a.arp_due) : NoPlace b address := by
  obtain ⟨timed, others, rests, ready, wanted⟩ := none_
  constructor <;> simpa only [rows, timer]

/-- Every step of a call keeps it, but an ARP packet and a new address. -/
theorem noPlaceKeeper : Keeper (lm := lm) (NoPlaceUntil · address t) (fun _ => False) True False := by
  have clock (start : U64) : Keeper (lm := lm) fun s => start.val ≤ s.now.val :=
    clockKeeper (R := fun now => start.val ≤ now.val) fun _ le => le.trans (le_advancedNow _ _)
  exact {
    advance := fun {a now} _ h => ⟨neighbourReadyKeeper.advance trivial h.table, h.cleared, fun le =>
      have ⟨early, none_⟩ := h.lacks ((le_advancedNow a.now now).trans le)
      ⟨early, none_.of_rows rfl rfl⟩⟩
    unch := fun h same step => ⟨neighbourReadyKeeper.unch h.table same (step.mono False.elim),
      emptyClearedKeeper.unch h.cleared same (step.mono False.elim), fun le =>
        have ⟨early, none_⟩ := h.lacks (step.clock ▸ le)
        have timer := step.timer
        ⟨timer ▸ early, none_.of_rows same.1 timer⟩⟩
    dfs := fun {a b _ _} h ran => ⟨neighbourReadyKeeper.dfs h.table ran, emptyClearedKeeper.dfs h.cleared ran, fun le => by
      have ⟨early, none_⟩ := h.lacks (((clock a.now).dfs (Nat.le_refl _) ran).trans le)
      cases (destination_for_send_effect lm.mem _ _ _).mp ran with
      | kept => exact ⟨early, none_⟩
      | remembered _ _ remember =>
        cases (remember_neighbour_effect lm.mem _ _ _).mp remember
        exact ⟨early, none_.of_rows rfl rfl⟩⟩
    resolve4 := fun {a _ _ _} h at_ ran => ⟨neighbourReadyKeeper.resolve4 h.table at_ ran, emptyClearedKeeper.resolve4 h.cleared at_ ran,
      fun le =>
        have before := ((clock a.now).resolve4 (Nat.le_refl _) at_ ran).trans le
        have ⟨early, none_⟩ := h.lacks before
        none_.resolve4 h.table h.cleared (at_.trans before) early ran⟩
    requestHeader := fun {a b o} h ran => ⟨neighbourReadyKeeper.requestHeader h.table ran, emptyClearedKeeper.requestHeader h.cleared ran,
      fun le => by
        have before := ((clock a.now).requestHeader (Nat.le_refl _) ran).trans le
        cases (request_header_effect lm.mem a o b).mp ran with
        | early _ => exact h.lacks before
        | scanned due _ _ => exact absurd (UScalar.lt_equiv _ _ |>.mpr (before.trans_lt (h.lacks before).1)) due⟩
    writeRequest := fun {a _ _ _} h ran => ⟨neighbourReadyKeeper.writeRequest h.table ran, emptyClearedKeeper.writeRequest h.cleared ran,
      fun le => by
        have before := ((clock a.now).writeRequest (Nat.le_refl _) ran).trans le
        have ⟨early, none_⟩ := h.lacks before
        obtain ⟨_, _, wanted, len, same, -⟩ := write_request_effect lm.mem ran
        obtain rfl := Library.ok_inj ((neighbours_len_eq a).symm.trans len)
        obtain ⟨at_, found⟩ := wanted_spec a a.now
        obtain rfl := Library.ok_inj (found.run.symm.trans wanted)
        rcases found.idx_le.eq_or_lt with last | inside
        · rw [same (UScalar.eq_of_val_eq (by rw [nb_slice_len]; exact last))]; exact ⟨early, none_⟩
        · obtain ⟨-, n, here, -, -, unspent, spaced⟩ := found.found inside
          exact absurd (early.trans_le (none_.rests n (List.mem_of_getElem? here)))
            (not_resting ((spacedNow_iff n.asked a.now).mpr spaced) (fun _ all => absurd all unspent.ne) before)⟩
    failDueArp := fun {a _ _} h at_ ran => ⟨neighbourReadyKeeper.failDueArp h.table at_ ran, emptyClearedKeeper.failDueArp h.cleared at_ ran,
      fun le => by
        have before := ((clock a.now).failDueArp (Nat.le_refl _) at_ ran).trans le
        refine fail_due_arp_preserves (P := fun s => t.val < s.arp_due.val ∧ NoPlace s address)
          (fun old queue => have keep := queue_up_keeps_parts lm.mem queue
            ⟨keep.arp_due ▸ old.1, old.2.of_rows keep.neighbours keep.arp_due⟩)
          (fun {_ _ n _ _ late} old here _ _ => ?_) (h.lacks before) ran
        exact absurd (old.1.trans_le (old.2.rests n (List.mem_of_getElem? here)))
          (not_resting late.1 (fun _ _ => late.2) (at_.trans before))⟩
    arp := fun heard _ _ => heard.elim
    notice := fun took fewer h => ⟨neighbourReadyKeeper.notice took fewer h.table, h.cleared, fun le =>
      ⟨(h.lacks le).1, (h.lacks le).2.of_rows rfl rfl⟩⟩ }

#print axioms noPlaceKeeper

end LinkLayerTop
