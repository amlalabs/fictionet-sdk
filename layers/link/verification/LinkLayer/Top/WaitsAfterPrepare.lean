import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Top.WaitsAfterLookup

/-! # A lookup waits until Link's wake

`LookupWaits.prepare`: a lookup was put off without a time, and Link then offers no frame of its own at the
same clock. If Link's wake is after the clock, nothing changes for the hop before the wake, but by an ARP
packet. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerTop

variable {a b : ArrayLink} {address : U32} {now : U64} {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}

/-- `b` has the ARP rows, the addresses and the ARP timer of `a`. -/
private structure ArpKept (a b : ArrayLink) : Prop where
  rows : b.neighbours = a.neighbours
  addresses : b.addresses_len = a.addresses_len
  timer : b.arp_due = a.arp_due

/-- The clock, the timers and the prune of a `prepare` keep the ARP side. -/
private theorem settle_kept (inv : StateInv c a q) {s1 s2 s3 : ArrayLink} (settle : PrepareSettle Mem a now s1 s2 s3) :
    ArpKept a s3 ∧ s3.now = s1.now ∧ ∃ q', StateInv c s3 q' := by
  obtain rfl := Library.ok_inj ((advance_eq Mem a now).symm.trans settle.advance)
  have inv1 : StateInv c (advancedLink a now) _ :=
    inv.tick (advancedNow a.now now) (by rw [advancedNow_val]; exact Nat.le_max_right _ _)
  have timed : ArpKept a s2 ∧ s2.now = (advancedLink a now).now ∧ ∃ q', StateInv c s2 q' := by
    cases settle.timers with
    | early _ => exact ⟨⟨rfl, rfl, rfl⟩, rfl, _, inv1⟩
    | due due ran =>
      obtain ⟨_, _, _, post⟩ := timers_spec inv1 due
      obtain rfl := Library.ok_inj (post.run.symm.trans ran)
      obtain ⟨addresses, rows, -, timer, -⟩ := post.fields_kept
      exact ⟨⟨rows, addresses, timer⟩, post.now_eq, _, post.inv⟩
  obtain ⟨kept, clock, _, inv2⟩ := timed
  cases settle.prune with
  | empty _ => exact ⟨kept, clock, _, inv2⟩
  | owed _ ran =>
    obtain ⟨_, _, _, post⟩ := prune_owed_spec inv2
    rw [← clock] at ran
    obtain rfl := Library.ok_inj (post.run.symm.trans ran)
    obtain ⟨addresses, rows, -, timer, -⟩ := post.fields_kept
    exact ⟨⟨rows.trans kept.rows, addresses.trans kept.addresses, timer.trans kept.timer⟩, post.now_eq.trans clock, _, post.inv⟩

/-- The ARP step of a `prepare` that offers no frame and leaves no notice owed keeps the rows, and moves only a
timer that has come. -/
private theorem step_kept (inv : StateInv c a q) (step : PrepareArp Mem a.now a none b) (none_ : b.owed_up_len.val = 0) :
    b.neighbours = a.neighbours ∧ b.addresses_len = a.addresses_len ∧
      (b.arp_due = a.arp_due ∨ a.arp_due.val ≤ a.now.val) := by
  cases step with
  | quiet _ => exact ⟨rfl, rfl, .inl rfl⟩
  | request late ran =>
    rw [(request_header_none_exact inv ran).quiet none_]
    exact ⟨rfl, rfl, .inr (Nat.le_of_not_lt late)⟩

/-- A `prepare` that offers no frame and leaves no notice owed keeps the rows, and moves only a timer that has
come. -/
private theorem prepare_kept (inv : StateInv c a q) (ran : linkLayer.prepare a now = ok (none, b))
    (none_ : b.owed_up_len.val = 0) :
    b.neighbours = a.neighbours ∧ b.addresses_len = a.addresses_len ∧
      (b.arp_due = a.arp_due ∨ a.arp_due.val ≤ (advancedNow a.now now).val) := by
  have clocked {s1 s2 s3 : ArrayLink} (settle : PrepareSettle Mem a now s1 s2 s3) : s1.now = advancedNow a.now now :=
    congrArg (·.now) (Library.ok_inj (settle.advance.symm.trans (advance_eq Mem a now)))
  cases (prepare_effect Mem a now none b).mp ran with
  | held settle _ held =>
    obtain ⟨kept, -, -⟩ := settle_kept inv settle
    cases held <;> exact ⟨kept.rows, kept.addresses, .inl kept.timer⟩
  | due settle _ _ _ _ _ next step =>
    obtain ⟨kept, clock, _, inv3⟩ := settle_kept inv settle
    obtain ⟨_, nextRun, bound, -⟩ := next_due_spec _ inv3.own_len_le
    obtain rfl := Library.ok_inj (nextRun.symm.trans next)
    rw [← clock] at step
    obtain ⟨rows, addresses, timer⟩ := step_kept (inv3.with_due bound) step none_
    rw [← clocked settle, ← clock, ← kept.timer]
    exact ⟨rows.trans kept.rows, addresses.trans kept.addresses, timer⟩
  | idle settle _ _ _ step =>
    obtain ⟨kept, clock, _, inv3⟩ := settle_kept inv settle
    rw [← clock] at step
    obtain ⟨rows, addresses, timer⟩ := step_kept inv3 step none_
    rw [← clocked settle, ← clock, ← kept.timer]
    exact ⟨rows.trans kept.rows, addresses.trans kept.addresses, timer⟩

/-- A lookup was put off at Link's clock, and Link offers no frame at that clock. If its wake is after the clock
and before the end of time, the lookup waits until the wake. -/
theorem LookupWaits.prepare (waits : LookupWaits a address) (inv : StateInv c a q) {q' : _root_.Link.Calls.State}
    (after : StateInv c b q') (same : now.val ≤ a.now.val)
    (ran : linkLayer.prepare a now = ok (none, b)) (free : b.deferred = .Never) {wake : U64}
    (wakes : linkLayer.wake b = ok wake) (later : a.now.val < wake.val) (ends : wake.val < U64.max)
    {t : U64} (soon : t.val < wake.val) : Waits4 b address t := by
  have clear : b.deferred ≠ .At b.now := by rw [free]; exact nofun
  obtain ⟨-, none_, before, -⟩ := link_quiet clear wakes soon
  obtain ⟨-, -, clock, -⟩ := link_quiet clear wakes later
  obtain ⟨rows, addresses, timer⟩ := prepare_kept inv ran none_
  have young : ∀ n ∈ a.neighbours.val, n.kept = .Unresolved → b.arp_due.val ≤ whenReady n.asked 1000 :=
    fun n row open_ => (after.arp_due_bound (addresses ▸ waits.addressed) n (rows ▸ row) open_
      (after.nb_arp_unresolved_wanted n (rows ▸ row) open_)).trans (Nat.min_le_left _ _)
  rcases waits.timer with ⟨n, row, open_, named⟩ | due
  · exact .inl ⟨n, rows ▸ row, open_, named, before.trans_le (young n row open_)⟩
  · rcases timer with kept | come
    · exact (waits.until_timer t (kept ▸ before)).of_rows rows
    · rw [advancedNow_val] at come
      obtain ⟨n, row, open_, ready⟩ := due (by omega) (by omega)
      have := young n row open_
      omega

end LinkLayerTop
