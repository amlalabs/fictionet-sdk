import FictionetEngineDns
import Queue
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Dns.Cancel
import DnsEngine.Effect.Lookup.RemoveHandle
import DnsEngine.Effect.Slots.Find
import DnsEngine.Effect.Slots.FindFrom
import DnsEngine.Effect.Slots.Slot
import DnsEngine.Effect.Slots.RemoveAt
import DnsEngine.Effect.Table.DropWhere
import DnsEngine.Effect.Table.HandleIs
import DnsEngine.Lemmas.Resolver.Live

/-! # DNS engine: a cancelled lookup

`Dns.cancel` (`Input::Cancel`, `crates/engines/dns/src/lib.rs`) is how a caller
gives up a lookup. `cancel_retracts` says what it does to the translated
engine, for every engine state whose lookup list fits its table:

* every lookup with that handle leaves the lookup list, and the others stay
  in their order (`live`);
* when a live lookup had that handle, its queued queries leave the output
  queue and every other output stays, in order (an earlier lookup's result
  with the same handle is never taken); when none had it, every queued
  output of that handle (the result its ended lookup left) leaves the queue
  and the others stay in order.

No lookup is left to send for that handle and none of its queries is queued,
so nothing more is sent for it. The proof reads `cancel`, `remove_handle`,
`find_from`, `remove_at` and `drop_where` through their effect lemmas. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEngineCancel

variable {L S A C Q P X : Std.Usize}

/-- Whether a lookup has `handle`: what the `HandleIs` row test answers. -/
def handleHit (handle : Std.U64) (p : Pending S A) : Bool := decide (p.request.handle = handle)

/-- A search for `handle` from position `from_` that answered `r`: no row
before `r` from `from_` on has `handle`, and the row at `r` has it when `r`
is below the count. -/
private theorem handle_search (s : slots.Slots (Pending S A) L) (handle : Std.U64)
    (hcnt : s.count.val ≤ L.val) (from_ : Nat) (r : Std.Usize) (hfrom : from_ ≤ s.count.val)
    (hr : r.val = DnsEffect.Slots.findFrom s (handleHit handle) from_) :
    from_ ≤ r.val ∧ r.val ≤ s.count.val ∧
      (∀ i, from_ ≤ i → i < r.val → ∀ p, rowAt s i = some p → p.request.handle ≠ handle) ∧
      (r.val < s.count.val → ∃ p, rowAt s r.val = some p ∧ p.request.handle = handle) := by
  have hle := DnsEffect.Slots.findFrom_le s (handleHit handle) from_
  refine ⟨by rw [hr]; exact DnsEffect.Slots.le_findFrom s _ from_ hfrom, by rw [hr]; exact hle,
    fun i h1 h2 p hp => ?_, fun hlt => ?_⟩
  · have hpick := DnsEffect.Slots.not_picks_before s (handleHit handle) from_ i h1 (by omega)
    unfold DnsEffect.Slots.picks at hpick
    rw [← rowAt_entryAt s i (by omega), hp] at hpick
    simpa [handleHit] using hpick
  · have hpick := DnsEffect.Slots.picks_findFrom s (handleHit handle) from_ (by omega)
    rw [← hr] at hpick
    unfold DnsEffect.Slots.picks at hpick
    rw [← rowAt_entryAt s r.val (by omega)] at hpick
    cases hrow : rowAt s r.val with
    | none => rw [hrow] at hpick; simp at hpick
    | some p => rw [hrow] at hpick; exact ⟨p, rfl, by simpa [handleHit] using hpick⟩

/-- Dropping, from a list, an entry whose row is not kept leaves the kept
rows as they were. -/
theorem filter_filterMap_eraseIdx {α β : Type} (l : List α) (f : α → Option β)
    (keep : β → Bool) (i : Nat) (hi : i < l.length) (p : β) (hp : f (l[i]'hi) = some p)
    (hk : keep p = false) :
    ((l.eraseIdx i).filterMap f).filter keep = (l.filterMap f).filter keep := by
  have hsplit : l = l.take i ++ l[i]'hi :: l.drop (i + 1) := by
    have h := List.take_append_drop i l
    rw [List.drop_eq_getElem_cons hi] at h
    exact h.symm
  conv => rhs; rw [hsplit]
  rw [List.eraseIdx_eq_take_drop_succ, List.filterMap_append, List.filterMap_append,
    List.filterMap_cons, hp]
  simp [List.filter_append, hk]

/-- The rounds of `remove_handle` from position `at_`, which holds a row with
`handle` unless it is the count, with no such row before it: they remove
every row with `handle`, keep the others in order, and gain credits exactly
when a row was removed. -/
private theorem remove_handle_from (handle : Std.U64) {s s' : slots.Slots (Pending S A) L}
    {credits credits' : Std.U64} {at_ : Std.Usize}
    (run : DnsEffect.Lookup.RemoveHandleFrom handle s credits at_ credits' s') :
    s.count.val ≤ L.val → at_.val ≤ s.count.val →
    (∀ i, i < at_.val → ∀ p, rowAt s i = some p → p.request.handle ≠ handle) →
    (at_.val < s.count.val → ∃ p, rowAt s at_.val = some p ∧ p.request.handle = handle) →
    live s' = (live s).filter (keeps handle) ∧ credits.val ≤ credits'.val ∧
      (at_.val < s.count.val → credits.val < credits'.val) := by
  induction run with
  | @done s _ _ h =>
    intro _ _ hpre _
    have hall := live_all_keep s handle (fun i hi p hp => hpre i (by omega) p hp)
    rw [List.filter_eq_self.mpr hall]
    exact ⟨rfl, le_refl _, fun h' => by omega⟩
  | @step s s1 _ credits c1 _ at_ at1 sl h slot gain rm find _ ih =>
    intro hcnt _ hpre hmatch
    obtain ⟨p, hrow, hph⟩ := hmatch h
    have hol : at_.val < s.order.val.length := by rw [s.order.property]; omega
    have hrowv : s.rows.val[(s.order.val[at_.val]'hol).val]? = some p := by
      unfold rowAt at hrow
      simpa [List.getElem?_eq_getElem hol] using hrow
    have hslv : sl.val = (s.order.val[at_.val]'hol).val := by
      rw [DnsEffect.Slots.slot_eq, ok.injEq] at slot
      rw [← slot, DnsEffect.Slots.slotAt_val s at_ (by omega), List.getD_eq_getElem _ _ hol]
    have hrl : (s.order.val[at_.val]'hol).val < L.val := by
      have := (List.getElem?_eq_some_iff.mp hrowv).1
      rwa [s.rows.property] at this
    -- the removed row's slot is a row of the table, and adds its credits
    have hcred1 : credits.val < c1.val := by
      cases gain with
      | outside hL => omega
      | @row _ w w1 _ _ _ _ one add =>
        have h1 := UScalar.add_equiv w 1#u64
        rw [one] at h1
        have h2 := UScalar.add_equiv credits w1
        rw [add] at h2
        simp at h1 h2
        omega
    have removeAt := (DnsEffect.Slots.remove_at_effect _ _ _ _).mp rm
    have hrows := removeAt.rows
    have hcount := removeAt.count_val h hcnt
    have htake := removeAt.order_erase h hcnt
    have hc1 : s1.count.val ≤ L.val := by omega
    have hfind := (DnsEffect.Slots.find_from_effect _ _ s1 handle (handleHit handle)
      (fun x _ => DnsEffect.Table.handleIs_test handle x) at_ at1).mp find
    obtain ⟨-, hr2, hr3, hr4⟩ := handle_search s1 handle hc1 at_.val at1 (by omega) hfind
    -- the rows before `at_` are where they were
    have hsame : ∀ i, i < at_.val → rowAt s1 i = rowAt s i := by
      intro i hi
      apply rowAt_of_order s s1 hrows i
      have h := congrArg (fun l => l[i]?) htake
      simp only [List.getElem?_take, List.getElem?_eraseIdx] at h
      have hi1 : i < s1.count.val := by omega
      have hi2 : i < s.count.val := by omega
      simpa [hi, hi1, hi2] using h
    have hpre1 : ∀ i, i < at1.val → ∀ q, rowAt s1 i = some q → q.request.handle ≠ handle := by
      intro i hi q hq
      by_cases hia : i < at_.val
      · rw [hsame i hia] at hq; exact hpre i hia q hq
      · exact hr3 i (by omega) hi q hq
    obtain ⟨hih, hle, -⟩ := ih hc1 hr2 hpre1 hr4
    refine ⟨?_, by omega, fun _ => by omega⟩
    rw [hih]
    -- removing the row with `handle` at `at_` leaves the kept rows
    unfold live
    rw [htake, hrows]
    have hal : at_.val < (s.order.val.take s.count.val).length := by
      rw [List.length_take, s.order.property]; omega
    apply filter_filterMap_eraseIdx _ _ _ at_.val hal p
    · unfold rowAt at hrow
      rw [List.getElem?_eq_getElem hol] at hrow
      simpa [List.getElem_take] using hrow
    · simp [keeps, hph]

/-- `Input::Cancel` (`Dns.cancel`): every lookup with `handle` leaves the
lookup list and the other lookups keep their order. When a live lookup had
`handle`, its queued queries leave the output queue and every other output
(an earlier lookup's result with the same handle too) stays, in order; when
none had it, every queued output of `handle` (the result its ended lookup
left) leaves the queue and the others stay in order. So no lookup is left to
send for `handle` and none of its queries is still queued, and a live
lookup's cancel never takes an earlier lookup's result. -/
theorem cancel_retracts
    (self self' : Dns L S A C Q P X) (handle : Std.U64) (outXs : List Queued)
    (hOut : QueueProofs.Holds self.output outXs)
    (hlcnt : self.lookups.count.val ≤ L.val)
    (hcancel : Dns.cancel self handle = ok self') :
    live self'.lookups = (live self.lookups).filter (keeps handle) ∧
    ((∃ p ∈ live self.lookups, p.request.handle = handle) →
      QueueProofs.Holds self'.output (outXs.filter fun q => !queryOf q handle)) ∧
    ((∀ p ∈ live self.lookups, p.request.handle ≠ handle) →
      QueueProofs.Holds self'.output (outXs.filter fun q => !ownedBy q handle)) := by
  have hdrops : ∀ {K : Type} (inst : table.Test K Queued) (test : K) (pred : Queued → Bool),
      (∀ x, inst.test test x = ok (pred x)) → ∀ q,
      table.drop_where inst self.output test = ok q →
      QueueProofs.Holds q (outXs.filter fun x => !pred x) := by
    intro K inst test pred htest q hdrop
    exact ((DnsEffect.Table.drop_where_effect inst self.output test q).mp hdrop).holds hOut
      (fun x _ => htest x)
  -- What `remove_handle` did: the lookups it kept, and credits exactly when one had `handle`.
  have removed : ∀ credits sl, lookup.remove_handle self.lookups handle = ok (credits, sl) →
      live sl = (live self.lookups).filter (keeps handle) ∧
      ((∃ p ∈ live self.lookups, p.request.handle = handle) ↔ credits > 0#u64) := by
    intro credits sl remove
    obtain ⟨at0, hfind, hfrom⟩ := (DnsEffect.Lookup.remove_handle_effect _ _ _ _).mp remove
    have hat0 := (DnsEffect.Slots.find_effect _ _ self.lookups handle (handleHit handle)
      (fun x _ => DnsEffect.Table.handleIs_test handle x) at0).mp hfind
    obtain ⟨-, hr2, hr3, hr4⟩ := handle_search self.lookups handle hlcnt 0 at0 (Nat.zero_le _) hat0
    obtain ⟨hlive, -, hpos⟩ := remove_handle_from handle hfrom hlcnt hr2
      (fun i hi p hp => hr3 i (Nat.zero_le _) hi p hp) hr4
    refine ⟨hlive, Iff.intro (fun hex => ?_) (fun hc => ?_)⟩
    · obtain ⟨p, hp, hph⟩ := hex
      by_cases hat : at0.val < self.lookups.count.val
      · have := hpos hat; simp at this; scalar_tac
      · have hall := live_all_keep self.lookups handle
          (fun i hi q hq => hr3 i (Nat.zero_le _) (by omega) q hq)
        have := hall p hp
        simp [keeps, hph] at this
    · by_cases hat : at0.val < self.lookups.count.val
      · obtain ⟨p, hrow, hph⟩ := hr4 hat
        exact ⟨p, rowAt_live _ _ hat p hrow, hph⟩
      · exfalso
        cases hfrom with
        | done _ => simp at hc
        | step h' => exact hat h'
  match (DnsEffect.Lib.dns_cancel_effect self self' handle).mp hcancel with
  | .refunded (remove := remove) (held := held) (drop := drop) .. =>
    obtain ⟨hlive, hiff⟩ := removed _ _ remove
    refine ⟨hlive, fun _ => hdrops _ handle (fun x => queryOf x handle) (queryOf_test handle) _ drop,
      fun hnone => ?_⟩
    obtain ⟨p, hp, hph⟩ := hiff.mpr held
    exact absurd hph (hnone p hp)
  | .owned (remove := remove) (none := hnot) (drop := drop) .. =>
    obtain ⟨hlive, hiff⟩ := removed _ _ remove
    refine ⟨hlive, fun h => absurd (hiff.mp h) hnot, fun _ => hdrops _ handle
      (fun x => ownedBy x handle) (ownedBy_test handle) _ drop⟩

end DnsEngineCancel
