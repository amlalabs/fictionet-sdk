import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.RequestHeader
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Progress.Agree
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.Progress.NdBuild
import LinkLayer.Effect.Constants

/-! # Progress, recoverability, `wake`, quiescence, and `linkRank` for `Link<Arrays>`

This file: `resolveWithoutLive`, `unresolvedNoCacheCount`, `cacheAny_set_eq`, `unresolvedNoCacheCount_expire`, `unresolvedNoCacheCount_fail_le`, `cacheSlotWeight_reachable_to_stale`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

theorem cacheAny_set_eq {cache : List nd.Neighbour6} {slot : Nat} {before after : nd.Neighbour6}
    {p : nd.Neighbour6 → Bool} (hrow : cache[slot]? = some before) (hsame : p after = p before) :
    (cache.set slot after).any p = cache.any p := by
  induction cache generalizing slot with
  | nil => simp at hrow
  | cons row tail ih =>
    cases slot with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hrow
      subst row
      simp [hsame]
    | succ slot =>
      simp only [List.getElem?_cons_succ] at hrow
      simp only [List.set_cons_succ, List.any_cons, ih hrow]

theorem cacheSlotWeight_reachable_to_stale (n : nd.Neighbour6)
    (hnz : n.address ≠ 0#u128) (hlive : n.failed = false) (hr : n.entry.reach = .Reachable) :
    cacheSlotWeight { n with entry := { n.entry with reach := .Stale } } + 60 = cacheSlotWeight n := by
  have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
  simp [cacheSlotWeight, hbz, hlive, hr]

theorem cacheSlotWeight_delay_to_probe (n : nd.Neighbour6) (sent' : U8) (wn' : nd.Solicit)
    (hnz : n.address ≠ 0#u128) (hlive : n.failed = false) (hr : n.entry.reach = .Delay) :
    cacheSlotWeight { n with entry := { n.entry with reach := .Probe }, sent := sent', want_ns := wn' } <
      cacheSlotWeight n := by
  have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
  simp only [cacheSlotWeight, hbz, hlive, Bool.false_eq_true, ↓reduceIte, hr]
  cases wn' <;> dsimp only <;> omega

theorem cacheSlotWeight_retrans_want_ns (n : nd.Neighbour6) (wn' : nd.Solicit)
    (hnz : n.address ≠ 0#u128) (hlive : n.failed = false) (hr : n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe)
    (hwn : n.want_ns = .Nothing) (hwn' : wn' ≠ .Nothing) :
    cacheSlotWeight { n with want_ns := wn' } + 2 = cacheSlotWeight n := by
  have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
  cases wn' with
  | Nothing => exact absurd rfl hwn'
  | Multicast =>
    rcases hr with hr | hr <;> simp [cacheSlotWeight, hbz, hlive, hr, hwn]
  | Unicast =>
    rcases hr with hr | hr <;> simp [cacheSlotWeight, hbz, hlive, hr, hwn]

theorem cacheSlotWeight_sent_inc (n : nd.Neighbour6) (sent' : U8)
    (hnz : n.address ≠ 0#u128) (hlive : n.failed = false) (hr : n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe)
    (hsent : n.sent.val < 4) (hsent' : sent'.val = n.sent.val + 1) :
    cacheSlotWeight { n with sent := sent', want_ns := .Nothing } + 2 ≤ cacheSlotWeight n := by
  have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
  rcases hr with hr | hr <;>
  · simp only [cacheSlotWeight, hbz, hlive, Bool.false_eq_true, ↓reduceIte, hr, hsent']
    cases n.want_ns <;> dsimp only <;> omega

theorem cacheSlotWeight_delete (n : nd.Neighbour6)
    (hnz : n.address ≠ 0#u128) (hlive : n.failed = false) (hr : n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe)
    (hsent : n.sent.val ≤ 3) :
    cacheSlotWeight nd.NO_NEIGHBOUR6 + 4 ≤ cacheSlotWeight n := by
  have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
  have h0 : cacheSlotWeight nd.NO_NEIGHBOUR6 = 0 := by simp [cacheSlotWeight, LinkEffect.no_neighbour6_eq]
  rw [h0]
  rcases hr with hr | hr <;>
  · simp only [cacheSlotWeight, hbz, hlive, Bool.false_eq_true, ↓reduceIte, hr]
    cases n.want_ns <;> dsimp only <;> omega

theorem cacheSlotWeight_le_60 (n : nd.Neighbour6) : cacheSlotWeight n ≤ 60 := by
  unfold cacheSlotWeight
  split_ifs
  · omega
  · omega
  · cases n.entry.reach <;> dsimp only <;> first | omega | (cases n.want_ns <;> dsimp only <;> omega)

theorem cacheSlotWeight_incomplete_le_18 (n : nd.Neighbour6)
    (hr : n.entry.reach = .Incomplete) : cacheSlotWeight n ≤ 18 := by
  unfold cacheSlotWeight
  split_ifs
  · omega
  · omega
  · rw [hr]; dsimp only; cases n.want_ns <;> dsimp only <;> omega

theorem cacheSlotWeight_failed (n : nd.Neighbour6)
    (hnz : n.address ≠ 0#u128) (hfailed : n.failed = true) :
    cacheSlotWeight n = 1 := by
  simp [cacheSlotWeight, beq_false_of_ne hnz, hfailed]

theorem cacheSlotWeight_fail (n : nd.Neighbour6) (deadline : U64)
    (hnz : n.address ≠ 0#u128) (hlive : n.failed = false)
    (hr : n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) (hsent : n.sent.val ≤ 3) :
    cacheSlotWeight { n with failed := true, deadline := deadline } < cacheSlotWeight n := by
  rw [cacheSlotWeight_failed { n with failed := true, deadline := deadline } hnz rfl]
  have hdelete := cacheSlotWeight_delete n hnz hlive hr hsent
  omega

theorem cacheSlotWeight_expire (n : nd.Neighbour6)
    (hnz : n.address ≠ 0#u128) (hfailed : n.failed = true) :
    cacheSlotWeight nd.NO_NEIGHBOUR6 < cacheSlotWeight n := by
  rw [cacheSlotWeight_failed _ hnz hfailed]
  simp [cacheSlotWeight, LinkEffect.no_neighbour6_eq]

private theorem foldl_min_le_init {α : Type} (l : List α) (f : α → Option Nat) (acc : Nat) :
    l.foldl (fun a x => match f x with | some v => min a v | none => a) acc ≤ acc := by
  induction l generalizing acc with
  | nil => exact le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases f x with
    | none => exact ih acc
    | some v => exact Nat.le_trans (ih (min acc v)) (Nat.min_le_left _ _)

private theorem foldl_min_le_mem {α : Type} (l : List α) (f : α → Option Nat) (acc : Nat) :
    ∀ x ∈ l, ∀ v, f x = some v →
      l.foldl (fun a y => match f y with | some u => min a u | none => a) acc ≤ v := by
  induction l generalizing acc with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx v hv
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · rw [hv]
      exact Nat.le_trans (foldl_min_le_init ys f (min acc v)) (Nat.min_le_right _ _)
    · cases hfy : f y with
      | none => exact ih acc x hmem v hv
      | some u => exact ih (min acc u) x hmem v hv

private theorem le_foldl_min {α : Type} (l : List α) (f : α → Option Nat) (acc d : Nat)
    (hd_acc : d ≤ acc) (hd_all : ∀ x ∈ l, ∀ v, f x = some v → d ≤ v) :
    d ≤ l.foldl (fun a x => match f x with | some v => min a v | none => a) acc := by
  induction l generalizing acc with
  | nil => exact hd_acc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases hfx : f x with
    | none => exact ih acc hd_acc (fun y hy => hd_all y (List.mem_cons_of_mem _ hy))
    | some v =>
      exact ih (min acc v) (le_min hd_acc (hd_all x List.mem_cons_self v hfx))
        (fun y hy => hd_all y (List.mem_cons_of_mem _ hy))

private theorem arp_scan_fields {now : U64} {i : Nat}
    {s final : ArrayLink} {failed : List U32} (scan : ArpFailureScan now i s final failed) :
    final = { s with
      neighbours := final.neighbours
      owed_up := final.owed_up
      owed_up_len := final.owed_up_len } := by
  induction scan with
  | done _ => rfl
  | skip _ _ _ ih => exact ih
  | expire step _ ih =>
    exact ih.trans (by rw [step.fields])

theorem arp_scan_queue_length {now : U64} {i : Nat}
    {s final : ArrayLink} {failed : List U32} (scan : ArpFailureScan now i s final failed) :
    final.owed_up_len.val = s.owed_up_len.val + failed.length := by
  induction scan with
  | done _ => simp
  | skip _ _ _ ih => exact ih
  | expire step _ ih => rw [ih, step.length]; simp only [List.length_cons]; omega

theorem arp_scan_unchanged {now : U64} {i : Nat} {s final : ArrayLink}
    (scan : ArpFailureScan now i s final []) : final = s := by
  generalize empty : ([] : List U32) = failed at scan
  induction scan with
  | done _ => rfl
  | skip _ _ _ ih => exact ih empty
  | expire _ _ _ => cases empty

private theorem arp_scan_no_due {now : U64} {i : Nat}
    {s final : ArrayLink} {failed : List U32} (scan : ArpFailureScan now i s final failed) :
    final.owed_up_len.val = 0 →
      ∀ j, i ≤ j → j < 8 → ∀ row, s.neighbours.val[j]? = some row → ¬ ArpFailureDue row now := by
  induction scan with
  | done s =>
    intro zero j lo hi
    omega
  | @skip i s final row failed entry blocked rest ih =>
    intro zero j lo hi target current
    by_cases equal : j = i
    · subst j
      have same : target = row := Option.some.inj (current.symm.trans entry)
      subst target
      have length := arp_scan_queue_length rest
      exact blocked.resolve_left (by omega)
    · exact ih zero j (by omega) hi target current
  | expire step rest ih =>
    intro zero
    have length := arp_scan_queue_length rest
    have appended := step.length
    omega

/-- Pure `Nat` value of the exact ARP due time (matching `request_header` for `s.now < U64.max / 2`). -/
def pureExactArpDue (s : ArrayLink) : Nat :=
  if s.addresses_len.val = 0 then U64.max
  else
    s.neighbours.val.foldl (fun acc n =>
      match n.kept, n.want with
      | .Wanted, .Yes | .Unresolved, .Yes =>
          min acc (activeAt (arpRetryAt n))
      | _, _ => acc) U64.max

structure ArpHeaderNone (s s' : ArrayLink) : Prop where
  fields : s' = { s with
    neighbours := s'.neighbours
    owed_up := s'.owed_up
    owed_up_len := s'.owed_up_len
    arp_due := s'.arp_due }
  early : s.now.val < s.arp_due.val → s' = s
  due : s.arp_due.val ≤ s.now.val → s.now.val < U64.max / 2 →
    s'.arp_due.val = pureExactArpDue s'
  quiet : s'.owed_up_len.val = 0 → s' = { s with arp_due := s'.arp_due }
  noFailure : s.arp_due.val ≤ s.now.val → s'.owed_up_len.val = 0 →
    ∀ row ∈ s.neighbours.val, ¬ ArpFailureDue row s.now

/-- An unsuccessful ARP header read schedules the scanned state. An empty
upper queue certifies that the scan did not expire a neighbour. -/
theorem request_header_none_exact {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q)
    (hreq : fictionet_layer_link.Link.request_header Mem s = ok (none, s')) :
    ArpHeaderNone s s' := by
  cases (LinkEffect.request_header_effect Mem s none s').mp hreq with
  | early before =>
    have more : s.now.val < s.arp_due.val := by simpa only [UScalar.lt_equiv] using before
    refine ⟨rfl, fun _ => rfl, fun hge _ => ?_, fun _ => rfl, fun hge _ _ _ => ?_⟩
    all_goals omega
  | @scanned s1 s2 o hlt fail scan =>
  obtain ⟨scanned, failed, run, trace⟩ := fail_due_arp_read s s.now inv.owed_up_start_lt inv.owed_up_len_le
  rw [run] at fail
  have sameScan := Result.ok_injective fail
  subst s1
  have fields := arp_scan_fields trace
  have clock : scanned.now = s.now := congrArg (·.now) fields
  have finish (timer : U64) (exactDue : scanned.now.val < U64.max / 2 →
      timer.val = pureExactArpDue scanned) : ArpHeaderNone s { scanned with arp_due := timer } := by
    refine ⟨?_, fun early => (hlt (by simpa only [UScalar.lt_equiv] using early)).elim,
      fun _ half => ?_, fun zero => ?_, fun _ zero row member => ?_⟩
    · rw [fields]
    · exact exactDue (by rwa [clock])
    · have length := arp_scan_queue_length trace
      change scanned.owed_up_len.val = 0 at zero
      have empty : failed = [] := List.length_eq_zero_iff.mp (by omega)
      rw [empty] at trace
      rw [arp_scan_unchanged trace]
    · change scanned.owed_up_len.val = 0 at zero
      obtain ⟨j, bound, rfl⟩ := List.getElem_of_mem member
      have inBounds : j < 8 := by rw [s.neighbours.property] at bound; exact bound
      exact arp_scan_no_due trace zero j (Nat.zero_le j) inBounds _ (List.getElem?_eq_getElem bound)
  cases scan with
  | @idle index count next place wanted len missing nextArp free =>
  obtain ⟨due, hdue, hdue0, hduepos⟩ := next_arp_spec scanned
  rw [hdue] at nextArp
  have sameNext := Result.ok_injective nextArp
  subst next
  rw [neighbours_len_eq] at len
  have sameCount := Result.ok_injective len
  subst sameCount
  rw [← clock]
  have hdue1_val : due.val = pureExactArpDue scanned := by
      by_cases h0 : scanned.addresses_len.val = 0
      · rw [hdue0 h0]
        simp only [pureExactArpDue, h0, ↓reduceIte]
      · simp only [pureExactArpDue, h0, ↓reduceIte]
        let f : Neighbour → Option Nat := fun n =>
          match n.kept, n.want with
          | .Wanted, .Yes | .Unresolved, .Yes =>
              some (activeAt (arpRetryAt n))
          | _, _ => none
        have hfold_eq :
            scanned.neighbours.val.foldl (fun acc n =>
              match n.kept, n.want with
              | .Wanted, .Yes | .Unresolved, .Yes =>
                  min acc (activeAt (arpRetryAt n))
              | _, _ => acc) U64.max =
            scanned.neighbours.val.foldl (fun a x => match f x with | some v => min a v | none => a) U64.max := by
          congr 1; funext acc n; cases hk : n.kept <;> cases hw : n.want <;> simp [f, hk, hw]
        rw [hfold_eq]
        have hle1 : due.val ≤ scanned.neighbours.val.foldl
            (fun a x => match f x with | some v => min a v | none => a) U64.max := by
          apply le_foldl_min
          · have := due.hBounds; have := u64_max_nat; simp [UScalarTy.numBits] at *; omega
          · intro n hn v hv
            cases hk : n.kept <;> cases hw : n.want <;> simp only [f, hk, hw] at hv <;> cases hv <;>
              exact (hduepos (by omega)).below n hn (by rw [hk]; rfl) hw
        have hle2 : scanned.neighbours.val.foldl
            (fun a x => match f x with | some v => min a v | none => a) U64.max ≤ due.val := by
          rcases (hduepos (by omega)).reached with hmax | ⟨n, hn, hk, hw, heq⟩
          · rw [hmax]; exact foldl_min_le_init _ _ _
          · exact foldl_min_le_mem _ f U64.max n hn due.val (by
            cases kept : n.kept <;> rw [kept] at hk <;>
              first | (simp [f, kept, hw, heq]; done) | cases hk)
        omega
  apply finish
  intro hhalf
  unfold LinkEffect.idleDue
  split
  · rename_i hcond
    exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨-, hge⟩, -⟩ := hcond
    rw [GE.ge, UScalar.le_equiv, LinkEffect.beforeNever_val] at hge
    have sameClock : scanned.now.val = s.now.val := by rw [clock]
    have := u64_max_nat
    omega
  · exact hdue1_val

/-- Combined progress rank for `MeetsRfc.progress` on `ArrayLink`. -/
noncomputable def linkRank (s : ArrayLink) : Nat :=
  (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
  10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
  10 * ((s.nd.own.val.take s.nd.own_len.val).countP fun o =>
    match o.state with | .Tentative => true | _ => false) +
  (s.nd.cache.val.map cacheSlotWeight).sum +
  (if s.due.val < pureNextDue s then 1 else 0) +
  (if s.arp_due.val < pureExactArpDue s ∧ s.now.val < U64.max / 2 then 1 else 0)

theorem linkRank_advance_le (s : ArrayLink) (now' : U64) (hle : s.now.val ≤ now'.val) :
    linkRank { s with now := now' } ≤ linkRank s := by
  unfold linkRank
  have hnd : pureNextDue { s with now := now' } = pureNextDue s := rfl
  rw [hnd]
  have hmono_ind : ∀ a b : Nat, a = b →
      (if s.arp_due.val < a ∧ now'.val < U64.max / 2 then 1 else 0) ≤
      (if s.arp_due.val < b ∧ s.now.val < U64.max / 2 then 1 else 0) := by
    intro a b hab; subst hab
    split <;> split <;> omega
  -- Only `now < U64.max / 2` depends on `s.now`
  have hpa : pureExactArpDue { s with now := now' } = pureExactArpDue s := rfl
  rw [hpa]
  exact Nat.add_le_add_left (hmono_ind (pureExactArpDue s) (pureExactArpDue s) rfl) _

theorem linkRank_set_arp_due_exact (s : ArrayLink) (due' : U64)
    (heq : due'.val = pureExactArpDue s) :
    linkRank { s with arp_due := due' } ≤ linkRank s ∧
    (s.arp_due.val < pureExactArpDue s → s.now.val < U64.max / 2 →
      linkRank { s with arp_due := due' } < linkRank s) := by
  have hnd : pureNextDue { s with arp_due := due' } = pureNextDue s := rfl
  have hpa : pureExactArpDue { s with arp_due := due' } = pureExactArpDue s := rfl
  unfold linkRank
  rw [hnd, hpa]
  simp only [heq, lt_irrefl, false_and, ↓reduceIte]
  constructor
  · split <;> omega
  · intro hlt hhalf
    have hc : s.arp_due.val < pureExactArpDue s ∧ s.now.val < U64.max / 2 := ⟨hlt, hhalf⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    omega

theorem linkRank_set_due_exact (s : ArrayLink) (due' : U64)
    (heq : due'.val = pureNextDue s) :
    linkRank { s with due := due' } ≤ linkRank s ∧
    (s.due.val < pureNextDue s → linkRank { s with due := due' } < linkRank s) := by
  have hnd : pureNextDue { s with due := due' } = pureNextDue s := rfl
  have hpa : pureExactArpDue { s with due := due' } = pureExactArpDue s := rfl
  unfold linkRank
  rw [hnd, hpa]
  simp only [heq, lt_irrefl, ↓reduceIte]
  constructor
  · split <;> omega
  · intro hlt
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    omega

/-- `Link.request_header` returning `none` never increases `linkRank`.
The ARP scan only changes the rows and upward FIFO, and a nonterminal
header attempt installs the recomputed deadline. -/
theorem linkRank_request_header_none_le {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q)
    (hreq : fictionet_layer_link.Link.request_header Mem s = ok (none, s')) :
    linkRank s' ≤ linkRank s := by
  have read := request_header_none_exact inv hreq
  by_cases early : s.now.val < s.arp_due.val
  · rw [read.early early]
  have hnd : pureNextDue s' = pureNextDue s := by rw [read.fields]; rfl
  have nd : s'.nd = s.nd := by rw [read.fields]
  have clock : s'.now = s.now := by rw [read.fields]
  have due : s'.due = s.due := by rw [read.fields]
  unfold linkRank
  rw [hnd, nd, clock, due]
  by_cases nonterminal : s.now.val < U64.max / 2
  · rw [read.due (by omega) nonterminal]
    simp
  · simp [nonterminal]

/-- Strict decrease after an exact ARP deadline recomputation with no queued
notice. With a queued notice, the next pull already has work. -/
theorem linkRank_request_header_none_strict {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q)
    (hreq : fictionet_layer_link.Link.request_header Mem s = ok (none, s'))
    (hhalf : s.now.val < U64.max / 2)
    (hge : s.arp_due.val ≤ s.now.val)
    (hqueue : s'.owed_up_len.val = 0) :
    s'.arp_due.val = pureExactArpDue s ∧
    (s.now.val < pureExactArpDue s → linkRank s' < linkRank s) := by
  have read := request_header_none_exact inv hreq
  have frame := read.quiet hqueue
  have pureDue : pureExactArpDue s' = pureExactArpDue s := by rw [frame]; rfl
  have hval := (read.due hge hhalf).trans pureDue
  refine ⟨hval, fun hlt => ?_⟩
  rw [frame]
  exact (linkRank_set_arp_due_exact s s'.arp_due hval).2 (by omega) hhalf

private theorem foldl_arp_due_ge (l : List Neighbour) (k : Nat)
    (hk_max : k ≤ U64.max)
    (hall : ∀ n ∈ l, LinkEffect.isPending n.kept → n.want = .Yes →
      k ≤ activeAt (arpRetryAt n)) :
    k ≤ l.foldl (fun acc n =>
      match n.kept, n.want with
      | .Wanted, .Yes | .Unresolved, .Yes => min acc (activeAt (arpRetryAt n))
      | _, _ => acc) U64.max := by
  have hgen : ∀ (xs : List Neighbour) (acc : Nat), k ≤ acc →
      (∀ n ∈ xs, LinkEffect.isPending n.kept → n.want = .Yes →
        k ≤ activeAt (arpRetryAt n)) →
      k ≤ xs.foldl (fun acc n =>
        match n.kept, n.want with
        | .Wanted, .Yes | .Unresolved, .Yes => min acc (activeAt (arpRetryAt n))
        | _, _ => acc) acc := by
    intro xs; induction xs with
    | nil => intro acc hacc _; exact hacc
    | cons x xs ih =>
      intro acc hacc hxall
      simp only [List.foldl_cons]
      have hrest : ∀ n ∈ xs, LinkEffect.isPending n.kept → n.want = .Yes →
          k ≤ activeAt (arpRetryAt n) :=
        fun n hn => hxall n (List.mem_cons_of_mem _ hn)
      cases hk : x.kept <;> cases hw : x.want
      case Wanted.Yes | Unresolved.Yes =>
        have hx := hxall x (List.mem_cons_self ..) (by rw [hk]; rfl) hw
        exact ih _ (Nat.le_min.mpr ⟨hacc, hx⟩) hrest
      all_goals exact ih _ hacc hrest
  exact hgen l U64.max hk_max hall

/-- A header read that leaves no upper notice and has no reply ready
sets an exact ARP wake strictly in the future. -/
theorem lt_pureExactArpDue_of_request_header_none {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q)
    (hreq : fictionet_layer_link.Link.request_header Mem s = ok (none, s'))
    (hge : s.arp_due.val ≤ s.now.val)
    (hhalf : s.now.val < U64.max / 2)
    (empty : s'.owed_up_len.val = 0) :
    s.now.val < pureExactArpDue s := by
  have hmax_nat := u64_max_nat
  have hlt_m1 : s.now.val < U64.max - 1 := by omega
  have noFailure := (request_header_none_exact inv hreq).noFailure hge empty
  have scan := fail_due_arp_stalled s s.now (Or.inr noFailure)
  have hnot_lt : ¬ (s.now < s.arp_due) := fun h => by
    have : s.now.val < s.arp_due.val := h
    omega
  cases (LinkEffect.request_header_effect Mem s none s').mp hreq with
  | early before => exact absurd before hnot_lt
  | @scanned s1 s2 o due fail scanRun =>
  rw [scan] at fail
  have sameScan := Result.ok_injective fail
  subst s1
  cases scanRun with
  | @idle index count next place wanted len missing nextArp free =>
  obtain ⟨idx, wanted_post⟩ := wanted_spec s s.now
  have hidx := wanted_post.run
  have hidx_le := wanted_post.idx_le
  have hidx8 := wanted_post.none_ready
  have h8 : idx = 8#usize := by
    have e1 := Result.ok_injective (hidx.symm.trans wanted)
    have e2 := Result.ok_injective ((neighbours_len_eq s).symm.trans len)
    rw [e1, missing, ← e2]
  have h8v : idx.val = 8 := by rw [h8]; rfl
  by_cases noAddress : s.addresses_len.val = 0
  · simp only [pureExactArpDue, noAddress, ↓reduceIte]
    omega
  · simp only [pureExactArpDue, noAddress, ↓reduceIte]
    apply Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    apply foldl_arp_due_ge s.neighbours.val (s.now.val + 1) (by omega)
    intro n hn unresolved wanted
    have spacing : s.now.val < arpRetryAt n := by
      have count : ARP_ATTEMPTS.val = 3 := by simp [LinkEffect.arp_attempts_eq]
      by_cases spent : n.sent = ARP_ATTEMPTS
      · by_contra ready
        rw [arpRetryAt, ite_eq_left (by rw [spent, count])] at ready
        have over : n.failed.until ≤ s.now := by
          rw [UScalar.le_equiv]
          omega
        have failure : spaced n.asked s.now = ok true := by
          rw [spaced_spec]
          cases asked : n.asked with
          | Never => rfl
          | At t =>
            rw [asked] at ready
            simp only [whenReady] at ready
            have elapsed : t.val + 1000 ≤ s.now.val := by omega
            simp [elapsed]
        exact noFailure n hn ⟨unresolved, spent, failure, over⟩
      · have sentDiff : n.sent.val ≠ 3 := fun same => spent (UScalar.eq_of_val_eq (same.trans count.symm))
        obtain ⟨attempts, -⟩ := inv.nb_arp_attempts n hn unresolved
        rw [arpRetryAt_of_unspent sentDiff]
        rcases hidx8 h8v with no | noReady
        · exact (noAddress no).elim
        · obtain ⟨t, ht, spacedFuture⟩ := noReady n hn unresolved wanted (by omega)
          rw [ht]
          simp only [whenReady]
          omega
    unfold activeAt
    omega



end LinkLayerProgress
