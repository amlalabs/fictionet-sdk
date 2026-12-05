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

/-! # Progress, recoverability, `wake`, quiescence, and `linkRank` for `Link<Arrays>`

This file: `resolveWithoutLive`, `unresolvedNoCacheCount`, `cacheAny_set_eq`, `unresolvedNoCacheCount_expire`, `unresolvedNoCacheCount_fail_le`, `cacheSlotWeight_reachable_to_stale`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerProgress

abbrev resolveWithoutLive (cache : List nd.Neighbour6) : Owed → Bool
  | .Arp _ => false
  | .Nd out =>
      match out.target_link with
      | .Resolve => !(cache.any (liveCacheMatches out.destination))
      | .Known => false

/-- Number of `Resolve` ND frames in `s.owed` whose destination has no live entry in `s.nd.cache`. -/
def unresolvedNoCacheCount (s : ArrayLink) : Nat :=
  (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).countP (resolveWithoutLive s.nd.cache.val)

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

theorem unresolvedNoCacheCount_expire {s s' : ArrayLink} {slot : Nat} {row : nd.Neighbour6}
    (hrow : s.nd.cache.val[slot]? = some row) (hfailed : row.failed = true)
    (hcache : s'.nd.cache.val = s.nd.cache.val.set slot nd.NO_NEIGHBOUR6)
    (hqueue : ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
      ringElems s.owed.val s.owed_start.val s.owed_len.val 8) :
    unresolvedNoCacheCount s' = unresolvedNoCacheCount s := by
  unfold unresolvedNoCacheCount
  rw [hcache, hqueue]
  apply List.countP_congr
  intro item _
  cases item with
  | Arp _ => rfl
  | Nd out =>
    cases htarget : out.target_link with
    | Known => simp [resolveWithoutLive, htarget]
    | Resolve =>
      have hsame : liveCacheMatches out.destination nd.NO_NEIGHBOUR6 =
          liveCacheMatches out.destination row := by simp [liveCacheMatches, nd.NO_NEIGHBOUR6, hfailed]
      simp only [resolveWithoutLive, htarget, cacheAny_set_eq hrow hsame]

theorem unresolvedNoCacheCount_fail_le {s s' : ArrayLink} {slot : Nat} {row : nd.Neighbour6}
    {deadline : U64} (hrow : s.nd.cache.val[slot]? = some row) (hunicast : row.address ≠ nd.ALL_NODES)
    (hcache : s'.nd.cache.val = s.nd.cache.val.set slot { row with failed := true, deadline := deadline })
    (hqueue : ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
      (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).filter fun
        | .Arp _ => true
        | .Nd out => !((out.destination == row.address) && (out.destination != nd.ALL_NODES))) :
    unresolvedNoCacheCount s' ≤ unresolvedNoCacheCount s := by
  unfold unresolvedNoCacheCount
  rw [hcache, hqueue]
  have hsub := List.filter_sublist
    (p := fun (item : Owed) => match item with
      | .Arp _ => true
      | .Nd out => !((out.destination == row.address) && (out.destination != nd.ALL_NODES)))
    (l := ringElems s.owed.val s.owed_start.val s.owed_len.val 8)
  refine Nat.le_trans (le_of_eq ?_) (hsub.countP_le (p := resolveWithoutLive s.nd.cache.val))
  apply List.countP_congr
  intro item hitem
  cases item with
  | Arp _ => rfl
  | Nd out =>
    cases htarget : out.target_link with
    | Known => simp [resolveWithoutLive, htarget]
    | Resolve =>
      have hkeep := (List.mem_filter.mp hitem).2
      have hdest : row.address ≠ out.destination := by
        intro heq
        change (!((out.destination == row.address) && (out.destination != nd.ALL_NODES))) = true at hkeep
        have hsame : (out.destination == row.address) = true := beq_iff_eq.mpr heq.symm
        have hnotAll : (out.destination != nd.ALL_NODES) = true := bne_iff_ne.mpr (heq ▸ hunicast)
        simp only [hsame, hnotAll, Bool.and_true, Bool.not_true, Bool.false_eq_true] at hkeep
      have hsame : liveCacheMatches out.destination { row with failed := true, deadline := deadline } =
          liveCacheMatches out.destination row := by simp [liveCacheMatches, beq_false_of_ne hdest]
      simp only [resolveWithoutLive, htarget, cacheAny_set_eq hrow hsame]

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
  have h0 : cacheSlotWeight nd.NO_NEIGHBOUR6 = 0 := by simp [cacheSlotWeight, nd.NO_NEIGHBOUR6]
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
  simp [cacheSlotWeight, nd.NO_NEIGHBOUR6]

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

private theorem arp_scan_queue_length {now : U64} {i : Nat}
    {s final : ArrayLink} {failed : List U32} (scan : ArpFailureScan now i s final failed) :
    final.owed_up_len.val = s.owed_up_len.val + failed.length := by
  induction scan with
  | done _ => simp
  | skip _ _ _ ih => exact ih
  | expire step _ ih => rw [ih, step.length]; simp only [List.length_cons]; omega

private theorem arp_scan_unchanged {now : U64} {i : Nat} {s final : ArrayLink}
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
  if s.addresses_len.val = 0 then
    match s.unheld_since with
    | .Never => U64.max
    | .At u =>
      if s.now.val < u.val + s.keep_ms.val then
        activeAt (min U64.max (u.val + s.keep_ms.val))
      else U64.max
  else
    s.neighbours.val.foldl (fun acc n =>
      match n.kept, n.want with
      | .Unresolved, .Yes =>
          min acc (activeAt (arpRetryAt s n))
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
  have heval : ∃ o s_out, fictionet_layer_link.Link.request_header Mem s = ok (o, s_out) ∧
      (o = none → ArpHeaderNone s s_out) := by
    unfold fictionet_layer_link.Link.request_header
    by_cases hlt : s.now < s.arp_due
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      have more : s.now.val < s.arp_due.val := by simpa only [UScalar.lt_equiv] using hlt
      refine ⟨none, s, rfl, fun _ => ⟨rfl, fun _ => rfl, fun hge _ => ?_,
        fun _ => rfl, fun hge _ _ _ => ?_⟩⟩
      all_goals omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      obtain ⟨scanned, failed, run, trace⟩ := fail_due_arp_read s s.now inv.owed_up_start_lt inv.owed_up_len_le
      have fields := arp_scan_fields trace
      have clock : scanned.now = s.now := congrArg (·.now) fields
      rw [run, Std.bind_ok]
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
      rw [← clock]
      obtain ⟨idx, wanted_post⟩ := wanted_spec scanned scanned.now
      have hidx := wanted_post.run
      obtain ⟨nlen, hnlen, hnlen_eq⟩ : ∃ nlen : Usize,
          fictionet_layer_link.Link.neighbours_len Mem scanned = ok nlen ∧ nlen = 8#usize :=
        ⟨8#usize, neighbours_len_eq scanned, rfl⟩
      rw [hidx, Std.bind_ok, hnlen, Std.bind_ok]
      by_cases h8 : idx = nlen
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h8)]
        obtain ⟨due, hdue, hdue0, hduepos⟩ := next_arp_spec scanned
        obtain ⟨b_live, hbl_ok, hbl_eq⟩ : ∃ b_live : Bool,
            fictionet_layer_link.Link.unheld_live Mem scanned scanned.now = ok b_live ∧
            b_live = (match scanned.unheld_since with | .Never => false | .At u => decide (scanned.now.val < u.val + scanned.keep_ms.val)) :=
          ⟨_, unheld_live_spec scanned scanned.now, rfl⟩
        rw [hdue, Std.bind_ok, hbl_ok, Std.bind_ok]
        have hdue1_spec : ∃ due1 : U64,
            (if (scanned.addresses_len = 0#usize) && b_live
             then do
               let unheld ← when_ready_at scanned.unheld_since scanned.keep_ms
               let unheld1 ← if unheld = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok unheld
               if unheld1 < due then ok unheld1 else ok due
             else ok due) = ok due1 ∧
            due1.val = pureExactArpDue scanned := by
          by_cases h0u : (scanned.addresses_len = 0#usize) && b_live
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h0u)]
            have ⟨h0, u, hu, hlive⟩ : scanned.addresses_len = 0#usize ∧
                ∃ u : U64, scanned.unheld_since = .At u ∧ scanned.now.val < u.val + scanned.keep_ms.val := by
              rw [hbl_eq] at h0u
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h0u
              refine ⟨h0u.1, ?_⟩
              cases hu' : scanned.unheld_since with
              | Never => simp [hu'] at h0u
              | At u => rw [hu'] at h0u; exact ⟨u, rfl, of_decide_eq_true h0u.2⟩
            obtain ⟨unh, hunh, hunhv⟩ := when_ready_at_spec scanned.unheld_since scanned.keep_ms
            rw [hunh, Std.bind_ok]
            have hmax := u64_max_val; have hnat := u64_max_nat
            obtain ⟨unh1, hunh1, hunh1v⟩ : ∃ unh1 : U64,
                (if unh = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok unh) = ok unh1 ∧
                unh1.val = activeAt unh.val := by
              by_cases hm : unh = core.num.U64.MAX
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
                obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
                  (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by rw [hmax]; have : (1#u64).val = 1 := rfl; omega))
                refine ⟨r, hr, ?_⟩
                unfold activeAt
                rw [hm, hmax]
                have hv := hrv.1
                rw [hmax] at hv
                change r.val = U64.max - 1 at hv
                omega
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]
                have hne : unh.val ≠ U64.max := fun e => hm (UScalar.eq_of_val_eq (by rw [e, hmax]))
                have hlt' : unh.val < U64.max := by have := unh.hBounds; simp [UScalarTy.numBits] at *; omega
                exact ⟨unh, rfl, by unfold activeAt; omega⟩
            rw [hunh1, Std.bind_ok]
            have hdue_max : due.val = U64.max := hdue0 (by rw [h0]; rfl)
            have hunh1_lt : unh1 < due := by
              rw [UScalar.lt_equiv, hdue_max]
              unfold activeAt at hunh1v
              have := u64_max_nat
              omega
            rw [ite_eq_left_of_eq_true _ _ (eq_true hunh1_lt)]
            refine ⟨unh1, rfl, ?_⟩
            have h0v : scanned.addresses_len.val = 0 := by rw [h0]; rfl
            simp only [pureExactArpDue, h0v, ↓reduceIte, hu, hlive]
            rw [hu] at hunhv
            exact hunh1v.trans (congrArg activeAt hunhv)
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h0u)]
            refine ⟨due, rfl, ?_⟩
            by_cases h0 : scanned.addresses_len.val = 0
            · have h0' : scanned.addresses_len = 0#usize := UScalar.eq_of_val_eq h0
              rw [hdue0 h0]
              simp only [pureExactArpDue, h0, ↓reduceIte]
              rw [hbl_eq] at h0u
              cases hu : scanned.unheld_since with
              | Never => rfl
              | At u =>
                simp only [h0', hu, decide_true, Bool.true_and, decide_eq_true_eq] at h0u
                simp only [h0u, ↓reduceIte]
            · simp only [pureExactArpDue, h0, ↓reduceIte]
              let f : Neighbour → Option Nat := fun n =>
                match n.kept, n.want with
                | .Unresolved, .Yes =>
                    some (activeAt (arpRetryAt scanned n))
                | _, _ => none
              have hfold_eq :
                  scanned.neighbours.val.foldl (fun acc n =>
                    match n.kept, n.want with
                    | .Unresolved, .Yes =>
                        min acc (activeAt (arpRetryAt scanned n))
                    | _, _ => acc) U64.max =
                  scanned.neighbours.val.foldl (fun a x => match f x with | some v => min a v | none => a) U64.max := by
                congr 1; funext acc n; cases hk : n.kept <;> cases hw : n.want <;> simp [f, hk, hw]
              rw [hfold_eq]
              have hle1 : due.val ≤ scanned.neighbours.val.foldl
                  (fun a x => match f x with | some v => min a v | none => a) U64.max := by
                apply le_foldl_min
                · have := due.hBounds; have := u64_max_nat; simp [UScalarTy.numBits] at *; omega
                · intro n hn v hv
                  cases hk : n.kept <;> cases hw : n.want <;> simp only [f, hk, hw] at hv <;> cases hv
                  exact (hduepos (by omega)).1 n hn hk hw
              have hle2 : scanned.neighbours.val.foldl
                  (fun a x => match f x with | some v => min a v | none => a) U64.max ≤ due.val := by
                rcases (hduepos (by omega)).2 with hmax | ⟨n, hn, hk, hw, heq⟩
                · rw [hmax]; exact foldl_min_le_init _ _ _
                · exact foldl_min_le_mem _ f U64.max n hn due.val (by simp [f, hk, hw, heq])
              omega
        obtain ⟨due1, hdue1_eq, hdue1_val⟩ := hdue1_spec
        rw [hdue1_eq, Std.bind_ok]
        obtain ⟨m1, hm1, hm1v⟩ := LinkStationSend.ok_of_spec
          (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by
            rw [u64_max_val]
            change 1 ≤ U64.max
            rw [u64_max_nat]
            decide))
        rw [hm1, Std.bind_ok]
        obtain ⟨fp, hfp, -, -, -⟩ := free_place_spec scanned scanned.now
        rw [hfp, Std.bind_ok, Std.bind_ok]
        by_cases hcond : ((due1 = core.num.U64.MAX) && (scanned.now >= m1)) && (fp = nlen)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
          refine ⟨none, { scanned with arp_due := m1 }, rfl, fun _ => finish m1 (fun hhalf => ?_)⟩
          exfalso
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hm1_nat : m1.val = U64.max - 1 := by
            have value := hm1v.1
            rw [u64_max_val] at value
            exact value
          have hge : scanned.now.val ≥ m1.val := by
            simpa only [UScalar.le_equiv] using hcond.1.2
          have := u64_max_nat
          omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
          exact ⟨none, { scanned with arp_due := due1 }, rfl, fun _ => finish due1 (fun _ => hdue1_val)⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h8)]
        exact ⟨some ⟨MIN_FRAME, (), 0#usize⟩, scanned, rfl, fun h => by cases h⟩
  obtain ⟨o, s_out, heq, hprop⟩ := heval
  rw [heq, ok.injEq, Prod.mk.injEq] at hreq
  obtain ⟨rfl, rfl⟩ := hreq
  exact hprop rfl

/-- Whether `unheld_since` is still live at `s.now` while no IPv4 addresses are configured. -/
def unheldZeroLive (s : ArrayLink) : Bool :=
  (s.addresses_len == 0#usize) &&
    match s.unheld_since with
    | .Never => false
    | .At u => decide (s.now.val < u.val + s.keep_ms.val)

/-- Combined progress rank for `MeetsRfc.progress` on `ArrayLink`. -/
def linkRank (s : ArrayLink) : Nat :=
  (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
  10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
  10 * ((s.nd.own.val.take s.nd.own_len.val).countP fun o =>
    match o.state with | .Tentative => true | _ => false) +
  (s.nd.cache.val.map cacheSlotWeight).sum +
  40 * unresolvedNoCacheCount s +
  (if unheldZeroLive s then 4 else 0) +
  (if s.due.val < pureNextDue s then 1 else 0) +
  (if s.arp_due.val < pureExactArpDue s ∧ s.now.val < U64.max / 2 then 1 else 0)

theorem linkRank_advance_le (s : ArrayLink) (now' : U64) (hle : s.now.val ≤ now'.val) :
    linkRank { s with now := now' } ≤ linkRank s := by
  unfold linkRank
  have hnd : pureNextDue { s with now := now' } = pureNextDue s := rfl
  have hunc : unresolvedNoCacheCount { s with now := now' } = unresolvedNoCacheCount s := rfl
  rw [hnd, hunc]
  have hmono_ind : ∀ a b : Nat, a = b →
      (if s.arp_due.val < a ∧ now'.val < U64.max / 2 then 1 else 0) ≤
      (if s.arp_due.val < b ∧ s.now.val < U64.max / 2 then 1 else 0) := by
    intro a b hab; subst hab
    split <;> split <;> omega
  -- Only `unheldZeroLive`, `pureExactArpDue`, and `now < U64.max / 2` depend on `s.now`
  by_cases h0 : s.addresses_len.val = 0
  · have h0b : (s.addresses_len == 0#usize) = true := beq_iff_eq.mpr (UScalar.eq_of_val_eq h0)
    cases hu : s.unheld_since with
    | Never =>
      simp only [unheldZeroLive, pureExactArpDue, h0, h0b, ↓reduceIte, hu, Bool.and_false,
        Bool.false_eq_true]
      have := hmono_ind U64.max U64.max rfl
      omega
    | At u =>
      by_cases h1 : s.now.val < u.val + s.keep_ms.val
      · by_cases h2 : now'.val < u.val + s.keep_ms.val
        · simp only [unheldZeroLive, pureExactArpDue, h0, h0b, ↓reduceIte, hu, h1, h2, decide_true,
            Bool.true_and]
          have := hmono_ind (activeAt (min U64.max (u.val + s.keep_ms.val))) _ rfl
          omega
        · simp only [unheldZeroLive, pureExactArpDue, h0, h0b, ↓reduceIte, hu, h1, h2, decide_true,
            decide_false, Bool.true_and, Bool.and_false, Bool.false_eq_true]
          have hle1 : (if s.arp_due.val < U64.max ∧ now'.val < U64.max / 2 then 1 else 0) ≤ 1 := by
            split <;> omega
          omega
      · have h2 : ¬ now'.val < u.val + s.keep_ms.val := by omega
        simp only [unheldZeroLive, pureExactArpDue, h0, h0b, ↓reduceIte, hu, h1, h2, decide_false,
          Bool.and_false, Bool.false_eq_true]
        have := hmono_ind U64.max U64.max rfl
        omega
  · have h0b : (s.addresses_len == 0#usize) = false :=
      beq_false_of_ne (fun h => h0 (by rw [h]; rfl))
    have hpa : pureExactArpDue { s with now := now' } = pureExactArpDue s := by
      simp [pureExactArpDue, h0, arpRetryAt]
    have huz : unheldZeroLive { s with now := now' } = false ∧ unheldZeroLive s = false := by
      simp [unheldZeroLive, h0b]
    rw [hpa, huz.1, huz.2]
    exact Nat.add_le_add_left (hmono_ind (pureExactArpDue s) (pureExactArpDue s) rfl) _

theorem linkRank_set_arp_due_exact (s : ArrayLink) (due' : U64)
    (heq : due'.val = pureExactArpDue s) :
    linkRank { s with arp_due := due' } ≤ linkRank s ∧
    (s.arp_due.val < pureExactArpDue s → s.now.val < U64.max / 2 →
      linkRank { s with arp_due := due' } < linkRank s) := by
  have hnd : pureNextDue { s with arp_due := due' } = pureNextDue s := rfl
  have hpa : pureExactArpDue { s with arp_due := due' } = pureExactArpDue s := rfl
  have huz : unheldZeroLive { s with arp_due := due' } = unheldZeroLive s := rfl
  have hunc : unresolvedNoCacheCount { s with arp_due := due' } = unresolvedNoCacheCount s := rfl
  unfold linkRank
  rw [hnd, hpa, huz, hunc]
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
  have huz : unheldZeroLive { s with due := due' } = unheldZeroLive s := rfl
  have hunc : unresolvedNoCacheCount { s with due := due' } = unresolvedNoCacheCount s := rfl
  unfold linkRank
  rw [hnd, hpa, huz, hunc]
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
  have hunc : unresolvedNoCacheCount s' = unresolvedNoCacheCount s := by rw [read.fields]; rfl
  have huz : unheldZeroLive s' = unheldZeroLive s := by rw [read.fields]; rfl
  have nd : s'.nd = s.nd := by rw [read.fields]
  have clock : s'.now = s.now := by rw [read.fields]
  have due : s'.due = s.due := by rw [read.fields]
  unfold linkRank
  rw [hnd, hunc, huz, nd, clock, due]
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

/-- When every ND timer deadline, NS spacing window, and owed NA is quiet at `s.now`
(the exact postcondition of `prepare` returning `none` with `pull = .Nothing`),
`q.nd` is not overdue at `s.now.val + 1`. -/
theorem not_overdue_next_of_quiet {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm live)
    (hlive : List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live)
    (hown : ∀ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Tentative →
      s.now.val < o.deadline.val)
    (hcache : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 →
      (n.entry.reach = .Delay ∨ n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) →
      n.want_ns = .Nothing → s.now.val < n.deadline.val)
    (hns : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
      s.now.val < whenReady n.ns_spaced_from s.nd.retrans_ms.val)
    (hrouters : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.until.val)
    (howed : ∀ out, Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 →
      out.target_link = .Resolve) :
    ¬ q.nd.Overdue c (s.now.val + 1) := by
  have hvars := inv.vars_eq
  have hret_eq : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [hvars]
  have htr1 : c.transmits = 1 := by rw [inv.transmits_eq, inv.dad_one]; rfl
  rintro ⟨-, ⟨a, d, htest, hcase⟩ | ⟨a, en, hc, hcase⟩ | ⟨a, act, hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ |
    ⟨a, d, hrt, hlt⟩⟩
  · -- Case 1: tentative address DAD timer
    unfold _root_.Link.Calls.NdState.test at htest
    rw [List.findSome?_eq_some_iff] at htest
    obtain ⟨l₁, ox, l₂, hown_eq, hox, -⟩ := htest
    have hox_mem : ox ∈ q.nd.own := by rw [hown_eq]; simp
    rw [inv.own_eq, List.mem_filterMap] at hox_mem
    obtain ⟨o, ho_take, ho_eq⟩ := hox_mem
    obtain ⟨i, hi_len, ho_get⟩ : ∃ i < s.nd.own_len.val, s.nd.own.val[i]? = some o := by
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ho_take
      have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
      have hown_le := inv.own_len_le
      have hi1 : i < s.nd.own_len.val := by simp only [List.length_take] at hi; omega
      have hi2 : i < s.nd.own.val.length := by omega
      refine ⟨i, hi1, ?_⟩
      rw [List.getElem?_eq_getElem hi2]
      rw [List.getElem_take] at hget
      exact congrArg some hget
    cases hst : o.state with
    | Tentative =>
      simp only [hst, Option.some.injEq] at ho_eq
      subst ho_eq
      simp only at hox
      split at hox
      · rename_i haeq
        simp only [Option.some.injEq] at hox
        subst hox
        have hdl_gt := hown o ho_take hst
        have i_dad := inv.own_dad_inv i hi_len o ho_get hst
        have hsent_le := i_dad.sent_le
        have hsent0 := i_dad.unsent
        have hsent1 := i_dad.sent_once
        rcases hcase with ⟨hlt1, hlt2⟩ | ⟨heq1, hlt2⟩
        · have hs0 : o.dad.sent.val = 0 := by dsimp only at hlt1; omega
          obtain ⟨hdt, hdl⟩ := hsent0 hs0
          rw [← haeq, hdt] at hlt2
          simp only [List.getLast?_nil] at hlt2
          have hact : o.deadline.val ≤
              max (q.nd.started (ip6Of o.address)) (ownRetryAt o s.nd.retrans_ms) :=
            hdl ▸ Nat.min_le_left _ _
          rw [inv.dadRetryAt_eq hi_len ho_get hst] at hlt2
          omega
        · have hs1 : o.dad.sent.val = 1 := by dsimp only at heq1; omega
          obtain ⟨hdt, -, hdl⟩ := hsent1 hs1
          rw [← haeq, hdt] at hlt2
          simp only [List.getLast?_singleton, Option.getD_some] at hlt2
          have hact : o.deadline.val ≤ o.last.val + s.nd.retrans_ms.val := hdl ▸ Nat.min_le_left _ _
          rw [hret_eq] at hlt2
          omega
      · cases hox
    | Assigned =>
      simp only [hst, Option.some.injEq] at ho_eq
      subst ho_eq
      simp only at hox
      split at hox <;> cases hox
    | Duplicate =>
      simp [hst] at ho_eq
  · -- Case 2: Neighbor Cache entry timer
    rw [inv.cache_eq] at hc
    cases hfind : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a)) with
    | none => rw [hfind] at hc; cases hc
    | some n =>
      rw [hfind] at hc
      have hlive : n.failed = false := by
        cases hfl : n.failed
        · rfl
        · simp [hfl] at hc
      simp only [Option.bind_some, hlive, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc
      subst hc
      have hn_mem := List.mem_of_find?_eq_some hfind
      have hn_pred := List.find?_some hfind
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hn_pred
      obtain ⟨hnz, haeq⟩ := hn_pred
      have n_cf := inv.cache_fields n hn_mem hnz
      have hsince := n_cf.since_eq
      have hwn_reach := n_cf.want_ns_sent
      have hdl := n_cf.deadline_eq
      replace hsince := hsince hlive
      replace hdl := hdl hlive
      rcases hcase with ⟨hr, hlt⟩ | ⟨hr, hnotM, hnotU, hlt⟩
      · cases hnr : n.entry.reach <;> simp [readEntry, readReach, hnr] at hr
        have hwn : n.want_ns = .Nothing := by
          by_contra hne
          rcases (hwn_reach hne).2 with h1 | h1 <;> rw [hnr] at h1 <;> cases h1
        have hdl_gt := hcache n hn_mem hnz (Or.inl hnr) hwn
        simp only [cacheDeadline, hnr] at hdl
        have hact : n.deadline.val ≤ n.since.val + 5000 := hdl ▸ Nat.min_le_left _ _
        have hdp : delayFirstProbeTime = 5000 := rfl
        rw [← haeq, ← hsince, hdp] at hlt
        omega
      · have hwn : n.want_ns = .Nothing := by
          have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
          cases hwn' : n.want_ns with
          | Nothing => rfl
          | Multicast =>
            have hmem_f : (a, Action.multicastNs) ∈
                s.nd.cache.val.filterMap (fun n =>
                  if n.address == 0#u128 then none
                  else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
              rw [List.mem_filterMap]
              exact ⟨n, hn_mem, by simp [hbz, hwn', readSolicit, haeq]⟩
            exact absurd (inv.owedNs_perm.mem_iff.mpr hmem_f) hnotM
          | Unicast =>
            have hmem_f : (a, Action.unicastNs) ∈
                s.nd.cache.val.filterMap (fun n =>
                  if n.address == 0#u128 then none
                  else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
              rw [List.mem_filterMap]
              exact ⟨n, hn_mem, by simp [hbz, hwn', readSolicit, haeq]⟩
            exact absurd (inv.owedNs_perm.mem_iff.mpr hmem_f) hnotU
        cases hnr : n.entry.reach <;> simp [readEntry, readReach, hnr] at hr
        · have hdl_gt := hcache n hn_mem hnz (Or.inr (Or.inl hnr)) hwn
          simp only [cacheDeadline, hnr, hwn] at hdl
          have hact : n.deadline.val ≤ n.since.val + s.nd.retrans_ms.val := hdl ▸ Nat.min_le_left _ _
          rw [← haeq, ← hsince, hret_eq] at hlt
          omega
        · have hdl_gt := hcache n hn_mem hnz (Or.inr (Or.inr hnr)) hwn
          simp only [cacheDeadline, hnr, hwn] at hdl
          have hact : n.deadline.val ≤ n.since.val + s.nd.retrans_ms.val := hdl ▸ Nat.min_le_left _ _
          rw [← haeq, ← hsince, hret_eq] at hlt
          omega
  · -- Case 3: owedNs
    have hmem_f := inv.owedNs_perm.mem_iff.mp hmem
    rw [List.mem_filterMap] at hmem_f
    obtain ⟨n, hn_mem, hn_eq⟩ := hmem_f
    by_cases hnz : n.address = 0#u128
    · simp [hnz] at hn_eq
    · have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
      simp only [hbz, Bool.false_eq_true, ↓reduceIte] at hn_eq
      have hwn : n.want_ns ≠ .Nothing := by
        intro h; rw [h] at hn_eq; cases hn_eq
      have hns_gt := hns n hn_mem hnz hwn
      have haeq : ip6Of n.address = a := by
        cases h : n.want_ns <;> rw [h] at hn_eq <;> simp [readSolicit] at hn_eq
        · exact hn_eq.1
        · exact hn_eq.1
      have hsn : n.since.val = q.nd.since a :=
        haeq ▸ (inv.cache_fields n hn_mem hnz).since_eq (LinkLayerNdCore.live_of_want inv hn_mem hnz hwn)
      have hwr_le : whenReady n.ns_spaced_from s.nd.retrans_ms.val ≤
          q.nd.since a + s.nd.retrans_ms.val := by
        cases hl : n.ns_spaced_from with
        | Never => simp [whenReady]
        | At l =>
          have hll := inv.cache_spaced_le_since n hn_mem hnz l hl
          simp only [whenReady]; omega
      rw [hret_eq] at hlt
      have hmax1 : q.nd.since a ≤ max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) :=
        le_max_right _ _
      have hmax2 : max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) + s.nd.retrans_ms.val ≤
          max (max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) + s.nd.retrans_ms.val)
            q.nd.retransChangedAt :=
        le_max_left _ _
      omega
  · -- Case 4: ready anycast owedNa
    obtain ⟨out, hout_mem, hrel⟩ := forall₂_mem_right hlive (hperm.mem_iff.mp hsol)
    have htl_res := howed out (list_mem_owedNds_iff.mp hout_mem)
    obtain ⟨-, -, -, -, htl_rel, -⟩ := hrel
    simp only [htl_res] at htl_rel
    obtain ⟨hnot_mcast, hall_inc⟩ := htl_rel
    have hnot_unspec : isUnspecified sol.ip.src = false := by
      cases hu : isUnspecified sol.ip.src
      · rfl
      · have heq := (isUnspecified_iff_eq _).mp hu
        simp only [naReply, heq, ↓reduceIte, allNodes_props.2.2] at hnot_mcast
        cases hnot_mcast
    have hdst_eq : (naReply false (macOf s.address) sol.ip.src sol.ip.dst sol.target
        (q.nd.own.any fun o => o.address == sol.target && o.anycast) false true).destination = sol.ip.src := by
      simp only [naReply]
      have hne : sol.ip.src ≠ unspecified := fun h => by
        rw [(isUnspecified_iff_eq _).mpr h] at hnot_unspec; cases hnot_unspec
      simp [hne]
    rw [hdst_eq] at hall_inc
    rcases hready with hu | hres
    · rw [hnot_unspec] at hu; cases hu
    · cases hc : q.nd.cache sol.ip.src with
      | none => rw [hc] at hres; cases hres
      | some en =>
        rw [hc] at hres hall_inc
        simp only [Option.any_some, Option.all_some, bne_iff_ne, beq_iff_eq] at hres hall_inc
        exact hres hall_inc
  · -- Case 5: a default router, alive at `s.now`
    rw [inv.routers_eq] at hrt
    cases hf : s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a)) with
    | none => rw [hf] at hrt; cases hrt
    | some r =>
      rw [hf] at hrt; simp only [Option.map_some, Option.some.injEq] at hrt
      have hr_mem := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
      have hal := hrouters r hr_mem hp.1
      have hdl := (inv.routers_fields r hr_mem hp.1).2
      rw [hdl] at hal; unfold activeAt at hal
      omega

/-- Corollary of `not_overdue_next_of_quiet` when `s.now < s.due` and no owed NA is `.Known`. -/
theorem not_overdue_next_of_lt_due {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm live)
    (hlive : List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live)
    (hlt_due : s.now.val < s.due.val)
    (howed : ∀ out, Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 →
      out.target_link = .Resolve) :
    ¬ q.nd.Overdue c (s.now.val + 1) := by
  refine not_overdue_next_of_quiet inv hperm hlive ?_ ?_ ?_ (fun r hr hnz => by
    have := inv.due_bound.2.2.2 r hr hnz; omega) howed
  · intro o ho_take htent
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ho_take
    have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hown_le := inv.own_len_le
    have hi1 : i < s.nd.own_len.val := by simp only [List.length_take] at hi; omega
    have hi2 : i < s.nd.own.val.length := by omega
    have hget' : s.nd.own.val[i]? = some o := by
      rw [List.getElem?_eq_getElem hi2]; rw [List.getElem_take] at hget; exact congrArg some hget
    have hdb := inv.due_bound.2.1 i hi1 o hget' htent
    omega
  · intro n hn hnz _ _
    have hdb := (inv.due_bound.2.2.1 n hn hnz).1
    omega
  · intro n hn hnz hwn
    have hdb := (inv.due_bound.2.2.1 n hn hnz).2 hwn
    have hact : activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val) ≤
        whenReady n.ns_spaced_from s.nd.retrans_ms.val := Nat.min_le_left _ _
    omega

private theorem foldl_arp_due_ge (s : ArrayLink) (l : List Neighbour) (k : Nat)
    (hk_max : k ≤ U64.max)
    (hall : ∀ n ∈ l, n.kept = .Unresolved → n.want = .Yes →
      k ≤ activeAt (arpRetryAt s n)) :
    k ≤ l.foldl (fun acc n =>
      match n.kept, n.want with
      | .Unresolved, .Yes => min acc (activeAt (arpRetryAt s n))
      | _, _ => acc) U64.max := by
  have hgen : ∀ (xs : List Neighbour) (acc : Nat), k ≤ acc →
      (∀ n ∈ xs, n.kept = .Unresolved → n.want = .Yes →
        k ≤ activeAt (arpRetryAt s n)) →
      k ≤ xs.foldl (fun acc n =>
        match n.kept, n.want with
        | .Unresolved, .Yes => min acc (activeAt (arpRetryAt s n))
        | _, _ => acc) acc := by
    intro xs; induction xs with
    | nil => intro acc hacc _; exact hacc
    | cons x xs ih =>
      intro acc hacc hxall
      simp only [List.foldl_cons]
      have hrest : ∀ n ∈ xs, n.kept = .Unresolved → n.want = .Yes →
          k ≤ activeAt (arpRetryAt s n) :=
        fun n hn => hxall n (List.mem_cons_of_mem _ hn)
      cases hk : x.kept <;> cases hw : x.want
      · exact ih _ hacc hrest
      · exact ih _ hacc hrest
      · exact ih _ hacc hrest
      · have hx := hxall x (List.mem_cons_self ..) hk hw
        exact ih _ (Nat.le_min.mpr ⟨hacc, hx⟩) hrest
      · exact ih _ hacc hrest
      · exact ih _ hacc hrest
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
  unfold fictionet_layer_link.Link.request_header at hreq
  have hnot_lt : ¬ (s.now < s.arp_due) := fun h => by
    have : s.now.val < s.arp_due.val := h
    omega
  rw [ite_eq_right hnot_lt, scan, Std.bind_ok] at hreq
  obtain ⟨idx, wanted_post⟩ := wanted_spec s s.now
  have hidx := wanted_post.run
  have hidx_le := wanted_post.idx_le
  have hidx8 := wanted_post.none_ready
  rw [hidx, Std.bind_ok, neighbours_len_eq, Std.bind_ok] at hreq
  by_cases h8 : idx = 8#usize
  · have h8v : idx.val = 8 := by rw [h8]; rfl
    by_cases noAddress : s.addresses_len.val = 0
    · simp only [pureExactArpDue, noAddress, ↓reduceIte]
      cases s.unheld_since with
      | Never => dsimp only; omega
      | At u =>
        dsimp only
        split_ifs
        · unfold activeAt; omega
        · omega
    · simp only [pureExactArpDue, noAddress, ↓reduceIte]
      apply Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      apply foldl_arp_due_ge s s.neighbours.val (s.now.val + 1) (by omega)
      intro n hn unresolved wanted
      have spacing : s.now.val < arpRetryAt s n := by
        unfold arpRetryAt
        by_cases spent : n.sent = ARP_ATTEMPTS
        · rw [ite_eq_left spent]
          by_contra ready
          have failure : spaced n.asked s.now = ok true := by
            rw [spaced_spec]
            cases asked : n.asked with
            | Never => rfl
            | At t =>
              rw [asked] at ready
              simp only [whenReady] at ready
              have elapsed : t.val + 1000 ≤ s.now.val := by omega
              simp [elapsed]
          exact noFailure n hn ⟨unresolved, spent, failure⟩
        · rw [ite_eq_right spent]
          have count : ARP_ATTEMPTS.val = 3 := by unfold ARP_ATTEMPTS; rfl
          have sentDiff : n.sent.val ≠ 3 := fun same => spent (UScalar.eq_of_val_eq (same.trans count.symm))
          have attempts := (inv.nb_arp_attempts n hn unresolved).1
          rcases hidx8 h8v with no | ⟨u, hu, live⟩ | noReady
          · exact (noAddress no).elim
          · rw [hu]
            simp only [whenReady]
            omega
          · obtain ⟨t, ht, spacedFuture⟩ := noReady n hn unresolved wanted (by omega)
            rw [ht]
            simp only [whenReady]
            omega
      unfold activeAt
      omega
  · rw [ite_eq_right h8, ok.injEq, Prod.mk.injEq] at hreq
    cases hreq.1

#print axioms lt_pureExactArpDue_of_request_header_none

end LinkLayerProgress
