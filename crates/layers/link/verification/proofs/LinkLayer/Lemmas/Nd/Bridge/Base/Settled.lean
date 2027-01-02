import LinkLayer.Lemmas.Nd.Bridge.Base.TimersQuiet
import LinkLayer.Lemmas.Nd.Core.RowsQuiet
import LinkLayer.Lemmas.Nd.Wire.NextDue

/-! # The timers have run

`Settled s`: at the link's time `timers` has nothing left to do. The timers leave it (`timers_settled`), and it
holds before the link's timer is due (`Settled.of_early`). When no frame of Neighbor Discovery is ready either,
no row is due at all (`Settled.rowsQuiet`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore LinkLayerNdWire LinkEffect

set_option autoImplicit false

namespace LinkLayerNdBridge

variable {lm : _root_.Link.Calls.LinkMemory}

structure Settled (s : lm.State) : Prop where
  quiescent : TimersQuiescentFull s
  neighbors : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → Passed s n

variable {c : _root_.Link.Calls.Config} {s s' : lm.State} {q : _root_.Link.Calls.State} {n : nd.Neighbour6}

/-- The timers do not read the MTU. -/
theorem Settled.of_mtu (settled : Settled s) (nd : s'.nd = { s.nd with link_mtu := s'.nd.link_mtu }) (now : s'.now = s.now)
    (longer : s.owed_up_len.val ≤ s'.owed_up_len.val)
    (ups : s'.owed_up.val.length = s.owed_up.val.length := by rfl) : Settled s' := by
  have own : s'.nd.own = s.nd.own := by rw [nd]
  have len : s'.nd.own_len = s.nd.own_len := by rw [nd]
  have cache : s'.nd.cache = s.nd.cache := by rw [nd]
  have retrans : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [nd]
  have reachable : s'.nd.reachable_ms = s.nd.reachable_ms := by rw [nd]
  obtain ⟨tests, neighbors, routers⟩ := settled.quiescent
  refine ⟨⟨by rw [now, own, len, retrans]; exact tests, fun n member used live none_ => ?_, by rw [now, nd]; exact routers⟩,
    fun n member used => (settled.neighbors n (cache ▸ member) used).of_same now own len retrans reachable longer ups⟩
  exact liveRowQuiet_mono (neighbors n (cache ▸ member) used live none_) now retrans reachable longer ups

theorem Settled.of_nd (settled : Settled s) (nd : s'.nd = s.nd) (now : s'.now = s.now)
    (longer : s.owed_up_len.val ≤ s'.owed_up_len.val)
    (ups : s'.owed_up.val.length = s.owed_up.val.length := by rfl) : Settled s' :=
  settled.of_mtu (by rw [nd]) now longer ups

theorem timers_settled (inv : StateInv c s q) (run : discovery.Link.timers lm.mem s s.now = ok s') : Settled s' := by
  obtain ⟨_, _, _, post⟩ := timers_quiescent_full inv
  obtain rfl := Library.ok_inj (run.symm.trans post.run)
  have now := congrArg UScalar.val post.now_eq
  exact ⟨post.quiescent, fun n member used =>
    { quiet := post.quiescent.2.1 n member used
      failed := fun failed early => (post.failed_live (by omega)).1 n member used failed
      failed_end := fun failed ending => post.failed_end (by omega) n member used failed
      goes_on := post.goes_on n member used }⟩

/-- A solicitation is spaced from the one before it when it is not ready. -/
theorem spaced_iff (used : n.address ≠ 0#u128) (wants : n.want_ns ≠ .Nothing) :
    (match n.ns_spaced_from with
      | .Never => False
      | .At t => s.now.val < t.val + s.nd.retrans_ms.val) ↔ ¬ nsReadyPred s s.now n := by
  unfold nsReadyPred
  cases n.ns_spaced_from <;> simp [used, wants]

/-- A solicitation that is ready cannot be sent when no unicast address is assigned, either with none tested or
after three `RetransTimer`s while an address is tested. -/
theorem unsendable_iff (own : s.nd.own_len.val ≤ 4) (used : n.address ≠ 0#u128) :
    Unsendable s s.now n ↔
      nsReadyPred s s.now n ∧ nd.Nd.assigned_source lm.mem s.nd = ok 0#u128 ∧
        (¬ awaitsTest s.nd ∨ unsendableBaseVal n + unsendableWaitVal s.nd.retrans_ms.val ≤ s.now.val) := by
  obtain ⟨tested, test, isTested⟩ := has_tentative_spec s.nd own
  have tests : nd.Nd.has_tentative lm.mem s.nd = ok false ↔ ¬ ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Tentative := by
    rw [test, ← isTested, ok.injEq, Bool.not_eq_true]
  have testsT : nd.Nd.has_tentative lm.mem s.nd = ok true ↔ ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Tentative := by
    rw [test, ← isTested, ok.injEq]
  have ready : nsReadyPred s s.now n ↔
      n.want_ns ≠ .Nothing ∧ discovery.Link.ns_ready lm.mem s n.ns_spaced_from s.now = ok true := by
    rw [ns_ready_spec, nsReadyPred]
    cases n.ns_spaced_from <;> simp [used]
  rw [ready, awaitsTest, assigned_source_eq s.nd own, ok.injEq]
  constructor
  · rintro ⟨wants, source, spaced, due⟩
    refine ⟨⟨wants, spaced⟩, by rwa [assigned_source_eq s.nd own, ok.injEq] at source, ?_⟩
    rcases due with untested | ⟨-, hle⟩
    · exact .inl fun waits => tests.mp untested waits.2
    · exact .inr hle
  · rintro ⟨⟨wants, spaced⟩, source, due⟩
    refine ⟨wants, by rw [assigned_source_eq s.nd own, source], spaced, ?_⟩
    cases htb : tested with
    | false => exact .inl (by rw [test, htb])
    | true =>
      rcases due with sends | hle
      · exact False.elim (sends ⟨source, isTested.mp htb⟩)
      · exact .inr ⟨by rw [test, htb], hle⟩

/-- Before the link's timer is due there is nothing to do. -/
theorem Settled.of_early (inv : StateInv c s q) (early : s.now.val < s.due.val) : Settled s := by
  have rows := RowsQuiet.of_due inv early
  have quiet (n) (member : n ∈ s.nd.cache.val) (used : n.address ≠ 0#u128) (live : n.failed = false)
      (none_ : n.want_ns = .Nothing) : LiveRowQuiet s n := by
    refine ⟨fun reach => ?_, (rows.neighbors n member used live).1,
      fun waits => (rows.neighbors n member used live).2 (waits.imp_left And.left) none_⟩
    have deadline := (inv.cache_fields n member used).deadline_eq live
    simp only [cacheDeadline, reach] at deadline
    have := (inv.due_bound.2.2.1 n member used).1
    have := activeAt_le (n.since.val + s.nd.reachable_ms.val)
    omega
  refine ⟨⟨fun i inside o read tested once => ?_, quiet, rows.routers⟩, fun n member used => ?_⟩
  · rcases rows.tests i inside o read tested with ⟨-, waits⟩ | ⟨unsent, -⟩ <;> omega
  · have deadline := (inv.cache_fields n member used).deadline_eq
    have hdb := (inv.due_bound.2.2.1 n member used).1
    refine ⟨quiet n member used, fun _ _ => by omega, fun _ _ => by omega, fun ends => ?_⟩
    obtain ⟨ready, -, hcase⟩ := (unsendable_iff inv.own_len_le used).mp ends.1
    by_cases waits : awaitsTest s.nd
    · have hle := hcase.resolve_left (not_not.mpr waits)
      have hlt := rows.solicitations_tentative waits n member used ready.2.1
      have hwr : whenReady n.ns_spaced_from s.nd.retrans_ms.val ≤ s.now.val := by
        unfold nsReadyPred at ready; cases hsp : n.ns_spaced_from <;> simp [hsp, whenReady] at ready ⊢; omega
      omega
    · exact (spaced_iff used ready.2.1).mp (rows.solicitations waits n member used ready.2.1) ready

/-- A neighbor in DELAY, INCOMPLETE or PROBE waits, when IP has room for the end of every lookup. -/
theorem Settled.waits (settled : Settled s) (inv : StateInv c s q)
    (room : ∀ n ∈ s.nd.cache.val, isPendingNd n = true → s.owed_up_len.val < s.owed_up.val.length)
    (member : n ∈ s.nd.cache.val) (used : n.address ≠ 0#u128) (live : n.failed = false) :
    (n.entry.reach = .Delay → s.now.val < n.since.val + 5000) ∧
    ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
      s.now.val < n.since.val + s.nd.retrans_ms.val) := by
  have quiet := (settled.neighbors n member used).quiet live
  refine ⟨fun delay => ?_, fun waits none_ => ?_⟩
  · have none_ : n.want_ns = .Nothing := by
      by_contra wants
      have := ((inv.cache_fields n member used).want_ns_sent wants).2
      simp [delay] at this
    exact (quiet none_).2.1 delay
  · exact (quiet none_).2.2 (waits.imp_left fun looked =>
      ⟨looked, .inr (room n member (by simp [isPendingNd, used, live, looked]))⟩)

/-- A solicitation with no address to send it from is not ready, unless it waits for a test. -/
theorem Settled.unready (settled : Settled s) (inv : StateInv c s q)
    (room : ∀ n ∈ s.nd.cache.val, isPendingNd n = true → s.owed_up_len.val < s.owed_up.val.length)
    (source : nd.Nd.assigned_source lm.mem s.nd = ok 0#u128) (sends : ¬ awaitsTest s.nd)
    (member : n ∈ s.nd.cache.val) (used : n.address ≠ 0#u128) : ¬ nsReadyPred s s.now n := fun ready =>
  (settled.neighbors n member used).goes_on ⟨(unsendable_iff inv.own_len_le used).mpr ⟨ready, source, .inl sends⟩,
    fun looked live => room n member (by simp [isPendingNd, used, live, looked])⟩

/-- A solicitation waiting for an address test has not passed three `RetransTimer`s (or its spacing). -/
theorem Settled.unready_tentative (settled : Settled s) (inv : StateInv c s q)
    (room : ∀ n ∈ s.nd.cache.val, isPendingNd n = true → s.owed_up_len.val < s.owed_up.val.length)
    (waits : awaitsTest s.nd)
    (member : n ∈ s.nd.cache.val) (used : n.address ≠ 0#u128) (wants : n.want_ns ≠ .Nothing) :
    s.now.val < max (unsendableBaseVal n + unsendableWaitVal s.nd.retrans_ms.val)
      (whenReady n.ns_spaced_from s.nd.retrans_ms.val) := by
  by_contra hge
  have hle1 : unsendableBaseVal n + unsendableWaitVal s.nd.retrans_ms.val ≤ s.now.val := by omega
  have hle2 : whenReady n.ns_spaced_from s.nd.retrans_ms.val ≤ s.now.val := by omega
  have hsrc : nd.Nd.assigned_source lm.mem s.nd = ok 0#u128 := by
    rw [assigned_source_eq s.nd inv.own_len_le, waits.1]
  have htent : nd.Nd.has_tentative lm.mem s.nd = ok true := by
    obtain ⟨tests, htest, hiff⟩ := has_tentative_spec s.nd inv.own_len_le
    rw [hiff.mpr waits.2] at htest; exact htest
  have hsp_ok : discovery.Link.ns_ready lm.mem s n.ns_spaced_from s.now = ok true := by
    unfold discovery.Link.ns_ready
    rw [when_elapsed_spec]
    cases hsp : n.ns_spaced_from with
    | Never => rfl
    | At t =>
      have ht_le : t.val ≤ unsendableBaseVal n := by
        unfold unsendableBaseVal
        split_ifs
        · rw [hsp]
        · exact inv.cache_spaced_le_since n member used t hsp
      have hw_le : s.nd.retrans_ms.val ≤ unsendableWaitVal s.nd.retrans_ms.val := by
        unfold unsendableWaitVal
        have hrm : s.nd.retrans_ms.val ≤ U64.max := by scalar_tac
        omega
      exact congrArg ok (decide_eq_true (by omega))
  exact (settled.neighbors n member used).goes_on
    ⟨⟨wants, hsrc, hsp_ok, .inr ⟨htent, hle1⟩⟩,
     fun looked live => room n member (by simp [isPendingNd, used, live, looked])⟩

/-- Nothing is due when no frame is ready either. -/
theorem Settled.rowsQuiet (settled : Settled s) (inv : StateInv c s q)
    (room : ∀ n ∈ s.nd.cache.val, isPendingNd n = true → s.owed_up_len.val < s.owed_up.val.length)
    (idle : discovery.Link.nd_ready_len lm.mem s s.now = ok 0#usize) : RowsQuiet s := by
  obtain ⟨_, _, _, _, _, ready⟩ := nd_ready_len_spec s s.now inv.own_len_le
  obtain rfl := Library.ok_inj (idle.symm.trans ready.len_run)
  obtain ⟨noTest, noSolicitation, -⟩ := ready.len_zero_iff.mp rfl
  obtain ⟨_, tests⟩ := ready_dad_spec s s.now inv.own_len_le
  obtain rfl := Library.ok_inj (ready.dad_run.symm.trans tests.run)
  obtain ⟨_, _, solicits⟩ := ready_ns_spec s s.now inv.own_len_le
  obtain rfl := Library.ok_inj (ready.ns_run.symm.trans solicits.run)
  refine ⟨fun i inside o read tested => ?_, fun n member used live => settled.waits inv room member used live,
    fun sends n member used wants => (spaced_iff used wants).mpr ?_,
    fun waits n member used wants => settled.unready_tentative inv room waits member used wants,
    settled.quiescent.2.2⟩
  · have most := (inv.own_dad_inv i inside o read tested).sent_le
    by_cases once : o.dad.sent.val = 1
    · exact .inl ⟨once, settled.quiescent.1 i inside o read tested once⟩
    have unsent : o.dad.sent.val = 0 := by omega
    have one : s.nd.dad_transmits.val = 1 := by rw [inv.dad_one]; rfl
    refine .inr ⟨unsent, ?_⟩
    by_contra passed
    refine tests.before i (by omega) o read ⟨tested, by omega, .inl unsent, fun t refused => ?_⟩
    simp only [ownRetryAt, refused] at passed
    omega
  · rcases solicits.none noSolicitation with rfl | none_
    · exact settled.unready inv room solicits.assigned sends member used
    · obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
      exact none_ j (by simpa using inside) _ (List.getElem?_eq_getElem inside)

end LinkLayerNdBridge
