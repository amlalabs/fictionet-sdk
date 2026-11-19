import FictionetEngineTls
import Table
import Timers
import TlsEngineSpec

open Aeneas Aeneas.Std Result
open fictionet_engine_tls.tickets

namespace TlsRust.TicketProofs

variable {P : Type} {N : Usize}

private def occupied {P : Type} {N : Usize} (rows : fictionet_core.table.Table Unit P N) (row : Usize) : Bool :=
  ((rows.rows.val[row.val]?).bind TableProofs.valueOf).isSome

private theorem slot_is_retained (cache : Tickets P N) (row : Usize) :
    Tickets.retained cache row = ok (occupied cache.rows row) := by
  simp [Tickets.retained, TableProofs.get_spec, occupied, core.option.Option.is_some]

private theorem compact_loop (cache : Tickets P N) (read write : Usize)
    (placed : write.val ≤ read.val) (scanned : read.val ≤ cache.len.val) (within : cache.len.val ≤ N.val) :
    ∃ order : Array Usize N, ∃ len : Usize,
      Tickets.compact_loop cache read write = ok (cache.rows, cache.deadlines, order, len) ∧
      len.val ≤ cache.len.val ∧
      order.val.take len.val = cache.order.val.take write.val ++
        ((cache.order.val.take cache.len.val).drop read.val).filter (occupied cache.rows) := by
  by_cases more : read.val < cache.len.val
  · have atRow : read.val < cache.order.val.length := by rw [cache.order.property]; omega
    let row := cache.order.val[read.val]
    have indexed : Array.index_usize cache.order read = ok row := by
      obtain ⟨_, ran, result⟩ := TableProofs.ok_of_spec (Array.index_usize_spec cache.order read (by omega))
      exact ran.trans (congrArg ok result)
    have nextReadFits : read.val + (1#usize).val ≤ Usize.max := by
      have maximum : N.val ≤ Usize.max := by scalar_tac
      change read.val + 1 ≤ Usize.max
      omega
    obtain ⟨read', advanceRead, advancedRead⟩ := TableProofs.ok_of_spec (Usize.add_spec nextReadFits)
    change read'.val = read.val + 1 at advancedRead
    have tail : (cache.order.val.take cache.len.val).drop read.val =
        row :: (cache.order.val.take cache.len.val).drop read'.val := by
      have valid : read.val < (cache.order.val.take cache.len.val).length := by
        rw [List.length_take, cache.order.property, Nat.min_eq_left within]
        exact more
      rw [List.drop_eq_getElem_cons valid, advancedRead]
      simp [row]
    rw [Tickets.compact_loop]
    simp only [UScalar.lt_equiv, more, ↓reduceIte, indexed, bind_ok, slot_is_retained]
    cases saved : occupied cache.rows row with
    | false =>
      obtain ⟨order, len, ran, bound, exactOrder⟩ :=
        compact_loop cache read' write (by omega) (by omega) within
      refine ⟨order, len, ?_, bound, ?_⟩
      · simp [advanceRead, ran]
      · simpa [tail, saved] using exactOrder
    | true =>
      let rows := cache.order.set write row
      have writeInOrder : write.val < cache.order.val.length := by omega
      have updateRun : Array.update cache.order write row = ok rows := by
        obtain ⟨_, ran, result⟩ := TableProofs.ok_of_spec
          (Array.update_spec cache.order write row (by simpa using writeInOrder))
        exact ran.trans (congrArg ok result)
      have nextWriteFits : write.val + (1#usize).val ≤ Usize.max := by
        have maximum : N.val ≤ Usize.max := by scalar_tac
        change write.val + 1 ≤ Usize.max
        omega
      obtain ⟨write', advanceWrite, advancedWrite⟩ := TableProofs.ok_of_spec (Usize.add_spec nextWriteFits)
      change write'.val = write.val + 1 at advancedWrite
      let next := { cache with order := rows }
      obtain ⟨order, len, ran, bound, exactOrder⟩ :=
        compact_loop next read' write' (by omega) (by change read'.val ≤ cache.len.val; omega) within
      have savedPrefix : rows.val.take write'.val = cache.order.val.take write.val ++ [row] := by
        rw [advancedWrite, Array.set_val_eq, List.take_succ_eq_append_getElem (by simpa using writeInOrder),
          List.take_set_of_le (Nat.le_refl _), List.getElem_set_self]
      have untouched : (rows.val.take cache.len.val).drop read'.val =
          (cache.order.val.take cache.len.val).drop read'.val := by
        rw [Array.set_val_eq, List.take_set, List.drop_set, ite_eq_left (by omega)]
      refine ⟨order, len, ?_, bound, ?_⟩
      · simp [updateRun, advanceWrite, advanceRead, ← ran, next]
      · change order.val.take len.val = rows.val.take write'.val ++
          ((rows.val.take cache.len.val).drop read'.val).filter (occupied cache.rows) at exactOrder
        simpa [savedPrefix, untouched, tail, saved, List.append_assoc] using exactOrder
  · have done : read.val = cache.len.val := by omega
    refine ⟨cache.order, write, ?_, by omega, ?_⟩
    · rw [Tickets.compact_loop]
      simp [UScalar.lt_equiv, more]
    · simp [done]
termination_by cache.len.val - read.val
decreasing_by all_goals omega

/-- Compacting the occupied entries preserves slot identity and order.
Every vacant row disappears from the logical prefix. The timer heap and
all live ticket owners remain unchanged. -/
theorem compact_retains_order (cache : Tickets P N) (within : cache.len.val ≤ N.val) :
    Tickets.compact cache ⦃ next => next.rows = cache.rows ∧ next.deadlines = cache.deadlines ∧
      next.len.val ≤ cache.len.val ∧ next.order.val.take next.len.val =
        (cache.order.val.take cache.len.val).filter (occupied cache.rows) ⦄ := by
  obtain ⟨order, len, ran, bound, exactOrder⟩ := compact_loop cache 0#usize 0#usize (by simp) (by simp) within
  simp [Tickets.compact, ran, bound, exactOrder]

private def armed (heap : fictionet_core.timers.TimerTable N N) (row : Nat) : Prop :=
  row < N.val ∧ TimersProofs.slotOf heap row < heap.len.val

private def due (heap : fictionet_core.timers.TimerTable N N) (now : U64) (row : Nat) : Prop :=
  armed heap row ∧ TimersProofs.deadlineOf heap row ≤ now.val

/-- Every armed timer names an occupied ticket row. A ticket whose
expiration cannot be represented may have no armed timer. -/
structure TimedRows (cache : Tickets P N) : Prop where
  heap : TimersProofs.HeapInv cache.deadlines
  live : ∀ row, armed cache.deadlines row → ∃ value, cache.rows.rows.val[row]? = some (some ((), value))

private theorem first_deadline (heap : fictionet_core.timers.TimerTable N N)
    (valid : TimersProofs.HeapInv heap) (row : Nat) (timer : armed heap row) :
    TimersProofs.deadlineOf heap (TimersProofs.rowAt heap 0) ≤ TimersProofs.deadlineOf heap row := by
  have indexed := valid.1.2.2 row timer.1
  rcases indexed with indexed | absent
  · have ordered := TimersProofs.heap_root valid.2 _ indexed.1
    rw [indexed.2] at ordered
    exact Nat.le_of_not_gt fun earlier => ordered (Or.inl earlier)
  · have used := timer.2
    rw [absent] at used
    have bound := valid.1.1
    omega

/-- Ticket wake uses the earliest armed deadline. A heap without an
armed timer produces no wake, even if it retains tickets whose first
expiration is beyond the machine clock. -/
theorem next_expiry_agrees (cache : Tickets P N) (valid : TimersProofs.HeapInv cache.deadlines) :
    Tickets.next_expiry cache ⦃ deadline =>
      match deadline with
      | none => ∀ row, ¬ armed cache.deadlines row
      | some clock =>
        (∃ row, armed cache.deadlines row ∧ clock.val = TimersProofs.deadlineOf cache.deadlines row) ∧
        ∀ row, armed cache.deadlines row → clock.val ≤ TimersProofs.deadlineOf cache.deadlines row ⦄ := by
  obtain ⟨result, ran, value⟩ := TimersProofs.next_deadline_spec cache.deadlines valid
  simp only [Tickets.next_expiry, ran, WP.spec_ok]
  cases result with
  | none =>
    have empty : cache.deadlines.len.val = 0 := by
      by_contra filled
      simp [filled] at value
    intro row present
    have used := present.2
    omega
  | some clock =>
    have filled : 0 < cache.deadlines.len.val := by
      by_contra empty
      have equalZero : cache.deadlines.len.val = 0 := by omega
      simp [equalZero] at value
    have exactClock : clock.val = TimersProofs.deadlineOf cache.deadlines (TimersProofs.rowAt cache.deadlines 0) :=
      by simpa [Nat.ne_of_gt filled] using value
    obtain ⟨within, slot⟩ := valid.1.2.1 0 filled
    exact ⟨⟨_, ⟨within, by simpa only [slot] using filled⟩, exactClock⟩,
      fun row present => exactClock ▸ first_deadline cache.deadlines valid row present⟩

private theorem remove_due (cache : Tickets P N) (valid : TimedRows cache) (now : U64) :
    ∃ removed next,
      Tickets.remove_due cache now = ok (removed, next) ∧
      if removed then ∃ row, due cache.deadlines now row ∧ TimedRows next ∧
        next.deadlines.len.val + 1 = cache.deadlines.len.val ∧ next.deadlines.deadlines = cache.deadlines.deadlines ∧
        next.rows.rows.val = cache.rows.rows.val.set row none ∧ next.order = cache.order ∧ next.len = cache.len ∧
        (∀ other, armed next.deadlines other ↔ armed cache.deadlines other ∧ other ≠ row)
      else next = cache ∧ ∀ row, ¬ due cache.deadlines now row := by
  let heap := cache.deadlines
  let root := TimersProofs.rowAt heap 0
  have pop := TimersProofs.pop_due_spec heap valid.heap now
  by_cases empty : heap.len.val = 0
  · refine ⟨false, cache, ?_, rfl, ?_⟩
    · have ran : fictionet_core.timers.TimerTable.pop_due cache.deadlines now = ok (none, cache.deadlines) :=
        pop.1 empty
      simp [Tickets.remove_due, ran]
    · intro row expired
      have := expired.1.2
      change TimersProofs.slotOf heap row < heap.len.val at this
      omega
  have filled : 0 < heap.len.val := Nat.pos_of_ne_zero empty
  by_cases ready : TimersProofs.deadlineOf heap root ≤ now.val
  · obtain ⟨nextHeap, row, _, popped, slot, _, nextValid, sameTimes, decreases, others⟩ := pop.2.2 filled ready
    have inHeap : armed heap root := by
      obtain ⟨within, atRoot⟩ := valid.heap.1.2.1 0 filled
      refine ⟨within, ?_⟩
      change TimersProofs.slotOf cache.deadlines (TimersProofs.rowAt cache.deadlines 0) < _
      exact atRoot.symm ▸ filled
    obtain ⟨value, live⟩ := valid.live root inHeap
    obtain ⟨nextRows, erased, removed⟩ := TableProofs.remove_spec cache.rows row
    have erases : fictionet_core.table.Table.remove cache.rows row = ok (some ((), value), nextRows) := by
      have atRow : cache.rows.rows.val[row.val]? = some (some ((), value)) := by rw [slot]; exact live
      simpa [atRow] using erased
    let next := { cache with rows := nextRows, deadlines := nextHeap }
    have armedRows : ∀ other, armed nextHeap other ↔ armed heap other ∧ other ≠ root := by
      intro other
      by_cases bound : other < N.val
      · simpa [armed, bound, root] using others other bound
      · simp [armed, bound]
    have nextRowsSound : TimedRows next := by
      refine ⟨nextValid, ?_⟩
      intro other active
      have ⟨was, distinct⟩ := (armedRows other).mp active
      obtain ⟨retained, exactly⟩ := valid.live other was
      refine ⟨retained, ?_⟩
      change nextRows.rows.val[other]? = _
      rw [removed, slot, List.getElem?_set_ne (by exact Ne.symm distinct)]
      exact exactly
    refine ⟨true, next, ?_, root, ⟨inHeap, ready⟩, nextRowsSound, decreases, sameTimes, ?_, rfl, rfl, armedRows⟩
    · have run : fictionet_core.timers.TimerTable.pop_due cache.deadlines now = _ := popped
      simp [Tickets.remove_due, run, erases, next]
    · simpa only [slot] using removed
  · refine ⟨false, cache, ?_, rfl, ?_⟩
    · have run : fictionet_core.timers.TimerTable.pop_due cache.deadlines now = ok (none, heap) :=
        pop.2.1 filled (Nat.lt_of_not_ge ready)
      simp [Tickets.remove_due, run, heap]
    · intro row expired
      exact ready ((first_deadline heap valid.heap row expired.1).trans expired.2)

private instance (heap : fictionet_core.timers.TimerTable N N) (now : U64) (row : Nat) :
    Decidable (due heap now row) := by
  unfold due armed
  infer_instance

/-- Physical row and timer changes from expiry. Surviving owners keep
their exact table indices. Due rows lose their ticket and their timer. -/
structure ExpiredRows (before after : Tickets P N) (now : U64) : Prop where
  timed : TimedRows after
  times : after.deadlines.deadlines = before.deadlines.deadlines
  slots : ∀ row, armed after.deadlines row ↔ armed before.deadlines row ∧ ¬ due before.deadlines now row
  values : ∀ row, row < N.val → after.rows.rows.val[row]? =
    if due before.deadlines now row then some none else before.rows.rows.val[row]?

private theorem no_expirations (cache : Tickets P N) (valid : TimedRows cache) (now : U64)
    (fresh : ∀ row, ¬ due cache.deadlines now row) : ExpiredRows cache cache now := by
  refine ⟨valid, rfl, fun row => ?_, fun row _ => ?_⟩ <;> simp [fresh]

private theorem merge_expirations (before middle after : Tickets P N) (now : U64) (root : Nat)
    (elapsed : due before.deadlines now root)
    (times : middle.deadlines.deadlines = before.deadlines.deadlines)
    (removed : middle.rows.rows.val = before.rows.rows.val.set root none)
    (remaining : ∀ row, armed middle.deadlines row ↔ armed before.deadlines row ∧ row ≠ root)
    (pruned : ExpiredRows middle after now) : ExpiredRows before after now := by
  have dueStill (row : Nat) : due middle.deadlines now row ↔ due before.deadlines now row ∧ row ≠ root := by
    simp only [due, remaining row, TimersProofs.deadlineOf, times]
    tauto
  refine ⟨pruned.timed, pruned.times.trans times, ?_, ?_⟩
  · intro row
    rw [pruned.slots, dueStill, remaining]
    by_cases equal : row = root
    · subst row
      simp [elapsed]
    · simp [equal]
  · intro row within
    rw [pruned.values row within, removed]
    by_cases equal : row = root
    · subst row
      have noLonger : ¬ due middle.deadlines now root := by simp [dueStill]
      simp [elapsed, noLonger, List.getElem?_set_self (by rw [before.rows.rows.property]; exact within)]
    · simp [dueStill, equal, Ne.symm equal]

private theorem expire_loop (cache : Tickets P N) (valid : TimedRows cache) (now : U64) :
    Tickets.expire_loop cache now ⦃ after => ExpiredRows cache after now ∧
      after.order = cache.order ∧ after.len = cache.len ⦄ := by
  obtain ⟨removed, next, ran, outcome⟩ := remove_due cache valid now
  cases removed
  case false =>
    obtain ⟨same, none⟩ := outcome
    subst next
    rw [Tickets.expire_loop]
    simp [ran, no_expirations cache valid now none]
  case true =>
    obtain ⟨row, elapsed, nextValid, dec, times, removed, order, len, remaining⟩ := outcome
    obtain ⟨after, loop, pruned, fixedOrder, fixedLen⟩ :=
      TableProofs.ok_of_spec (expire_loop next nextValid now)
    rw [Tickets.expire_loop]
    have exactRows := merge_expirations cache next after now row elapsed times removed remaining pruned
    simpa [ran, loop] using And.intro exactRows (And.intro (fixedOrder.trans order) (fixedLen.trans len))
termination_by cache.deadlines.len.val
decreasing_by omega

/-- Expiry removes precisely the due rows and keeps survivor order. Without
any expiration the translated path preserves the cache exactly. -/
theorem expire_agrees (cache : Tickets P N) (valid : TimedRows cache) (now : U64)
    (within : cache.len.val ≤ N.val) (present : ∀ row ∈ cache.order.val.take cache.len.val, occupied cache.rows row) :
    Tickets.expire cache now ⦃ after => ExpiredRows cache after now ∧
      after.len.val ≤ cache.len.val ∧
      after.order.val.take after.len.val = (cache.order.val.take cache.len.val).filter (occupied after.rows) ∧
      ((∀ row, ¬ due cache.deadlines now row) → after = cache) ⦄ := by
  obtain ⟨removed, next, ran, outcome⟩ := remove_due cache valid now
  cases removed
  case false =>
    obtain ⟨same, none⟩ := outcome
    subst next
    have sameOrder : cache.order.val.take cache.len.val =
        (cache.order.val.take cache.len.val).filter (occupied cache.rows) :=
      (List.filter_eq_self.mpr present).symm
    simp [Tickets.expire, ran, no_expirations cache valid now none, ← sameOrder]
  case true =>
    obtain ⟨row, elapsed, nextValid, _, times, removed, order, len, remaining⟩ := outcome
    obtain ⟨pruned, loop, filtered, fixedOrder, fixedLen⟩ := TableProofs.ok_of_spec (expire_loop next nextValid now)
    have compactFits : pruned.len.val ≤ N.val := by rw [fixedLen, len]; exact within
    obtain ⟨after, compact, sameRows, sameTimers, bounded, ordered⟩ :=
      TableProofs.ok_of_spec (compact_retains_order pruned compactFits)
    have exactRows := merge_expirations cache next pruned now row elapsed times removed remaining filtered
    have final : ExpiredRows cache after now := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · obtain ⟨heap, live⟩ := exactRows.timed
        exact ⟨sameTimers.symm ▸ heap, fun r active => by simpa [sameRows] using live r (sameTimers ▸ active)⟩
      · simpa [sameTimers] using exactRows.times
      · simpa [sameTimers] using exactRows.slots
      · simpa [sameRows] using exactRows.values
    simp [Tickets.expire, ran, loop, compact]
    refine ⟨final, ?_, ?_, fun noDue => (noDue row elapsed).elim⟩
    · simpa [fixedLen, len] using bounded
    · simpa [fixedOrder, fixedLen, order, len, sameRows] using ordered

private def valueAt (cache : Tickets P N) (row : Usize) : Option P :=
  (cache.rows.rows.val[row.val]?).bind TableProofs.valueOf

private def orderOf (cache : Tickets P N) : List Usize := cache.order.val.take cache.len.val

private def ticketView (project : P → TlsEngine.Psk) (cache : Tickets P N) : List TlsEngine.Psk :=
  (orderOf cache).filterMap fun row => (valueAt cache row).map project

/-- The ticket validity check in `Step.tick`, including the endpoint's
authentication material policy. -/
def validAt (cfg : TlsEngine.Config) (now : Nat) (psk : TlsEngine.Psk) : Prop :=
  now - psk.issuedAt ≤ min psk.lifetime 604800 * 1000 ∧
    now - psk.authenticationAt ≤ cfg.ticketMaterialLifetime

instance (cfg : TlsEngine.Config) (now : Nat) (psk : TlsEngine.Psk) : Decidable (validAt cfg now psk) := by
  unfold validAt
  infer_instance

/-- The order prefix lists each occupied physical slot once. Timer
validity binds the actual cached ticket and every representable time. -/
structure CacheRep (project : P → TlsEngine.Psk) (cfg : TlsEngine.Config)
    (cache : Tickets P N) (contents : List TlsEngine.Psk) : Prop where
  timed : TimedRows cache
  bounded : cache.len.val ≤ N.val
  distinct : (orderOf cache).Nodup
  slots : ∀ row, occupied cache.rows row ↔ row ∈ orderOf cache
  validity : ∀ row value, valueAt cache row = some value → ∀ now,
    due cache.deadlines now row.val ↔ ¬ validAt cfg now.val (project value)
  ordered : ticketView project cache = contents

private theorem value_after_expiry {before after : Tickets P N} {now : U64}
    (expired : ExpiredRows before after now) (row : Usize) :
    valueAt after row = if due before.deadlines now row.val then none else valueAt before row := by
  by_cases bound : row.val < N.val
  · unfold valueAt
    rw [expired.values row.val bound]
    split <;> rfl
  · simp [valueAt, due, armed, bound]

/-- Running the translated cache expiry keeps exactly the spec's valid
tickets in their previous order, and re-establishes the cache relation. -/
theorem expire_filters (project : P → TlsEngine.Psk) (cfg : TlsEngine.Config)
    (cache : Tickets P N) (contents : List TlsEngine.Psk) (rep : CacheRep project cfg cache contents) (now : U64) :
    Tickets.expire cache now ⦃ after => CacheRep project cfg after
      (contents.filter (fun psk => decide (validAt cfg now.val psk))) ⦄ := by
  obtain ⟨after, ran, expired, bounded, order, _⟩ := TableProofs.ok_of_spec
    (expire_agrees cache rep.timed now rep.bounded (fun row inside => (rep.slots row).mpr inside))
  have ordered : orderOf after = (orderOf cache).filter (occupied after.rows) := order
  have fromBefore (row : Usize) (value : P) (stored : valueAt after row = some value) :
      valueAt cache row = some value ∧ ¬ due cache.deadlines now row.val := by
    rw [value_after_expiry expired] at stored
    split at stored
    · contradiction
    · exact ⟨stored, by assumption⟩
  have retained : ∀ row, occupied after.rows row ↔ row ∈ orderOf after := by
    intro row
    rw [ordered, List.mem_filter]
    constructor
    · intro present
      obtain ⟨value, stored⟩ := Option.isSome_iff_exists.mp (show (valueAt after row).isSome from present)
      have oldValue := (fromBefore row value stored).1
      exact ⟨(rep.slots row).mp (by change (valueAt cache row).isSome; simp [oldValue]), present⟩
    · exact And.right
  have valid : ∀ row value, valueAt after row = some value → ∀ later,
      due after.deadlines later row.val ↔ ¬ validAt cfg later.val (project value) := by
    intro row value stored later
    obtain ⟨oldValue, remained⟩ := fromBefore row value stored
    rw [← rep.validity row value oldValue later]
    have unchanged : due after.deadlines later row.val ↔
        due cache.deadlines later row.val ∧ ¬ due cache.deadlines now row.val := by
      simp only [due, expired.slots, TimersProofs.deadlineOf, expired.times]
      tauto
    simp [unchanged, remained]
  have view_eq : ticketView project after = contents.filter (fun psk => decide (validAt cfg now.val psk)) := by
    rw [← rep.ordered]
    unfold ticketView
    rw [ordered, List.filterMap_filter, List.filter_filterMap]
    apply List.filterMap_congr
    intro row _
    have exactValue := value_after_expiry expired row
    cases earlier : valueAt cache row with
    | none => simp [earlier, exactValue]
    | some stored =>
      have clock := rep.validity row stored earlier now
      by_cases fresh : validAt cfg now.val (project stored)
      · have here : valueAt after row = some stored := by simp [exactValue, clock, fresh, earlier]
        have live : occupied after.rows row := by change (valueAt after row).isSome; simp [here]
        simp [here, live, fresh, Option.filter]
      · simp [exactValue, clock, fresh, Option.filter]
  rw [ran, WP.spec_ok]
  exact ⟨expired.timed, bounded.trans rep.bounded, ordered ▸ rep.distinct.filter _, retained, valid, view_eq⟩

variable {project : P → TlsEngine.Psk} {cfg : TlsEngine.Config}
  {cache : Tickets P N} {contents : List TlsEngine.Psk}

private theorem stored_psk (rep : CacheRep project cfg cache contents) (psk : TlsEngine.Psk) :
    psk ∈ contents ↔ ∃ row value, valueAt cache row = some value ∧ project value = psk := by
  rw [← rep.ordered]
  unfold ticketView
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨row, _, mapped⟩
    cases entry : valueAt cache row with
    | none => simp [entry] at mapped
    | some value => exact ⟨row, value, entry, by simpa [entry] using mapped⟩
  · rintro ⟨row, value, entry, rfl⟩
    exact ⟨row, (rep.slots row).mp (by change (valueAt cache row).isSome; simp [entry]), by simp [entry]⟩

/-- Wake reports the first representable time when any cached ticket is
invalid. An unrepresentable expiration contributes no wake. -/
def WakeDeadline (cfg : TlsEngine.Config) (contents : List TlsEngine.Psk) : Option U64 → Prop
  | none => ∀ now : U64, ∀ psk ∈ contents, validAt cfg now.val psk
  | some time => (∃ psk ∈ contents, ¬ validAt cfg time.val psk) ∧
      ∀ earlier : U64, earlier.val < time.val → ∀ psk ∈ contents, validAt cfg earlier.val psk

theorem wake_matches_cache (rep : CacheRep project cfg cache contents) :
    Tickets.next_expiry cache ⦃ deadline => WakeDeadline cfg contents deadline ⦄ := by
  obtain ⟨deadline, ran, earliest⟩ := TableProofs.ok_of_spec (next_expiry_agrees cache rep.timed.heap)
  rw [ran, WP.spec_ok]
  cases deadline with
  | none =>
    intro now psk inside
    obtain ⟨row, value, entry, rfl⟩ := (stored_psk rep psk).mp inside
    exact Decidable.not_not.mp fun invalid => earliest row.val ((rep.validity row value entry now).mpr invalid).1
  | some time =>
    obtain ⟨⟨root, armedAt, exactTime⟩, minimum⟩ := earliest
    have fits : root < 2 ^ UScalarTy.Usize.numBits := armedAt.1.trans N.hBounds
    let row : Usize := UScalar.ofNatCore root fits
    have index : row.val = root := UScalar.ofNatCore_val_eq fits
    obtain ⟨value, occupies⟩ := rep.timed.live root armedAt
    have present : valueAt cache row = some value := by simp [valueAt, index, occupies, TableProofs.valueOf]
    refine ⟨⟨project value, (stored_psk rep _).mpr ⟨row, value, present, rfl⟩, ?_⟩, ?_⟩
    · apply (rep.validity row value present time).mp
      rw [index]
      exact ⟨armedAt, exactTime.ge⟩
    · rintro earlier before psk inside
      obtain ⟨index, stored, present, rfl⟩ := (stored_psk rep psk).mp inside
      by_contra invalid
      have due := (rep.validity index stored present earlier).mpr invalid
      exact (Nat.not_le_of_gt before) ((minimum index.val due.1).trans due.2)

/-- RFC 8446 section 4.6.1. A zero-lifetime ticket never reaches the table
or reserves a timer, including when there is no room for another ticket. -/
theorem insert_discards_zero {T : Type} {N : Usize} (cache : Tickets T N)
    (ticket : T) (life : Lifetime) (zero : life.ticket_lifetime_s = 0#u32) :
    Tickets.insert cache ticket life = ok (.Ok false, cache) := by
  simp [Tickets.insert, zero]

def fresh (life : Lifetime) (now : Nat) : Prop :=
  now - life.issued_at_ms.val ≤ min life.ticket_lifetime_s.val 604800 * 1000 ∧
    now - life.authenticated_at_ms.val ≤ life.material_lifetime_ms.val

private theorem after_deadline (life : Lifetime) (now : Nat) :
    ¬ fresh life now ↔
      min (life.issued_at_ms.val + min life.ticket_lifetime_s.val 604800 * 1000)
        (life.authenticated_at_ms.val + life.material_lifetime_ms.val) + 1 ≤ now := by
  unfold fresh
  rw [Nat.min_def]
  split <;> omega

/-- A ticket timer is due exactly when the validity predicate from
`TlsEngine.Step.tick` would remove the ticket at that machine clock time. -/
theorem deadline_agrees (life : Lifetime) : Lifetime.deadline life ⦃ deadline =>
    ∀ now : U64, (∃ d : U64, deadline = some d ∧ d.val ≤ now.val) ↔ ¬ fresh life now.val ⦄ := by
  unfold Lifetime.deadline
  simp only [lift, bind_ok]
  step*
  all_goals intro now
  all_goals have clockBound : now.val ≤ U64.rMax := now.hrBounds
  all_goals rw [after_deadline]
  all_goals simp_all [U64.rMax, Nat.min_def]
  all_goals omega

def exampleLifetime : Lifetime := ⟨100#u64, 2#u32, 100#u64, 9000#u64⟩

/-- Run the translated deadline calculation for a ticket valid through
millisecond 2100. The next millisecond is the first expiration. -/
theorem deadline_witness : ∃ d : U64,
    Lifetime.deadline exampleLifetime = ok (some d) ∧ d.val = 2101 := by
  have run := deadline_agrees exampleLifetime
  cases evaluated : Lifetime.deadline exampleLifetime with
  | ret deadline =>
    have contract : ∀ now : U64, (∃ d : U64, deadline = some d ∧ d.val ≤ now.val) ↔
        ¬ fresh exampleLifetime now.val := by simpa [evaluated] using run
    obtain ⟨d, present, atMost⟩ := (contract 2101#u64).mpr (by unfold fresh exampleLifetime; decide)
    have later : 2100 < d.val := by
      by_contra! early
      exact ((contract 2100#u64).mp ⟨d, present, early⟩)
        (by unfold fresh exampleLifetime; decide)
    refine ⟨d, by simp [present], ?_⟩
    change d.val ≤ 2101 at atMost
    omega
  | vis _ _ => simp_all
  | div => simp_all

section Witness

open TlsEngine.HandshakeExample (config)

def witnessTicket : TlsEngine.Psk where
  identity := [1]
  secret := List.replicate 32 0
  hash := .sha256
  external := false
  issuedAt := 0
  lifetime := 2
  ageAdd := 0
  earlyLimit := 0
  suite := 0x1301
  alpn := none
  serverName := []
  certificateChain := []
  authenticationAt := 0
  externallySharedNames := []

def witnessLifetime : Lifetime := ⟨0#u64, 2#u32, 0#u64, 1#u64⟩

theorem witness_ticket_due (now : U64) : ¬ validAt config now.val witnessTicket ↔ 2 ≤ now.val := by
  simp [validAt, config, witnessTicket]
  omega

/-- The translated constructor and insertion populate one physical slot
and its timer under the supported client's material policy. -/
theorem insert_ticket_witness : ∃ empty full : Tickets Unit 1#usize,
    Tickets.new Unit 1#usize = ok empty ∧ Tickets.insert empty () witnessLifetime = ok (.Ok true, full) ∧
    CacheRep (fun _ => witnessTicket) config full [witnessTicket] := by
  obtain ⟨emptyRows, rowsCreated, vacancies⟩ := TableProofs.new_spec Unit Unit 1#usize
  obtain ⟨emptyTimers, timersCreated, noTimers, absent⟩ := TimersProofs.new_spec 1#usize 1#usize
  let empty : Tickets Unit 1#usize := ⟨emptyRows, emptyTimers, Array.repeat 1#usize 0#usize, 0#usize⟩
  have created : Tickets.new Unit 1#usize = ok empty := by simp [Tickets.new, rowsCreated, timersCreated, empty]
  obtain ⟨inserted, rows, put, found⟩ := TableProofs.insert_spec emptyRows () ()
  have first : emptyRows.rows.val.findIdx? Option.isNone = some 0 := by simp [vacancies]
  rw [first] at found
  obtain ⟨row, position, rfl, rowValues⟩ := found
  have slot : row = 0#usize := UScalar.eq_of_val_eq position
  subst row
  have stored : rows.rows.val[0]? = some (some ((), ())) := by simp [rowValues, vacancies]
  obtain ⟨deadline, deadlineRan, deadlineOk⟩ := TableProofs.ok_of_spec (deadline_agrees witnessLifetime)
  have expired : ¬ fresh witnessLifetime (2#u64).val := by unfold fresh witnessLifetime; decide
  obtain ⟨time, rfl, atMost⟩ := (deadlineOk 2#u64).mpr expired
  have valid : fresh witnessLifetime (1#u64).val := by unfold fresh witnessLifetime; decide
  have afterOne : 1 < time.val := by
    by_contra! early
    exact ((deadlineOk 1#u64).mp ⟨time, rfl, early⟩) valid
  have exactTime : time = 2#u64 := by apply UScalar.eq_of_val_eq; scalar_tac
  subst time
  have emptyHeap := (TimersProofs.inv_of_empty noTimers absent).1.1
  have canArm := TimersProofs.arm_spec emptyTimers emptyHeap 0#usize 2#u64
  have capacity : emptyTimers.len.val < (1#usize).val := by rw [noTimers]; decide
  simp only [show (0#usize).val < (1#usize).val by decide, capacity, or_true, ↓reduceIte] at canArm
  obtain ⟨timers, arm, indexed, times, _, armedSlots⟩ := canArm
  have liveTimer : armed timers 0 := ⟨by decide, (armedSlots 0 (by decide)).mpr (.inr rfl)⟩
  have timeValue : TimersProofs.deadlineOf timers 0 = 2 := by simp [times, TimersProofs.update]
  let order := empty.order.set 0#usize 0#usize
  let full : Tickets Unit 1#usize := ⟨rows, timers, order, 1#usize⟩
  have updated : Array.update empty.order 0#usize 0#usize = ok order := by
    obtain ⟨_, ran, equal⟩ := TableProofs.ok_of_spec
      (Array.update_spec empty.order 0#usize 0#usize (by simp))
    exact ran.trans (congrArg ok equal)
  have advanced : 0#usize + 1#usize = ok 1#usize := by
    obtain ⟨one, added, value⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have one_eq : one = 1#usize := UScalar.eq_of_val_eq value
    simpa only [one_eq] using added
  have inserted : Tickets.insert empty () witnessLifetime = ok (.Ok true, full) := by
    have nonzero : witnessLifetime.ticket_lifetime_s ≠ 0#u32 := by decide
    simp [Tickets.insert, nonzero, show empty.rows = emptyRows from rfl, put, deadlineRan,
      show empty.deadlines = emptyTimers from rfl, arm, show empty.len = 0#usize from rfl, updated, advanced, full]
  have slots : orderOf full = [0#usize] := by
    simp [orderOf, full, order, Array.set_val_eq, empty]
  have cellZero : valueAt full 0#usize = some () := by
    change rows.rows.val[0]?.bind TableProofs.valueOf = some ()
    rw [stored]
    rfl
  have cell (row : Usize) : valueAt full row = if row = 0#usize then some () else none := by
    by_cases zero : row = 0#usize
    · simpa [zero] using cellZero
    · have exceeds : ¬ row.val < 1 := by
        intro small
        exact zero (UScalar.eq_of_val_eq (by scalar_tac))
      simp [zero, valueAt, full, exceeds]
  refine ⟨empty, full, created, inserted, ⟨indexed, ?_⟩, by change (1 : Nat) ≤ 1; decide, by simp [slots], ?_, ?_, ?_⟩
  · intro row timer
    have width : row < 1 := timer.1
    have exactRow : row = 0 := by omega
    subst row
    exact ⟨(), stored⟩
  · intro row
    change (valueAt full row).isSome ↔ row ∈ orderOf full
    rw [slots, cell]
    by_cases equality : row = 0#usize <;> simp [equality]
  · intro row value entry now
    have first : row = 0#usize := by by_contra other; simp [cell, other] at entry
    subst row
    rw [witness_ticket_due]
    change armed timers 0 ∧ TimersProofs.deadlineOf timers 0 ≤ now.val ↔ 2 ≤ now.val
    simp [liveTimer, timeValue]
  · simp [ticketView, slots, cellZero]

end Witness

#print axioms compact_retains_order
#print axioms next_expiry_agrees
#print axioms expire_agrees
#print axioms expire_filters
#print axioms wake_matches_cache
#print axioms insert_ticket_witness

end TlsRust.TicketProofs
