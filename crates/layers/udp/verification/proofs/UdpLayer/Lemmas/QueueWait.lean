import UdpLayer.Top.DatagramWaits
import FictionetLayerUdp.Groups.Queue_set_wait
import FictionetLayerUdp.Groups.Queue_fail_v6_loop
import UdpLayer.Lemmas.QueueAt

/-! # The neighbour lookups a queue's datagrams wait for

`Queue::set_wait` records the lookup one datagram waits for
(`set_wait_view`); `Queue::fail_v6` marks every datagram that waits for a
lookup as failed (`fail_v6_view`). This is the only file that opens the two. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpQueue

variable {M P : Type}
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
  (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
  {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}

/-- Entries rewritten with their runs have the same runs. -/
theorem mapIdx_runs {f : Nat → Meta → Meta} (runs : ∀ k m, run (f k m) = run m) : (es.mapIdx f).map run = es.map run :=
  List.ext_getElem (by simp) fun k _ _ => by simp [runs]

variable {refM refP} in
/-- Entries rewritten in their places, their octets where they were. -/
theorem rewritten (v : View refM refP q es met pay) {f : Nat → Meta → Meta} {t' : M} {met' : Slice Meta}
    (runs : ∀ k m, run (f k m) = run m) (read : refM.as_ref t' = ok met') (length : met'.length = met.length)
    (slots : ∀ k (hk : k < es.length), met'.val[(q.start.val + k) % met.length]? = some (f k es[k])) :
    View refM refP { q with «meta» := t' } (es.mapIdx f) met' pay := {
  hmeta := read, hpay := v.hpay, len := by rw [List.length_mapIdx]; exact v.len,
  room := length ▸ v.room, start := length ▸ v.start,
  slots := fun k hk => by
    rw [length, List.getElem_mapIdx]
    exact slots k (by simpa using hk),
  layout := by rw [mapIdx_runs runs]; exact v.layout,
  fitsP := v.fitsP, fitsM := length ▸ v.fitsM }

/-- `set_wait` writes nothing but the entries. -/
theorem set_wait_rest {before : Usize} {wait : WaitV6} {q' : Queue M P}
    (run : Queue.set_wait refM mutM refP mutP q before wait = ok q') : q' = { q with «meta» := q'.meta } := by
  unfold Queue.set_wait at run
  split at run
  · iterate 5 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    rw [← Library.ok_inj run]
  · rw [← Library.ok_inj run]

/-- `set_wait` has the datagram with `before` older ones wait for `wait`. -/
theorem set_wait_view (hM : Lawful refM mutM) (v : View refM refP q es met pay) (before : Usize) (wait : WaitV6) :
    ∃ q' met', Queue.set_wait refM mutM refP mutP q before wait = ok q' ∧ met'.length = met.length ∧
      View refM refP q' (es.mapIdx fun k m => if k = before.val then waitingFor wait m else m) met' pay := by
  have len := v.len
  by_cases here : before.val < es.length
  · obtain ⟨past, slot, hpast, hslot, slotVal, hm⟩ := entry_at refM refP v here
    obtain ⟨back, hmut, keep⟩ := lawful_of hM v.hmeta
    have slotIn : slot.val < met.length := by rw [slotVal]; exact Nat.mod_lt _ (v.entries (by omega))
    have length : (met.set slot (waitingFor wait es[before.val])).length = met.length := by simp
    refine ⟨_, _, ?_, length, rewritten v (fun k m => by split <;> rfl) (keep _ length) length fun k hk => ?_⟩
    · have inQueue : before < q.len := by scalar_tac
      simp [Queue.set_wait, inQueue, v.hmeta, hmut, hpast, hslot, Slice.index_mut_usize, hm, waitingFor]
    · rw [Slice.set_val_eq]
      by_cases same_ : k = before.val
      · subst same_
        rw [← slotVal, List.getElem?_set_self (by simpa using slotIn), ite_eq_left rfl]
      · rw [List.getElem?_set_ne, v.slots k hk, ite_eq_right same_]
        have := v.room
        rw [slotVal]
        rcases Nat.lt_or_gt_of_ne same_ with h | h
        · exact fun e => mod_ne h (by omega) e.symm
        · exact mod_ne h (by omega)
  · refine ⟨q, met, ?_, rfl, ?_⟩
    · have past : ¬ before < q.len := by scalar_tac
      simp only [Queue.set_wait, past, ↓reduceIte]
    · rw [show es.mapIdx _ = es from List.ext_getElem (by simp) fun k _ hk => by
        rw [List.getElem_mapIdx, ite_eq_right (by omega)]]
      exact v

/-- `fail_v6`'s loop from the entry with `seen` older ones on: those are
marked, the older ones as they were. -/
private theorem fail_v6_loop_spec (hM : Lawful refM mutM) (start len entries : Usize) (hop : U128)
    (count : es.length = len.val) (room : len.val ≤ entries.val) (at_ : 0 < entries.val → start.val < entries.val)
    (twice : entries.val + entries.val ≤ Usize.max) :
    ∀ (k : Nat) (seen : Usize) (t : M) (met : Slice Meta), len.val - seen.val = k → seen.val ≤ len.val →
      refM.as_ref t = ok met → met.length = entries.val →
      (∀ j (hj : j < es.length), seen.val ≤ j → met.val[(start.val + j) % met.length]? = some es[j]) →
      ∃ t' met', Queue.fail_v6_loop refM mutM t start len hop entries seen = ok t' ∧ refM.as_ref t' = ok met' ∧
        met'.length = met.length ∧
        (∀ j, j < seen.val → met'.val[(start.val + j) % met.length]? = met.val[(start.val + j) % met.length]?) ∧
        ∀ j (hj : j < es.length), seen.val ≤ j →
          met'.val[(start.val + j) % met.length]? = some (failedV6 hop es[j]) := by
  intro k
  induction k with
  | zero =>
    intro seen t met hk hle read _ _
    refine ⟨t, met, ?_, read, rfl, fun _ _ => rfl, fun j hj hj' => by omega⟩
    rw [Queue.fail_v6_loop]
    have : ¬ seen < len := by scalar_tac
    simp [this]
  | succ k ih =>
    intro seen t met hk hle read size slots
    have more : seen < len := by scalar_tac
    have here : seen.val < es.length := by omega
    have at_ := at_ (by omega)
    obtain ⟨past, hpast, pastVal⟩ := ok_of_spec (Usize.add_spec (x := start) (y := seen) (by scalar_tac))
    obtain ⟨slot, hslot, slotVal⟩ := wrap_slot_spec past entries (by omega)
    rw [pastVal, ← size] at slotVal
    have slotIn : slot.val < met.length := by rw [slotVal]; exact Nat.mod_lt _ (by omega)
    obtain ⟨m, hm, mVal⟩ := ok_of_spec (Slice.index_usize_spec met slot slotIn)
    have isEntry : m = es[seen.val] := by
      have := slots seen.val here (le_refl _)
      rw [← slotVal, List.getElem?_eq_getElem slotIn, Option.some.injEq] at this
      exact mVal.trans this
    obtain ⟨next, hnext, nextVal⟩ := ok_of_spec (Usize.add_spec (x := seen) (y := 1#usize) (by scalar_tac))
    have nextIs : next.val = seen.val + 1 := nextVal
    -- This entry's turn leaves it marked and the others as they were.
    obtain ⟨t₁, met₁, step, read₁, size₁, marked, kept⟩ : ∃ t₁ met₁,
        Queue.fail_v6_loop refM mutM t start len hop entries seen =
          Queue.fail_v6_loop refM mutM t₁ start len hop entries next ∧
        refM.as_ref t₁ = ok met₁ ∧ met₁.length = met.length ∧
        met₁.val[(start.val + seen.val) % met.length]? = some (failedV6 hop m) ∧
        ∀ j, j < es.length → j ≠ seen.val →
          met₁.val[(start.val + j) % met.length]? = met.val[(start.val + j) % met.length]? := by
      have reads := slots seen.val here (le_refl _)
      rw [← isEntry] at reads
      have stays (keeps : failedV6 hop m = m) : refM.as_ref t = ok met ∧ met.length = met.length ∧
          met.val[(start.val + seen.val) % met.length]? = some (failedV6 hop m) ∧
          ∀ j, j < es.length → j ≠ seen.val →
            met.val[(start.val + j) % met.length]? = met.val[(start.val + j) % met.length]? :=
        ⟨read, rfl, by rw [keeps, reads], fun _ _ _ => rfl⟩
      cases wait : m.wait_v6 with
      | None | Failed =>
        refine ⟨t, met, ?_, stays (by cases m; cases wait; rfl)⟩
        rw [Queue.fail_v6_loop]
        simp [more, hpast, hslot, read, hm, wait, hnext]
      | Resolving waiting =>
        by_cases isHop : waiting = hop
        · obtain ⟨back, hmut, keep⟩ := lawful_of hM read
          have length : (met.set slot (failedV6 hop m)).length = met.length := by simp
          have write : failedV6 hop m = { m with wait_v6 := .Failed } := by
            simp [failedV6, waitingFor, failedWait, wait, isHop]
          refine ⟨back (met.set slot (failedV6 hop m)), _, ?_, keep _ length, length, ?_, fun j hj other => ?_⟩
          · rw [Queue.fail_v6_loop]
            simp [more, hpast, hslot, read, hm, wait, isHop, hnext, hmut, Slice.index_mut_usize, write]
          · rw [Slice.set_val_eq, ← slotVal, List.getElem?_set_self (by simpa using slotIn)]
          · rw [Slice.set_val_eq, List.getElem?_set_ne]
            rw [slotVal]
            rcases Nat.lt_or_gt_of_ne other with h | h
            · exact fun e => mod_ne h (by omega) e.symm
            · exact mod_ne h (by omega)
        · refine ⟨t, met, ?_, stays (by cases m; cases wait; simp [failedV6, waitingFor, failedWait, isHop])⟩
          rw [Queue.fail_v6_loop]
          simp [more, hpast, hslot, read, hm, wait, isHop, hnext]
    obtain ⟨t', met', run, read', size', before, after⟩ := ih next t₁ met₁ (by omega) (by omega) read₁
      (size₁.trans size) fun j hj hj' => by rw [size₁, kept j hj (by omega)]; exact slots j hj (by omega)
    rw [size₁] at before after
    refine ⟨t', met', step.trans run, read', size'.trans size₁, fun j hj => ?_, fun j hj hj' => ?_⟩
    · rw [before j (by omega), kept j (by omega) (by omega)]
    · by_cases this_ : j = seen.val
      · subst this_
        rw [before seen.val (by omega), marked, isEntry]
      · exact after j hj (by omega)

/-- `fail_v6` writes nothing but the entries. -/
theorem fail_v6_rest {hop : U128} {q' : Queue M P} (run : Queue.fail_v6 refM mutM refP mutP q hop = ok q') :
    q' = { q with «meta» := q'.meta } := by
  unfold Queue.fail_v6 at run
  iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj run]

/-- `fail_v6` marks every datagram that waits for the lookup `hop`. -/
theorem fail_v6_view (hM : Lawful refM mutM) (v : View refM refP q es met pay) (hop : U128) :
    ∃ q' met', Queue.fail_v6 refM mutM refP mutP q hop = ok q' ∧ met'.length = met.length ∧
      View refM refP q' (es.map (failedV6 hop)) met' pay := by
  have size := slice_len_val met
  have room := v.room
  have start := v.start
  have twice := v.fitsM
  obtain ⟨t', met', loop, read, length, _, after⟩ := fail_v6_loop_spec refM mutM hM q.start q.len (Slice.len met) hop
    v.len.symm (by omega) (by omega) (by omega) _ 0#usize q.meta met rfl (Nat.zero_le _) v.hmeta size.symm
    (fun j hj _ => v.slots j hj)
  refine ⟨{ q with «meta» := t' }, met', by simp only [Queue.fail_v6, v.hmeta, Std.bind_ok, loop], length, ?_⟩
  rw [show es.map (failedV6 hop) = es.mapIdx fun _ => failedV6 hop from List.ext_getElem (by simp) (by simp)]
  exact rewritten v (fun _ _ => rfl) read length fun k hk => after k hk (Nat.zero_le _)

end UdpQueue
