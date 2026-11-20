import IpRustLinks

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

/-- The translated key comparison agrees with equality for both address families. -/
theorem key_same_spec (a b : engine.Key) [Decidable (a = b)] :
    engine.Key.same a b = ok (decide (a = b)) := by
  classical
  cases a <;> cases b <;> simp [engine.Key.same, ← Bool.decide_and, and_assoc]

/-- Searching the slot chain returns the first matching row, or the end marker
when every reassembly has a different key. -/
theorem slot_of_spec {B Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (xs : List (engine.Reassembly B))
    (okS : LinksOk s.slots [s.slot_chain])
    (holdS : ChainHolds s.slots s.slot_chain xs) (k : engine.Key) :
    ∃ row, reassembly.Ip.slot_of inst s k = ok row ∧
      ((row = types.END ∧ ∀ r ∈ xs, r.key ≠ k) ∨
        ∃ p, ∃ hp : p < xs.length,
          (rowsOf s.slots s.slot_chain)[p]? = some row.val ∧ xs[p].key = k ∧
          ∀ q (hq : q < p), xs[q].key ≠ k) := by
  classical
  let run := fun row counter => reassembly.Ip.slot_of_loop inst
    s.now s.storage s.ttl s.hop_limit s.ids s.error_credit s.error_send_credit
    s.received s.outputs s.transmitted s.icmp s.delivered s.delivered_chain s.serials s.charges s.next_serial s.handed s.parked
    s.slots s.slot_chain.head s.slot_chain.tail s.slot_chain.len s.fragments s.recent s.id_stamps
    s.sent s.paths s.routes s.failed s.config k row counter
  have step (row counter : Usize) : run row counter = (do
      if counter < s.slot_chain.len then
        let found ← reassembly.Ip.slot_is inst s row k
        if found then ok row else
          let next ← types.Links.impl.next s.slots row
          let counter' ← counter + 1#usize
          run next counter'
      else ok types.END) := by
    dsimp only [run]
    rw [reassembly.Ip.slot_of_loop]
  have search : ∀ n (counter row : Usize), n + counter.val = xs.length →
      row.val = (nextOf s.slots)^[counter.val] s.slot_chain.head.val →
      (∀ q (hq : q < xs.length), q < counter.val → xs[q].key ≠ k) →
      ∃ answer, run row counter = ok answer ∧
        ((answer = types.END ∧ ∀ r ∈ xs, r.key ≠ k) ∨
          ∃ p, ∃ hp : p < xs.length,
            (rowsOf s.slots s.slot_chain)[p]? = some answer.val ∧ xs[p].key = k ∧
            ∀ q (hq : q < p), xs[q].key ≠ k) := by
    intro n
    induction n with
    | zero =>
      intro counter row remaining _ before
      have stop : ¬ counter < s.slot_chain.len := by
        intro h
        have := (UScalar.lt_equiv _ _).mp h
        have := holdS.length
        omega
      refine ⟨types.END, by rw [step]; simp only [stop, ↓reduceIte], Or.inl ⟨rfl, ?_⟩⟩
      intro r hr
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hr
      exact before p hp (by omega)
    | succ n ih =>
      intro counter row remaining atRow before
      have hp : counter.val < xs.length := by omega
      have more : counter < s.slot_chain.len :=
        (UScalar.lt_equiv _ _).mpr (by rw [holdS.length]; exact hp)
      have rowAt : (rowsOf s.slots s.slot_chain)[counter.val]? = some row.val := by
        unfold rowsOf
        rw [chainRows_get]
        simp only [show counter.val < s.slot_chain.len.val by omega, ↓reduceIte, atRow]
      obtain ⟨r, hr, item⟩ := holdS.items counter.val hp
      have sameRow : r = row.val := Option.some.inj (hr.symm.trans rowAt)
      rw [sameRow] at item
      have rowBound : row.val < S.val := by
        have := okS.below row.val (by simpa using List.mem_of_getElem? rowAt)
        have := okS.fresh
        omega
      have rowSmall : ¬ row ≥ S := by
        intro h
        have := (UScalar.le_equiv _ _).mp h
        omega
      obtain ⟨v, hv, hvAt⟩ := index_ok s.slots.items row rowBound
      have value : v = some xs[counter.val] := Option.some.inj (hvAt.symm.trans item)
      have checked : reassembly.Ip.slot_is inst s row k =
          ok (decide (xs[counter.val].key = k)) := by
        simp only [reassembly.Ip.slot_is, types.Links.get, rowSmall, ↓reduceIte,
          hv, bind_ok, value, key_same_spec]
      by_cases foundKey : xs[counter.val].key = k
      · refine ⟨row, ?_, Or.inr ⟨counter.val, hp, rowAt, foundKey, ?_⟩⟩
        · rw [step, checked]
          simp only [more, ↓reduceIte, foundKey, decide_true, bind_ok]
        · intro q hq
          exact before q (by omega) hq
      · obtain ⟨next, hn, hnAt⟩ := index_ok s.slots.next row rowBound
        have nextRun : types.Links.impl.next s.slots row = ok next := by
          simp only [types.Links.impl.next, rowSmall, ↓reduceIte, hn]
        have nextVal : next.val = nextOf s.slots row.val := by
          unfold nextOf
          rw [getD_of_get hnAt]
        obtain ⟨counter', hc, hcv⟩ := ok_of_spec
          (Usize.add_spec (x := counter) (y := 1#usize) (by
            have := holdS.length
            scalar_tac))
        have counterVal : counter'.val = counter.val + 1 := by simpa using hcv
        obtain ⟨answer, executed, result⟩ := ih counter' next (by omega) (by
          rw [counterVal, Function.iterate_succ_apply', ← atRow, nextVal]) (by
          intro q hq earlier
          by_cases lt : q < counter.val
          · exact before q hq lt
          · have e : q = counter.val := by omega
            subst q
            exact foundKey)
        refine ⟨answer, ?_, result⟩
        rw [step]
        simp only [more, ↓reduceIte, checked, foundKey, decide_false, Bool.false_eq_true, bind_ok,
          nextRun, hc, executed]
  exact search xs.length 0#usize s.slot_chain.head (by simp) (by simp) (by simp)

end IpRust

#print axioms IpRust.slot_of_spec
