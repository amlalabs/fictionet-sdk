import LinkLayer.Lemmas.Nd.Places
import LinkLayer.Inv.State.NewTick
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Lemmas.Progress.PutOff
import LinkLayer.Record.Clause.Calls

/-! # Record the wait for an address test -/

open Aeneas Aeneas.Std fictionet_layer_link LinkLayerState LinkLayerProgress
open _root_.Link.Calls _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerNdRecv

variable {c : Config} {s : ArrayLink} {q : State}

/-- Moving the timers of owed solicitations in the record leaves the native link related. -/
theorem putOff_keeps_inv (inv : StateInv c s q) {owed : List (Ip6 × Action)}
    (held : owed ⊆ q.nd.owedNs) : StateInv c s { q with nd := putOff q.nd s.now.val owed } := by
  refine { inv with cache_fields := ?_ }
  intro row member valid
  have fields := inv.cache_fields row member valid
  by_cases stamped : ip6Of row.address ∈ owed.map Prod.fst
  swap
  · simpa only [putOff, stamped, ↓reduceIte] using fields
  obtain ⟨⟨target, act⟩, inside, atRow⟩ := List.mem_map.mp stamped
  obtain ⟨n, mem, read⟩ := List.mem_filterMap.mp (inv.owedNs_perm.mem_iff.mp (held inside))
  have nonzero : n.address ≠ 0#u128 := by
    intro zero
    simp [zero] at read
  have read := (Option.map_eq_some_iff.mp (by simpa [nonzero] using read :
    (readSolicit n.want_ns).map (ip6Of n.address, ·) = some (target, act)))
  obtain ⟨_, wants, eq⟩ := read
  have wanted : n.want_ns ≠ .Nothing := by
    intro rests
    simp [rests, readSolicit] at wants
  have named : ip6Of n.address = target := (Prod.mk.inj eq).1
  have addresses := ip6Of_inj (atRow.symm.trans named.symm)
  obtain ⟨i, hi, rowAt⟩ := List.getElem_of_mem member
  obtain ⟨j, hj, nAt⟩ := List.getElem_of_mem mem
  have bound : s.nd.cache.val.length = 8 := s.nd.cache.property
  have sameSlot : i = j := by
    by_contra different
    exact inv.cache_nodup i j (bound ▸ hi) (bound ▸ hj) different row n
      (by rw [List.getElem?_eq_getElem hi, rowAt])
      (by rw [List.getElem?_eq_getElem hj, nAt]) valid nonzero addresses
  have sameRow : row = n := rowAt.symm.trans (by simpa only [sameSlot] using nAt)
  refine { fields with since_eq := ?_, since_owed := ?_ }
  · intro _ rests
    exact (wanted (sameRow ▸ rests)).elim
  · intro _
    simpa only [putOff, stamped, ↓reduceIte, Nat.le_refl, and_true] using fields.since_le

/-- Put off waiting solicitations before reading a frame, recording any overdue timer first. -/
theorem refresh_waiting (inv : StateInv c s q) :
    ∃ es since m, let q' := { q with nd := { q.nd with since := since, missedDeadline := m } }
      Machines.Rfc.Runs (· = q) (Step c) es q' ∧ StateInv c s q' ∧
      (∀ e ∈ es, QuietAt c s.now.val e) ∧
      (q.nd.missedDeadline = false → ¬ Late c q.nd s.now.val →
        q'.nd.missedDeadline = false ∧ ¬ Late c q'.nd s.now.val) ∧
      (Late c q'.nd s.now.val → q'.nd.missedDeadline = true ∨ q'.nd.Overdue c s.now.val) := by
  cases targets : waiting q.nd with
  | nil =>
    refine ⟨[], q.nd.since, q.nd.missedDeadline, .nil rfl, inv, by simp,
      fun unmarked timely => ⟨unmarked, timely⟩, fun late => .inr ?_⟩
    refine overdue_of_late_putOff (t := s.now.val) ?_
    simpa [targets, putOff] using late
  | cons first rest =>
    have held (p : Ip6 × Action) (member : p ∈ first :: rest) : p ∈ q.nd.owedNs ∧ q.nd.AwaitsTest := by
      rw [← targets, waiting] at member
      split at member
      · exact ⟨member, ‹_›⟩
      · cases member
    obtain ⟨m, missed⟩ := exists_missedAt c q.nd s.now.val
    let q₁ := { q with nd := { putOff q.nd s.now.val [first] with missedDeadline := m } }
    have hfirst := held first List.mem_cons_self
    have step : Step c q (.nsUnsendable s.now.val first.1 first.2) q₁ :=
      LinkStep.nsUnsendable_iff.mpr ⟨m, ⟨inv.clock_eq.le, inv.ipv6_enabled, hfirst.1, hfirst.2,
        missed, by simp [q₁, putOff, state_at_eq inv.clock_eq]⟩⟩
    have seen (over : q₁.nd.Overdue c s.now.val) : q₁.nd.missedDeadline = true :=
      missed.mpr (.inr (overdue_of_putOff (owed := [first]) over))
    have initial : Machines.Rfc.Runs (· = q) (Step c) [.nsUnsendable s.now.val first.1 first.2] q₁ :=
      runs_single step
    have run := runs_putOff (owed := rest) initial inv.clock_eq inv.ipv6_enabled seen
      (fun p inside => held p (List.mem_cons_of_mem _ inside))
    have since :
        (putOff q₁.nd s.now.val rest).since = (putOff q.nd s.now.val (first :: rest)).since := by
      funext a
      simp only [q₁, putOff, List.map_cons, List.map_nil, List.mem_cons]
      split_ifs <;> simp_all
    have final := (putOff_keeps_inv inv (fun p member => (held p member).1)).with_missedDeadline m
      (fun old => missed.mpr (.inl old))
    refine ⟨putOffs s.now.val (first :: rest), (putOff q.nd s.now.val (first :: rest)).since, m,
      ?_, final, ?_, ?_, ?_⟩
    · simp only [q₁, putOff] at since run ⊢
      rw [since] at run
      simpa only [putOffs, List.map_cons, List.cons_append, List.nil_append] using run
    · intro e member
      obtain ⟨⟨a, act⟩, _, rfl⟩ := List.mem_map.mp member
      exact ⟨nd_step_silent_of_nsUnsendable, trivial⟩
    · intro unmarked timely
      refine ⟨Bool.eq_false_iff.mpr (fun marked => (missed.mp marked).elim
        (fun old => by simp [unmarked] at old) (fun over => timely (Late.of_overdue over))), ?_⟩
      intro late
      exact timely (Late.of_overdue (overdue_of_late_putOff (by rwa [targets])))
    · intro late
      exact .inl (missed.mpr (.inr (overdue_of_late_putOff (by rwa [targets]))))

end LinkLayerNdRecv
