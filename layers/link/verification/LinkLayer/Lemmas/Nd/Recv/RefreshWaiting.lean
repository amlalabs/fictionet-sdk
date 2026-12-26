import LinkLayer.Inv.State.NewTick
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Record.Clause.Calls

/-! # Record the wait for an address test -/

open Aeneas Aeneas.Std fictionet_layer_link LinkLayerState
open _root_.Link.Calls _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerNdRecv

variable {c : Config} {s : ArrayLink} {q : State}

private theorem refresh_since (inv : StateInv c s q) {target : Ip6} {act : Action}
    (owed : (target, act) ∈ q.nd.owedNs) :
    StateInv c s { q with nd := { q.nd with
      since := fun a => if a = target then s.now.val else q.nd.since a } } := by
  obtain ⟨n, mem, read⟩ := List.mem_filterMap.mp (inv.owedNs_perm.mem_iff.mp owed)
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
  refine { inv with cache_fields := ?_ }
  intro row member valid
  have fields := inv.cache_fields row member valid
  by_cases same : ip6Of row.address = target
  · have addresses := ip6Of_inj (same.trans named.symm)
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
      simpa only [same, ↓reduceIte, Nat.le_refl, and_true] using fields.since_le
  · simpa only [same, ↓reduceIte] using fields

/-- A waiting solicitation can be recorded at the call's clock with the same native link. -/
theorem refresh_waiting_step (inv : StateInv c s q) {target : Ip6} {act : Action}
    (owed : (target, act) ∈ q.nd.owedNs) (waiting : q.nd.AwaitsTest) :
    ∃ m, let q' := { q with nd := { q.nd with
                since := fun a => if a = target then s.now.val else q.nd.since a
                missedDeadline := m } }
      Step c q (.nsUnsendable s.now.val target act) q' ∧ StateInv c s q' := by
  obtain ⟨m, missed⟩ := exists_missedAt c q.nd s.now.val
  refine ⟨m, LinkStep.nsUnsendable_iff.mpr ⟨m, ?_⟩,
    (refresh_since inv owed).with_missedDeadline m (fun old => missed.mpr (.inl old))⟩
  exact ⟨inv.clock_eq.le, inv.ipv6_enabled, owed, waiting, missed, by rw [state_at_eq inv.clock_eq]⟩

end LinkLayerNdRecv
