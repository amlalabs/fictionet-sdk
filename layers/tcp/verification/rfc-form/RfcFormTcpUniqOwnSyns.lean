import RfcFormTcpUniqPlaces

/-! # This side's <SYN,ACK>s all carry Timestamps, or none does

A <SYN,ACK> sent again has the option exactly when the first one had it (`TimestampOfferOkWith`). -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

variable {Message : Type}

/-- A prefix of the wire log is the wire log of a prefix. -/
theorem proj_take (tr : List (Entry Message)) (k : Nat) : ∃ n, (proj tr).take k = proj (tr.take n) := by
  induction tr generalizing k with
  | nil => exact ⟨0, by simp [proj]⟩
  | cons e tr ih =>
    cases event : e.event? with
    | none =>
      obtain ⟨n, same⟩ := ih k
      exact ⟨n + 1, by simpa [proj, List.filterMap_cons, event] using same⟩
    | some w =>
      cases k with
      | zero => exact ⟨0, by simp [proj]⟩
      | succ k =>
        obtain ⟨n, same⟩ := ih k
        exact ⟨n + 1, by simpa [proj, List.filterMap_cons, event] using same⟩

/-- An entry sent is an event of the wire log, after the wire log of the entries before it. -/
theorem sent_withPrefix {tr : List (Entry Message)} {j : Nat} {x : Tx} {m}
    (at_ : tr[j]? = some (.sent x m)) : (proj (tr.take j), Event.sent x) ∈ withPrefix (proj tr) := by
  obtain ⟨within, entry⟩ := List.getElem?_eq_some_iff.mp at_
  have split : proj tr = proj (tr.take j) ++ Event.sent x :: proj (tr.drop (j + 1)) := by
    conv_lhs => rw [← List.take_append_drop j tr, List.drop_eq_getElem_cons within, entry]
    simp [proj, List.filterMap_append, Entry.event?]
  have := mem_withPrefix_of_getElem? (proj tr) (k := (proj (tr.take j)).length) (e := .sent x) (by
    rw [split]; simp)
  rwa [split, List.take_left' rfl, ← split] at this

/-- On a connection that never sent an initial <SYN>, all of this side's <SYN>s carry Timestamps, or none does. -/
theorem own_syns_alike {offer : Nat → List (Option Bool)} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    (shape : ShapeOk tr) (offers : TimestampOfferOkWith offer a tr reopened) (n : Nat)
    (after : ∀ j x m, j < n → tr[j]? = some (.sent x m) → x.seg.isSynAck = true →
      ∃ s, peerInitialSyn (proj (tr.take j)) = some s)
    (passive : (ourSyns (proj (tr.take n))).any (·.isInitialSyn) = false) :
    ∃ b, ∀ o ∈ ourSyns (proj (tr.take n)), (!o.tsValues.isEmpty) = b := by
  induction n with
  | zero => exact ⟨true, by simp [proj, ourSyns, txs]⟩
  | succ n ih =>
    cases at_ : tr[n]? with
    | none =>
      have short : tr.take (n + 1) = tr.take n := by
        rw [List.take_of_length_le (List.getElem?_eq_none_iff.mp at_),
          List.take_of_length_le (Nat.le_succ_of_le (List.getElem?_eq_none_iff.mp at_))]
      rw [short] at passive ⊢
      exact ih (fun j x m less => after j x m (Nat.lt_succ_of_lt less)) passive
    | some e =>
      have grown : ourSyns (proj (tr.take (n + 1))) =
          ourSyns (proj (tr.take n)) ++ ourSyns (proj [e]) := by
        rw [List.take_add_one, at_, ← ourSyns_append]
        simp [proj, List.filterMap_append]
      rw [grown, List.any_append, Bool.or_eq_false_iff] at passive
      obtain ⟨b, alike⟩ := ih (fun j x m less => after j x m (Nat.lt_succ_of_lt less)) passive.1
      rw [grown]
      by_cases sends : ourSyns (proj [e]) = []
      · rw [sends, List.append_nil]; exact ⟨b, alike⟩
      · obtain ⟨x, m, rfl, syn⟩ : ∃ x m, e = .sent x m ∧ x.seg.isSyn = true := by
          cases e with
          | sent x m =>
            cases syn : x.seg.isSyn with
            | true => exact ⟨x, m, rfl, syn⟩
            | false => exact absurd (by simp [ourSyns, txs, proj, Entry.event?, Event.tx?, syn]) sends
          | wire w =>
            have wires := shape _ (List.mem_of_getElem? at_)
            cases w with
            | sent _ => exact wires.elim
            | received _ => exact wires.elim
            | _ => exact absurd rfl sends
          | user t call => cases call <;> exact absurd rfl sends
          | _ => exact absurd rfl sends
        have own : ourSyns (proj [(Entry.sent x m : Entry Message)]) = [x.seg] := by
          simp [ourSyns, txs, proj, Entry.event?, Event.tx?, syn]
        have synAck : x.seg.isSynAck = true := by
          have := passive.2
          rw [own] at this
          unfold Segment.isInitialSyn at this
          unfold Segment.isSynAck
          unfold Segment.isSyn at syn
          simp_all
        obtain ⟨s, initial⟩ := after n x m (Nat.lt_succ_self n) at_ synAck
        have same := offers.1 n x m at_ synAck (by rw [passive.1]; rfl) s initial
        rw [own]
        cases first : (txs (proj (tr.take n))).find? (fun tx => tx.seg.isSynAck) with
        | some f =>
          rw [first] at same
          have among : f.seg ∈ ourSyns (proj (tr.take n)) := by
            refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨f, List.mem_of_find?_eq_some first, rfl⟩, ?_⟩
            exact ((Bool.and_eq_true _ _).mp (List.find?_some (p := fun tx : Tx => tx.seg.isSynAck) first)).1
          refine ⟨b, fun o member => ?_⟩
          rcases List.mem_append.mp member with old | new
          · exact alike o old
          · rw [List.mem_singleton.mp new, same]; exact alike _ among
        | none =>
          refine ⟨!x.seg.tsValues.isEmpty, fun o member => ?_⟩
          rcases List.mem_append.mp member with old | new
          · exfalso
            obtain ⟨among, isSyn⟩ := List.mem_filter.mp old
            obtain ⟨t, sent, rfl⟩ := List.mem_map.mp among
            have noAck := List.find?_eq_none.mp first t sent
            have noInitial := List.any_eq_false.mp passive.1 _ old
            unfold Segment.isInitialSyn at noInitial
            unfold Segment.isSynAck at noAck
            unfold Segment.isSyn at isSyn
            simp_all
          · rw [List.mem_singleton.mp new]

end Uniq
end HostCalls
end TcpProtoSpec
