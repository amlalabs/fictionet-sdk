import DnsEngine.Lemmas.Responder.Lookup.NoDup

/-! # The data of one zone fits in the store

The rows of a zone hold different records, so no two of them share octets of the store (`Apart`). `spent` counts the octets of data that the rows of
a zone before row `i` have, and it is never more than the store holds. A lookup that stages the rows of one name goes through them once, so what
it stages of their data is bounded by `spent`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore

set_option autoImplicit false

namespace DnsResponderFull

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- Stretches of octets that are apart have no more octets than there are. -/
theorem apart_sum {α : Type} (start len : α → Nat) (rows : List α) (octets : Finset Nat)
    (inside : ∀ r ∈ rows, Finset.Ico (start r) (start r + len r) ⊆ octets)
    (apart : rows.Pairwise fun a b => start a + len a ≤ start b ∨ start b + len b ≤ start a) :
    (rows.map len).sum ≤ octets.card := by
  induction rows generalizing octets with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨here, apart⟩ := List.pairwise_cons.mp apart
    have mine := inside row (List.mem_cons_self ..)
    have rest := ih (octets \ Finset.Ico (start row) (start row + len row)) (fun r mem k at_ => by
      have := here r mem
      refine Finset.mem_sdiff.mpr ⟨inside r (List.mem_cons_of_mem _ mem) at_, fun other => ?_⟩
      simp only [Finset.mem_Ico] at at_ other
      omega) apart
    have := Finset.card_sdiff_add_card_eq_card mine
    simp only [List.map_cons, List.sum_cons, Nat.card_Ico] at this ⊢
    omega

/-- The octets of data in the rows of zone `z` before row `i`. -/
noncomputable def spent (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Usize) (i : Nat) : Nat :=
  ((((recordRows MI s).take i).filter (·.zone = z)).map (·.data_len.val)).sum

/-- The rows of a zone before row `i` have no more data than the store has octets. -/
theorem spent_le {config : responder.Config} {s : responder.Server M Z R B O S X} (good : StoreGood MI config s) (z : Usize) (i : Nat) :
    spent MI s z i ≤ (octetsOf MI s).length := by
  have octets := good.sizes.octets
  rw [← Finset.card_range (octetsOf MI s).length]
  refine apart_sum (fun r : responder.RecordRow => r.data.val) (fun r => r.data_len.val) _ _ (fun r mem k at_ => ?_) ?_
  · obtain ⟨_, ok_⟩ := good.rows r (List.mem_of_mem_take (List.mem_of_mem_filter mem))
    have := ok_.data
    simp only [Finset.mem_Ico, Finset.mem_range] at at_ ⊢
    omega
  · rw [List.pairwise_filter]
    refine List.Pairwise.sublist (List.take_sublist ..) (List.pairwise_iff_getElem.mpr fun a b ha hb lt inA inB => ?_)
    simp only [decide_eq_true_eq] at inA inB
    refine (good.apart _ (List.getElem_mem ha) _ (List.getElem_mem hb)).resolve_left fun same => ?_
    rw [inA, ← inB] at same
    obtain ⟨x, ok_⟩ := good.rows _ (List.getElem_mem hb)
    exact (pairwise_zoneRRs MI s z.val _).mp (good.nodup _ (inB ▸ (zone_of_row MI (good.toW MI none) hb).1)) a b ha hb lt
      (by rw [inA]) (by rw [inB]) x (by rw [same]; exact ok_.rr) x ok_.rr (sameRR_refl x)

/-- A row of the zone adds its data to what is spent. -/
theorem spent_row {s : responder.Server M Z R B O S X} {z : Usize} {i : Nat} (lt : i < (recordRows MI s).length)
    (held : (recordRows MI s)[i].zone = z) : spent MI s z (i + 1) = spent MI s z i + (recordRows MI s)[i].data_len.val := by
  unfold spent
  rw [List.take_add_one, List.getElem?_eq_getElem lt, List.filter_append, List.map_append, List.sum_append]
  simp [held]

theorem spent_keeps {s s' : responder.Server M Z R B O S X} {k : Nat} (keeps : DnsResponderLookupFrame.Keeps MI k s s') (z : Usize) (i : Nat) :
    spent MI s' z i = spent MI s z i := by
  unfold spent
  rw [(DnsResponderLookupExact.keeps_rows MI keeps).1]

theorem spent_mono {s : responder.Server M Z R B O S X} {z : Usize} {i j : Nat} (le : i ≤ j) : spent MI s z i ≤ spent MI s z j :=
  (((List.take_sublist_take_left le).filter _).map _).sum_le_sum fun _ _ => Nat.zero_le _

end DnsResponderFull
