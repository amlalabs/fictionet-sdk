import DnsEngine.Top.Loaded.Room
import DnsWork.Reply.Addresses
import DnsWork.Top.InTime

/-! # The octets of the addresses

They are no more than the octets that the program loaded, nor than those that the table of octets has. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {limits : responder.Limits} {udp : Nat}
  {loads : DnsLoaded.Loads} {s : responder.Server M Z R B O S X} {i j k : Nat} {r : Dns.RR}

/-- Each `a` is paid for by a `b` of its own. -/
theorem sum_le_paid {α β : Type} [DecidableEq α] {cost : α → Nat} {price : β → Nat} (Pays : β → α → Prop) {payers : List β} {all : Finset α}
    (once : ∀ b a a', Pays b a → Pays b a' → a = a') (paid : ∀ a ∈ all, ∃ b ∈ payers, Pays b a ∧ cost a ≤ price b) :
    ∑ a ∈ all, cost a ≤ (payers.map price).sum := by
  induction payers generalizing all with
  | nil => simp [Finset.eq_empty_of_forall_notMem fun a mem => by simpa using paid a mem]
  | cons b payers ih =>
    rw [List.map_cons, List.sum_cons]
    by_cases pays : ∃ a ∈ all, Pays b a ∧ cost a ≤ price b
    · obtain ⟨a, mem, pays, few⟩ := pays
      rw [← Finset.add_sum_erase _ _ mem]
      refine Nat.add_le_add few (ih fun a' mem => ?_)
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp mem
      obtain ⟨b', isPayer, pays', few⟩ := paid a' mem
      rcases List.mem_cons.mp isPayer with rfl | isPayer
      · exact absurd (once _ _ _ pays' pays) ne
      · exact ⟨b', isPayer, pays', few⟩
    · refine (ih fun a mem => ?_).trans (Nat.le_add_left ..)
      obtain ⟨b', isPayer, pays', few⟩ := paid a mem
      rcases List.mem_cons.mp isPayer with rfl | isPayer
      · exact absurd ⟨a, mem, pays', few⟩ pays
      · exact ⟨b', isPayer, pays', few⟩

/-- Row `i` holds the address `r`, which is in no other row. -/
structure AddressAt (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (i : Nat) (r : Dns.RR) : Prop where
  at_ : ∃ k, DnsLoaded.RowAt MI s i k r
  type : r.type.val = 1 ∨ r.type.val = 28

theorem AddressAt.unique (good : StoreGood MI config s) (isI : AddressAt MI s i r) (isJ : AddressAt MI s j r) : i = j := by
  obtain ⟨⟨_, atI⟩, type⟩ := isI
  obtain ⟨⟨_, atJ⟩, -⟩ := isJ
  have cuts := Cuts.of_good MI good
  have notNs : r.type.val ≠ Dns.RRType.ns := by rintro is; rw [is] at type; revert type; decide
  have same := DnsLoaded.one_place (base_of MI (good.toW MI none)) cuts.share.owned atI.zoneInUse atJ.zoneInUse atI.mem atJ.mem
    (iff_of_false (fun cut => notNs cut.1) fun cut => notNs cut.1)
  exact atI.unique cuts (same ▸ atJ)

theorem AddressRow.is_at (good : StoreGood MI config s) (is : AddressRow MI s i) :
    ∃ r, AddressAt MI s i r ∧ dataOctets MI s i = (Dns.flatRData r.rdata).length := by
  obtain ⟨inRows, kind⟩ := is
  obtain ⟨_, r, at_⟩ := DnsLoaded.row_at (good.toW MI none) inRows
  obtain ⟨_, -, reads⟩ := at_.row
  obtain ⟨_, row⟩ := good.rows _ (List.getElem_mem inRows)
  obtain rfl := Option.some.inj (reads.symm.trans row.rr)
  refine ⟨_, ⟨⟨_, at_⟩, by rwa [(rrOf_fields reads).1, fin16_val]⟩, ?_⟩
  rw [← row.flat, DnsEncFlatRData.slice_length _ (row.data.trans good.sizes.octets), dataOctets, List.getElem?_eq_getElem inRows]
  rfl

theorem addressOctets_eq (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) [DecidablePred (AddressRow MI s)] :
    addressOctets MI s = ∑ i ∈ Finset.range s.records_len.val with AddressRow MI s i, dataOctets MI s i := by
  rw [addressOctets, owed, Finset.sum_filter, Finset.range_eq_Ico]
  exact Finset.sum_congr rfl fun _ _ => by congr

theorem addressOctets_le (law : DnsResponderArena.MemoryLawful MI) (given : DnsLoaded.Given (DnsLoaded.engine MI) limits udp loads s) :
    addressOctets MI s ≤ DnsLoaded.octetsOf limits loads := by
  classical
  have tables := DnsLoaded.tables law given
  obtain ⟨_, good, -⟩ := tables.good
  rw [addressOctets_eq]
  refine Nat.le_min.mpr ⟨?_, ?_⟩
  · refine (sum_le_paid (payers := loads.records) (price := fun r => DnsLoaded.recordOctets r.2)
      (fun given i => ∃ r, AddressAt MI s i r ∧ RecordRR (fin16 given.1.class) (DnsLoaded.nameOf given.2.owner) (DnsLoaded.typeOf given.2.data)
        given.2.ttl_s (wireOf (DnsEffect.Responder.Store.dataOctets given.2.data)) r) ?_ fun i mem => ?_).trans (Nat.le_add_left ..)
    · rintro _ i j ⟨_, isI, givenI⟩ ⟨_, isJ, givenJ⟩
      exact isI.unique good (givenI.unique givenJ ▸ isJ)
    · obtain ⟨r, is, length⟩ := (Finset.mem_filter.mp mem).2.is_at good
      have type := is.type
      cases tables.given r (mem_held MI is.at_.choose_spec.mem) with
      | soa _ is | nameServer _ is => exact absurd (is.type ▸ type) (by decide)
      | record given gives =>
        refine ⟨_, given, ⟨r, is, gives⟩, ?_⟩
        rw [length, ← gives.flat, DnsLoaded.recordOctets, wireOf, List.length_map]
        exact Nat.le_add_left ..
  · rw [← (DnsLoaded.room_left law given).octets]
    refine le_trans ?_ good.sizes.octets
    -- The data of two addresses are apart.
    let data (i : Nat) : Nat := ((recordRows MI s)[i]?.map fun row => row.data.val).getD 0
    have card i : dataOctets MI s i = (Finset.Ico (data i) (data i + dataOctets MI s i)).card := by simp
    rw [Finset.sum_congr rfl fun i _ => card i, ← Finset.card_biUnion fun i memI j memJ ne => ?_, ← Finset.card_range s.octets_len.val]
    · refine Finset.card_le_card (Finset.biUnion_subset.mpr fun i mem octet inData => ?_)
      obtain ⟨inRows, -⟩ := (Finset.mem_filter.mp mem).2
      obtain ⟨_, row⟩ := good.rows _ (List.getElem_mem inRows)
      have := row.data
      simp only [data, dataOctets, List.getElem?_eq_getElem inRows, Option.map_some, Option.getD_some, Finset.mem_Ico, Finset.mem_range] at inData ⊢
      omega
    · obtain ⟨r, isI, -⟩ := (Finset.mem_filter.mp memI).2.is_at good
      obtain ⟨r', isJ, -⟩ := (Finset.mem_filter.mp memJ).2.is_at good
      obtain ⟨_, -, -, inI, -, readI⟩ := isI.at_
      obtain ⟨_, -, -, inJ, -, readJ⟩ := isJ.at_
      have apart := good.apart _ (List.getElem_mem inI) _ (List.getElem_mem inJ)
      have differ : ¬ (recordRows MI s)[i] = { (recordRows MI s)[j] with zone := (recordRows MI s)[i].zone, cut := (recordRows MI s)[i].cut } := by
        intro same
        rw [same] at readI
        obtain rfl := Option.some.inj (readI.symm.trans readJ)
        exact ne (isI.unique good isJ)
      have apart := apart.resolve_left differ
      refine Finset.disjoint_left.mpr fun octet => ?_
      simp only [data, dataOctets, List.getElem?_eq_getElem inI, List.getElem?_eq_getElem inJ, Option.map_some, Option.getD_some, Finset.mem_Ico]
      omega

end DnsWork
