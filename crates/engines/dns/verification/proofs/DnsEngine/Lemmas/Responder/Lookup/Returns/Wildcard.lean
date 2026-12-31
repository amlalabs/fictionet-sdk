import DnsEngine.Lemmas.Responder.Lookup.Returns.Addresses
import DnsEngine.Lemmas.Responder.Lookup.Returns.AddRow
import DnsEngine.Lemmas.Responder.Lookup.Returns.Counted
import DnsEngine.Lemmas.Responder.Lookup.Returns.Negative
import DnsEngine.Lemmas.Responder.Lookup.Returns.Searches

/-! # `wildcard` returns

It goes over the record rows once. Each row it takes is one more answer, so it can count them. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt
open DnsResponderLookupNegative (NameIs)
open DnsEffect.Responder.Resolve (Wildcard.At Wildcard.Walk takesB wildcard_effect)

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}

/-- `wildcard` finds whether it takes a row that is in use. -/
private theorem wild_cell_returns (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X} (good : StoreGood MI config s)
    (z star : Usize) (qtype : U16) (cname : Bool) {i : Usize} (inUse : i.val < s.records_len.val) :
    ∃ row taken, Wildcard.At MI s z star qtype cname i row taken := by
  obtain ⟨_, _, read, _⟩ := row_view MI hlaw (good.toW MI none) i inUse
  obtain ⟨selected, selects, -⟩ := DnsResponderNames.selects_rfc qtype ((recordRows MI s)[i.val]).kind
  cases taken : takesB ((recordRows MI s)[i.val]) z selected cname with
  | false => exact ⟨_, _, .untaken inUse read selects taken⟩
  | true =>
    obtain ⟨_, octets, -⟩ := octets_ok MI hlaw s
    obtain ⟨_, view⟩ := ref_ok hlaw.stage s.arenas.stage
    exact ⟨_, _, .taken inUse read selects taken octets view (DnsEngineNames.same_name_returns ..).choose_spec⟩

private theorem wild_walk_returns (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (inv : Inv MI config held .Answer s rp) {z : Usize} (inUse : z.val < s.zones_len.val) {at_ length : Usize}
    {n : Dns.Name} (named : NameIs MI s rp at_ length n) (star : Usize) (qtype wanted : U16) (cname : Bool) :
    ∃ r s' rp', Wildcard.Walk MI z at_ length star qtype wanted cname s rp none 0#i32 0#usize r s' rp' :=
  DnsEffect.Lib.climb (n := s.records_len.val)
    (motive := fun i => ∀ {s1 : responder.Server M Z R B O S X} {rp1} {next : Option (Usize × Usize)} {added : I32},
      s1.records_len = s.records_len ∧ s1.zones_len = s.zones_len → Inv MI config held .Answer s1 rp1 → NameIs MI s1 rp1 at_ length n →
      0 ≤ added.val ∧ added.val ≤ rp1.answers.val →
      ∃ r s' rp', Wildcard.Walk MI z at_ length star qtype wanted cname s1 rp1 next added i r s' rp')
    (by scalar_tac)
    (fun i past s1 rp1 next added same inv _ _ => by
      rw [← same.1] at past
      cases next with
      | some target => exact ⟨_, _, _, .follow past⟩
      | none =>
      by_cases none : added = 0#i32
      · subst none
        obtain ⟨_, _, _, negative⟩ := negative_returns hlaw inv (by simp [rank]) (by rwa [same.2]) responder.write.NOERROR
        exact ⟨_, _, _, .nodata past negative⟩
      · obtain ⟨_, _, _, additional⟩ := additional_returns hlaw inv
        exact ⟨_, _, _, .answered past none additional⟩)
    (fun i next lt succ rest s1 rp1 _ added same inv named counted => by
      rw [← same.1] at lt
      obtain ⟨row, taken, cell⟩ := wild_cell_returns hlaw inv.good z star wanted cname lt
      cases taken with
      | false =>
        obtain ⟨_, _, _, walk⟩ := rest same inv named counted
        exact ⟨_, _, _, .pass cell succ walk⟩
      | true =>
      have owner : ∀ a l, responder.resolve.Owner.Staged at_ length = .Staged a l → NameIs MI s1 rp1 a l n := by
        rintro _ _ ⟨⟩; exact named
      obtain ⟨r, _, _, add, kept⟩ := add_row_returns hlaw inv .Answer le_rfl lt (addrRow_low _ (by simp [rank])) (.Staged at_ length) n owner
      cases r with
      | Err => exact ⟨_, _, _, .full cell add⟩
      | Ok d =>
        have more := answer_counted hlaw inv lt owner add
        obtain ⟨added', count⟩ := count_next added counted.1 (by have := answers_few inv; omega)
        have same' := kept_counts kept.moves
        obtain ⟨_, _, _, walk⟩ := rest ⟨same'.1.trans same.1, same'.2.trans same.2⟩ (kept.on_ok d rfl).1 (added := added')
          (named.moves kept.moves hlaw) (by omega)
        exact ⟨_, _, _, .added cell add count succ walk⟩) 0#usize ⟨rfl, rfl⟩ inv named (by scalar_tac)

/-- `wildcard` returns for a zone in use and two staged names: the query's and the wildcard's. -/
theorem wildcard_returns (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (inv : Inv MI config held .Answer s rp) {z at_ length star : Usize} (inUse : z.val < s.zones_len.val) {n source : Dns.Name}
    (named : NameIs MI s rp at_ length n) (valid : source.Valid) (staged : DnsResponderLookupExact.StagedName MI s rp star source) :
    ∃ r s' rp', responder.resolve.Server.wildcard MI s rp z at_ length star = ok (r, s', rp') := by
  obtain ⟨st, view⟩ := ref_ok hlaw.stage s.arenas.stage
  obtain ⟨chosen, answered⟩ := answered_type_returns hlaw inv.good rp z view (.staged valid (staged st view))
  cases chosen with
  | Err => exact ⟨_, _, _, (wildcard_effect ..).mpr (.unheld answered)⟩
  | Ok qtype =>
  obtain ⟨beside, isBeside, -⟩ := DnsResponderLookupExact.beside_answers_spec MI hlaw inv.good z star qtype _ valid staged
  obtain ⟨_, _, _, walk⟩ := wild_walk_returns hlaw inv inUse named star rp.qtype qtype (¬ beside)
  exact ⟨_, _, _, (wildcard_effect ..).mpr (.mk answered isBeside walk)⟩

end DnsResponderLookupReturns
