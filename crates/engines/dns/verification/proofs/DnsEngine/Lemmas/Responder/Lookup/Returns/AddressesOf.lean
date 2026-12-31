import DnsEngine.Lemmas.Responder.Lookup.Returns.AddRow
import DnsEngine.Lemmas.Responder.Lookup.Returns.ReplyRows
import DnsEngine.Lemmas.Responder.Lookup.Returns.Usable

/-! # `addresses_of` returns

If the target's zone may use its addresses, it goes over the record rows once. It adds each address of the target that the reply does not hold yet. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt DnsResponderLookupAdditional
open DnsEffect.Responder.Resolve (AddressesOf.Walk AddressesOf.At Additionals wantedB addresses_of_effect)

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}

/-- `addresses_of` finds whether a row in use is an address of the target. -/
private theorem address_returns (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    (good : StoreGood MI config s) (target : Usize) (six : Bool) (cls : U16) {i : Usize} (inUse : i.val < s.records_len.val) :
    ∃ row taken, AddressesOf.At MI s target six cls i row taken := by
  obtain ⟨_, _, read, -⟩ := row_view MI hlaw (good.toW MI none) i inUse
  cases wanted : wantedB ((recordRows MI s)[i.val]) six cls with
  | false => exact ⟨_, _, .unwanted inUse read wanted⟩
  | true =>
    obtain ⟨_, octets, -⟩ := octets_ok MI hlaw s
    obtain ⟨_, view⟩ := ref_ok hlaw.stage s.arenas.stage
    obtain ⟨owned, owner⟩ := DnsEngineNames.same_name_returns ..
    cases owned with
    | false => exact ⟨_, _, .other inUse read wanted octets view owner⟩
    | true => exact ⟨_, _, .wanted inUse read wanted octets view owner⟩

/-- The additional records from before are in sections. -/
private theorem adding_inSection {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {L : Secs} (built : Built MI s rp L)
    {first stop : Usize} {before : List Dns.RR} {i : Nat} (adding : Adding MI s rp first stop before i L) (n : Nat) (low : first.val ≤ n)
    (high : n < stop.val) : InSection rp n := by
  obtain ⟨_, _, at_⟩ := built
  obtain ⟨start, length, _, all, -⟩ := adding
  have total := congrArg List.length all
  rw [List.length_append, List.length_append, at_.glue_len, at_.extra_len] at total
  rw [at_.answers_len, at_.authorities_len] at start
  exact .inr (by omega)

theorem addresses_of_returns (hlaw : DnsResponderArena.MemoryLawful MI) {phase : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (inv : Inv MI config held phase s rp) {target : Usize}
    {host : Dns.Name} (valid : host.Valid) (staged : DnsResponderLookupExact.StagedName MI s rp target host) (six : Bool)
    (cls : U16) (glue : Bool) (before : rank phase ≤ rank (addrPart glue)) :
    ∃ r s' rp', responder.resolve.Server.addresses_of MI s rp target six cls glue = ok (r, s', rp') := by
  obtain ⟨usable, isUsable⟩ := usable_returns hlaw inv.good valid staged cls
  cases usable with
  | false => exact ⟨_, _, _, (addresses_of_effect ..).mpr (.unusable isUsable)⟩
  | true =>
  obtain ⟨L, rows⟩ := inv.rows
  obtain ⟨_, _, at_⟩ := id rows.built
  have fit := at_.sections_fit
  obtain ⟨first, start⟩ := DnsNameWire.usize_at (rp.answers.val + rp.authorities.val + optN rp) (by scalar_tac)
  obtain ⟨stop, length⟩ := DnsNameWire.usize_at (first.val + rp.glue.val + rp.extra.val) (by scalar_tac)
  have bounds : Additionals rp first stop := { start, length }
  have ⟨_, _, _, walk⟩ := DnsEffect.Lib.climb (n := s.records_len.val)
    (motive := fun i => ∀ {s1 : responder.Server M Z R B O S X} {rp1 phase}, s1.records_len = s.records_len → Inv MI config held phase s1 rp1 →
      rank phase ≤ rank (addrPart glue) → (∀ L', Built MI s1 rp1 L' → Adding MI s1 rp1 first stop (L.gl ++ L.ex) i.val L') →
      ∃ r s' rp', AddressesOf.Walk MI target six cls (addrPart glue) first stop s1 rp1 i r s' rp')
    (by scalar_tac) (fun _ past _ _ _ same _ _ _ => ⟨_, _, _, .done (by rwa [same])⟩)
    (fun i next lt succ rest s1 rp1 phase same inv before inPart => by
      rw [← same] at lt
      obtain ⟨row, taken, at_⟩ := address_returns hlaw inv.good target six cls lt
      cases taken with
      | false =>
        obtain ⟨_, _, _, walk⟩ := rest same inv before fun L1 built => (inPart L1 built).pass succ
        exact ⟨_, _, _, .pass at_ succ walk⟩
      | true =>
      obtain ⟨_, read, wanted⟩ := addr_at_read at_
      obtain ⟨L1, rows⟩ := inv.rows
      have adding := inPart L1 rows.built
      obtain ⟨_, _, read', -⟩ := row_view MI hlaw (inv.good.toW MI none) i lt
      rw [read', ok.injEq] at read
      subst read
      obtain ⟨known, answered⟩ := rrset_among_returns hlaw rows.built ((recordRows MI s1)[i.val]) (first := 0#usize) (stop := rp1.answers)
        fun n _ lt => .inl (by omega)
      obtain ⟨known', there⟩ := rrset_among_returns hlaw rows.built ((recordRows MI s1)[i.val]) (adding_inSection rows.built adding)
      by_cases inReply : known = true ∨ known' = true
      · obtain ⟨_, _, _, walk⟩ := rest same inv before fun L1 built => (inPart L1 built).pass succ
        exact ⟨_, _, _, .present at_ answered there inReply succ walk⟩
      obtain ⟨rfl, rfl⟩ : known = false ∧ known' = false := by simpa using inReply
      have addr := addrRow_of_test MI hlaw inv.good (addrPart glue) i lt read' wanted
      obtain ⟨r, s2, rp2, add, kept⟩ := add_row_returns hlaw inv _ before lt addr .Own [] nofun
      cases r with
      | Err => exact ⟨_, _, _, .full at_ answered there add⟩
      | Ok d =>
        have isOpen := open_mono rows.isOpen before
        obtain ⟨_, _, added⟩ := (add_built MI hlaw inv.good rp1 L1 _ i .Own [] lt rows.built isOpen nofun add).on_ok d rfl
        obtain ⟨_, _, _, walk⟩ := rest ((kept_counts kept.moves).1.trans same) (kept.on_ok d rfl).1 le_rfl fun L2 built =>
          DnsResponderLookupNegative.built_unique added.built built ▸
            adding.add succ (by unfold addrPart; split <;> simp [rank]) isOpen kept.moves added.rr
        exact ⟨_, _, _, .added at_ answered there add succ walk⟩) 0#usize rfl inv before
    fun L1 built => DnsResponderLookupNegative.built_unique rows.built built ▸ .begin rows.built bounds
  exact ⟨_, _, _, (addresses_of_effect ..).mpr (.walk isUsable bounds walk)⟩

end DnsResponderLookupReturns
