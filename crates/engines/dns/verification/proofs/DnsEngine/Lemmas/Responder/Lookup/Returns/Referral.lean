import DnsEngine.Lemmas.Responder.Lookup.Returns.Addresses

/-! # `referral` returns

It goes over the record rows once, and then adds the addresses of the name servers. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt
open DnsEffect.Responder.Resolve (Referral.Walk Referral.Cut nsOfZone referral_effect)

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}

/-- `referral` finds whether a row in use is a name server of the cut. -/
private theorem server_returns (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    (good : StoreGood MI config s) (z owner : Usize) {i : Usize} (inUse : i.val < s.records_len.val) :
    ∃ row taken, Referral.Cut MI s z owner i row taken := by
  obtain ⟨_, _, read, _⟩ := row_view MI hlaw (good.toW MI none) i inUse
  cases isNs : nsOfZone ((recordRows MI s)[i.val]) z with
  | false => exact ⟨_, _, .other inUse read isNs⟩
  | true =>
    obtain ⟨_, octets, -⟩ := octets_ok MI hlaw s
    exact ⟨_, _, .ns inUse read isNs octets (DnsEngineNames.same_name_returns ..).choose_spec⟩

/-- The addresses that end a referral. -/
private theorem referral_addresses_returns (hlaw : DnsResponderArena.MemoryLawful MI) {phase : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (inv : Inv MI config held phase s rp)
    (before : rank phase ≤ rank .Authority) (z owner : Usize) {i : Usize} (past : s.records_len.val ≤ i.val) :
    ∃ r s' rp', Referral.Walk MI z owner s rp i r s' rp' := by
  obtain ⟨_, rows⟩ := inv.rows
  obtain ⟨_, _, at_⟩ := id rows.built
  have fit := at_.sections_fit
  obtain ⟨stop, isStop⟩ := DnsNameWire.usize_at (rp.answers.val + rp.authorities.val) (by scalar_tac)
  have toGlue : rank phase ≤ rank .Glue := before.trans (by simp [rank])
  obtain ⟨r, s1, rp1, glue, added⟩ := addresses_returns hlaw inv rp.answers .Glue toGlue isStop.le
  cases r with
  | Err => exact ⟨_, _, _, .glueFull past isStop glue⟩
  | Ok =>
  obtain ⟨inv1, same⟩ := added rfl
  obtain ⟨_, _, _, others, -⟩ := addresses_returns hlaw inv1 rp.answers .NotGlue (by simp [rank, pickPart]) (isStop.trans same.symm).le
  exact ⟨_, _, _, .tail past isStop glue others⟩

theorem referral_returns (hlaw : DnsResponderArena.MemoryLawful MI) {phase : responder.resolve.Part} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (inv : Inv MI config held phase s rp) (before : rank phase ≤ rank .Authority) (z : Usize) {cut : Usize}
    (inUse : cut.val < s.records_len.val) : ∃ r s' rp', responder.resolve.Server.referral MI s rp z cut = ok (r, s', rp') := by
  obtain ⟨_, _, read, _⟩ := row_view MI hlaw (inv.good.toW MI none) cut inUse
  have ⟨_, _, _, walk⟩ := DnsEffect.Lib.climb (n := s.records_len.val)
    (motive := fun i => ∀ {s1 : responder.Server M Z R B O S X} {rp1 phase}, s1.records_len = s.records_len → Inv MI config held phase s1 rp1 →
      rank phase ≤ rank .Authority → ∃ r s' rp', Referral.Walk MI z ((recordRows MI s)[cut.val]).owner s1 rp1 i r s' rp')
    (by scalar_tac) (fun _ past _ _ _ same inv before => referral_addresses_returns hlaw inv before _ _ (by rwa [same]))
    (fun i next lt succ rest s1 rp1 phase same inv before => by
      rw [← same] at lt
      obtain ⟨row, taken, cut⟩ := server_returns hlaw inv.good z ((recordRows MI s)[cut.val]).owner lt
      cases taken with
      | false =>
        obtain ⟨_, _, _, walk⟩ := rest same inv before
        exact ⟨_, _, _, .pass cut succ walk⟩
      | true =>
      obtain ⟨r, s2, rp2, add, kept⟩ := add_row_returns hlaw inv .Authority before lt (addrRow_low _ (by simp [rank])) .Own [] nofun
      cases r with
      | Err => exact ⟨_, _, _, .full cut add⟩
      | Ok d =>
        obtain ⟨_, _, _, walk⟩ := rest ((kept_counts kept.moves).1.trans same) (kept.on_ok d rfl).1 le_rfl
        exact ⟨_, _, _, .added cut add succ walk⟩) 0#usize rfl (inv.head responder.write.NOERROR rp.aa rp.blocked) before
  exact ⟨_, _, _, (referral_effect ..).mpr (.mk read walk)⟩

end DnsResponderLookupReturns
