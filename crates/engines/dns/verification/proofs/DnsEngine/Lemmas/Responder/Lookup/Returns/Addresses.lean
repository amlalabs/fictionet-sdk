import DnsEngine.Lemmas.Responder.Lookup.Returns.AddressesOf
import DnsEngine.Lemmas.Responder.Lookup.Returns.LookedUp
import DnsEngine.Lemmas.Responder.Lookup.Sets.Passes

/-! # The passes that add addresses return

`addresses` goes once over records of the answer and authority sections. The addresses it adds come after these sections. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt
open DnsEffect.Responder.Resolve (Addresses.Walk takenB glueOf addresses_effect)

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}

/-- A pass that adds addresses keeps the invariant and leaves the answer and authority sections as they are. -/
structure AddressesAdded (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR) (part : responder.resolve.Part)
    (rp : responder.write.Reply) (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) : Prop where
  inv : Inv MI config held part s' rp'
  before : rp'.answers.val + rp'.authorities.val = rp.answers.val + rp.authorities.val

private theorem addresses_of_added (hlaw : DnsResponderArena.MemoryLawful MI) {phase : responder.resolve.Part}
    {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} (inv : Inv MI config held phase s rp) {target : Usize}
    {six : Bool} {cls : U16} {glue : Bool} (before : rank phase ≤ rank (addrPart glue))
    (run : responder.resolve.Server.addresses_of MI s rp target six cls glue = ok (.Ok (), s', rp')) :
    AddressesAdded MI config held (addrPart glue) rp s' rp' := by
  have inv' := (addresses_of_inv MI hlaw inv target six cls glue before run).2 rfl
  obtain ⟨L, rows⟩ := inv.rows
  obtain ⟨L', rows'⟩ := inv'.rows
  have count := fun {s rp L} (built : Built MI s rp L) =>
    show L.an.length + L.ns.length = rp.answers.val + rp.authorities.val from
      have ⟨_, _, at_⟩ := built; congrArg₂ _ at_.answers_len at_.authorities_len
  exact ⟨inv', (count rows'.built).symm.trans (DnsResponderLookupSets.addresses_of_keep MI hlaw
    (.ofRows inv.good inv.data ⟨rows.built, rows.allFrom, rows.isOpen, rfl⟩) target six cls glue before
    (fun L => L.an.length + L.ns.length = rp.answers.val + rp.authorities.val)
    (fun L y _ => by unfold addrPart; split <;> exact id) (fun _ => count) run rfl L' rows'.built)⟩

theorem addresses_returns (hlaw : DnsResponderArena.MemoryLawful MI) {phase : responder.resolve.Part} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (inv : Inv MI config held phase s rp) (from_ : Usize) {stop : Usize} (pick : responder.resolve.Pick)
    (before : rank phase ≤ rank (pickPart pick)) (inReply : stop.val ≤ rp.answers.val + rp.authorities.val) :
    ∃ r s' rp', responder.resolve.Server.addresses MI s rp from_ stop pick = ok (r, s', rp') ∧
      (r = .Ok () → AddressesAdded MI config held (pickPart pick) rp s' rp') := by
  have ⟨_, _, _, walk, added⟩ := DnsEffect.Lib.climb (n := stop.val)
    (motive := fun n => ∀ {s : responder.Server M Z R B O S X} {rp phase}, Inv MI config held phase s rp → rank phase ≤ rank (pickPart pick) →
      stop.val ≤ rp.answers.val + rp.authorities.val → ∃ r s' rp', Addresses.Walk MI from_ stop pick s rp n r s' rp' ∧
        (r = .Ok () → AddressesAdded MI config held (pickPart pick) rp s' rp'))
    (by scalar_tac) (fun _ past _ _ _ inv before _ => ⟨_, _, _, .done past, fun _ => ⟨inv.mono before, rfl⟩⟩)
    (fun n next lt succ rest s rp phase inv before inReply => by
      obtain ⟨record, x, here⟩ := row_at inv lt (by omega)
      rcases x with _ | ⟨target, six, inside⟩
      · obtain ⟨_, _, _, walk, added⟩ := rest inv before inReply
        exact ⟨_, _, _, .noTarget here succ walk, added⟩
      obtain ⟨seen, looked⟩ := looked_up_returns inv from_ (stop := n) (by omega) pick record target
      by_cases skip : takenB pick record.kind inside = true → seen = true
      · obtain ⟨_, _, _, walk, added⟩ := rest inv before inReply
        exact ⟨_, _, _, .notTaken here (fun taken => skip taken ▸ looked) succ walk, added⟩
      obtain ⟨taken, fresh⟩ := Classical.not_imp.mp skip
      rw [Bool.not_eq_true] at fresh
      subst fresh
      rw [← addrPart_glueOf pick] at before
      obtain ⟨_, valid, staged⟩ := target_staged inv here (by omega)
      obtain ⟨r, s1, rp1, addresses⟩ := addresses_of_returns hlaw inv valid staged six record.class (glueOf pick) before
      cases r with
      | Err => exact ⟨_, _, _, .full here taken looked addresses, nofun⟩
      | Ok =>
        obtain ⟨inv1, same⟩ := addresses_of_added hlaw inv before addresses
        obtain ⟨_, _, _, walk, added⟩ := rest inv1 (by rw [addrPart_glueOf]) (by omega)
        exact ⟨_, _, _, .taken here taken looked addresses succ walk, fun complete => ⟨(added complete).inv, (added complete).before.trans same⟩⟩) from_ inv before inReply
  exact ⟨_, _, _, (addresses_effect ..).mpr walk, added⟩

theorem additional_returns (hlaw : DnsResponderArena.MemoryLawful MI) {phase : responder.resolve.Part} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (inv : Inv MI config held phase s rp) :
    ∃ r s' rp', responder.resolve.Server.additional MI s rp = ok (r, s', rp') := by
  rw [DnsEffect.Responder.Resolve.additional_eq]
  obtain ⟨r, s', rp', run, -⟩ := addresses_returns hlaw inv 0#usize .All (by cases phase <;> simp [rank, pickPart]) (Nat.le_add_right _ _)
  exact ⟨r, s', rp', run⟩

end DnsResponderLookupReturns
