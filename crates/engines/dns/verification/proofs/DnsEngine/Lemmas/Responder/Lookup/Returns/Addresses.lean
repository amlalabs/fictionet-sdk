import DnsEngine.Lemmas.Responder.Lookup.Returns.AddressesOf
import DnsEngine.Lemmas.Responder.Lookup.Sets.Passes

/-! # The passes that add addresses return

`addresses` goes once over records of the answer and authority sections. The addresses it adds come after these sections. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt
open DnsNameWire (usize_at)
open DnsEffect.Responder.Resolve (Addresses.Walk Target target_effect mailKind octetAt takenB glueOf addresses_effect)

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}

/-- `target` returns for any octets. -/
private theorem target_returns (kind : U16) (x : Slice U8) {data : Usize} (room : data.val + 6 ≤ Usize.max) :
    ∃ found, responder.resolve.target kind x data = ok found := by
  suffices ∃ found, Target kind x data found from this.imp fun _ => (target_effect ..).mpr
  by_cases ns : kind = responder.store.NS
  · exact ⟨_, .ns ns⟩
  by_cases mail : mailKind kind
  · exact ⟨_, .mail ns mail⟩
  by_cases mx : kind = responder.store.MX
  · exact ⟨_, .mx ns mail mx (usize_at (data.val + 2) (by omega)).choose_spec⟩
  obtain ⟨t, isT⟩ := usize_at (data.val + 6) room
  by_cases srv : kind = responder.store.SRV ∧ octetAt x t.val ≠ 0
  · exact ⟨_, .srv ns mail mx srv.1 isT srv.2⟩
  · exact ⟨_, .none ns mail mx isT srv⟩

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
      stop.val ≤ rp.answers.val + rp.authorities.val → ∃ r s' rp', Addresses.Walk MI stop pick s rp n r s' rp' ∧
        (r = .Ok () → AddressesAdded MI config held (pickPart pick) rp s' rp'))
    (by scalar_tac) (fun _ past _ _ _ inv before _ => ⟨_, _, _, .done past, fun _ => ⟨inv.mono before, rfl⟩⟩)
    (fun n next lt succ rest s rp phase inv before inReply => by
      obtain ⟨_, rows⟩ := inv.rows
      obtain ⟨st, _, at_⟩ := id rows.built
      obtain ⟨record, x, read, flat⟩ := reply_row rows.built at_.stage_ref (n := n) (.inl (by omega))
      obtain ⟨_, _, ready⟩ := inv.good.sizes.arenas
      have most := ready.stage_max
      have same := ready.stage_ref
      rw [at_.stage_ref, ok.injEq] at same
      rw [← same] at most
      have ends := flat.data_end
      have inside := flat.data_le
      simp only [List.length_take] at inside
      obtain ⟨found, target⟩ := target_returns record.kind st (data := record.data.start) (by scalar_tac)
      cases found with
      | none =>
        obtain ⟨_, _, _, walk, added⟩ := rest inv before inReply
        exact ⟨_, _, _, .noTarget (.none lt read at_.stage_ref target) succ walk, added⟩
      | some found =>
      obtain ⟨_, labels, -⟩ := labels_returns (.staged flat.name_valid flat.name_at)
      obtain ⟨inside, below⟩ := DnsEngineNames.below_returns (x := st) (by omega) found.1 labels
      have here := DnsEffect.Responder.Resolve.Addresses.At.some lt read at_.stage_ref target below
      cases taken : takenB pick record.kind inside with
      | false =>
        obtain ⟨_, _, _, walk, added⟩ := rest inv before inReply
        exact ⟨_, _, _, .notTaken here taken succ walk, added⟩
      | true =>
      rw [← addrPart_glueOf pick] at before
      obtain ⟨r, s1, rp1, addresses⟩ := addresses_of_returns hlaw inv found.1 found.2 record.class (glueOf pick) before
      cases r with
      | Err => exact ⟨_, _, _, .full here taken addresses, nofun⟩
      | Ok =>
        obtain ⟨inv1, same⟩ := addresses_of_added hlaw inv before addresses
        obtain ⟨_, _, _, walk, added⟩ := rest inv1 (by rw [addrPart_glueOf]) (by omega)
        exact ⟨_, _, _, .taken here taken addresses succ walk, fun complete => ⟨(added complete).inv, (added complete).before.trans same⟩⟩) from_ inv before inReply
  exact ⟨_, _, _, (addresses_effect ..).mpr walk, added⟩

theorem additional_returns (hlaw : DnsResponderArena.MemoryLawful MI) {phase : responder.resolve.Part} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (inv : Inv MI config held phase s rp) :
    ∃ r s' rp', responder.resolve.Server.additional MI s rp = ok (r, s', rp') := by
  rw [DnsEffect.Responder.Resolve.additional_eq]
  obtain ⟨r, s', rp', run, -⟩ := addresses_returns hlaw inv 0#usize .All (by cases phase <;> simp [rank, pickPart]) (Nat.le_add_right _ _)
  exact ⟨r, s', rp', run⟩

end DnsResponderLookupReturns
