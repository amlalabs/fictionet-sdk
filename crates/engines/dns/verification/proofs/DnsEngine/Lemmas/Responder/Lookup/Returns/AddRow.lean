import DnsEngine.Lemmas.Responder.Lookup.Exact.Node
import DnsEngine.Lemmas.Responder.Lookup.Returns.Add
import DnsEngine.Lemmas.Responder.Lookup.Returns.Names

/-! # Adding a row to a reply that keeps the lookup's invariant -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}

/-- `add` returns for a row in use, with the row's own owner or with the name `n` that the lookup staged. -/
theorem add_row_returns (hlaw : DnsResponderArena.MemoryLawful MI) {phase : responder.resolve.Part} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (inv : Inv MI config held phase s rp) (part : responder.resolve.Part) (later : rank phase ≤ rank part)
    {i : Usize} (inUse : i.val < s.records_len.val) (addr : AddrRow MI s part i) (owner : responder.resolve.Owner) (n : Dns.Name)
    (named : ∀ a length, owner = .Staged a length → DnsResponderLookupNegative.NameIs MI s rp a length n) :
    ∃ r s' rp', responder.resolve.Server.add MI s rp part i owner = ok (r, s', rp') ∧ AddInv MI config held part i s s' rp rp' r := by
  obtain ⟨_, rows⟩ := inv.rows
  obtain ⟨r, s', rp', add⟩ := add_returns hlaw inv.good rows.built part owner (fun a length isStaged => by
    obtain ⟨_, _, _, _, _, ends⟩ := named_here hlaw ⟨n, named a length isStaged⟩
    scalar_tac) inUse
  exact ⟨r, s', rp', add, add_inv MI hlaw inv part later i owner n inUse named addr add⟩

/-- A row added to the answer is one more answer. -/
theorem answer_counted (hlaw : DnsResponderArena.MemoryLawful MI) {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}
    (inv : Inv MI config held .Answer s rp) {i d : Usize} (inUse : i.val < s.records_len.val) {owner : responder.resolve.Owner} {n : Dns.Name}
    (named : ∀ a length, owner = .Staged a length → DnsResponderLookupNegative.NameIs MI s rp a length n)
    (add : responder.resolve.Server.add MI s rp .Answer i owner = ok (.Ok d, s', rp')) : rp'.answers.val = rp.answers.val + 1 := by
  obtain ⟨_, rows⟩ := inv.rows
  obtain ⟨_, _, added⟩ := (add_built MI hlaw inv.good rp _ .Answer i owner n inUse rows.built rows.isOpen named add).on_ok d rfl
  obtain ⟨_, _, before⟩ := rows.built
  obtain ⟨_, _, after⟩ := added.built
  rw [← after.answers_len, ← before.answers_len]
  simp [Secs.add]

/-- A step that keeps the store keeps the counts of its rows. -/
theorem kept_counts {k : Nat} {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}
    (moves : DnsResponderLookupFrame.Moves MI k s rp s' rp') : s'.records_len = s.records_len ∧ s'.zones_len = s.zones_len :=
  (DnsResponderLookupExact.keeps_rows MI moves.keeps).2.2

end DnsResponderLookupReturns
