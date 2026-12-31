import DnsEngine.Lemmas.Responder.Lookup.Full.Owed
import DnsEngine.Lemmas.Responder.Lookup.Full.Walk

/-! # A lookup that fails has more to tell than there is room for

The records that a lookup has put in the reply when it fails, and those that it puts there for the name where it fails, are more than the reply has
room for. All of them are what the zones hold for the query, and no two are the same (`Stops.leads`). -/

open fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupChain DnsResponderLookupBuilt DnsResponderLookupNoDup

set_option autoImplicit false

namespace DnsResponderFull

variable {zones : List HeldZone} {q : Dns.Message} {qn : Dns.Question} {n : Dns.Name} {any : responder.write.AnyAnswer} {most : Nat}
  {said held : List Dns.RR}

/-- What a server may tell for the name `n`, after the answer `said`. In the authority section it is a record of a TYPE that the answer does not
have for `n`. The SOA is there with the TTL that the zone has for it. -/
def tellFor (zones : List HeldZone) (held : List Dns.RR) (q : Dns.Message) (qn : Dns.Question) (said : List Dns.RR) (n : Dns.Name) : Demand where
  before := said
  answer x := x ∈ said ∨ ∃ z, SpeaksFor zones q qn z n ∧ InAnswer qn z n x
  authority y := (y.type.val = Dns.RRType.soa ∨ y.type.val = Dns.RRType.ns) ∧
    (∀ z, SpeaksFor zones q qn z n → ∀ x, InAnswer qn z n x → x.type ≠ y.type) ∧ ∃ x, InAuthority zones q qn n x ∧ Dns.SameRR x y
  additional := InAdditional held
  tried := True

theorem tellFor_asks (kept : WellKept zones) (formed : Formed zones) (one : q.question = [qn]) (tried : HasTried any zones q qn n) :
    Asks (tellFor zones held q qn said n) zones (Dns.UsableData zones held) q qn any n where
  answer z speaks x asked := .inr ⟨z, speaks, asked.said⟩
  soa z speaks silent y mem type _ := by
    refine ⟨.inl type, fun z' speaks' x is same => ?_, ?_⟩
    · obtain rfl := one_speaker kept (by simp [one]) speaks speaks'
      have nothing := silent.nothing x is
      cases is with
      | own _ owner | wildcard _ _ _ owner | synthesized _ _ owner => exact nothing owner
      | dname _ isDname => rw [same, type] at isDname; revert isDname; decide
    · obtain ⟨_, _, _, _, _, _, minimum, rdata⟩ := formed.soa z speaks.isZone y mem type
      have small : min y.ttl (Dns.ttlClamp minimum.val) < 2 ^ 32 := lt_of_le_of_lt (min_le_left _ _) (by unfold Dns.RR.ttl; split <;> omega)
      exact ⟨{ y with ttlRaw := ⟨_, small⟩ }, .negative speaks mem type rdata rfl rfl, ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩
  referral z cut left y mem type owner :=
    ⟨.inr type, fun z' speaks => (LeftAt.no_speaker kept left speaks).elim, y,
      .referral left.isZone left.rclass mem type left.isCut owner left.below, DnsResponderStore.sameRR_refl y⟩
  addresses _ _ x mem host six target y usable owner rclass type := ⟨usable.1, x, mem, host, six, target, owner, rclass, type⟩
  tried _ := tried

theorem Stops.leads {p : Dns.Run.Responder} (stops : Stops most p.zones q qn (Dns.UsableData p.zones p.held) any said n) (kept : WellKept p.zones)
    (formed : Formed p.zones) (one : q.question = [qn]) (tried : HasTried any p.zones q qn n) :
    ∃ told, OnlyTells p q told ∧ (told.answer ++ told.authority ++ told.additionalRRs).Pairwise (¬ Dns.SameRR · ·) ∧
      most < (told.answer ++ told.authority ++ told.additionalRRs).length := by
  obtain ⟨L, due, many⟩ := stops.many (tellFor p.zones p.held q qn said n) trivial (fun _ => id) (fun _ => .inl)
    (tellFor_asks kept formed one tried)
  have isQuestion : qn ∈ q.question := by simp [one]
  have ofZone : ∀ z ∈ p.zones, ∀ y ∈ z.2.2, y.rclass = z.2.1 := fun z isZone y mem => ((kept.rules z isZone).in_zone y mem).1
  have led := answerName_mono stops.led due.before
  have : Nonempty Dns.RR := ⟨⟨[], 0, 0, 0, .a ⟨0, by decide⟩⟩⟩
  have source := fun y mem => (due.authority y mem).2.2
  choose! sent inAuthority same using source
  let told : Dns.Message := { q with answer := L.an, authority := L.ns.map sent, additional := (L.gl ++ L.ex).map .rr }
  have additional : told.additionalRRs = L.gl ++ L.ex := by simp [told, Dns.Message.additionalRRs, List.filterMap_map]
  refine ⟨told, ⟨fun x mem => ?_, fun x mem => ?_, fun x mem => ?_, by simp [told],
    (congrArg List.length (List.filter_eq_nil_iff.mpr fun x mem => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem; exact nofun)).trans_le (Nat.zero_le _)⟩, ?_, ?_⟩
  · obtain ⟨m, led, z, speaks, is⟩ : ∃ m, Dns.AnswerName qn L.an qn.qclass m ∧ ∃ z, SpeaksFor p.zones q qn z m ∧ InAnswer qn z m x :=
      (due.answer x mem).elim (fun mem => (Told.mono (stops.told x mem) due.before).tells) fun answers => ⟨n, led, answers⟩
    exact ⟨qn, isQuestion, (inAnswer_rclass (ofZone z speaks.isZone) is).trans speaks.rclass, m, led, z, speaks, is⟩
  · obtain ⟨y, isThere, rfl⟩ := List.mem_map.mp mem
    exact ⟨qn, isQuestion, inAuthority_rclass ofZone (inAuthority y isThere), n, led, inAuthority y isThere⟩
  · obtain ⟨isHeld, r, mem, host, six, target, owner, rclass, type⟩ := due.additional x (additional ▸ mem)
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨isHeld, r, List.mem_append_left _ mem, host, six, target, owner, rclass, type⟩
    · obtain ⟨host', target', named⟩ := target_copy (same r mem) target
      exact ⟨isHeld, sent r, List.mem_append_right _ (List.mem_map_of_mem mem), host', six, target', owner.trans named.symm,
        rclass.trans (same r mem).1.2.1.symm, type⟩
  · -- the authority section has other TYPEs than the rest
    have apart : ∀ x ∈ L.an ++ (L.gl ++ L.ex), ∀ y ∈ L.ns, x.type ≠ y.type := fun x mem y isThere is => by
      obtain ⟨type, notSaid, -⟩ := due.authority y isThere
      rw [← is] at type
      rcases List.mem_append.mp mem with mem | mem
      · rcases due.answer x mem with mem | ⟨z, speaks, answers⟩
        · rcases stops.aliases x mem with isAlias | isAlias <;> rw [isAlias] at type <;> revert type <;> decide
        · exact notSaid z speaks x answers is
      · obtain ⟨-, _, _, _, _, _, -, -, isAddress | ⟨-, isAddress⟩⟩ := due.additional x mem <;> rw [isAddress] at type <;> revert type <;> decide
    have order : (L.an ++ (L.gl ++ L.ex) ++ L.ns.map sent).Perm (L.an ++ L.ns.map sent ++ (L.gl ++ L.ex)) := by
      simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := L.gl ++ L.ex) (l₂ := L.ns.map sent)).append_left L.an
    have onceSent : (L.ns.map sent).Pairwise (¬ Dns.SameRR · ·) := List.pairwise_map.mpr <| due.onceAuthority.imp_of_mem fun one two differ is =>
      differ (DnsResponderLookupSets.sameRR_trans (DnsResponderLookupSets.sameRR_symm (same _ one))
        (DnsResponderLookupSets.sameRR_trans is (same _ two)))
    rw [additional]
    refine (order.pairwise_iff fun differ is => differ (DnsResponderLookupSets.sameRR_symm is)).mp
      (List.pairwise_append.mpr ⟨due.once, onceSent, fun x mem y' isThere is => ?_⟩)
    obtain ⟨y, one, rfl⟩ := List.mem_map.mp isThere
    exact apart x mem y one (is.1.2.2.1.trans (same y one).1.2.2.1)
  · rw [additional]
    simpa [told, Secs.all, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using many

end DnsResponderFull
