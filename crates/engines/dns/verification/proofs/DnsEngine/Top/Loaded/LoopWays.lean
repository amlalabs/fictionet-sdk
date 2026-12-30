import Dns.Witnesses.Fixtures
import DnsEngine.Top.Loaded.Loop

/-! # Zones with a loop, and one without

Two aliases that lead to each other (`two_aliases`), and an alias that a DNAME leads back to (`through_a_dname`), are loops. An alias of a name
that has an address is not (`plain_alias`). A reply can be too short to show the loop (`not_in_an_empty_answer`). -/

open DnsResponderRun Dns.Run Dns.Satisfiable Dns.AuditWitnesses Dns.ResponderWitnesses

set_option autoImplicit false

namespace DnsLoaded.LoopWays

/-- A server for `ex.` with these records. -/
abbrev holds (records : List Dns.RR) : Responder := { responder with zones := [(zone, 1, records)], held := records }

/-- The query for the addresses of `n`. -/
abbrev asks (n : Dns.Name) : Dns.Message := ⟨hdr 68 false 0 false false 0, [⟨n, 1, 1⟩], [], [], []⟩

/-- The zone has no cut, so it answers for every name in it. -/
theorem speaks {records : List Dns.RR} {n asked : Dns.Name} (inZone : zone.Contains n) :
    SpeaksFor (holds records).zones (asks asked) ⟨asked, 1, 1⟩ (zone, 1, records) n where
  isZone := List.mem_singleton_self _
  rclass := rfl
  here := .inl ⟨inZone, fun ⟨⟨⟨_, isQuestion, ds, _⟩, _⟩, _⟩ => by
    obtain rfl := List.mem_singleton.mp isQuestion
    exact absurd ds (show (1 : Fin (2 ^ 16)).val ≠ 43 by decide)⟩

theorem leads_on {records : List Dns.RR} {n target asked : Dns.Name} (inZone : zone.Contains n) (x : Dns.RR)
    (said : InAnswer ⟨asked, 1, 1⟩ (zone, 1, records) n x) (type : x.type.val = 5) (rdata : x.rdata = .cname target)
    (noAddress : ∀ r ∈ records, r.type ≠ 1) : LeadsOn (holds records) (asks asked) ⟨asked, 1, 1⟩ n target where
  held := by
    refine ⟨_, speaks inZone, ⟨x, said, type, rdata⟩, fun y other _ => ?_⟩
    cases other with
    | own mem => exact noAddress y mem
    | wildcard mem _ _ _ copy => exact fun is => noAddress _ mem (by rw [copy] at is; exact is)
    | dname _ type => exact fun is => absurd (congrArg Fin.val is ▸ type) (show (1 : Fin (2 ^ 16)).val ≠ 39 by decide)
    | synthesized _ made => exact fun is => absurd (congrArg Fin.val is ▸ made.2.1) (show (1 : Fin (2 ^ 16)).val ≠ 5 by decide)
  notCname := show (1 : Fin (2 ^ 16)).val ≠ _ by decide
  notAny := show (1 : Fin (2 ^ 16)).val ≠ _ by decide

/-! ## Two aliases -/

@[simp] def leftN : Dns.Name := nm ["left", "ex"]
@[simp] def rightN : Dns.Name := nm ["right", "ex"]
@[simp] def toRight : Dns.RR := ⟨leftN, 5, 1, 300, .cname rightN⟩
@[simp] def toLeft : Dns.RR := ⟨rightN, 5, 1, 300, .cname leftN⟩

theorem two_aliases : LeadsIntoLoop (holds [toRight, toLeft]) (asks leftN) :=
  have there := leads_on (by decide) toRight (.own (by simp) rfl (.inr rfl)) rfl rfl (by decide)
  have back := leads_on (by decide) toLeft (.own (by simp) rfl (.inr rfl)) rfl rfl (by decide)
  ⟨_, List.mem_singleton_self _, leftN, leftN, .refl, .tail (.single there) back, rfl⟩

/-- Where a reply has room for one record, the server says SERVFAIL to this query and gives no record (the test
`a_loop_longer_than_the_reply_is_a_server_failure`). An empty answer shows no loop, so the reason is what the server holds. -/
theorem not_in_an_empty_answer {qn : Dns.Question} : ¬ Dns.CnameLoopIn qn [] := fun ⟨_, last, _, mem, _⟩ => by
  simpa using mem last (by simp)

/-! ## An alias and a DNAME -/

@[simp] def below (parent : String) : Dns.Name := nm ["host", parent, "ex"]
/-- What is below `old.ex.` is at the same place below `new.ex.` -/
@[simp] def oldToNew : Dns.RR := ⟨nm ["old", "ex"], 39, 1, 300, .fields [] [nm ["new", "ex"]] []⟩
@[simp] def newToOld : Dns.RR := ⟨below "new", 5, 1, 300, .cname (below "old")⟩

theorem through_a_dname : LeadsIntoLoop (holds [oldToNew, newToOld]) (asks (below "old")) :=
  have made : Dns.CnameSynthesizable oldToNew ⟨below "old", 5, 1, 300, .cname (below "new")⟩ :=
    ⟨rfl, rfl, rfl, _, _, rfl, rfl, _, by decide, rfl⟩
  have there := leads_on (by decide) _ (.synthesized (by simp) made rfl rfl) rfl rfl (by decide)
  have back := leads_on (by decide) newToOld (.own (by simp) rfl (.inr rfl)) rfl rfl (by decide)
  ⟨_, List.mem_singleton_self _, below "old", below "old", .refl, .tail (.single there) back, rfl⟩

/-! ## No loop -/

@[simp] def plain : List Dns.RR := [anCnameWww, wwwA]

/-- The only alias is that of `an.ex.`, and it leads to `www.ex.` -/
theorem only_step {n target : Dns.Name} (leads : LeadsOn (holds plain) (asks anN) ⟨anN, 1, 1⟩ n target) (named : n = anN ∨ n = wwwN) :
    n = anN ∧ target = wwwN := by
  obtain ⟨z, speaks, ⟨x, said, type, rdata⟩, -⟩ := leads.held
  obtain rfl := List.mem_singleton.mp speaks.isZone
  cases said with
  | own mem owner =>
    simp at mem
    rcases mem with rfl | rfl
    · cases rdata
      exact ⟨named.resolve_right fun is => absurd (is ▸ owner) (by decide), rfl⟩
    · exact absurd type (by decide)
  | wildcard _ covers => exact absurd (by rcases named with rfl | rfl <;> decide) covers.2.1
  | dname _ isDname => exact absurd (type.symm.trans isDname) (by decide)
  | synthesized mem made =>
    simp at mem
    rcases mem with rfl | rfl <;> exact absurd made.1 (by decide)

theorem plain_alias : ¬ LeadsIntoLoop (holds plain) (asks anN) := by
  rintro ⟨_, isQuestion, n, again, toHere, around, same⟩
  obtain rfl := List.mem_singleton.mp isQuestion
  have here : n = anN ∨ n = wwwN := by
    clear around same
    induction toHere with
    | refl => exact .inl rfl
    | tail _ last ih => exact .inr (only_step last ih).2
  obtain ⟨_, first, -⟩ := Relation.TransGen.head'_iff.mp around
  obtain rfl := (only_step first here).1
  have there : again = wwwN := by
    clear same
    induction around with
    | single last => exact (only_step last here).2
    | tail _ last ih => exact (only_step last (.inr ih)).2
  exact absurd (there ▸ same) (by decide)

end DnsLoaded.LoopWays
