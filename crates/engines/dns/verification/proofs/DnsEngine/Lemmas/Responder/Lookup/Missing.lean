import DnsEngine.Lemmas.Responder.Lookup.Full.Walk

/-! # The name that the lookup reports as missing

A program may ask the lookup to report a name that its zone does not hold. `follow_missed` says which names those are: the lookup comes to them,
their zone does not hold them, and no wildcard stands for them. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderLookupChain
open DnsResponderLookupNegative (NameIs)
open DnsResponderLookupAbsent (absent_finds not_covered)
open DnsResponderFull (Reaches Walking)
open DnsEffect.Responder.Resolve (doneOr)

set_option autoImplicit false

namespace DnsResponderLookupMissing

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s s' : responder.Server M Z R B O S X}
  {reply reply' : responder.write.Reply} {z at_ len a l : Usize} {ask : responder.Ask}
  {result : core.result.Result responder.resolve.Step responder.resolve.Full}

theorem doneOr_never_missing {result : core.result.Result Unit responder.resolve.Full} : doneOr result ≠ .Ok (.Missing a l) := by
  cases result <;> nofun

/-- A name that the zone holds is not missing. -/
theorem node_never_missing (run : responder.resolve.Server.node MI s reply z at_ len = ok (result, s', reply')) :
    result ≠ .Ok (.Missing a l) := by
  have never {qtype : U16} {before : Usize} {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {added : I32} {i : Usize}
      (walk : DnsEffect.Responder.Resolve.Node.Walk MI z at_ qtype before s reply added i result s' reply') : result ≠ .Ok (.Missing a l) := by
    clear run
    induction walk with
    | pass _ _ _ rest | put _ _ _ _ _ rest => exact rest
    | full => nofun
    | nodata | answered => exact doneOr_never_missing
  cases (DnsEffect.Responder.Resolve.node_effect MI s reply z at_ len _ _ _).mp run with
  | cname | cnameFull | unheld => nofun
  | noCname _ _ _ _ _ walk | data _ _ _ walk => exact never walk

/-- Nor is one that a wildcard stands for. -/
theorem wildcard_never_missing {star : Usize} (run : responder.resolve.Server.wildcard MI s reply z at_ len star = ok (result, s', reply')) :
    result ≠ .Ok (.Missing a l) := by
  have never {qtype wanted : U16} {cname : Bool} {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
      {next : Option (Usize × Usize)} {added : I32} {i : Usize}
      (walk : DnsEffect.Responder.Resolve.Wildcard.Walk MI z at_ len star qtype wanted cname s reply next added i result s' reply') :
      result ≠ .Ok (.Missing a l) := by
    clear run
    induction walk with
    | pass _ _ _ rest | added _ _ _ _ _ rest => exact rest
    | full | follow => nofun
    | nodata | answered => exact doneOr_never_missing
  cases (DnsEffect.Responder.Resolve.wildcard_effect MI s reply z at_ len star _ _ _).mp run with
  | mk _ _ walk => exact never walk
  | unheld => nofun

/-- If the lookup of the name at `at_` reports a missing name, it is that one, and the program asked for it. -/
theorem nxdomain_missing (run : responder.resolve.Server.nxdomain MI s reply z at_ len ask = ok (.Ok (.Missing a l), s', reply')) :
    ask = .Missing ∧ a = at_ ∧ l = len := by
  generalize isMissing : core.result.Result.Ok (responder.resolve.Step.Missing a l) = result at run
  cases (DnsEffect.Responder.Resolve.nxdomain_effect MI s reply z at_ len ask _ _ _).mp run with
  | blocked | negative => exact absurd isMissing.symm doneOr_never_missing
  | missing _ _ asks => cases isMissing; exact ⟨asks, rfl, rfl⟩

/-- The name `n` is missing for the question: the program asked for missing names, the lookup comes to `n`, and one of `zones` is the zone of `n`
and has neither that name nor a wildcard for it. -/
structure Missed (ask : responder.Ask) (zones : List HeldZone) (query : Dns.Message) (question : Dns.Question) (n : Dns.Name) : Prop where
  asks : ask = .Missing
  reached : Reaches zones query question n
  absent : ∃ zone ∈ zones, zone.2.1 = question.qclass ∧ zone.1.Contains n ∧ ¬ zone.1.NameExists zone.2.1 zone.2.2 n ∧
    ¬ ∃ star, Dns.WildcardSource zone.1 zone.2.1 zone.2.2 n star

variable {config : responder.Config} {most : Nat} {held : List Dns.RR} {zones : List HeldZone} {query : Dns.Message} {question : Dns.Question}
  {use : Dns.RR → Prop} {any : responder.write.AnyAnswer} {visited : List Dns.Name} {L : Secs} {n : Dns.Name} {first : Bool}

theorem one_name_missed (hlaw : DnsResponderArena.MemoryLawful MI)
    (walking : Walking MI config most held zones query question use any visited L n first s reply at_ len)
    (run : responder.resolve.Server.one_name MI s reply at_ len first ask = ok (.Ok (.Missing a l), s', reply')) :
    NameIs MI s' reply' a l n ∧ Missed ask zones query question n := by
  have inv := walking.inv
  have good := inv.ainv.good
  obtain ⟨_, stage⟩ := stageLen_of MI hlaw s
  have moves := (one_name_moves MI hlaw _ _ s reply at_ len first ask le_rfl stage (DnsResponderLookup.storeGood_rowsShort MI hlaw good)
    (name_in MI hlaw inv.named stage) run).1
  cases DnsResponderLookupNegative.one_name_cases MI s reply at_ len first ask run _ rfl with
  | dsNode _ _ _ _ _ _ _ node | node _ _ _ _ _ _ node => exact absurd rfl (node_never_missing node)
  | dname _ _ _ _ _ _ _ _ dname =>
    exact absurd rfl (dname_never_missing ((DnsEffect.Responder.Resolve.dname_effect MI _ _ _ _ _ _ _ _).mp dname))
  | absent _ view best zone uncut _ notHeld _ absent =>
    cases absent_finds MI hlaw inv.head _ at_ len n inv.named ask absent with
    | star _ _ _ wild => exact absurd rfl (wildcard_never_missing wild)
    | none noStar _ _ nx =>
      obtain ⟨asks, rfl, rfl⟩ := nxdomain_missing nx
      obtain ⟨_, octets⟩ := drop_of_at (inv.named.2.2 _ view)
      obtain ⟨rfl, here, rclass, contains⟩ := inzone MI hlaw good view _ _ _ n _ inv.named.1 octets best zone uncut
      exact ⟨inv.named.moves moves hlaw, asks, walking.way.reaches,
        _, inv.zones ▸ DnsResponderStore.zoneOf_mem MI s _ here, Fin.ext (rclass.trans inv.qclass), contains,
        not_exists_of MI hlaw good _ here _ _ n _ inv.named.1 octets notHeld, not_covered good noStar⟩

/-- The name that `follow` reports as missing. -/
theorem follow_missed (hlaw : DnsResponderArena.MemoryLawful MI) (one : query.question = [question])
    (walking : Walking MI config most held zones query question use any [] L question.qname true s reply 0#usize reply.qname_len)
    (run : responder.resolve.Server.follow MI s reply ask = ok (.Ok (.Missing a l), s', reply')) :
    ∃ n, NameIs MI s' reply' a l n ∧ Missed ask zones query question n := by
  have along {turns at_ len turn : Usize} {first : Bool} {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
      {result : core.result.Result responder.resolve.Step responder.resolve.Full}
      (walk : DnsEffect.Responder.Resolve.Follow.Walk MI ask turns s reply at_ len first turn result s' reply')
      (isMissing : result = .Ok (.Missing a l)) {visited : List Dns.Name} {L : Secs} {n : Dns.Name}
      (walking : Walking MI config most held zones query question use any visited L n first s reply at_ len) :
      ∃ n, NameIs MI s' reply' a l n ∧ Missed ask zones query question n := by
    clear run
    induction walk generalizing visited L n with
    | next _ step _ _ rest =>
      obtain ⟨_, _, walking⟩ := walking.next hlaw one step
      exact rest isMissing walking
    | missing _ last => cases isMissing; exact ⟨_, one_name_missed hlaw walking last⟩
    | done | full | out => cases isMissing
  cases (DnsEffect.Responder.Resolve.follow_effect MI s reply ask _ _ _).mp run with
  | mk _ _ walk => exact along walk rfl walking

end DnsResponderLookupMissing
