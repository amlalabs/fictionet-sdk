import DnsEngine.Lemmas.Responder.Lookup.Chain.Next

/-! # The name that the lookup reports as missing

A program may ask the lookup to report a name that its zone does not hold. `follow_missed` says which names those are: the name of the
question, or the target of a CNAME of the answer, and in both cases one that the zone does not hold. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderLookupChain
open DnsResponderLookupNegative (AInv NameIs)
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
  have never {qtype : U16} {fresh : Bool} {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {added : I32} {i : Usize}
      (walk : DnsEffect.Responder.Resolve.Node.Walk MI z at_ qtype fresh s reply added i result s' reply') : result ≠ .Ok (.Missing a l) := by
    clear run
    induction walk with
    | pass _ _ _ rest | put _ _ _ _ _ rest => exact rest
    | full => nofun
    | nodata | answered => exact doneOr_never_missing
  cases (DnsEffect.Responder.Resolve.node_effect MI s reply z at_ len _ _ _).mp run with
  | cname | cnameFull => nofun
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

/-- If the lookup of the name at `at_` reports a missing name, it is that one, and the program asked for it. -/
theorem nxdomain_missing (run : responder.resolve.Server.nxdomain MI s reply z at_ len ask = ok (.Ok (.Missing a l), s', reply')) :
    ask = .Missing ∧ a = at_ ∧ l = len := by
  generalize isMissing : core.result.Result.Ok (responder.resolve.Step.Missing a l) = result at run
  cases (DnsEffect.Responder.Resolve.nxdomain_effect MI s reply z at_ len ask _ _ _).mp run with
  | blocked | negative => exact absurd isMissing.symm doneOr_never_missing
  | missing _ _ asks => cases isMissing; exact ⟨asks, rfl, rfl⟩

theorem absent_missing (run : responder.resolve.Server.absent MI s reply z at_ len ask = ok (.Ok (.Missing a l), s', reply')) :
    ask = .Missing ∧ a = at_ ∧ l = len := by
  cases (DnsEffect.Responder.Resolve.absent_effect MI s reply z at_ len ask _ _ _).mp run with
  | mk _ _ walk =>
    clear run
    generalize isMissing : core.result.Result.Ok (responder.resolve.Step.Missing a l) = result, 1#usize = k at walk
    induction walk with
    | up _ _ _ _ _ rest => exact rest isMissing
    | none _ nx => exact nxdomain_missing (isMissing ▸ nx)
    | closest _ _ _ found =>
      subst isMissing
      cases (DnsEffect.Responder.Resolve.closest_effect MI _ _ z at_ len _ ask _ _ _).mp found with
      | wildcard _ _ _ wild => exact absurd rfl (wildcard_never_missing wild)
      | nxdomain _ _ _ nx => exact nxdomain_missing nx

/-- The name `n` is missing for the question: the program asked for missing names, the question or the RRs `answer`, which come from the
RRs that are held, lead to `n`, and one of `zones` is the zone of `n` and does not hold it. -/
structure Missed (ask : responder.Ask) (held : List Dns.RR) (zones : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (question : Dns.Question)
    (answer : List Dns.RR) (n : Dns.Name) : Prop where
  asks : ask = .Missing
  reached : ReachedBy question answer question.qclass n
  rows : ∀ x ∈ answer, FromZones held x
  absent : ∃ zone ∈ zones, zone.2.1 = question.qclass ∧ zone.1.Contains n ∧ ¬ zone.1.NameExists zone.2.1 zone.2.2 n

variable {config : responder.Config} {held : List Dns.RR} {zones : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {query : Dns.Message}
  {question : Dns.Question} {visited : List Dns.Name} {answer : List Dns.RR} {n : Dns.Name} {first : Bool}

theorem one_name_missed (hlaw : DnsResponderArena.MemoryLawful MI)
    (inv : WalkInv MI config held zones query question visited answer n first s reply at_ len)
    (run : responder.resolve.Server.one_name MI s reply at_ len first ask = ok (.Ok (.Missing a l), s', reply')) :
    NameIs MI s' reply' a l n ∧ Missed ask held zones question answer n := by
  have good := inv.ainv.good
  obtain ⟨_, stage⟩ := stageLen_of MI hlaw s
  have moves := (one_name_moves MI hlaw _ _ s reply at_ len first ask le_rfl stage (DnsResponderLookup.storeGood_rowsShort MI hlaw good)
    (name_in MI hlaw inv.named stage) run).1
  cases DnsResponderLookupNegative.one_name_cases MI s reply at_ len first ask run _ rfl with
  | dsNode _ _ _ _ _ _ _ node | node _ _ _ _ _ _ node => exact absurd rfl (node_never_missing node)
  | dname _ _ _ _ _ _ _ _ dname =>
    exact absurd rfl (dname_never_missing ((DnsEffect.Responder.Resolve.dname_effect MI _ _ _ _ _ _ _ _).mp dname))
  | absent _ view best zone uncut _ notHeld _ absent =>
    obtain ⟨asks, rfl, rfl⟩ := absent_missing absent
    obtain ⟨_, octets⟩ := drop_of_at (inv.named.2.2 _ view)
    obtain ⟨rfl, here, rclass, contains⟩ := inzone MI hlaw good view _ _ _ n _ inv.named.1 octets best zone uncut
    obtain ⟨_, rows⟩ := inv.ainv.rows
    refine ⟨inv.named.moves moves hlaw, asks, ?_, fun x mem => rows.allFrom.1 x (by simp [Secs.all, rows.an, mem]),
      _, inv.zones ▸ DnsResponderStore.zoneOf_mem MI s _ here, Fin.ext (rclass.trans inv.qclass), contains,
      not_exists_of MI hlaw good _ here _ _ n _ inv.named.1 octets notHeld⟩
    cases first with
    | true => exact .question (inv.fst rfl).2
    | false => exact answerName_cases (inv.reach (inv.later_qtype rfl).1 (inv.later_qtype rfl).2)

/-- The name that `follow` reports as missing. -/
theorem follow_missed (hlaw : DnsResponderArena.MemoryLawful MI) (one : query.question = [question])
    (inv : WalkInv MI config held zones query question visited answer n true s reply 0#usize reply.qname_len)
    (run : responder.resolve.Server.follow MI s reply ask = ok (.Ok (.Missing a l), s', reply')) :
    ∃ answer n, NameIs MI s' reply' a l n ∧ Missed ask held zones question answer n := by
  have along {turns at_ len turn : Usize} {first : Bool} {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
      {result : core.result.Result responder.resolve.Step responder.resolve.Full}
      (walk : DnsEffect.Responder.Resolve.Follow.Walk MI ask turns s reply at_ len first turn result s' reply')
      (isMissing : result = .Ok (.Missing a l)) {visited : List Dns.Name} {answer : List Dns.RR} {n : Dns.Name}
      (inv : WalkInv MI config held zones query question visited answer n first s reply at_ len) :
      ∃ answer n, NameIs MI s' reply' a l n ∧ Missed ask held zones question answer n := by
    clear run
    induction walk generalizing visited answer n with
    | next _ step _ _ rest =>
      obtain ⟨_, _, _, inv⟩ := walk_next MI hlaw one ask inv step
      exact rest isMissing inv
    | missing _ last => cases isMissing; exact ⟨_, _, one_name_missed hlaw inv last⟩
    | done | full | out => cases isMissing
  cases (DnsEffect.Responder.Resolve.follow_effect MI s reply ask _ _ _).mp run with
  | mk _ _ walk => exact along walk rfl inv

end DnsResponderLookupMissing
