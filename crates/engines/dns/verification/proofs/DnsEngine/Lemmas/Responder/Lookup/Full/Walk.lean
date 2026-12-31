import DnsEngine.Lemmas.Responder.Lookup.Chain.OneSpeaker
import DnsEngine.Lemmas.Responder.Lookup.Chain.Rcode
import DnsEngine.Lemmas.Responder.Lookup.Full.Kept
import DnsEngine.Lemmas.Responder.Lookup.Full.OneName
import DnsEngine.Lemmas.Responder.Lookup.Full.Way

/-! # A lookup fails only when too many records are demanded

`follow` goes from name to name. It never runs out of turns: it has one more than the sections have rows, and each name that it has followed put a
CNAME of its own in the answer. So it fails only at a name where `one_name` does (`Stops`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt DnsResponderLookupFrame DnsResponderLookupNegative DnsResponderLookupChain
open DnsResponderLookupSets
open DnsResponderLookupMisc (TInv one_name_ttl)

set_option autoImplicit false

namespace DnsResponderFull

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {most : Nat} {held : List Dns.RR}
  {zones : List HeldZone} {q : Dns.Message} {qn : Dns.Question} {use : Dns.RR → Prop} {any : responder.write.AnyAnswer}
  {visited : List Dns.Name} {n : Dns.Name} {first : Bool} {L : Secs} {s s' : responder.Server M Z R B O S X}
  {rp rp' : responder.write.Reply} {at_ len : Usize} {ask : responder.Ask}

/-- The records of the answer are demanded too when it is `demand` that asks. -/
theorem Saying.asked {demand demand' : Demand} {extra : Nat} (saying : Saying MI config most demand .Answer L s rp extra)
    (before : ∀ x ∈ demand'.before, x ∈ L.an) (answer : ∀ x ∈ L.an, demand'.answer x) : Saying MI config most demand' .Answer L s rp extra := by
  obtain ⟨ns, gl, ex⟩ := saying.isOpen
  exact { saying with due := { saying.due with before, answer, authority := by simp [ns], additional := by simp [gl, ex] } }

/-- What holds when a lookup comes to the name `n`, with the names `visited` behind it. -/
structure Walking (MI : responder.Memory M Z R B O S X) (config : responder.Config) (most : Nat) (held : List Dns.RR) (zones : List HeldZone)
    (q : Dns.Message) (qn : Dns.Question) (use : Dns.RR → Prop) (any : responder.write.AnyAnswer) (visited : List Dns.Name) (L : Secs)
    (n : Dns.Name) (first : Bool) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ len : Usize) : Prop where
  inv : WalkInv MI config held zones q qn visited L.an n first s rp at_ len
  ttls : TInv MI config held zones L.an first s rp at_ len
  saying : Saying MI config most (askedFor zones q qn any) .Answer L s rp 0
  way : Way zones q qn visited n
  use : UsableNow MI s = use
  any : rp.any = any

/-- A lookup has no room for what the name `n` asks for, after the answer `said`. -/
structure Stops (most : Nat) (zones : List HeldZone) (q : Dns.Message) (qn : Dns.Question) (use : Dns.RR → Prop) (any : responder.write.AnyAnswer)
    (said : List Dns.RR) (n : Dns.Name) : Prop where
  reaches : Reaches zones q qn n
  led : Dns.AnswerName qn said qn.qclass n
  told : ∀ x ∈ said, Told zones q qn said x
  asked : ∀ x ∈ said, (askedFor zones q qn any).answer x
  aliases : ∀ x ∈ said, x.type.val = Dns.RRType.cname ∨ x.type.val = 39
  many : ∀ demand : Demand, demand.tried → (∀ x ∈ demand.before, x ∈ said) → (∀ x ∈ said, demand.answer x) → Asks demand zones use q qn any n →
    ∃ L, Due demand L ∧ most < L.all.length

/-- The reply that the lookup leaves, with the reason for its RCODE when that is an error. -/
structure Finished (MI : responder.Memory M Z R B O S X) (zones : List HeldZone) (q : Dns.Message) (qn : Dns.Question)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) : Prop where
  room : Ends MI s rp
  fails : rp.rcode.val = Dns.Rcode.servFail → Loops zones q qn
  refused : rp.rcode.val = Dns.Rcode.refused → ∀ z ∈ zones, z.2.1 = qn.qclass → ¬ Dns.Name.AtOrBelow qn.qname z.1.origin

theorem Walking.next (law : DnsResponderArena.MemoryLawful MI) (one : q.question = [qn])
    (walking : Walking MI config most held zones q qn use any visited L n first s rp at_ len) {a l : Usize}
    (run : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok (.Next a l), s', rp')) :
    ∃ L' m, Walking MI config most held zones q qn use any (visited ++ [n]) L' m false s' rp' a l := by
  obtain ⟨inv, ttls, saying, way, rfl, rfl⟩ := walking
  obtain ⟨any, _, m, inv'⟩ := walk_next MI law one ask inv run
  obtain ⟨_, ttls'⟩ := (one_name_ttl MI law ttls ask run).2 _ _ rfl
  cases one_name_full law one saying inv ttls.kind (way.reaches.asks _) run with
  | on after =>
  obtain ⟨L', saying'⟩ := after
  obtain ⟨_, rows⟩ := inv'.ainv.rows
  obtain rfl := built_unique rows.built saying'.built
  obtain rfl := rows.an
  obtain rfl := ainv_eq inv'.ainv ttls'.ainv
  obtain ⟨notCname, notAny⟩ := inv'.later_qtype rfl
  obtain ⟨_, leads, same⟩ := leads_to_next (fun z isZone => saying.good.zones z (inv.zones ▸ isZone)) inv'.chain saying'.due.answer notCname notAny
  obtain ⟨_, stage⟩ := stageLen_of MI law s
  have moves := (one_name_moves MI law _ _ s rp at_ len first ask le_rfl stage (DnsResponderLookup.storeGood_rowsShort MI law saying.good)
    (name_in MI law inv.named stage) run).1
  exact ⟨_, m, inv', ttls', saying', way.next leads same, usableNow_keeps moves.keeps, any⟩

theorem Walking.done (law : DnsResponderArena.MemoryLawful MI) (one : q.question = [qn])
    (walking : Walking MI config most held zones q qn use any visited L n first s rp at_ len)
    (run : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok .Done, s', rp')) : Finished MI zones q qn s' rp' := by
  obtain ⟨inv, ttls, saying, way, rfl, rfl⟩ := walking
  cases one_name_full law one saying inv ttls.kind (way.reaches.asks _) run with
  | on room =>
  have ends := one_name_rcode law one inv run
  exact ⟨room, fun is => let ⟨_, seen, same⟩ := ends.failed is; way.loops seen same, ends.refused⟩

/-- On the way to a name a lookup puts only aliases in the answer, and the DNAMEs that they come from. -/
theorem Walking.aliases (one : q.question = [qn]) (walking : Walking MI config most held zones q qn use any visited L n first s rp at_ len) :
    ∀ x ∈ L.an, x.type.val = Dns.RRType.cname ∨ x.type.val = 39 := fun x mem => by
  obtain ⟨inv, ttls, saying, -, -, -⟩ := walking
  rcases ttls.kind x mem with isCname | ⟨isDname, -⟩ | ⟨-, c, isThere, isCname, owner⟩
  · exact .inl isCname
  · exact .inr isDname
  -- a name with an alias in the answer was followed, and gets nothing else
  cases first with
  | true => rw [ttls.fst rfl] at mem; cases mem
  | false =>
  obtain ⟨notCname, notAny⟩ := inv.later_qtype rfl
  obtain ⟨_, z, -, speaks, asked⟩ := saying.due.answer x mem
  obtain ⟨_, z', -, speaks', asked'⟩ := saying.due.answer c isThere
  cases asked with
  | «alias» is => exact .inl is.isCname
  | dname _ isDname => exact .inr isDname
  | synthesized _ made => exact .inl made.2.1
  | row _ named ends =>
    have kept := inv.zones ▸ wellKept_of saying.good
    have is := asked'.followed (kept.rules z' speaks'.isZone) isCname notCname notAny
    have same := (followed_owner is).symm.trans (owner.trans named)
    obtain rfl := one_speaker kept (by simp [one]) (SpeaksFor.congr speaks' same) speaks
    exact (ends c (is.congr same)).elim

theorem Walking.stops (law : DnsResponderArena.MemoryLawful MI) (one : q.question = [qn])
    (walking : Walking MI config most held zones q qn use any visited L n first s rp at_ len)
    (run : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Err (), s', rp')) : Stops most zones q qn use any L.an n := by
  have aliases := walking.aliases one
  obtain ⟨inv, ttls, saying, way, rfl, rfl⟩ := walking
  refine ⟨way.reaches, inv.here MI, inv.told, saying.due.answer, aliases, fun demand tried before answer asks => ?_⟩
  cases one_name_full law one (saying.asked before answer) inv ttls.kind asks run with
  | full due many => exact ⟨_, due, many tried⟩

theorem follow_full (law : DnsResponderArena.MemoryLawful MI) (one : q.question = [qn])
    (walking : Walking MI config most held zones q qn use any [] L qn.qname true s rp 0#usize rp.qname_len)
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    (run : responder.resolve.Server.follow MI s rp ask = ok (r, s', rp')) :
    (r = .Ok .Done → Finished MI zones q qn s' rp') ∧ (r = .Err () → ∃ said n, Stops most zones q qn use any said n) := by
  have along {turns at_ len turn : Usize} {first : Bool} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
      (walk : DnsEffect.Responder.Resolve.Follow.Walk MI ask turns s rp at_ len first turn r s' rp') (enough : turns.val = most + 2)
      {visited : List Dns.Name} {L : Secs} {n : Dns.Name} (walking : Walking MI config most held zones q qn use any visited L n first s rp at_ len)
      (count : turn.val = visited.length) :
      (r = .Ok .Done → Finished MI zones q qn s' rp') ∧ (r = .Err () → ∃ said n, Stops most zones q qn use any said n) := by
    clear run
    induction walk generalizing visited L n with
    | next _ run step _ rest =>
      obtain ⟨_, _, walking⟩ := walking.next law one run
      exact rest walking (by simp [step, count])
    | done _ run => exact ⟨fun _ => walking.done law one run, nofun⟩
    | missing => exact ⟨nofun, nofun⟩
    | full _ run => exact ⟨nofun, fun _ => ⟨_, _, walking.stops law one run⟩⟩
    | out past =>
      have := followed_few walking.inv.chain
      have := walking.saying.few
      simp only [Secs.all, List.length_append] at this
      omega
  cases (DnsEffect.Responder.Resolve.follow_effect ..).mp run with
  | mk view turns walk =>
    obtain ⟨_, view', len⟩ := walking.saying.room.seats
    obtain rfl := DnsEffect.Lib.ok_inj (view.symm.trans view')
    exact along walk (by omega) walking rfl

end DnsResponderFull
