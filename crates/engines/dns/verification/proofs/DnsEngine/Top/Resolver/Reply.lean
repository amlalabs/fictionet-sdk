import DnsEngine.Effect.Resolver.ReplyWays
import DnsEngine.Lemmas.Resolver.Left

/-! # What a lookup does with the reply to its query -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}

/-- The program or the lookup's result has something from the reply. -/
def usedReply (taken : Taken) (after : lookup.LookupRow) : Bool :=
  match taken, after.state with
  | .Answer _ _, _ => true
  | .Ended, .Ended .NameError => true
  | .Ended, .Ended .NoData => true
  | _, _ => false

/-- The most octets that the reply to the query `a` can have (RFC 1035 4.2.1 and 4.2.2,
RFC 6891 6.2.3). -/
def replyLimit (a : lookup.Attempt) : Nat :=
  match a.route with
  | .Udp _ _ => max 512 ((a.opt.map (·.val)).getD 512)
  | .Tcp _ => 65535

/-- Only the server of a reply that fits no rule is removed. -/
private theorem use_ok (lawful : MemoryLawful mem) {r r' : resolver.Resolver M L S T C R D P}
    {t : Tables} (tables : TablesOf mem r t) {slot : Usize} {row : lookup.LookupRow}
    (before : t.lookups.val[slot.val]? = some row) {place : Usize} {a : lookup.Attempt}
    (asked : (t.attemptsOf r.settings slot row)[place.val]? = some a) {taken : Taken}
    {s : lookup.ServerRow} (from_ : (t.serversOf r.settings slot row)[a.server.val]? = some s)
    (apart : (endpoints (t.serversOf r.settings slot row)).Nodup) {found : message.Found}
    (run : use mem r slot place found = ok (taken, r')) :
    ∃ t' after, Changes mem r r' t t' slot row after ∧ after.edns = row.edns ∧
      (found = .Bizarre → left (t'.serversOf r.settings slot row) =
        (left (t.serversOf r.settings slot row)).filter (· ≠ epOf(s.remote))) ∧
      (found ≠ .Bizarre → left (t'.serversOf r.settings slot row) =
        left (t.serversOf r.settings slot row)) := by
  have ended {why : Failure} (run : resolver.Resolver.end mem r slot why = ok (taken, r')) :
      ∃ t' after, Changes mem r r' t t' slot row after ∧ after.edns = row.edns ∧
        left (t'.serversOf r.settings slot row) = left (t.serversOf r.settings slot row) := by
    obtain ⟨-, t', c, same, -⟩ := end_ok lawful tables before run
    exact ⟨t', _, c, rfl, by rw [Tables.serversOf, same]; rfl⟩
  cases found with
  | Data new =>
    obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
    obtain ⟨⟨_, puts⟩, place, run⟩ := bind_ok_inv run
    obtain rfl := Option.some.inj
      (before.symm.trans (row_put lawful.lookups tables.lookups takes place).1)
    cases ok_inj run
    exact ⟨_, _, changes_row lawful tables takes place rfl, rfl, by simp, fun _ => rfl⟩
  | LeadsTo new =>
    obtain ⟨-, t', c, same, -⟩ := follow_ok lawful tables before run
    exact ⟨t', _, c, rfl, by simp, fun _ => left_same (by simp [same, renewed])⟩
  | Bizarre =>
    obtain ⟨t', after, c, same, way⟩ := server_fault_ok lawful tables before asked from_ run
    refine ⟨t', after, c, ?_, fun _ => same ▸ left_removed from_ apart, by simp⟩
    rcases way with ⟨-, -, rfl, -⟩ | ⟨-, -, _, _, -, -, rfl, -⟩ <;> rfl
  | NameError | NoData | Loop =>
    obtain ⟨t', after, c, edns, same⟩ := ended run
    exact ⟨t', after, c, edns, by simp, fun _ => same⟩

/-- What the lookup `row` at `slot` does with the reply `m` to its query `a`:
* RFC 2181 9: a reply cut short is not used, and one over UDP is asked for again over TCP
  (`TcReplyHandling`);
* RFC 6891 6.2.2: a lookup that needs EDNS never goes on without it
  (`EdnsFallbackRecommended`);
* RFC 1035 7.2: a server error or a reply that fits no rule removes the server that sent
  it (`PruneRecommended`), and nothing else removes one;
* RFC 1035 7.3: a round trip is measured from the query that the reply answers
  (`RttSampleOk`), and remembered for its two addresses. -/
def UsesReply (mem : resolver.Memory M L S T C R D P)
    (reply : resolver.Resolver M L S T C R D P → Usize → Usize → message.Message →
      Result (Taken × resolver.Resolver M L S T C R D P)) : Prop :=
  ∀ (r r' : resolver.Resolver M L S T C R D P) (t t' : Tables), TablesOf mem r t →
    TablesOf mem r' t' →
    ∀ (octets : Slice U8) (msg : message.Message) (m : Dns.Message), ReadFrom octets msg m →
    ∀ (slot place : Usize) (row : lookup.LookupRow), t.Going slot row →
    ∀ a : lookup.Attempt, (t.attemptsOf r.settings slot row)[place.val]? = some a →
    ∀ server : lookup.ServerRow, (t.serversOf r.settings slot row)[a.server.val]? = some server →
    (endpoints (t.serversOf r.settings slot row)).Nodup →
    ∀ taken : Taken, reply r slot place msg = ok (taken, r') →
    ∃ after, t'.lookups.val[slot.val]? = some after ∧
      (∃ again, Dns.TcReplyHandling m (replyLimit a) (usedReply taken after) again ∧
        ∀ limit, again = some limit → taken = .Again ∧ after.tcp = true ∧ limit = 65535) ∧
      (∀ needs : Bool, (needs = true ↔ row.mode = .Required) →
        Dns.EdnsFallbackRecommended needs (row.edns && !after.edns)) ∧
      (let refuses := row.edns = true ∧ (m.rcode = Dns.Rcode.badVers ∨ m.opt? = none ∧
          (m.rcode = Dns.Rcode.formErr ∨ m.rcode = Dns.Rcode.notImp ∨ row.mode = .Required))
       let left := fun (t : Tables) row =>
         endpoints ((t.serversOf r.settings slot row).filter (!·.removed))
       ∀ bad : Bool, (bad = true ↔ m.header.tc = false ∧ ¬ refuses ∧
          (m.rcode ≠ Dns.Rcode.noError ∧ m.rcode ≠ Dns.Rcode.nxDomain ∨
            message.Message.found msg row.question = ok .Bizarre)) →
         Dns.Resolver.PruneRecommended (left t row) epOf(server.remote) bad (left t' after) ∧
         (bad = false → left t' after = left t row)) ∧
      ∃ sample : Option U64, Dns.Resolver.RttSampleOk
          ((t.attemptsOf r.settings slot row).map (·.sent.val)) (some place.val) r.now.val
          (sample.map (·.val)) ∧
        match sample with
        | none => t'.roundTrips = t.roundTrips
        | some time => ∃ host remote, a.route = .Udp host remote ∧
            round_trips.remember t.roundTrips r.oldest host.address remote time =
              ok (r'.oldest, t'.roundTrips)

theorem reply_rfc (lawful : MemoryLawful mem) : UsesReply mem (resolver.Resolver.reply mem) := by
  intro r r' t t' tables tables' octets msg m read slot place row going a asked server from_ apart
    taken run
  have here := going.1
  have limit : replyLimit a ≤ 65535 := by
    simp only [replyLimit]
    split
    · cases a.opt with
      | none => simp
      | some size => have := size.hBounds; simp at this ⊢; omega
    · rfl
  obtain ⟨Bad, bad_⟩ : ∃ Bad : Prop, Bad ↔ m.header.tc = false ∧
      ¬ Refuses row m ∧
      (m.rcode ≠ Dns.Rcode.noError ∧ m.rcode ≠ Dns.Rcode.nxDomain ∨
        message.Message.found msg row.question = ok .Bizarre) := ⟨_, Iff.rfl⟩
  suffices ∃ (r₁ : resolver.Resolver M L S T C R D P) (t₁ t₂ : Tables) (after : lookup.LookupRow),
      Changes mem r₁ r' t₁ t₂ slot row after ∧
      (m.header.tc = true → usedReply taken after = false ∧
        (replyLimit a < 65535 → taken = .Again ∧ after.tcp = true)) ∧
      (row.mode = .Required → row.edns = true → after.edns = true) ∧
      (Bad → left (t₂.serversOf r.settings slot row) =
        (left (t.serversOf r.settings slot row)).filter (· ≠ epOf(server.remote))) ∧
      (¬ Bad → left (t₂.serversOf r.settings slot row) =
        left (t.serversOf r.settings slot row)) ∧
      ∃ sample : Option U64, Dns.Resolver.RttSampleOk
          ((t.attemptsOf r.settings slot row).map (·.sent.val)) (some place.val) r.now.val
          (sample.map (·.val)) ∧
        match sample with
        | none => t₁.roundTrips = t.roundTrips
        | some time => ∃ host remote, a.route = .Udp host remote ∧
            round_trips.remember t.roundTrips r.oldest host.address remote time =
              ok (r₁.oldest, t₁.roundTrips) by
    obtain ⟨r₁, t₁, t₂, after, c, short, edns, gone, kept, sample⟩ := this
    obtain rfl := c.tables.unique tables'
    have at_ := c.at_
    have left_ : left (t₂.serversOf r.settings slot after) =
        left (t₂.serversOf r.settings slot row) := by simp [Tables.serversOf, c.room]
    obtain ⟨_, _, _, rfl⟩ := c.rest
    obtain ⟨_, _, _, rfl⟩ := c.tablesRest
    refine ⟨after, at_, ⟨if m.header.tc = true ∧ replyLimit a < 65535 then some 65535 else none,
      ⟨limit, ?_, fun cut => ⟨(short cut).1, fun less => ⟨65535, ?_, less⟩⟩⟩, ?_⟩, ?_, ?_, sample⟩
    · intro n; split <;> simp [Dns.tcpMessageLimit]; omega
    · simp [cut, show replyLimit a < 65535 from less]
    · intro n
      split <;> rename_i cut <;> simp
      rintro rfl
      exact ⟨((short cut.1).2 cut.2).1, ((short cut.1).2 cut.2).2, rfl⟩
    · intro needs needs_ is_
      cases on : row.edns <;> simp [edns (needs_.1 is_), on]
    · intro _ _ bad bads
      have bads := bads.trans bad_.symm
      exact ⟨fun is_ => left_.trans (gone (bads.1 is_)),
        fun is_ => left_.trans (kept fun b => by simp [bads.2 b] at is_)⟩
  -- A way that measures no round trip and removes no server.
  have unmeasured : Dns.Resolver.RttSampleOk ((t.attemptsOf r.settings slot row).map (·.sent.val))
      (some place.val) r.now.val none := fun _ is_ => by simp at is_
  have uncut {P : Prop} (whole : m.header.tc = false) : m.header.tc = true → P :=
    fun cut => by simp [whole] at cut
  -- The way of a reply that is read.
  have way {found : message.Found} (whole : m.header.tc = false) (well : ¬ Refuses row m)
      (fine : m.rcode = Dns.Rcode.noError ∨ m.rcode = Dns.Rcode.nxDomain)
      (finds : message.Message.found msg row.question = ok found) : Bad ↔ found = .Bizarre := by
    rw [bad_, finds]
    refine ⟨fun bad => bad.2.2.elim (fun code => absurd fine (not_or.2 code)) ok_inj, ?_⟩
    rintro rfl; exact ⟨whole, well, .inr rfl⟩
  cases reply_ways lawful tables read here asked run with
  | overTcp host remote cut route run =>
    obtain ⟨rfl, t₂, _, _, _, -, -, -, c, same, -⟩ := again_over_tcp_ok lawful tables here run
    exact ⟨r, t, t₂, _, c, fun _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, fun _ on => on,
      fun bad => by simp [cut] at bad_; exact absurd bad bad_,
      fun _ => by simp [Tables.serversOf, same], none, unmeasured, rfl⟩
  | cut key cut route run =>
    obtain ⟨rfl, t₂, c, same, -⟩ := end_ok lawful tables here run
    exact ⟨r, t, t₂, _, c, fun _ => ⟨rfl, by simp [replyLimit, route]⟩, fun _ on => on,
      fun bad => by simp [cut] at bad_; exact absurd bad bad_,
      fun _ => by simp [Tables.serversOf, same], none, unmeasured, rfl⟩
  | noEdns whole refuses needs run =>
    obtain ⟨rfl, t₂, c, same, -⟩ := end_ok lawful tables here run
    exact ⟨r, t, t₂, _, c, uncut whole, fun _ on => on,
      fun bad => absurd refuses (bad_.1 bad).2.1, fun _ => by simp [Tables.serversOf, same], none,
      unmeasured, rfl⟩
  | withoutEdns whole refuses needs run =>
    obtain ⟨rfl, t₂, _, s, -, at_, c, same, -⟩ := again_without_edns_ok lawful tables here run
    exact ⟨r, t, t₂, _, c, uncut whole, fun is_ => absurd is_ needs,
      fun bad => absurd refuses (bad_.1 bad).2.1,
      fun _ => left_same (same ▸ fresh_same at_ fun _ _ => rfl), none, unmeasured, rfl⟩
  | fault whole well bad run =>
    obtain ⟨t₂, after, c, same, way⟩ := server_fault_ok lawful tables here asked from_ run
    refine ⟨r, t, t₂, after, c, uncut whole, fun _ on => ?_,
      fun _ => same ▸ left_removed from_ apart,
      fun ok_ => absurd (bad_.2 ⟨whole, well, .inl bad⟩) ok_, none, unmeasured, rfl⟩
    rcases way with ⟨-, -, rfl, -⟩ | ⟨-, -, _, _, -, -, rfl, -⟩ <;> exact on
  | measured host remote time oldest trips rows found route whole well fine finds minus remembers
      tables₁ run =>
    obtain ⟨t₂, after, c, edns, gone, kept⟩ := use_ok lawful tables₁ here asked from_ apart run
    have way := way whole well fine finds
    exact ⟨_, _, t₂, after, c, uncut whole, fun _ on => edns.trans on,
      fun bad => gone (way.1 bad), fun bad => kept (mt way.2 bad), some time,
      fun s is_ => .inl ⟨place.val, a.sent.val, rfl, by simp [asked], by simp at is_; omega⟩,
      host, remote, route, remembers⟩
  | read key found route whole well fine finds run =>
    obtain ⟨t₂, after, c, edns, gone, kept⟩ := use_ok lawful tables here asked from_ apart run
    have way := way whole well fine finds
    exact ⟨r, t, t₂, after, c, uncut whole, fun _ on => edns.trans on,
      fun bad => gone (way.1 bad), fun bad => kept (mt way.2 bad), none, unmeasured, rfl⟩

end DnsResolver
