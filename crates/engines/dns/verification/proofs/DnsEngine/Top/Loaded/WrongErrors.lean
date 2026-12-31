import DnsEngine.Lemmas.Responder.MessageFields
import DnsEngine.Lemmas.Responder.Store.Accepted
import DnsEngine.Lemmas.Responder.Store.Cuts
import DnsEngine.Lemmas.Responder.Store.SameFlat
import DnsEngine.Top.Loaded.Example
import DnsEngine.Top.Loaded.OutOfRoom

/-! # Servers that refuse, or fail, without a reason

The program loads the zone `a.`, with room for one record in a reply, and asks for the addresses of `a.` All that the query leads to is the SOA
(`leads_to_one`). A server that refuses it (`refusing_refuted`, `refusing_refuted_for_room`), or fails (`failing_refuted`), has no reason. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsEffect.Responder.Store

set_option autoImplicit false

namespace DnsLoaded.WrongErrors

open Example

/-- The reply with this RCODE and nothing else. -/
def empty (code : Fin (2 ^ 4)) : Dns.Message :=
  let reply := replyTo question []
  { reply with header := { reply.header with aa := false, rcode := code } }

/-- It takes every load, and gives every query the same reply. -/
def server (code : Fin (2 ^ 4)) : Calls Unit where
  New _ _ _ := True
  addZone _ _ := ok (.Ok 0#usize, ())
  addRecord _ _ _ := ok (.Ok (), ())
  block _ _ := ok (.Ok (), ())
  answer _ _ _ _ _ := ok (.Reply (octets (Dns.Encode.message (empty code))).len, (), octets (Dns.Encode.message (empty code)))
  answerTruncated _ _ out _ := ok (.Dropped, (), out)
  serve _ _ out buffer _ := ok ({ consumed := 0#usize, written := 0#usize, stop := .Incomplete }, (), out, buffer)

/-- What the program loaded. -/
def loads : Loads := ⟨[(0#usize, zone)], [], []⟩

theorem loaded (code : Fin (2 ^ 4)) : Given (server code) room 512 loads () := .zone (loads := ⟨[], [], []⟩) (s := ()) (.made trivial) origin_ok rfl

/-- The program reads the RCODE that was sent. -/
theorem read_code {code : Fin (2 ^ 4)} (isCode : code = 2 ∨ code = 5) {data : Dns.Run.ServedData} {full reply : Dns.Message}
    (allowed : Allowed (authority data 512) .udp question full reply
      (wireOf ((octets (Dns.Encode.message (empty code))).val.take (octets (Dns.Encode.message (empty code))).len.val))) :
    reply.rcode = code.val := by
  obtain ⟨_, truncation⟩ := allowed.cut
  rw [Slice.len_val, List.take_of_length_le (by simp), wireOf_octets] at truncation
  obtain ⟨actual, read, canon⟩ := (DnsResponderSpec.truncation_iff.mp truncation).encodes.1
  have sent : Dns.decode ((Dns.Encode.message (empty code)).take 512) = .ok (empty code) := by rcases isCode with rfl | rfl <;> decide +kernel
  obtain rfl : empty code = actual := Except.ok.inj (sent.symm.trans read)
  simp only [Dns.Message.canon, Dns.Message.mk.injEq] at canon
  obtain ⟨header, -, -, -, additional⟩ := canon
  have none_ : reply.additional = [] := List.map_eq_nil_iff.mp additional.symm
  rw [Dns.Message.rcode, Dns.Message.opt?, none_, ← header]
  rcases isCode with rfl | rfl <;> rfl

/-- The server gives what the query asks for. -/
theorem given {qn : Dns.Question} (isQuestion : qn ∈ question.question) : ¬ NotGiven loads qn := by
  obtain rfl := List.mem_singleton.mp isQuestion
  rintro (type | rclass | none)
  · revert type; decide
  · cases rclass
  · exact none _ (List.mem_singleton_self _) rfl (by decide +kernel)

theorem refusing_refuted : ¬ ErrsForAReason (server 5) := fun errs =>
  have ⟨_, _, _, _, allowed, refused, _⟩ :=
    errs (loaded 5) (on := .Udp) (ask := .Never) (rustSlice_octets _) (rustSlice_octets []) rfl question_read
  have ⟨_, isQuestion, reason⟩ := refused (read_code (.inr rfl) allowed)
  given isQuestion reason

theorem refusing_refuted_for_room : ¬ ErrsForLoopOrRoom (server 5) := fun errs =>
  have ⟨_, _, _, _, allowed, refused, _⟩ :=
    errs (loaded 5) (on := .Udp) (ask := .Never) (rustSlice_octets _) (rustSlice_octets []) rfl question_read
  have ⟨_, isQuestion, reason⟩ := refused (read_code (.inr rfl) allowed)
  given isQuestion reason

/-! ## What the query leads to -/

/-- An RR of the zone is its SOA or its NS record. -/
theorem of_zone {data : Dns.Run.ServedData} (serves : Serves loads data) {z : HeldZone} (isZone : z ∈ data.zones) {x : Dns.RR} (mem : x ∈ z.2.2) :
    (∃ ttl, RecordRR 1 (nameOf origin) 6#u16 ttl (wireOf (soaOctets zone.soa)) x) ∨ x.type.val = 2 ∧ x.name = nameOf origin := by
  cases (serves.given z isZone x mem).1 with
  | soa mem is => obtain ⟨-, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem); exact .inl ⟨_, is⟩
  | nameServer mem is => obtain ⟨-, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem); exact .inr ⟨by rw [is.type]; rfl, is.owner⟩
  | record mem => cases mem

theorem type_of_zone {data : Dns.Run.ServedData} (serves : Serves loads data) {z : HeldZone} (isZone : z ∈ data.zones) {x : Dns.RR}
    (mem : x ∈ z.2.2) : x.type.val = 6 ∨ x.type.val = 2 :=
  (of_zone serves isZone mem).imp (fun ⟨_, is⟩ => by rw [is.type]; rfl) (·.1)

/-- The zone has no cut, as its NS record is at the origin. -/
theorem no_cut {data : Dns.Run.ServedData} (serves : Serves loads data) {z : HeldZone} (isZone : z ∈ data.zones) : z.1.cuts = [] := by
  rw [serves.cuts z isZone, List.eq_nil_iff_forall_not_mem]
  intro cut isCut
  obtain ⟨r, source⟩ := (cutsOf_source _ _).source cut isCut
  have at_ : (z.1.origin, z.2.1) ∈ loads.zones.map fun z => (nameOf z.2.origin, fin16 z.2.class) :=
    serves.apexes ▸ List.mem_map_of_mem isZone
  have origins : z.1.origin = nameOf origin := congrArg Prod.fst (List.mem_singleton.mp at_)
  rcases of_zone serves isZone source.mem with ⟨_, is⟩ | ⟨-, owner⟩
  · exact absurd source.ns (by rw [is.type]; decide)
  · exact source.ne_origin (owner.trans origins.symm ▸ rfl)

/-- The zone has no address, and no alias. -/
theorem no_answer {data : Dns.Run.ServedData} (serves : Serves loads data) {told : Dns.Message}
    (tells : OnlyTells (authority data 512) question told) : told.answer = [] := List.eq_nil_iff_forall_not_mem.mpr fun x mem => by
  obtain ⟨_, isQuestion, _, _, _, z, speaks, said⟩ := tells.answer x mem
  obtain rfl := List.mem_singleton.mp isQuestion
  have types {r : Dns.RR} (mem : r ∈ z.2.2) := type_of_zone serves speaks.isZone mem
  cases said with
  | own mem _ wanted => rcases types mem with type | type <;> exact absurd wanted (by rw [Wanted, type]; decide)
  | wildcard mem _ _ _ copy wanted =>
    rw [copy] at wanted
    rcases types mem with type | type <;> exact absurd wanted (by rw [Wanted, type]; decide)
  | dname mem type => rcases types mem with other | other <;> exact absurd (type.symm.trans other) (by decide)
  | synthesized mem made => rcases types mem with other | other <;> exact absurd (made.1.symm.trans other) (by decide)

/-- The query leads to the SOA and to nothing else. -/
theorem leads_to_one {data : Dns.Run.ServedData} (serves : Serves loads data) {told : Dns.Message}
    (tells : OnlyTells (authority data 512) question told) (once : (recordsOf told).Pairwise (¬ Dns.SameRR · ·)) :
    (recordsOf told).length ≤ 1 := by
  have authority_ : ∀ x ∈ told.authority, ∃ ttl, RecordRR 1 (nameOf origin) 6#u16 ttl (wireOf (soaOctets zone.soa)) x := fun x mem => by
    obtain ⟨_, _, _, _, _, said⟩ := tells.authority x mem
    cases said with
    | negative speaks mem type _ _ copy =>
      rcases of_zone serves speaks.isZone mem with ⟨_, is⟩ | ⟨other, -⟩
      · rw [copy]
        exact ⟨⟨_, _⟩, is.owner, is.type, is.rclass, rfl, is.fits, is.flat⟩
      · exact absurd (type.symm.trans other) (by decide)
    | referral isZone _ _ _ isCut => rw [no_cut serves isZone] at isCut; cases isCut
  have additional : told.additionalRRs = [] := List.eq_nil_iff_forall_not_mem.mpr fun x mem => by
    obtain ⟨z, isZone, isHeld⟩ := (serves.held x).mp (tells.additional x mem).1
    obtain ⟨-, _, _, _, _, _, _, _, type⟩ := tells.additional x mem
    rcases type_of_zone serves isZone isHeld with other | other <;> rcases type with type | ⟨-, type⟩ <;>
      exact absurd (type.symm.trans other) (by decide)
  simp only [recordsOf, no_answer serves tells, additional, List.nil_append, List.append_nil] at once ⊢
  match authority : told.authority with
  | [] | [_] => simp
  | a :: b :: _ =>
    rw [authority] at once authority_
    obtain ⟨_, isA⟩ := authority_ a (by simp)
    obtain ⟨_, isB⟩ := authority_ b (by simp)
    have rdata := flat_inj isA.fits isB.fits (isA.flat.symm.trans isB.flat)
    have type := isA.type.trans isB.type.symm
    have covered : a.covered = b.covered := by rw [Dns.RR.covered, Dns.RR.covered, type, rdata]
    have same : Dns.SameRR a b :=
      ⟨⟨congrArg _ (isA.owner.trans isB.owner.symm), isA.rclass.trans isB.rclass.symm, type, covered, fun _ => rdata⟩, congrArg _ rdata⟩
    exact absurd same ((List.pairwise_cons.mp once).1 b (by simp))

/-- With room for the one record that the query leads to, the server has no reason to fail. This stands on `OutOfRoom.leads` alone. -/
theorem failing_refuted : ¬ ErrsForLoopOrRoom (server 2) := fun errs => by
  obtain ⟨data, full, reply, serves, allowed, -, fails⟩ :=
    errs (loaded 2) (on := .Udp) (ask := .Never) (rustSlice_octets _) (rustSlice_octets []) rfl question_read
  rcases fails (read_code (.inl rfl) allowed) with loop | reason
  · refine no_loop (fun z isZone r mem => ?_) loop
    rcases type_of_zone serves isZone mem with is | is <;> rw [is] <;> decide
  · obtain ⟨_, tells, once, more⟩ := reason.leads
    exact absurd (leads_to_one serves tells once) (Nat.not_le.mpr more)

end DnsLoaded.WrongErrors
