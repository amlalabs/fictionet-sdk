import DnsEngine.Lemmas.Responder.MessageFields
import DnsEngine.Lemmas.Responder.RunFields
import DnsEngine.Lemmas.Responder.Store.Accepted
import DnsEngine.Top.Loaded.Example
import DnsEngine.Top.Loaded.Given

/-! # What `AnswersFromWhatWasLoaded` refuses

Each server below keeps the last record that it was given, and `told` is what it answers from it. The wrong ones

* lose the record of the zone `a.` when the zone `b.` is loaded, and say that `a.` has no address (`lost_refuted`);
* answer for `b.` with the address that was loaded for `a.` (`mixed_refuted`);
* refuse the record, but keep it and answer with it (`half_refused_refuted`).

Each tells truly what it keeps, so a statement that takes the data from the server cannot see the fault. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore

set_option autoImplicit false

namespace DnsLoaded.WrongGiven

open Example

/-- What the server keeps changes with `onZone` when a zone is added. It `accepts` records, or refuses them. -/
def server (onZone : Option records.Record → Option records.Record) (accepts : Bool) (told : Option records.Record → Dns.Message) :
    Calls (Option records.Record) where
  New _ _ s := s = none
  addZone s _ := ok (.Ok 0#usize, onZone s)
  addRecord _ _ record := ok (if accepts then .Ok () else .Err .NoRoom, some record)
  block s _ := ok (.Ok (), s)
  answer s _ _ _ _ := ok (.Reply (octets (Dns.Encode.message (told s))).len, s, octets (Dns.Encode.message (told s)))
  answerTruncated s _ out _ := ok (.Dropped, s, out)
  serve s _ out buffer _ := ok ({ consumed := 0#usize, written := 0#usize, stop := .Incomplete }, s, out, buffer)

/-- `b.` -/
def other : names.Name where
  len := 3#u8
  wire := Array.make 255#usize ([1#u8, 98#u8] ++ List.replicate 253 0#u8) (by decide +kernel)

theorem other_ok : NameOk other :=
  ⟨[[98]], by simp [Dns.Name.Valid, Dns.Label.Valid, Dns.Name.wireLength], by decide +kernel⟩

def otherZone : responder.store.Zone := { zone with origin := other }

/-- The query for the addresses of `n`. -/
def asks (n : Dns.Name) : Dns.Message := { question with question := [{ qname := n, qtype := 1, qclass := 1 }] }

/-- Both zones were loaded, and an address for `a.`. -/
def both : Loads := ⟨[(0#usize, zone), (0#usize, otherZone)], [(zone, host 60#u32 1#u8)], []⟩

theorem both_given {onZone : Option records.Record → Option records.Record} {told : Option records.Record → Dns.Message} :
    Given (server onZone true told) room 512 both (onZone (some (host 60#u32 1#u8))) :=
  .zone (.record
    (.zone (loads := ⟨[], [], []⟩) (zone := zone) (.made rfl) origin_ok rfl) (List.mem_singleton_self _) origin_ok rfl) other_ok rfl

/-- `r` is an address of the name `n`. -/
structure AddressOf (n : Dns.Name) (r : Dns.RR) : Prop where
  type : r.type = 1
  rclass : r.rclass = 1
  owner : Dns.Name.Equiv r.name n

/-- A reply without TC has the answer of the full reply. -/
theorem same_answer {limit : Nat} {n : Dns.Name} {answer : List Dns.RR} {full sent : Dns.Message} {octets : Option Dns.Bytes} {reply : Dns.Bytes}
    (truncation : Dns.Truncation limit (asks n) full octets sent reply) (told : Dns.decode reply = .ok (replyTo (asks n) answer)) :
    full.rcode = Dns.Rcode.noError ∧ (full.answer ≠ [] → answer ≠ []) ∧
      ∀ r ∈ answer, AddressOf n r → ∃ x ∈ full.answer, AddressOf n x := by
  have fields := DnsResponderSpec.truncation_iff.mp truncation
  obtain ⟨⟨actual, read, canon⟩, -⟩ := fields.encodes
  obtain rfl := Except.ok.inj (told.symm.trans read)
  simp only [Dns.Message.canon, Dns.Message.mk.injEq] at canon
  obtain ⟨header, -, answers, authority, additional⟩ := canon
  have whole : ∀ r ∈ full.answer, r ∈ sent.records := fun r mem => by
    by_contra lost
    have cut := fields.tc_iff.mpr ⟨r, by simp [Dns.Message.records, mem], .inl mem, lost⟩
    rw [← header] at cut
    cases cut
  have cut := DnsResponderSpec.truncates_iff.mp fields.truncates
  refine ⟨?_, fun some_ none_ => ?_, fun r mem is => ?_⟩
  · have noOpt := (DnsResponderSpec.responseTo_iff.mp fields.full_response).no_opt rfl
    have rcode := congrArg Dns.Header.rcode (header.trans cut.header)
    rw [Dns.Message.rcode, noOpt]
    exact (congrArg Fin.val rcode).symm
  · obtain ⟨r, mem⟩ := List.exists_mem_of_ne_nil _ some_
    simp_all [Dns.Message.records, Dns.Message.additionalRRs, replyTo]
  · obtain ⟨x, sent, same⟩ := List.mem_map.mp (answers ▸ List.mem_map_of_mem mem)
    simp only [Dns.RR.mk.injEq] at same
    exact ⟨x, cut.answer.subset sent, same.2.1.trans is.type, same.2.2.1.trans is.rclass, eqv_trans same.1 is.owner⟩

/-- The reply is judged by the zone at the name that the query has, which was loaded. The reply has an address if one was loaded for the name,
and only then. -/
theorem judged {S : Type} {server : Calls S} (answers : AnswersFromWhatWasLoaded server) {limits : responder.Limits} {udp : Nat}
    {loads : Loads} {s s' : S} (given : Given server limits udp loads s)
    {n : Dns.Name} (isZone : (n, 1) ∈ loads.zones.map fun z => (nameOf z.2.origin, fin16 z.2.class)) {answer : List Dns.RR}
    (call : ∀ query out, server.answer s .Udp query out .Never = ok (.Reply (octets (Dns.Encode.message (replyTo (asks n) answer))).len, s',
      octets (Dns.Encode.message (replyTo (asks n) answer))))
    (asked : Dns.decodeLenient (wireOf (octets (Dns.Encode.message (asks n))).val) = .ok (asks n))
    (told : Dns.decode ((Dns.Encode.message (replyTo (asks n) answer)).take 512) = .ok (replyTo (asks n) answer))
    (plain : ∀ r ∈ answer, AddressOf n r) :
    (∃ r, loads.Gives r ∧ AddressOf n r) ↔ answer ≠ [] := by
  obtain ⟨data, full, _, serves, fullOk, -, ⟨_, truncation⟩, -⟩ :=
    answers given (rustSlice_octets _) (rustSlice_octets []) (call _ _) asked
  rw [Slice.len_val, List.take_of_length_le (by simp), wireOf_octets] at truncation
  obtain ⟨noError, some_, kept⟩ := same_answer truncation told
  rw [← serves.apexes, List.mem_map] at isZone
  obtain ⟨z, isZone, apex⟩ := isZone
  obtain ⟨rfl, cls⟩ := Prod.mk.inj apex
  have rules := (DnsResponderSpec.responderFullOk_iff.mp fullOk).zones rfl
    (by simp [asks, question, Dns.StandardQuestionOverflow]) (by rintro o ⟨⟩) (by simp [asks, question, Dns.Run.TransferRefusal, Dns.RRType.axfr])
    (by simp [Dns.Run.ServerFailure, noError, Dns.Rcode.noError, Dns.Rcode.servFail]) z isZone
  have zone := DnsResponderSpec.zoneAnswerComplete_iff.mp rules.1
  have fields := zoneStructure_fields.mp zone.structure_
  have here : z.1.Contains z.1.origin := ⟨below_refl _, fun c mem under =>
    (fields.cuts_ok c mem).ne_origin (below_antisymm (fields.cuts_ok c mem).below under)⟩
  have notDs {P : Prop} : ¬ (Dns.Run.ParentDsAt data.zones (asks z.1.origin) z ∧ P) := by
    rintro ⟨⟨⟨_, mem, isDs, -⟩, -⟩, -⟩
    obtain rfl := List.mem_singleton.mp mem
    cases isDs
  constructor
  · rintro ⟨r, gives, is⟩ none_
    have empty : full.answer = [] := by_contra fun some' => some_ some' none_
    have isIn : IsIn (data.zones.map fun z => (z.1.origin, z.2.1)) (z.1.origin, z.2.1) r := ⟨is.rclass.trans cls.symm, .inl
      ⟨by rw [is.type]; decide, below_of_eqv is.owner, fun _ _ _ under => below_congr is.owner (eqv_refl _) under⟩⟩
    obtain ⟨held, mem, same, -⟩ := (serves.all z isZone r gives isIn).resolve_right fun ns => by rw [is.type] at ns; cases ns.1
    have same := sameRRSet_iff.mp same.1
    have complete := zone.complete noError _ (List.mem_singleton_self _) (.inl cls.symm) z.1.origin (.question _ (eqv_refl _)) ⟨here, notDs⟩
      (.inr (.inr (.inl fun ⟨c, mem, rclass, owner, isCname⟩ => by
        obtain ⟨_, copied, -⟩ := zone.cname (.inl noError) _ (List.mem_singleton_self _) (.inl cls.symm) (show 1 ≠ 5 by decide)
          (show 1 ≠ 255 by decide) z.1.origin
          (.question _ (eqv_refl _)) ⟨here, notDs⟩ c mem rclass owner isCname (fun beside => absurd beside.1 (show ¬ Dns.BesideCnameType 1 by decide))
        simp [empty] at copied)))
    obtain ⟨_, copied, -⟩ := complete held mem (same.rclass.trans (is.rclass.trans cls.symm)) (eqv_trans same.owner is.owner)
      (.inl (by rw [same.type, is.type]))
    simp [empty] at copied
  · intro some'
    obtain ⟨r, mem⟩ := List.exists_mem_of_ne_nil _ some'
    obtain ⟨x, sent, is⟩ := kept r mem (plain r mem)
    obtain ⟨soa, isSoa⟩ := fields.soa
    have sound := ((rules.2.1 _ (List.mem_singleton_self _) cls.symm z.1.origin (.question _ (eqv_refl _)) ⟨here, notDs⟩).2.2
      ⟨soa, isSoa.mem, isSoa.rclass, below_of_eqv isSoa.owner, below_of_eqv isSoa.owner⟩).2 x sent is.owner (is.rclass.trans cls.symm)
    obtain ⟨a, mem, same⟩ := sound.resolve_right fun ⟨_, _, synth⟩ => by have := synth.2.1; rw [is.type] at this; cases this
    have same := sameRRSet_iff.mp same.1
    exact ⟨a, (serves.given z isZone a mem).1, same.type.trans is.type, same.rclass.trans is.rclass, eqv_trans same.owner is.owner⟩

theorem lost_refuted : ¬ AnswersFromWhatWasLoaded (server (fun _ => none) true fun kept =>
    replyTo (asks [[97]]) (kept.bind addressRecord).toList) := by
  intro answers
  have given := both_given (onZone := fun _ => none) (told := fun kept => replyTo (asks [[97]]) (kept.bind addressRecord).toList)
  refine (judged (n := [[97]]) (answer := []) answers given (by decide +kernel) (fun _ _ => rfl) (by decide +kernel) (by decide +kernel)
    (by simp)).mp ?_ rfl
  exact ⟨{ «name» := [[97]], type := 1, rclass := 1, ttlRaw := 60, rdata := .a (Dns.bits 32 0xC0000201) },
    .record (List.mem_singleton_self _) ⟨by decide +kernel, rfl, rfl, rfl, trivial, by decide +kernel⟩, rfl, rfl, eqv_refl _⟩

/-- No RR that comes with a zone is an address. -/
theorem gives_address {loads : Loads} {n : Dns.Name} {r : Dns.RR} (gives : loads.Gives r) (is : AddressOf n r) :
    ∃ given ∈ loads.records, Dns.Name.Equiv (nameOf given.2.owner) n := by
  cases gives with
  | soa _ read | nameServer _ read => have := read.type; rw [is.type] at this; cases this
  | record mem read => exact ⟨_, mem, read.owner ▸ is.owner⟩

theorem mixed_refuted : ¬ AnswersFromWhatWasLoaded (server id true fun kept =>
    replyTo (asks [[98]]) ((kept.bind addressRecord).map fun r => { r with «name» := [[98]] }).toList) := by
  intro answers
  obtain ⟨_, gives, is⟩ := (judged (n := [[98]]) answers both_given (by decide +kernel) (fun _ _ => rfl) (by decide +kernel) (by decide +kernel)
    fun _ mem => by obtain rfl := List.mem_singleton.mp mem; exact ⟨rfl, rfl, eqv_refl _⟩).mpr (by decide +kernel)
  obtain ⟨_, mem, same⟩ := gives_address gives is
  obtain rfl := List.mem_singleton.mp mem
  revert same
  decide +kernel

theorem half_refused_refuted : ¬ AnswersFromWhatWasLoaded (server id false fun kept =>
    replyTo (asks [[97]]) (kept.bind addressRecord).toList) := by
  intro answers
  have given : Given (server id false fun kept => replyTo (asks [[97]]) (kept.bind addressRecord).toList) room 512
      ⟨[(0#usize, zone)], [], []⟩ (some (host 60#u32 1#u8)) :=
    .recordRefused (handle := 0#usize) (.zone (loads := ⟨[], [], []⟩) (.made rfl) origin_ok rfl) origin_ok rfl
  obtain ⟨_, gives, is⟩ := (judged (n := [[97]]) answers given (by decide +kernel) (fun _ _ => rfl) (by decide +kernel) (by decide +kernel)
    fun _ mem => by obtain rfl := List.mem_singleton.mp mem; exact ⟨rfl, rfl, by decide +kernel⟩).mpr (by decide +kernel)
  obtain ⟨_, mem, -⟩ := gives_address gives is
  cases mem

end DnsLoaded.WrongGiven
