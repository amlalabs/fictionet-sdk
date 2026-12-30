import DnsEngine.Lemmas.Resolver.Answers
import DnsEngine.Lemmas.Resolver.Matches
import DnsEngine.Top.Resolver.Answered
import DnsEngine.Top.Resolver.Wrong.Message
import DnsEngine.Top.Resolver.Wrong.Sample

/-! # Resolvers that take a reply they did not ask for

`FindsQuery` refuses a resolver that

* does not look at the ID of a reply on a connection (`any_id_refuted`);
* takes a reply over UDP for IPv6 addresses when it asked for IPv4 ones (`other_type_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver.Wrong

/-- A reply for the records of type `qtype` that `a.` has. -/
abbrev replyFor (id qtype : U16) : Dns.Message :=
  reply (DnsQueryWire.u16Fin id) false 0 [⟨[[97]], DnsQueryWire.u16Fin qtype, 1⟩]

/-- It answers the query of the sample exactly when it has its ID and its type. -/
private theorem answers_same {id id' qtype qtype' : U16} {route : fictionet_engine_dns.Route}
    {octets : Nat} (short : octets ≤ 512) :
    (∃ s, SentBy (row .Optional true qtype).question (query id route) s ∧
      Answers s (wayOf route) (replyFor id' qtype') octets) ↔ id' = id ∧ qtype' = qtype := by
  obtain ⟨cased, run, named⟩ := cased (qtype := qtype)
  have offered : octets ≤ offered ⟨id, DnsQueryWire.nameOf ⟨cased, qtype, 1#u16⟩, qtype, 1#u16,
      some 1232#u16⟩ (wayOf route) := by
    cases route <;> simp [DnsResolver.offered, wayOf] <;> omega
  constructor
  · rintro ⟨_, ⟨_, run', rfl⟩, answers⟩
    cases ok_inj (run'.symm.trans run)
    obtain ⟨-, -, same, -, ⟨none_, -⟩ | ⟨q, one, -, type_, -⟩⟩ := (answers_iff named).1 answers
    · cases none_
    · cases one
      exact ⟨UScalar.eq_of_val_eq (congrArg Fin.val same),
        UScalar.eq_of_val_eq (congrArg Fin.val type_)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, ⟨cased, run, rfl⟩, (answers_iff named).2
      ⟨rfl, rfl, rfl, offered, .inr ⟨_, rfl, named.symm, rfl, rfl⟩⟩⟩

/-- The engine finds the query with the ID and the type of a reply. -/
private theorem finds {id qtype : U16} {route : fictionet_engine_dns.Route} {octets : Slice U8}
    {msg : message.Message} (short : octets.val.length ≤ 512)
    (read : ReadFrom octets msg (replyFor id qtype)) : ∃ place, resolver.Resolver.answered sliceMemory
      (sample (row .Optional true qtype) (query id route)) route msg = ok (some place) := by
  obtain ⟨found, run, -⟩ := ok_of_spec (answered_returns
    (Sample.tables_of (sample (row .Optional true qtype) (query id route))) shape read route)
  have right := answered_rfc sliceMemory _ _ (Sample.tables_of _) route octets msg _ read
    (fun slot row' going => (going_is going).2 ▸ named) found run
  match found, right with
  | some place, _ => exact ⟨place, run⟩
  | none, none_ =>
    refine (none_ 0#usize _ (query id route) ⟨going, ?_, rfl, (answers_same short).2 ⟨rfl, rfl⟩⟩).elim
    rw [show (sample _ (query _ _)).settings = settings from rfl, attempts_are _ rfl]; simp

/-- So a resolver that finds its query for another reply is wrong. -/
private theorem same_of_finds {wrong : Sample → fictionet_engine_dns.Route → message.Message →
      Result (Option (Usize × Usize))} (meets : FindsQuery sliceMemory wrong)
    {id id' qtype : U16} {route : fictionet_engine_dns.Route} {octets : Slice U8}
    {msg : message.Message} (short : octets.val.length ≤ 512)
    (read : ReadFrom octets msg (replyFor id' qtype)) {place : Usize × Usize}
    (run : wrong (sample (row .Optional true) (query id route)) route msg = ok (some place)) :
    id' = id ∧ qtype = 1#u16 := by
  obtain ⟨_, _, ⟨there, member, -, answers⟩, -⟩ := meets _ _ (Sample.tables_of _) _ octets msg _ read
    (fun slot row' going => (going_is going).2 ▸ named) _ run
  obtain ⟨at_, rfl⟩ := going_is there
  rw [show (sample _ (query _ _)).settings = settings from rfl, at_, attempts_are _ rfl,
    List.mem_singleton] at member
  subst member
  exact (answers_same short).1 answers

/-- On a connection it does not look at the ID of a reply. -/
def anyId (r : Sample) (route : fictionet_engine_dns.Route) (msg : message.Message) :
    Result (Option (Usize × Usize)) :=
  match route with
  | .Udp _ _ => resolver.Resolver.answered sliceMemory r route msg
  | .Tcp _ => do
    let id ← message.Message.id msg
    resolver.Resolver.answered sliceMemory
      { r with attempts := each (fun a => { a with draw := { a.draw with id } }) r.attempts } route msg

theorem any_id_refuted : ¬ FindsQuery sliceMemory anyId := by
  intro meets
  obtain ⟨octets, msg, short, read⟩ : ∃ octets msg, octets.val.length ≤ 512 ∧
    ReadFrom octets msg (replyFor 31#u16 1#u16) := by
    refine reads ?_; decide +kernel
  obtain ⟨place, run⟩ := finds (route := .Tcp 1#u64) short read
  have wrong : anyId (sample (row .Optional true) (query 30#u16 (.Tcp 1#u64))) (.Tcp 1#u64) msg =
      ok (some place) := by
    obtain ⟨id, reads, is_⟩ := (counts_ok read).1
    obtain rfl : id = 31#u16 := UScalar.eq_of_val_eq (congrArg Fin.val is_).symm
    rw [anyId, reads, bind_ok, ← run]
    simp only [sample, each_table]; rfl
  exact absurd (same_of_finds meets short read wrong).1 (by simp)

/-- It looks for a query for IPv6 addresses, whatever it asked for. -/
def otherType (r : Sample) (route : fictionet_engine_dns.Route) (msg : message.Message) :
    Result (Option (Usize × Usize)) :=
  resolver.Resolver.answered sliceMemory { r with
    lookups := each (fun row => { row with question := { row.question with qtype := 28#u16 } })
      r.lookups } route msg

theorem other_type_refuted : ¬ FindsQuery sliceMemory otherType := by
  intro meets
  obtain ⟨octets, msg, short, read⟩ : ∃ octets msg, octets.val.length ≤ 512 ∧
    ReadFrom octets msg (replyFor 30#u16 28#u16) := by
    refine reads ?_; decide +kernel
  obtain ⟨place, run⟩ := finds (route := udp.route) short read
  have wrong : otherType (sample (row .Optional true) udp) udp.route msg = ok (some place) := by
    rw [otherType, ← run]
    simp only [sample, each_table]; rfl
  exact absurd (same_of_finds meets short read wrong).2 (by simp)

end DnsResolver.Wrong
