import Dns.Facts.DecodedNames
import DnsEngine.Lemmas.Resolver.Read

/-! # The rows of a message that was read, against its records -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation
open DnsMessage (Spells)

set_option autoImplicit false

namespace DnsResolver

/-- The octets `o` spell the valid name `n` at `place`. -/
def NameAt (o : Slice U8) (place : U16) (n : Dns.Name) : Prop :=
  n.Valid ∧ ∃ k, Spells wire(o.val) k place.val n

/-- `row` is the record `a`: its type, its class, where its owner's name is, and for a
CNAME where the name it leads to is. -/
structure IsRecord (o : Slice U8) (row : message.RecordAt) (a : Dns.RR) : Prop where
  kind : row.kind.val = a.type.val
  «class» : row.class.val = a.rclass.val
  owner : NameAt o row.name_at a.name
  target : a.type.val = Dns.RRType.cname →
    ∃ target, a.rdata = .cname target ∧ NameAt o row.data_start target

/-- `row` is the additional record `a`, as far as the RCODE needs it: whether it is the OPT
record, and then its extended RCODE (RFC 6891 6.1.3). -/
def IsAdditional (row : message.RecordAt) : Dns.AdditionalRecord → Prop
  | .rr _ => row.kind.val ≠ Dns.RRType.opt
  | .opt opt => row.kind.val = Dns.RRType.opt ∧ row.ttl_s.val / 2 ^ 24 = opt.extendedRcode.val

/-- The octets spell the names of a record where its row says. -/
theorem row_is {octets : Slice U8} {part : fictionet_proto_dns.dns_message.Section}
    {event : fictionet_proto_dns.dns_message.Record} {a : Dns.RR} (most : octets.val.length ≤ 65535)
    (valid : a.name.Valid ∧ ∀ n ∈ Dns.DecodedNames.rdataNames a.rdata, n.Valid)
    (one : DnsMessage.RecordsMatch octets part [.Record part event] [.rr a]) :
    IsRecord octets (DnsEffect.Message.rowOf event) a := by
  obtain ⟨-, -, kind, «class», -, located, -⟩ := one
  have at_ : ∀ {place : Usize} {n : Dns.Name}, n.Valid → (∃ k, Spells wire(octets.val) k place.val n) →
      NameAt octets (UScalar.cast .U16 place) n := by
    rintro place n valid ⟨k, spells⟩
    have before := spells.starts
    rw [List.length_map] at before
    refine ⟨valid, k, ?_⟩
    rwa [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp; omega)]
  refine ⟨kind, «class», at_ valid.1 located.owner, fun cname => ?_⟩
  obtain ⟨table, table', placed, data⟩ := located.data
  simp only [cname, show Dns.rdataFormat Dns.RRType.cname a.rclass.val = .cname from rfl,
    Dns.decodeRData, Bind.bind, Except.bind] at data
  split at data
  · cases data
  rename_i named
  obtain ⟨-, -, spells, -⟩ :=
    DnsMessage.decodeName_placed placed (by simpa using located.within) named
  split at data
  · cases data
  obtain ⟨is_, -⟩ := Prod.mk.inj (Except.ok.inj data)
  exact ⟨_, is_.symm, at_ (valid.2 _ (by simp [← is_, Dns.DecodedNames.rdataNames])) spells⟩

/-- A message that was read keeps its octets, and its table holds one row for each record,
section by section and in their order. -/
theorem read_rows {octets : Slice U8} {msg : message.Message} {m : Dns.Message}
    (read : ReadFrom octets msg m) :
    msg.octets = octets ∧ octets.val.length ≤ 65535 ∧
    ∃ answers authorities additionals left,
      msg.records.val = answers ++ authorities ++ additionals ++ left ∧
      answers.length = msg.answers.val ∧ authorities.length = msg.authorities.val ∧
      additionals.length = msg.additionals.val ∧
      List.Forall₂ (IsRecord octets) answers m.answer ∧
      List.Forall₂ (IsRecord octets) authorities m.authority ∧
      List.Forall₂ IsAdditional additionals m.additional := by
  obtain ⟨rfl, -, most, ⟨answers, authorities, additionals, left, table, isAnswers, isAuthorities,
    isAdditionals, answer, authority, additional⟩, -⟩ := read.holds
  have valid := (Dns.DecodedNames.decode_names read.2).2
  refine ⟨rfl, most, answers.map _, authorities.map _, additionals.map _, left, by simpa using table,
    by simpa, by simpa, by simpa, ?_, ?_, ?_⟩
  · exact answer.rows fun _ a mem => row_is most (valid a (by simp [Dns.Message.records, mem]))
  · exact authority.rows fun _ a mem => row_is most (valid a (by simp [Dns.Message.records, mem]))
  · refine Section.rows (of := id) (by simpa using additional) fun event a _ one => ?_
    cases a with
    | rr a =>
      obtain ⟨-, plain, -⟩ := one
      exact fun same => plain (UScalar.eq_of_val_eq same)
    | opt opt =>
      obtain ⟨-, -, kind, -, code, -⟩ := one
      refine ⟨by simp [DnsEffect.Message.rowOf, kind, Dns.RRType.opt], ?_⟩
      have := event.ttl.hBounds
      simp only [UScalarTy.numBits] at this
      simp only [DnsEffect.Message.rowOf, ← code]
      omega

end DnsResolver
