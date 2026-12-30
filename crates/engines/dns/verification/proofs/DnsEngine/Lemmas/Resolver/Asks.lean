import DnsEngine.Effect.Names.SameOctets
import DnsEngine.Lemmas.Resolver.Endpoint
import DnsEngine.Lemmas.Resolver.Header
import DnsEngine.Lemmas.Resolver.Spelled

/-! # The one question of a reply -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

/-- Where the one question of a read message is: its name at `question_at`, and its type and
class before `question_end` (RFC 1035 4.1.2). -/
private theorem question_octets {octets : Slice U8} {msg : message.Message} {m : Dns.Message}
    (read : ReadFrom octets msg m) {q : Dns.Question} (one : m.question = [q]) :
    (∃ k, DnsMessage.Spells wire(msg.octets.val) k msg.question_at.val q.qname) ∧
    ∃ stop, msg.question_end.val = stop + 4 ∧ stop + 4 ≤ msg.octets.val.length ∧
      q.qtype = Dns.bits 16 (Dns.be16 wire(msg.octets.val) stop) ∧
      q.qclass = Dns.bits 16 (Dns.be16 wire(msg.octets.val) (stop + 2)) := by
  obtain ⟨rfl, -, -, -, asked, each, place⟩ := read.holds
  rw [one] at each
  obtain ⟨⟩ | ⟨is_, ⟨⟩⟩ := each
  obtain ⟨start, stop⟩ := place _ rfl
  obtain ⟨-, -, -, within, ⟨table, table', placed, decoded⟩, -⟩ := is_
  simp only [Dns.decodeQuestion, Bind.bind, Except.bind] at decoded
  split at decoded
  · cases decoded
  rename_i named
  obtain ⟨-, -, spells, -⟩ := DnsMessage.decodeName_placed placed (Nat.le_refl _) named
  split at decoded
  · cases decoded
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at decoded
  obtain ⟨rfl, ends, -⟩ := decoded
  exact ⟨start ▸ spells, _, stop, within, by rw [Nat.add_right_cancel ends],
    by rw [Nat.add_right_cancel ends]⟩

/-- `asks` tells whether the one question of a reply is `asked`, the letters of its name in
the same case. -/
theorem asks_ok {octets : Slice U8} {msg : message.Message} {m : Dns.Message}
    (read : ReadFrom octets msg m) {q : Dns.Question} (one : m.question = [q]) (asked : Question) :
    ∃ b, message.Message.asks msg asked = ok b ∧
      (b = true ↔ Dns.Name.flat q.qname = DnsQueryWire.nameOf asked ∧
        q.qtype = DnsQueryWire.u16Fin asked.qtype ∧
        q.qclass = DnsQueryWire.u16Fin asked.qclass) := by
  obtain ⟨⟨_, spells⟩, stop, isStop, within, isType, isClass⟩ := question_octets read one
  have most : msg.octets.length ≤ 65535 := read.holds.same ▸ read.holds.most
  have valid : q.qname.Valid := (Dns.DecodedNames.decode_names read.2).1 q (by simp [one])
  obtain ⟨nm, named, is_⟩ := name_at_spelled valid most spells
  obtain ⟨first, minus, atFirst⟩ := ok_of_spec
    (Usize.sub_spec (x := msg.question_end) (y := 4#usize) (by scalar_tac))
  obtain ⟨second, minus', atSecond⟩ := ok_of_spec
    (Usize.sub_spec (x := msg.question_end) (y := 2#usize) (by scalar_tac))
  have atFirst : first.val = stop := by scalar_tac
  have atSecond : second.val = stop + 2 := by scalar_tac
  obtain ⟨kind, readKind, isKind⟩ := be16_reads (octets := msg.octets) (at_ := first) (by omega)
  obtain ⟨«class», readClass, isClass'⟩ :=
    be16_reads (octets := msg.octets) (at_ := second) (by omega)
  have field : ∀ {v w : U16} {n : Nat}, v.val = n →
      (Dns.bits 16 n = DnsQueryWire.u16Fin w ↔ v = w) := by
    rintro v w _ rfl
    simp [Dns.bits, DnsQueryWire.u16Fin, Fin.ext_iff, UScalar.eq_equiv]
  rw [isType, isClass, field (atFirst ▸ isKind), field (atSecond ▸ isClass')]
  unfold message.Message.asks
  rw [ite_eq_right (by scalar_tac)]
  simp only [minus, minus', readKind, readClass, bind_ok]
  split
  · rename_i differ
    refine ⟨false, rfl, iff_of_false nofun fun ⟨_, sameKind, sameClass⟩ => ?_⟩
    simp [sameKind, sameClass] at differ
  · rename_i same
    simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, not_or, not_not] at same
    simp only [named, bind_ok]
    obtain ⟨b, run, -⟩ := ok_of_spec (DnsEffect.Names.same_octets_returns nm asked.name)
    refine ⟨b, run, ?_⟩
    rw [DnsEffect.Names.same_octets_iff run, ← DnsEngineConfig.wire_inj, ← is_.flat,
      DnsEffect.Names.nameBytes_val]
    exact (and_iff_left same).symm

end DnsResolver
