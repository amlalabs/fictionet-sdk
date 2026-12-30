import DnsEngine.Lemmas.Resolver.ReadRows
import DnsEngine.Lemmas.Resolver.Spelled

/-! # What a program reads of a reply -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

/-- The row `row` of `msg` tells the record `a`: its type, class and TTL, whether it
belongs to a name (without regard to case, RFC 1035 2.3.3), and the octets that its data
was decoded from. -/
def Tells (msg : message.Message) (row : message.RecordAt) (a : Dns.RR) : Prop :=
  row.kind.val = a.type.val ∧ row.class.val = a.rclass.val ∧ row.ttl_s.val = a.ttlRaw.val ∧
  (∀ (q : Question) (n : Dns.Name), n.Valid → DnsQueryWire.nameOf q = Dns.Name.flat n →
    ∃ same, message.Message.is_at msg row q.name = ok same ∧
      (same = true ↔ Dns.Name.Equiv a.name n)) ∧
  ∃ data start table table', message.Message.data msg row = ok data ∧
    data.val = (msg.octets.val.drop start).take data.val.length ∧
    Dns.decodeRData wire(msg.octets.val) true table (Dns.rdataFormat a.type.val a.rclass.val)
      start (start + data.val.length) = .ok (a.rdata, table')

/-- A place of a message keeps its value in sixteen bits. -/
private theorem place_kept {place : Usize} (small : place.val ≤ 65535) :
    (UScalar.cast .Usize (UScalar.cast .U16 place)).val = place.val := by
  have half : (UScalar.cast .U16 place).val = place.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp; omega)]
  scalar_tac

/-- The row of an answer tells that answer. -/
private theorem row_tells {msg : message.Message} {part : fictionet_proto_dns.dns_message.Section}
    {event : fictionet_proto_dns.dns_message.Record} {a : Dns.RR}
    (most : msg.octets.val.length ≤ 65535)
    (valid : a.name.Valid ∧ ∀ n ∈ Dns.DecodedNames.rdataNames a.rdata, n.Valid)
    (one : DnsMessage.RecordsMatch msg.octets part [.Record part event] [.rr a]) :
    Tells msg (DnsEffect.Message.rowOf event) a := by
  have is_ := row_is most valid one
  obtain ⟨-, -, kind, «class», ttl, located, -⟩ := one
  refine ⟨kind, «class», ttl, fun q n valid named =>
    is_at_eq most is_.owner ⟨valid, by rw [DnsEffect.Names.nameBytes_val]; exact named⟩, ?_⟩
  obtain ⟨table, table', -, data⟩ := located.data
  have ordered := located.ordered
  have within := located.within
  have start := place_kept (place := event.data.start) (by omega)
  have stop := place_kept (place := event.data.end) (by omega)
  obtain ⟨bytes, run, is_⟩ : ∃ bytes, message.Message.data msg (DnsEffect.Message.rowOf event) = ok bytes ∧
      bytes.val = (msg.octets.val.drop event.data.start.val).take
        (event.data.end.val - event.data.start.val) := by
    obtain ⟨bytes, run, is_, -⟩ := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      ⟨UScalar.cast .Usize (UScalar.cast .U16 event.data.start),
        UScalar.cast .Usize (UScalar.cast .U16 event.data.end)⟩ msg.octets
      (by rw [UScalar.le_equiv, start, stop]; exact ordered) (by rw [stop]; exact within))
    refine ⟨bytes, ?_, by rw [is_, start, stop]; rfl⟩
    simp only [message.Message.data, DnsEffect.Message.rowOf, lift, bind_ok]
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; scalar_tac)]
    exact run
  have length : bytes.val.length = event.data.end.val - event.data.start.val := by
    rw [is_, List.length_take, List.length_drop]; omega
  refine ⟨bytes, event.data.start.val, table, table', run, by rw [length, is_], ?_⟩
  rwa [length, Nat.add_sub_cancel' ordered]

/-- RFC 1035 4.1 and 4.2.2: `Message::read` takes exactly the octets that are one
message (`Dns.decodeLenient`, at most 65,535) with no more records than places, and names
what is wrong with others. The answers a program reads are those of the message. -/
theorem read_rfc (octets : Slice U8) (rows : Slice message.RecordAt) :
    ∃ r left, message.Message.read octets rows = ok (r, left) ∧
      match r with
      | .Err .Malformed => 65535 < octets.val.length ∨
          ∃ e, Dns.decodeLenient wire(octets.val) = .error e
      | .Err (.Records places) => places.val = rows.val.length ∧
          ∃ m, Dns.decodeLenient wire(octets.val) = .ok m ∧
            places.val < m.answer.length + m.authority.length + m.additional.length
      | .Ok msg => msg.octets = octets ∧ octets.val.length ≤ 65535 ∧
          ∃ m answers, Dns.decodeLenient wire(octets.val) = .ok m ∧
            message.Message.impl.answers msg = ok answers ∧
            List.Forall₂ (Tells msg) answers.val m.answer := by
  obtain ⟨r, left, run, meets⟩ := read_meets octets rows
  refine ⟨r, left, run, ?_⟩
  cases r with
  | Err error => cases error <;> exact meets
  | Ok msg =>
    obtain ⟨m, isM, rfl, -, most, ⟨answers, authorities, additionals, left, table, count, -, -,
      each, -, -⟩, -⟩ := meets
    have inside : msg.answers.val ≤ msg.records.val.length := by rw [table]; simp; omega
    have valid := (Dns.DecodedNames.decode_names isM).2
    obtain ⟨rows, run, is_, -⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := msg.answers } msg.records inside)
    refine ⟨rfl, most, m, rows, isM, run, ?_⟩
    have kept : rows.val = answers.map DnsEffect.Message.rowOf := by
      simp [is_, table, ← count]
    exact kept ▸ each.rows fun _ a mem =>
      row_tells most (valid a (by simp [Dns.Message.records, mem]))

end DnsResolver
