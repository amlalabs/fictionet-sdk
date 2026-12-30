import DnsEngine.Lemmas.Resolver.OverRows
import DnsEngine.Lemmas.Resolver.ReadRows

/-! # The run of `Message::without_data` -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

/-- The section has a record of this type and class. -/
def Has (cls : Fin (2 ^ 16)) (kind : Nat) (records : List Dns.RR) : Prop :=
  ∃ a ∈ records, a.type.val = kind ∧ a.rclass = cls

open Classical in
/-- `without_data` goes by the SOA and the NS records of the class. -/
theorem without_data_eq {msg : message.Message} {nm : names.Name} {cls : U16} {followed : Bool}
    {authority : List Dns.RR} (count : msg.authorities.val = authority.length)
    (rows : ∀ (k : Nat) a, authority[k]? = some a → ∃ row,
      msg.records.val[msg.answers.val + k]? = some row ∧ IsRecord msg.octets row a)
    (fits : msg.answers.val + msg.authorities.val ≤ Usize.max) :
    message.Message.without_data msg nm cls followed = ok (
      if Has (DnsQueryWire.u16Fin cls) Dns.RRType.soa authority then .NoData
      else if followed then .LeadsTo nm
      else if Has (DnsQueryWire.u16Fin cls) Dns.RRType.ns authority then .Bizarre
      else .NoData) := by
  obtain ⟨last, isLast, value⟩ := ok_of_spec
    (UScalar.add_spec (x := msg.answers) (y := msg.authorities) (by scalar_tac))
  obtain ⟨⟨soa, servers⟩, run, isSoa, isServers⟩ :=
    over_rows (xs := authority) (first := msg.answers) (last := last) (s := (false, false))
      (loop := fun s => message.Message.without_data_loop msg.records msg.answers
        msg.authorities cls s.1 s.2)
      (Inv := fun seen s => (s.1 = true ↔ Has (DnsQueryWire.u16Fin cls) Dns.RRType.soa seen) ∧
        (s.2 = true ↔ Has (DnsQueryWire.u16Fin cls) Dns.RRType.ns seen))
      (by omega) (fun k a s i at_ place below inv => by
        obtain ⟨row, isRow, is_⟩ := rows k a at_
        have reads : Slice.index_usize msg.records i = ok row :=
          (slice_index_iff _ _ _).2 (by simpa [place] using isRow)
        have sameClass : row.class = cls ↔ a.rclass = DnsQueryWire.u16Fin cls := by
          rw [UScalar.eq_equiv, is_.class, Fin.ext_iff]; rfl
        have more : ∀ kind, Has (DnsQueryWire.u16Fin cls) kind (authority.take k ++ [a]) ↔
            Has (DnsQueryWire.u16Fin cls) kind (authority.take k) ∨
              a.type.val = kind ∧ a.rclass = DnsQueryWire.u16Fin cls := fun kind => by
          simp [Has, or_and_right, exists_or]
        rw [message.Message.without_data_loop.eq_def]
        simp only [isLast, bind_ok, ite_eq_left (show i < last by scalar_tac), reads]
        by_cases same : row.class = cls
        · refine ⟨(s.1 || (row.kind = 6#u16), s.2 || (row.kind = 2#u16)), ?_, by simp [same]⟩
          simp [more, inv, ← is_.kind, sameClass.1 same, UScalar.eq_equiv,
            Dns.RRType.soa, Dns.RRType.ns]
        · refine ⟨s, ?_, by simp only [ite_eq_right same, bind_ok]; rfl⟩
          simpa [more, mt sameClass.2 same] using inv)
      (fun s i past => by
        rw [message.Message.without_data_loop.eq_def]
        simp only [isLast, bind_ok, ite_eq_right (show ¬ i < last by scalar_tac)])
      (by simp [Has])
  cases soa <;> cases servers <;> cases followed <;> simp_all [message.Message.without_data]

end DnsResolver
