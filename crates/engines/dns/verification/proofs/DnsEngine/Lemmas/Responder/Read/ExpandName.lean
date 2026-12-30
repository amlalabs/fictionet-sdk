import DnsEngine.Lemmas.Responder.Echo

/-! # What `expand` writes is a name

`expand` copies a name out of a message, label by label. If it gives a length, the octets it wrote are a valid name written out in full
(RFC 1035 3.1), whatever the message is. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsEffect.Responder.Read

set_option autoImplicit false

namespace DnsResponderEcho

/-- A label that was copied stands after the octets that were there, with its length before it. -/
theorem copied_label {m : Slice U8} {here len total size : Usize} {st st1 : Slice U8} {tag : U8}
    (read : responder.names.octet m here = ok tag) (copy : Copy m 0#usize here len st tag total size true st1) :
    total.val = len.val + tag.val + 1 ∧ total.val ≤ 255 ∧
      ∃ label : Dns.Label, label.length = tag.val ∧ tag.val ≤ 63 ∧
        wireOf (st1.val.take total.val) = wireOf (st.val.take len.val) ++ tag.val.toUInt8 :: label := by
  cases copy with
  | run short sum within sized at_ copy =>
    cases (DnsEffect.Responder.Names.copy_effect _ _ _ _ _ _ _).mp copy with
    | copied inMessage inStage written =>
      rw [DnsEffect.Responder.Names.NAME_MAX_val] at within
      simp only [Slice.length] at inMessage inStage
      have start : here.val < m.val.length := by omega
      have isTag : (wireOf m.val)[here.val]'(by simpa [wireOf] using start) = tag.val.toUInt8 := by
        obtain ⟨tag', read', isOctet⟩ := names_octet m here
        rw [read, ok.injEq] at read'
        rw [← read'] at isOctet
        rw [isOctet, Dns.octet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [wireOf] using start)]
        simp
      have isDest : _ = len.val := at_.trans (Nat.zero_add _)
      refine ⟨sum, within, ((wireOf m.val).drop (here.val + 1)).take tag.val, ?_, short, ?_⟩
      · simp [wireOf]; omega
      · rw [written, DnsEffect.Responder.Names.copied, isDest, List.take_left' (by simp; omega), sized]
        simp only [wireOf, List.map_append, List.map_take, List.map_drop] at isTag ⊢
        rw [List.drop_eq_getElem_cons (by simpa using start), isTag, List.take_succ_cons]

/-- `expand` from `here`, after `len` octets, writes the labels of a name and the root after them. -/
theorem expand_labels {m : Slice U8} {here len hops : Usize} {st : Slice U8} {result : Option Usize × Slice U8}
    (run : Expand m 0#usize here len hops st result) :
    ∀ total, result.1 = some total → total.val ≤ 255 ∧ ∃ n : Dns.Name, (∀ l ∈ n, Dns.Label.Valid l) ∧
      total.val = len.val + n.flat.length ∧ wireOf (result.2.val.take total.val) = wireOf (st.val.take len.val) ++ n.flat := by
  induction run with
  | spent | forward | wide | long | unfit => exact nofun
  | back _ _ _ _ _ _ rest => exact rest
  | root _ read copy zero =>
    rintro total ⟨⟩
    subst zero
    obtain ⟨sum, most, label, isLength, -, octets⟩ := copied_label read copy
    obtain rfl := List.length_eq_zero_iff.mp isLength
    exact ⟨most, [], nofun, sum, octets⟩
  | label _ read copy nonzero _ _ _ rest =>
    intro total isTotal
    obtain ⟨sum, -, label, isLength, short, octets⟩ := copied_label read copy
    obtain ⟨most, n, valid, length, after⟩ := rest total isTotal
    have positive : 0 < label.length := isLength ▸ Nat.pos_of_ne_zero fun zero => nonzero (UScalar.eq_of_val_eq zero)
    refine ⟨most, label :: n, ?_, ?_, ?_⟩
    · intro l member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨positive, by omega⟩
      · exact valid l member
    · rw [length, sum, Dns.Wire.flat_cons, List.length_append, List.length_cons, isLength]
      omega
    · rw [after, octets, Dns.Wire.flat_cons, isLength, List.append_assoc]

/-- What `expand` writes to the front of the stage is a valid name in full, of the length that it gives. -/
theorem expand_name {m st st1 : Slice U8} {here total : Usize}
    (run : responder.read.expand m here st 0#usize = ok (some total, st1)) :
    ∃ n : Dns.Name, n.Valid ∧ total.val = n.flat.length ∧ wireOf (st1.val.take total.val) = n.flat := by
  obtain ⟨most, n, valid, length, octets⟩ := expand_labels ((expand_effect _ _ _ _ _).mp run).2 total rfl
  have length : total.val = n.flat.length := length.trans (Nat.zero_add _)
  exact ⟨n, ⟨valid, by rw [← Dns.Wire.length_flat, ← length]; exact most⟩, length, octets⟩

end DnsResponderEcho
