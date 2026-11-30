import Dns.Facts.Wire

section

/-!
# The uncompressed writer sends what `Encodes` allows

`Encodes m b` (in `DnsProtoSpec`) is what a sender may put on the wire for
`m`: octets that decode to `m` up to the case of names behind pointers,
whose literal labels keep the case the sender was given (RFC 1035 2.3.3,
RFC 3597 3: "the character case of domain names that are not subject to
compression MUST be preserved"), under the sender rules.

`encodes_message`: for every message within the RFCs' field limits
(`MessageFits`) that meets the sender rules (`SenderRules`), the octets
`Encode.message` writes are one such octet string. So `Encodes` is met by a
writer that does the work for every such message, not only for the octets
of one run.
-/

namespace Dns.Spelling

open Dns.Encode Dns.Wire

/-- A name written in full keeps the spelling of every label (RFC 1035 3.1:
a length octet, then the label's octets). -/
theorem literalSpelling_flat {msg : Bytes} :
    ∀ (n : Name), (∀ l ∈ n, Label.Valid l) → ∀ {p : Nat}, At msg p n.flat →
    n.literalSpelling msg p = true
  | [], _, p, h => by
    have h0 : octet msg (p + 0) = 0 := by
      rw [at_octet h (by simp [Name.flat])]
      rfl
    simp only [Nat.add_zero] at h0
    simp [Name.literalSpelling, h0]
  | l :: n, hv, p, h => by
    have hlv := hv l (List.mem_cons_self ..)
    obtain ⟨h1, hrest⟩ := at_append.mp (by rw [← flat_cons]; exact h)
    obtain ⟨hlen, hlab⟩ := at_cons.mp h1
    have hb : octet msg p = l.length := by
      have := at_octet hlen (i := 0) (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at this
      rw [this, toUInt8_toNat (by unfold Label.Valid at hlv; omega)]
    unfold Label.Valid at hlv
    have ih := literalSpelling_flat n (fun x hx => hv x (List.mem_cons_of_mem _ hx))
      (p := p + 1 + l.length) (by simp only [List.length_cons] at hrest; rwa [Nat.add_assoc, Nat.add_comm 1])
    simp only [Name.literalSpelling, hb, show ¬ (192 ≤ l.length) by omega, ↓reduceIte,
      at_slice hlab, beq_self_eq_true, Bool.true_and, ih]

/-- The names in RDATA the writer lays out keep their spelling. -/
theorem rdataSpelling_flat {msg : Bytes} {tbl : Table} {fmt : RDataFormat} {rd : RData}
    (hf : RData.Fits fmt rd) {s : Nat} (h : At msg s (flatRData rd)) :
    rd.literalSpelling msg tbl s (s + (flatRData rd).length) = true := by
  cases rd
  all_goals first
    | rfl
    | skip
  case ns n | md n | mf n | cname n | mb n | mg n | mr n | ptr n =>
    have hn : n.Valid := by cases fmt <;> simp only [RData.Fits] at hf <;> exact hf
    exact literalSpelling_flat n hn.1 h
  case mx pref n =>
    have hn : n.Valid := by cases fmt <;> simp only [RData.Fits] at hf <;> exact hf
    simp only [flatRData] at h
    obtain ⟨-, hx⟩ := at_append.mp h
    rw [length_beBytes] at hx
    exact literalSpelling_flat n hn.1 hx
  case minfo a c =>
    have hn : a.Valid ∧ c.Valid := by cases fmt <;> simp only [RData.Fits] at hf <;> exact hf
    simp only [flatRData] at h ⊢
    obtain ⟨ha, hc⟩ := at_append.mp h
    obtain ⟨t1, h1⟩ := decodeName_flat msg tbl hn.1 ha
      (limit := s + (a.flat ++ c.flat).length) (by simp)
    simp only [RData.literalSpelling, literalSpelling_flat a hn.1.1 ha, h1, Bool.true_and,
      literalSpelling_flat c hn.2.1 hc]
  case soa mn rn a b c d e =>
    have hn : mn.Valid ∧ rn.Valid := by cases fmt <;> simp only [RData.Fits] at hf <;> exact hf
    simp only [flatRData] at h ⊢
    obtain ⟨hmr, -⟩ := at_append.mp h
    obtain ⟨hm, hr⟩ := at_append.mp hmr
    obtain ⟨t1, h1⟩ := decodeName_flat msg tbl hn.1 hm
      (limit := s + (mn.flat ++ rn.flat ++ ([a, b, c, d, e].flatMap fun n => beBytes 4 n.val)).length)
      (by simp only [List.length_append]; omega)
    simp only [RData.literalSpelling, literalSpelling_flat mn hn.1.1 hm, h1, Bool.true_and]
    exact literalSpelling_flat rn hn.2.1 hr

theorem questionSpellings_enc (msg : Bytes) :
    ∀ (qs : List Question), (∀ q ∈ qs, q.qname.Valid) → ∀ (tbl : Table) {p : Nat},
    At msg p (qs.flatMap question) →
    ∃ tbl', questionSpellings msg qs tbl p = some (p + (qs.flatMap question).length, tbl')
  | [], _, tbl, p, _ => ⟨tbl, by simp [questionSpellings]⟩
  | q :: qs, hv, tbl, p, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := at_append.mp h
    have hq := hv q (List.mem_cons_self ..)
    obtain ⟨t1, dq⟩ := decodeQuestion_enc msg tbl hq h1
    obtain ⟨t2, hqs⟩ := questionSpellings_enc msg qs (fun x hx => hv x (List.mem_cons_of_mem _ hx))
      t1 h2
    refine ⟨t2, ?_⟩
    have hl : q.qname.literalSpelling msg p = true := by
      unfold question at h1
      exact literalSpelling_flat q.qname hq.1 (at_append.mp (at_append.mp h1).1).1
    simp only [questionSpellings, hl, ↓reduceIte, dq, hqs, List.flatMap_cons, List.length_append,
      Nat.add_assoc]

theorem recordSpellings_enc (msg : Bytes) :
    ∀ (as : List AdditionalRecord), (∀ a ∈ as, AddFits a) → ∀ (tbl : Table) {p : Nat},
    At msg p (as.flatMap additional) → recordSpellings msg as tbl p = true
  | [], _, tbl, p, _ => rfl
  | a :: as, hv, tbl, p, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := at_append.mp h
    have ha := hv a (List.mem_cons_self ..)
    obtain ⟨t1, dr⟩ := decodeRecord_enc msg false tbl ha h1
    have ih := recordSpellings_enc msg as (fun x hx => hv x (List.mem_cons_of_mem _ hx)) t1 h2
    cases a with
    | rr r =>
      obtain ⟨hn, -, hf, -⟩ := ha
      have hr : At msg p (rr r) := h1
      unfold rr at hr
      simp only at hr
      obtain ⟨h5, hdata⟩ := at_append.mp hr
      have hown : At msg p r.name.flat :=
        (at_append.mp (at_append.mp (at_append.mp (at_append.mp h5).1).1).1).1
      have hlen : p + (rr r).length ≤ msg.length := by
        have := at_length h1 (by simp [additional, rr, List.append_eq_nil_iff, Name.flat])
        simpa [additional] using this
      have hrl : (rr r).length = r.name.flat.length + 10 + (flatRData r.rdata).length := by
        simp [rr, length_beBytes]; omega
      obtain ⟨t2, dn⟩ := decodeName_flat msg tbl hn hown (limit := msg.length) (by omega)
      simp only [List.length_append, length_beBytes] at hdata
      have hdata' : At msg (p + r.name.flat.length + 10) (flatRData r.rdata) := by
        simpa [Nat.add_assoc] using hdata
      have hsp := rdataSpelling_flat (tbl := t2) hf hdata'
      have hend : p + (additional (.rr r)).length =
          p + r.name.flat.length + 10 + (flatRData r.rdata).length := by
        simp only [additional, hrl]; omega
      rw [hend] at dr ih
      simp only [recordSpellings, dr, dn, literalSpelling_flat r.name hn.1 hown, hsp, ih,
        Bool.true_and]
    | opt o =>
      have hroot : Name.flat ([] : Name) = [0] := rfl
      have hr : At msg p (opt o) := h1
      unfold opt at hr
      have h0 : At msg p (Name.flat []) := by
        rw [hroot]
        exact (at_append.mp (at_append.mp (at_append.mp (at_append.mp (at_append.mp hr).1).1).1).1).1
      have hlen : p + 1 ≤ msg.length := by
        have := at_length h0 (by simp [hroot])
        simpa [hroot] using this
      obtain ⟨t2, dn⟩ := decodeName_flat msg tbl (n := []) ⟨(fun _ h => nomatch h), by decide⟩
        h0 (limit := msg.length) (by rw [hroot]; simpa using hlen)
      simp only [recordSpellings, dr, dn, ih, Bool.true_and]

/-- The literal labels of what `Encode.message` writes keep the spelling of
the message (RFC 1035 2.3.3, 4.1.4; RFC 3597 3). -/
theorem literalSpelling_message {m : Message} (hm : MessageFits m) :
    m.literalSpelling (message m) = true := by
  obtain ⟨hq, han, hns, har, -, -⟩ := hm
  have hall : At (message m) 0 (header m.header m.question.length m.answer.length
      m.authority.length m.additional.length ++ m.question.flatMap question ++
      m.answer.flatMap rr ++ m.authority.flatMap rr ++ m.additional.flatMap additional) :=
    ⟨[], by rw [List.drop_zero, List.append_nil]; rfl⟩
  have hhl : (header m.header m.question.length m.answer.length m.authority.length
      m.additional.length).length = 12 := by simp [header, length_beBytes]
  rw [List.append_assoc, List.append_assoc, List.append_assoc] at hall
  obtain ⟨-, hrest⟩ := at_append.mp hall
  rw [hhl, Nat.zero_add] at hrest
  obtain ⟨hQ, hR⟩ := at_append.mp hrest
  obtain ⟨t1, dq⟩ := questionSpellings_enc (message m) m.question hq [] hQ
  have hR' : At (message m) (12 + (m.question.flatMap question).length)
      ((m.answer.map AdditionalRecord.rr ++ m.authority.map AdditionalRecord.rr ++
        m.additional).flatMap additional) := by
    rw [List.flatMap_append, List.flatMap_append, ← flatMap_rr, ← flatMap_rr, List.append_assoc]
    exact hR
  have hfits : ∀ a ∈ m.answer.map AdditionalRecord.rr ++ m.authority.map AdditionalRecord.rr ++
      m.additional, AddFits a := by
    intro a ha
    simp only [List.mem_append, List.mem_map] at ha
    rcases ha with (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ha
    · exact han r hr
    · exact hns r hr
    · exact har a ha
  simp only [Message.literalSpelling, dq]
  exact recordSpellings_enc (message m) _ hfits t1 hR'

/-- What `Encode.message` writes for a message within the RFCs' limits that
meets the sender rules is an encoding the spec allows (`Encodes`). -/
theorem encodes_message {m : Message} (hm : MessageFits m) (hs : SenderRules m) :
    Encodes m (message m) :=
  ⟨⟨m, decode_message false hm, rfl⟩, literalSpelling_message hm, hs⟩

end Dns.Spelling

end
