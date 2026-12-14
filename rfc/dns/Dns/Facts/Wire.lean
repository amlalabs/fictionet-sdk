import Dns.Facts.Wire.Core

section

namespace Dns.Wire
open Dns.Encode

/-! ## The header (RFC 1035 4.1.1) -/

theorem bit_le (b : Bool) : bit b ≤ 1 := by
  cases b <;> decide

theorem beq_bit {x : Nat} {b : Bool} (h : x % 2 = bit b) : (x % 2 == 1) = b := by
  cases b <;> simp [bit] at h <;> simp [h]

theorem decodeHeader_at {msg : Bytes} (h : Header) (qd an ns ar : Nat)
    (hall : At msg 0 (header h qd an ns ar)) : decodeHeader msg = h := by
  have hq := bit_le h.qr
  have ha := bit_le h.aa
  have ht := bit_le h.tc
  have hr := bit_le h.rd
  have hra := bit_le h.ra
  have ho := h.opcode.isLt
  have hz := h.z.isLt
  have hc := h.rcode.isLt
  have hid := h.id.isLt
  unfold header at hall
  obtain ⟨h1, -⟩ := at_append.mp hall
  obtain ⟨h1, -⟩ := at_append.mp h1
  obtain ⟨h1, -⟩ := at_append.mp h1
  obtain ⟨h1, -⟩ := at_append.mp h1
  obtain ⟨hidb, hflags⟩ := at_append.mp h1
  rw [length_beBytes] at hflags
  have vid : be16 msg 0 = h.id.val := at_be16 hidb hid
  have b2 : octet msg 2 =
      bit h.qr * 128 + h.opcode.val * 8 + bit h.aa * 4 + bit h.tc * 2 + bit h.rd := by
    have := at_octet hflags (i := 0) (by simp)
    simp only [Nat.zero_add, Nat.add_zero, List.getElem_cons_zero] at this
    rw [this, toUInt8_toNat (by omega)]
  have b3 : octet msg 3 =
      bit h.ra * 128 + h.z.val * 16 + h.rcode.val := by
    have := at_octet hflags (i := 1) (by simp)
    simp only [Nat.zero_add, Nat.reduceAdd, List.getElem_cons_succ, List.getElem_cons_zero] at this
    rw [this, toUInt8_toNat (by omega)]
  simp only [decodeHeader, b2, b3, vid, bits_val]
  have eqr : ((bit h.qr * 128 + h.opcode.val * 8 + bit h.aa * 4 + bit h.tc * 2 + bit h.rd) / 128 % 2
      == 1) = h.qr := beq_bit (by omega)
  have eaa : ((bit h.qr * 128 + h.opcode.val * 8 + bit h.aa * 4 + bit h.tc * 2 + bit h.rd) / 4 % 2
      == 1) = h.aa := beq_bit (by omega)
  have etc : ((bit h.qr * 128 + h.opcode.val * 8 + bit h.aa * 4 + bit h.tc * 2 + bit h.rd) / 2 % 2
      == 1) = h.tc := beq_bit (by omega)
  have erd : ((bit h.qr * 128 + h.opcode.val * 8 + bit h.aa * 4 + bit h.tc * 2 + bit h.rd) % 2
      == 1) = h.rd := beq_bit (by omega)
  have era : ((bit h.ra * 128 + h.z.val * 16 + h.rcode.val) / 128 % 2 == 1) = h.ra :=
    beq_bit (by omega)
  rw [eqr, eaa, etc, erd, era]
  have fo : bits 4 ((bit h.qr * 128 + h.opcode.val * 8 + bit h.aa * 4 + bit h.tc * 2 + bit h.rd) / 8) =
      h.opcode := by
    apply Fin.ext; simp only [bits]; omega
  have fz : bits 3 ((bit h.ra * 128 + h.z.val * 16 + h.rcode.val) / 16) = h.z := by
    apply Fin.ext; simp only [bits]; omega
  have fc : bits 4 (bit h.ra * 128 + h.z.val * 16 + h.rcode.val) = h.rcode := by
    apply Fin.ext; simp only [bits]; omega
  rw [fo, fz, fc]

theorem header_counts {msg : Bytes} (h : Header) {qd an ns ar : Nat}
    (hq : qd < 2 ^ 16) (ha : an < 2 ^ 16) (hn : ns < 2 ^ 16) (hr : ar < 2 ^ 16)
    (hall : At msg 0 (header h qd an ns ar)) :
    be16 msg 4 = qd ∧ be16 msg 6 = an ∧ be16 msg 8 = ns ∧ be16 msg 10 = ar := by
  unfold header at hall
  obtain ⟨h1, har⟩ := at_append.mp hall
  obtain ⟨h1, hns⟩ := at_append.mp h1
  obtain ⟨h1, han⟩ := at_append.mp h1
  obtain ⟨h1, hqd⟩ := at_append.mp h1
  simp only [List.length_append, length_beBytes, List.length_cons, List.length_nil] at hqd han hns har
  exact ⟨at_be16 hqd hq, at_be16 han ha, at_be16 hns hn, at_be16 har hr⟩

/-- Encoding then decoding gives back the message (RFC 1035 4.1, 4.1.1-4.1.3;
RFC 3596 2.2; RFC 3597; RFC 6891 6.1.2), with either receiver profile. -/
theorem decode_message (opq : Bool) {m : Message} (hm : MessageFits m) :
    decodeWith opq (message m) = .ok m := by
  obtain ⟨hq, han, hns, har, hopt, hqc, hac, hnc, hrc⟩ := hm
  have hall : At (message m) 0 (header m.header m.question.length m.answer.length
      m.authority.length m.additional.length ++ m.question.flatMap question ++
      m.answer.flatMap rr ++ m.authority.flatMap rr ++ m.additional.flatMap additional) :=
    ⟨[], by rw [List.drop_zero, List.append_nil]; rfl⟩
  obtain ⟨h1, hR⟩ := at_append.mp hall
  obtain ⟨h1, hN⟩ := at_append.mp h1
  obtain ⟨hHQ, hA⟩ := at_append.mp h1
  obtain ⟨hH, hQ⟩ := at_append.mp hHQ
  have hhl : (header m.header m.question.length m.answer.length m.authority.length
      m.additional.length).length = 12 := by simp [header, length_beBytes]
  simp only [List.length_append, hhl, Nat.zero_add] at hQ hA hN hR
  obtain ⟨c4, c6, c8, c10⟩ := header_counts m.header hqc hac hnc hrc hH
  have hdh : decodeHeader (message m) = m.header := decodeHeader_at m.header _ _ _ _ hH
  obtain ⟨t1, dq⟩ := decodeQuestions_enc (message m) m.question hq [] hQ
  have hA' : At (message m) (12 + (m.question.flatMap question).length)
      ((m.answer.map .rr).flatMap additional) := by rw [← flatMap_rr]; exact hA
  have hN' : At (message m) (12 + (m.question.flatMap question).length +
      ((m.answer.map .rr).flatMap additional).length) ((m.authority.map .rr).flatMap additional) := by
    rw [← flatMap_rr, ← flatMap_rr]; exact hN
  have hR' : At (message m) (12 + (m.question.flatMap question).length +
      ((m.answer.map .rr).flatMap additional).length +
      ((m.authority.map .rr).flatMap additional).length) (m.additional.flatMap additional) := by
    rw [← flatMap_rr, ← flatMap_rr]; exact hR
  obtain ⟨t2, da⟩ := decodeRecords_enc (message m) opq (m.answer.map .rr)
    (fun a ha => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha; exact han r hr) t1 hA'
  obtain ⟨t3, dn⟩ := decodeRecords_enc (message m) opq (m.authority.map .rr)
    (fun a ha => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha; exact hns r hr) t2 hN'
  obtain ⟨t4, dr⟩ := decodeRecords_enc (message m) opq m.additional har t3 hR'
  simp only [List.length_map] at da dn
  have hlen : (message m).length = 12 + (m.question.flatMap question).length +
      ((m.answer.map AdditionalRecord.rr).flatMap additional).length +
      ((m.authority.map AdditionalRecord.rr).flatMap additional).length +
      (m.additional.flatMap additional).length := by
    simp only [message, List.length_append, hhl, flatMap_rr]
  have hopt' : ¬ (optCount m.additional > 1) := by omega
  simp only [decodeWith, c4, c6, c8, c10, ↓reduceIte, dq, da, dn, dr, bind, Except.bind,
    plainRRs_map, pure, Except.pure, hopt', hlen, ne_eq, not_true_eq_false, hdh]
  rw [ite_of_not (by omega)]

/-- Encoded messages are valid octet strings: `Valid` holds of every message
that fits. -/
theorem valid_message {m : Message} (hm : MessageFits m) : Valid (message m) :=
  ⟨m, decode_message false hm⟩

theorem lookup_mem {k : Nat} {v : Name} : ∀ {tbl : Table}, List.lookup k tbl = some v → (k, v) ∈ tbl
  | [], h => by simp at h
  | (a, b) :: t, h => by
    simp only [List.lookup_cons] at h
    split at h
    · rename_i heq
      cases h
      simp only [beq_iff_eq] at heq
      rw [heq]
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem readLabels_valid {msg : Bytes} {tbl : Table} (ht : TableValid tbl) {limit : Nat}
    (hlim : limit ≤ msg.length) :
    ∀ (n pos : Nat), limit - pos ≤ n → ∀ {ls : List (Nat × Label)} {tpos : Nat} {tail : Name}
    {e : Nat}, readLabels msg tbl limit pos = .ok (ls, tpos, tail, e) →
    (∀ x ∈ ls, Label.Valid x.2) ∧ (∀ l ∈ tail, Label.Valid l) := by
  intro n
  induction n with
  | zero =>
    intro pos hn ls tpos tail e hr
    rw [readLabels] at hr
    dsimp only at hr
    split at hr
    · omega
    · cases hr
  | succ n ih =>
  intro pos hn ls tpos tail e hr
  rw [readLabels] at hr
  dsimp only at hr
  split at hr
  · rename_i hlt
    split at hr
    · cases hr
      exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
    · rename_i hb
      split at hr
      · rename_i hb64
        split at hr
        · rename_i hle
          split at hr
          · rename_i ls' tp' tl' e' hrec
            cases hr
            obtain ⟨h1, h2⟩ := ih (pos + 1 + octet msg pos) (by omega) hrec
            refine ⟨fun x hx => ?_, h2⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · unfold Label.Valid
              simp only [slice, List.length_take, List.length_drop]
              omega
            · exact h1 x hx
          · cases hr
        · cases hr
      · split at hr
        · split at hr
          · split at hr
            · rename_i tl hl
              cases hr
              exact ⟨fun _ h => absurd h List.not_mem_nil, ht _ (lookup_mem hl)⟩
            · cases hr
          · cases hr
        · split at hr <;> cases hr
  · cases hr

theorem suffixEntries_valid {ls : List (Nat × Label)} {tail : Name}
    (hl : ∀ x ∈ ls, Label.Valid x.2) (ht : ∀ l ∈ tail, Label.Valid l) :
    TableValid (suffixEntries ls tail) := by
  induction ls with
  | nil => intro e he; cases he
  | cons x ls ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · intro l hl'
      rcases List.mem_cons.mp hl' with rfl | hl'
      · exact hl x (List.mem_cons_self ..)
      · rcases List.mem_append.mp hl' with hl' | hl'
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl'
          exact hl y (List.mem_cons_of_mem _ hy)
        · exact ht l hl'
    · exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) e he

/-- What `decodeName` accepts is a valid name (RFC 1035 2.3.4: labels of 63
octets or less, names of 255 octets or less), and the table it leaves holds
only valid names. -/
theorem decodeName_valid {msg : Bytes} {tbl : Table} (ht : TableValid tbl) {limit pos : Nat}
    (hlim : limit ≤ msg.length)
    {n : Name} {e : Nat} {tbl' : Table} (h : decodeName msg tbl limit pos = .ok (n, e, tbl')) :
    n.Valid ∧ TableValid tbl' := by
  unfold decodeName at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v hr
    obtain ⟨ls, tpos, tail, e'⟩ := v
    obtain ⟨hl, htail⟩ := readLabels_valid ht hlim _ pos (Nat.le_refl _) hr
    simp only at h
    split at h
    · cases h
    · rename_i hw
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      refine ⟨⟨fun l hl' => ?_, Nat.le_of_not_lt hw⟩, ?_⟩
      · rcases List.mem_append.mp hl' with hl' | hl'
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl'
          exact hl y hy
        · exact htail l hl'
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact suffixEntries_valid hl htail x hx
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact htail
          · exact ht x hx

/-- Every question name the decoder accepts is valid (RFC 1035 2.3.4,
4.1.2), whatever the octets. -/
theorem decodeQuestions_valid {msg : Bytes} :
    ∀ (k : Nat) {tbl : Table} {pos : Nat} {qs : List Question} {p : Nat} {tbl' : Table},
    TableValid tbl → decodeQuestions msg k tbl pos = .ok (qs, p, tbl') →
    (∀ q ∈ qs, q.qname.Valid) ∧ TableValid tbl'
  | 0, tbl, pos, qs, p, tbl', ht, h => by
    simp only [decodeQuestions, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact ⟨fun _ h => absurd h List.not_mem_nil, ht⟩
  | k + 1, tbl, pos, qs, p, tbl', ht, h => by
    simp only [decodeQuestions, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i v hq
      obtain ⟨q, p1, t1⟩ := v
      unfold decodeQuestion at hq
      simp only [bind, Except.bind] at hq
      split at hq
      · cases hq
      · rename_i w hn
        obtain ⟨n, e, t0⟩ := w
        obtain ⟨hnv, ht0⟩ := decodeName_valid ht (Nat.le_refl _) hn
        simp only at hq
        split at hq
        · cases hq
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hq
          obtain ⟨rfl, -, rfl⟩ := hq
          simp only at h
          split at h
          · cases h
          · rename_i w hrest
            obtain ⟨qs', p2, t2⟩ := w
            obtain ⟨hqs, ht2⟩ := decodeQuestions_valid k ht0 hrest
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, rfl⟩ := h
            refine ⟨fun x hx => ?_, ht2⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hnv
            · exact hqs x hx

/-- The question names of every message the decoder accepts are valid. -/
theorem decode_question_names {opq : Bool} {b : Bytes} {m : Message}
    (h : decodeWith opq b = .ok m) : ∀ q ∈ m.question, q.qname.Valid := by
  unfold decodeWith at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i v hq
  obtain ⟨qs, p, t⟩ := v
  have hv := (decodeQuestions_valid _ (fun _ h => absurd h List.not_mem_nil) hq).1
  simp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  rw [← h]
  exact hv

end Dns.Wire

end
