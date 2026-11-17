import DnsProtoSpec

namespace DnsEngine.Interface

theorem name_flat_cons (label : Dns.Label) (rest : Dns.Name) :
    Dns.Name.flat (label :: rest) = label.length.toUInt8 :: (label ++ rest.flat) := by
  simp [Dns.Name.flat, List.append_assoc]

theorem name_flat_length (name : Dns.Name) : name.flat.length = name.wireLength := by
  induction name with
  | nil => rfl
  | cons label rest ih =>
    rw [name_flat_cons]
    simp only [List.length_cons, List.length_append, ih, Dns.Name.wireLength, List.foldr_cons]
    omega

theorem octet_after_prefix (before : Dns.Bytes) (octet : UInt8) (rest : Dns.Bytes) :
    Dns.octet (before ++ octet :: rest) before.length = octet.toNat := by
  simp [Dns.octet, List.getD]

theorem slice_after_prefix (before data rest : Dns.Bytes) :
    Dns.slice (before ++ data ++ rest) before.length data.length = data := by
  simp [Dns.slice, List.append_assoc]

def literalLabels (pos : Nat) : Dns.Name → List (Nat × Dns.Label)
  | [] => []
  | label :: rest => (pos, label) :: literalLabels (pos + 1 + label.length) rest

theorem literalLabels_names (pos : Nat) (name : Dns.Name) :
    (literalLabels pos name).map Prod.snd = name := by
  induction name generalizing pos with
  | nil => rfl
  | cons label rest ih => simp [literalLabels, ih]

theorem name_flat_positive (name : Dns.Name) : 0 < name.flat.length := by
  simp [Dns.Name.flat]

theorem readLabels_flat : ∀ (name : Dns.Name),
    (∀ label ∈ name, Dns.Label.Valid label) →
    ∀ (before after : Dns.Bytes) (tbl : Dns.Table),
    Dns.readLabels (before ++ name.flat ++ after) tbl
      (before ++ name.flat ++ after).length before.length =
      .ok (literalLabels before.length name, before.length + name.flat.length - 1,
        [], before.length + name.flat.length)
  | [], _, before, after, tbl => by
    have hpos : before.length < (before ++ Dns.Name.flat [] ++ after).length := by
      simp [Dns.Name.flat]
    rw [Dns.readLabels, dite_eq_left hpos]
    simp [Dns.Name.flat, List.append_assoc, octet_after_prefix, literalLabels]
  | label :: rest, hlabels, before, after, tbl => by
    have hl := hlabels label List.mem_cons_self
    obtain ⟨hlmin, hlmax⟩ := hl
    have hrest := readLabels_flat rest (fun l hm => hlabels l (List.mem_cons_of_mem _ hm))
      (before ++ label.length.toUInt8 :: label) after tbl
    have hbytes : before ++ Dns.Name.flat (label :: rest) ++ after =
        (before ++ label.length.toUInt8 :: label) ++ Dns.Name.flat rest ++ after := by
      rw [name_flat_cons]
      simp [List.append_assoc]
    have hprefix : (before ++ label.length.toUInt8 :: label).length =
        before.length + 1 + label.length := by simp; omega
    rw [← hbytes, hprefix] at hrest
    have hbyte : Dns.octet (before ++ Dns.Name.flat (label :: rest) ++ after) before.length =
        label.length := by
      have ho := octet_after_prefix before label.length.toUInt8 (label ++ Dns.Name.flat rest ++ after)
      have hsmall : label.length < 256 := by omega
      simpa [name_flat_cons, List.append_assoc, Nat.toUInt8, Nat.mod_eq_of_lt hsmall] using ho
    have hslice : Dns.slice (before ++ Dns.Name.flat (label :: rest) ++ after)
        (before.length + 1) label.length = label := by
      have hs := slice_after_prefix (before ++ [label.length.toUInt8]) label (Dns.Name.flat rest ++ after)
      simpa [name_flat_cons, List.append_assoc] using hs
    have hlen : (Dns.Name.flat (label :: rest)).length = 1 + label.length + (Dns.Name.flat rest).length := by
      rw [name_flat_cons]
      simp
      omega
    have hpositive := name_flat_positive rest
    have hpos : before.length < (before ++ Dns.Name.flat (label :: rest) ++ after).length := by
      simp only [List.length_append, hlen]
      omega
    have hspace : before.length + 1 + label.length ≤
        (before ++ Dns.Name.flat (label :: rest) ++ after).length := by
      simp only [List.length_append, hlen]
      omega
    rw [Dns.readLabels, dite_eq_left hpos, hbyte, ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_left hspace, hslice, hrest]
    simp [literalLabels, hlen, Nat.add_assoc]

/-- Every valid binary DNS name has a literal encoding, independently of
the bytes before or after it and of the prior compression table. -/
theorem decodeName_flat (name : Dns.Name) (hn : name.Valid)
    (before after : Dns.Bytes) (tbl : Dns.Table) :
    Dns.decodeName (before ++ name.flat ++ after) tbl
      (before ++ name.flat ++ after).length before.length =
      .ok (name, before.length + name.flat.length,
        Dns.suffixEntries (literalLabels before.length name) [] ++
          (before.length + name.flat.length - 1, []) :: tbl) := by
  simp only [Dns.decodeName, readLabels_flat name hn.1 before after tbl,
    bind, Except.bind, literalLabels_names, List.append_nil]
  rw [ite_eq_right (Nat.not_lt.mpr hn.2)]
  rfl

theorem name_literalSpelling_flat : ∀ (name : Dns.Name),
    (∀ label ∈ name, Dns.Label.Valid label) → ∀ (before after : Dns.Bytes),
    name.literalSpelling (before ++ name.flat ++ after) before.length = true
  | [], _, before, after => by
    simp [Dns.Name.literalSpelling, Dns.Name.flat, List.append_assoc, octet_after_prefix]
  | label :: rest, hlabels, before, after => by
    obtain ⟨hlmin, hlmax⟩ := hlabels label List.mem_cons_self
    have hrest := name_literalSpelling_flat rest
      (fun l hm => hlabels l (List.mem_cons_of_mem _ hm))
      (before ++ label.length.toUInt8 :: label) after
    have hbytes : before ++ Dns.Name.flat (label :: rest) ++ after =
        (before ++ label.length.toUInt8 :: label) ++ Dns.Name.flat rest ++ after := by
      rw [name_flat_cons]
      simp [List.append_assoc]
    have hprefix : (before ++ label.length.toUInt8 :: label).length =
        before.length + 1 + label.length := by simp; omega
    rw [← hbytes, hprefix] at hrest
    have hbyte : Dns.octet (before ++ Dns.Name.flat (label :: rest) ++ after) before.length =
        label.length := by
      have ho := octet_after_prefix before label.length.toUInt8 (label ++ Dns.Name.flat rest ++ after)
      have hsmall : label.length < 256 := by omega
      simpa [name_flat_cons, List.append_assoc, Nat.toUInt8, Nat.mod_eq_of_lt hsmall] using ho
    have hslice : Dns.slice (before ++ Dns.Name.flat (label :: rest) ++ after)
        (before.length + 1) label.length = label := by
      have hs := slice_after_prefix (before ++ [label.length.toUInt8]) label (Dns.Name.flat rest ++ after)
      simpa [name_flat_cons, List.append_assoc] using hs
    rw [Dns.Name.literalSpelling, hbyte, ite_eq_right (by omega), hslice, hrest]
    simp

theorem be16_after_prefix (before after : Dns.Bytes) (value : Fin (2^16)) :
    Dns.be16 (before ++ Dns.beBytes 2 value.val ++ after) before.length = value.val := by
  simpa [Dns.be16, Dns.slice, List.append_assoc] using
    Dns.Interface.be16_beBytes_two value.isLt after

theorem bits_value {width : Nat} (value : Fin (2^width)) : Dns.bits width value.val = value := by
  apply Fin.ext
  simp [Dns.bits, Nat.mod_eq_of_lt value.isLt]

def flatQuestion (q : Dns.Question) : Dns.Bytes :=
  q.qname.flat ++ Dns.beBytes 2 q.qtype.val ++ Dns.beBytes 2 q.qclass.val

theorem flatQuestion_length (q : Dns.Question) : (flatQuestion q).length = q.qname.flat.length + 4 := by
  simp [flatQuestion, Dns.beBytes, List.length_append]

theorem decodeQuestion_flat (q : Dns.Question) (hq : q.qname.Valid)
    (before after : Dns.Bytes) (tbl : Dns.Table) :
    ∃ entries, Dns.decodeQuestion (before ++ flatQuestion q ++ after) tbl before.length =
      .ok (q, before.length + (flatQuestion q).length, entries) := by
  let nameEnd := before.length + q.qname.flat.length
  let msg := before ++ flatQuestion q ++ after
  have hname := decodeName_flat q.qname hq before
    (Dns.beBytes 2 q.qtype.val ++ Dns.beBytes 2 q.qclass.val ++ after) tbl
  have hbytes : before ++ q.qname.flat ++
      (Dns.beBytes 2 q.qtype.val ++ Dns.beBytes 2 q.qclass.val ++ after) = msg := by
    simp [msg, flatQuestion, List.append_assoc]
  rw [hbytes] at hname
  have hspace : nameEnd + 4 ≤ msg.length := by
    simp only [msg, List.length_append, flatQuestion_length, nameEnd]
    omega
  have htype : Dns.be16 msg nameEnd = q.qtype.val := by
    have ht := be16_after_prefix (before ++ q.qname.flat) (Dns.beBytes 2 q.qclass.val ++ after) q.qtype
    simpa [msg, nameEnd, flatQuestion, List.append_assoc] using ht
  have hclass : Dns.be16 msg (nameEnd + 2) = q.qclass.val := by
    have hc := be16_after_prefix (before ++ q.qname.flat ++ Dns.beBytes 2 q.qtype.val) after q.qclass
    simpa [msg, nameEnd, flatQuestion, List.append_assoc, Dns.beBytes, Nat.add_assoc] using hc
  unfold Dns.decodeQuestion
  rw [hname]
  simp only [bind, Except.bind]
  rw [ite_eq_right (Nat.not_lt.mpr hspace), htype, hclass, bits_value, bits_value]
  refine ⟨Dns.suffixEntries (literalLabels before.length q.qname) [] ++
    (nameEnd - 1, []) :: tbl, ?_⟩
  have hfields : Dns.Question.mk q.qname q.qtype q.qclass = q := by cases q; rfl
  simp only [pure, Except.pure, hfields, flatQuestion_length, nameEnd, Nat.add_assoc]

#print axioms name_flat_cons
#print axioms name_flat_length
#print axioms octet_after_prefix
#print axioms slice_after_prefix
#print axioms literalLabels_names
#print axioms name_flat_positive
#print axioms readLabels_flat
#print axioms decodeName_flat
#print axioms name_literalSpelling_flat
#print axioms be16_after_prefix
#print axioms bits_value
#print axioms flatQuestion_length
#print axioms decodeQuestion_flat

end DnsEngine.Interface
