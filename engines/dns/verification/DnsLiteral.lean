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

#print axioms name_flat_cons
#print axioms name_flat_length
#print axioms octet_after_prefix
#print axioms slice_after_prefix
#print axioms literalLabels_names
#print axioms name_flat_positive
#print axioms readLabels_flat
#print axioms decodeName_flat
#print axioms name_literalSpelling_flat

end DnsEngine.Interface
