import DnsLiteral
import DnsEngineSpec
import DnsDecodedNames

namespace DnsEngine.Interface

theorem beBytes_length (width value : Nat) : (Dns.beBytes width value).length = width := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih => simp [Dns.beBytes, ih]

theorem beNat_append_byte (bytes : Dns.Bytes) (octet : UInt8) :
    Dns.beNat (bytes ++ [octet]) = Dns.beNat bytes * 256 + octet.toNat := by
  simp [Dns.beNat, List.foldl_append]

theorem beNat_beBytes : ∀ (width value : Nat), value < 256^width →
    Dns.beNat (Dns.beBytes width value) = value
  | 0, value, hv => by
    have : value = 0 := by simpa using hv
    subst this
    rfl
  | width + 1, value, hv => by
    have hdiv : value / 256 < 256^width := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
      simpa [Nat.pow_succ, Nat.mul_comm] using hv
    rw [Dns.beBytes, beNat_append_byte, beNat_beBytes width (value / 256) hdiv]
    simp only [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_mod]
    omega

theorem be32_after_prefix (before after : Dns.Bytes) (value : Fin (2^32)) :
    Dns.be32 (before ++ Dns.beBytes 4 value.val ++ after) before.length = value.val := by
  have hs := slice_after_prefix before (Dns.beBytes 4 value.val) after
  rw [beBytes_length] at hs
  unfold Dns.be32
  rw [hs]
  exact beNat_beBytes 4 _ value.isLt

theorem readLabels_flat_with_limit : ∀ (name : Dns.Name),
    (∀ label ∈ name, Dns.Label.Valid label) →
    ∀ (before after : Dns.Bytes) (tbl : Dns.Table) (limit : Nat),
    before.length + name.flat.length ≤ limit →
    Dns.readLabels (before ++ name.flat ++ after) tbl limit before.length =
      .ok (literalLabels before.length name, before.length + name.flat.length - 1,
        [], before.length + name.flat.length)
  | [], _, before, after, tbl, limit, hlimit => by
    have hpos : before.length < limit := by
      simp only [Dns.Name.flat, List.map_nil, List.flatten_nil, List.nil_append, List.length_singleton] at hlimit
      omega
    rw [Dns.readLabels, dite_eq_left hpos]
    simp [Dns.Name.flat, List.append_assoc, octet_after_prefix, literalLabels]
  | label :: rest, hlabels, before, after, tbl, limit, hlimit => by
    obtain ⟨hlmin, hlmax⟩ := hlabels label List.mem_cons_self
    have hlen : (Dns.Name.flat (label :: rest)).length =
        1 + label.length + (Dns.Name.flat rest).length := by
      rw [name_flat_cons]
      simp
      omega
    have hrest := readLabels_flat_with_limit rest
      (fun l hm => hlabels l (List.mem_cons_of_mem _ hm))
      (before ++ label.length.toUInt8 :: label) after tbl limit (by
        simp only [List.length_append, List.length_cons]
        rw [hlen] at hlimit
        omega)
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
    have hpositive := name_flat_positive rest
    have hpos : before.length < limit := by rw [hlen] at hlimit; omega
    have hspace : before.length + 1 + label.length ≤ limit := by rw [hlen] at hlimit; omega
    rw [Dns.readLabels, dite_eq_left hpos, hbyte, ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_left hspace, hslice, hrest]
    simp [literalLabels, hlen, Nat.add_assoc]

theorem decodeName_flat_with_limit (name : Dns.Name) (hn : name.Valid)
    (before after : Dns.Bytes) (tbl : Dns.Table) (limit : Nat)
    (hlimit : before.length + name.flat.length ≤ limit) :
    ∃ entries, Dns.decodeName (before ++ name.flat ++ after) tbl limit before.length =
      .ok (name, before.length + name.flat.length, entries) := by
  simp only [Dns.decodeName, readLabels_flat_with_limit name hn.1 before after tbl limit hlimit,
    bind, Except.bind, literalLabels_names, List.append_nil]
  rw [ite_eq_right (Nat.not_lt.mpr hn.2)]
  exact ⟨_, rfl⟩

theorem octet_append_window (before data after : Dns.Bytes) (pos : Nat)
    (hpos : pos < data.length) :
    Dns.octet (before ++ data ++ after) (before.length + pos) = Dns.octet data pos := by
  have hdrop : (before ++ data ++ after).drop before.length = data ++ after := by
    simp [List.append_assoc]
  have heq := congrArg (fun bs : Dns.Bytes => bs[pos]?) hdrop
  rw [List.getElem?_drop, List.getElem?_append_left hpos] at heq
  simpa [Dns.octet, List.getD] using congrArg (fun x : Option UInt8 => (x.getD 0).toNat) heq

theorem slice_append_window (before data after : Dns.Bytes) (pos count : Nat)
    (hspan : pos + count ≤ data.length) :
    Dns.slice (before ++ data ++ after) (before.length + pos) count = Dns.slice data pos count := by
  simp only [Dns.slice]
  rw [← List.drop_drop]
  have hdrop : (before ++ data ++ after).drop before.length = data ++ after := by
    simp [List.append_assoc]
  rw [hdrop, List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
  simp only [List.length_drop]
  omega

theorem be16_append_window (before data after : Dns.Bytes) (pos : Nat)
    (hspan : pos + 2 ≤ data.length) :
    Dns.be16 (before ++ data ++ after) (before.length + pos) = Dns.be16 data pos := by
  unfold Dns.be16
  rw [slice_append_window before data after pos 2 hspan]

theorem be32_append_window (before data after : Dns.Bytes) (pos : Nat)
    (hspan : pos + 4 ≤ data.length) :
    Dns.be32 (before ++ data ++ after) (before.length + pos) = Dns.be32 data pos := by
  unfold Dns.be32
  rw [slice_append_window before data after pos 4 hspan]

theorem decodeCharString_append (before data after : Dns.Bytes) (limit pos : Nat)
    (hlimit : limit ≤ data.length) {chars : Dns.Bytes} {endPos : Nat}
    (h : Dns.decodeCharString data limit pos = .ok (chars, endPos)) :
    Dns.decodeCharString (before ++ data ++ after) (before.length + limit) (before.length + pos) =
      .ok (chars, before.length + endPos) := by
  simp only [Dns.decodeCharString] at h
  split at h
  · rename_i hspan
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have ho := octet_append_window before data after pos (by omega)
    have hs := slice_append_window before data after (pos + 1) (Dns.octet data pos) (by omega)
    unfold Dns.decodeCharString
    rw [ho, ite_eq_left (by constructor <;> omega)]
    simp only [Nat.add_assoc] at hs ⊢
    rw [hs]
  · cases h

theorem decodeCharStrings_append (before data after : Dns.Bytes) (limit pos : Nat)
    (hlimit : limit ≤ data.length) {strings : List Dns.Bytes}
    (h : Dns.decodeCharStrings data limit pos = .ok strings) :
    Dns.decodeCharStrings (before ++ data ++ after) (before.length + limit) (before.length + pos) =
      .ok strings := by
  rw [Dns.decodeCharStrings] at h
  split at h
  · rename_i hpos
    split at h
    · rename_i hspan
      have ho := octet_append_window before data after pos (by omega)
      have hs := slice_append_window before data after (pos + 1) (Dns.octet data pos) (by omega)
      split at h
      · rename_i tail htail
        have ih := decodeCharStrings_append before data after limit
          (pos + 1 + Dns.octet data pos) hlimit htail
        cases h
        rw [Dns.decodeCharStrings, dite_eq_left (by omega), ho, ite_eq_left (by omega)]
        simp only [Nat.add_assoc] at ih hs ⊢
        rw [ih, hs]
      · cases h
    · cases h
  · rename_i hpos
    cases h
    rw [Dns.decodeCharStrings, dite_eq_right (by omega)]
termination_by limit - pos
decreasing_by omega

theorem decodeRData_a_flat (addr : Fin (2^32)) (before after : Dns.Bytes) (tbl : Dns.Table) :
    Dns.decodeRData (before ++ flatRData (.a addr) ++ after) false tbl .a
      before.length (before.length + (flatRData (.a addr)).length) = .ok (.a addr, tbl) := by
  simp only [flatRData, beBytes_length, Dns.decodeRData, Dns.expectEnd, ite_true,
    pure, Except.pure, bind, Except.bind]
  rw [be32_after_prefix, bits_value]

theorem decodeRData_aaaa_flat (addr : Fin (2^128)) (before after : Dns.Bytes) (tbl : Dns.Table) :
    Dns.decodeRData (before ++ flatRData (.aaaa addr) ++ after) false tbl .aaaa
      before.length (before.length + (flatRData (.aaaa addr)).length) = .ok (.aaaa addr, tbl) := by
  simp only [flatRData, beBytes_length, Dns.decodeRData, Dns.expectEnd, ite_true,
    pure, Except.pure, bind, Except.bind]
  have hs := slice_after_prefix before (Dns.beBytes 16 addr.val) after
  rw [beBytes_length] at hs
  rw [hs, beNat_beBytes 16 _ addr.isLt, bits_value]

theorem decodeRData_unknown_flat (data : Dns.Bytes) (before after : Dns.Bytes) (tbl : Dns.Table) :
    Dns.decodeRData (before ++ flatRData (.unknown data) ++ after) false tbl .unknown
      before.length (before.length + data.length) = .ok (.unknown data, tbl) := by
  simp only [Dns.decodeRData, flatRData, Nat.add_sub_cancel_left]
  rw [slice_after_prefix]
  rfl

theorem decodeRData_null_flat (data : Dns.Bytes) (before after : Dns.Bytes) (tbl : Dns.Table) :
    Dns.decodeRData (before ++ flatRData (.null data) ++ after) false tbl .null
      before.length (before.length + data.length) = .ok (.null data, tbl) := by
  simp only [Dns.decodeRData, flatRData, Nat.add_sub_cancel_left]
  rw [slice_after_prefix]
  rfl

theorem singleName_result_shape {mk : Dns.Name → Dns.RData} {parsed : Except Dns.DecodeError (Dns.Name × Nat × Dns.Table)}
    {rd : Dns.RData} {resultEntries : Dns.Table} {limit : Nat}
    (h : (do let (name, pos, entries) ← parsed
             Dns.expectEnd pos limit
             pure (mk name, entries)) = .ok (rd, resultEntries)) :
    ∃ name, rd = mk name := by
  cases parsed with
  | error e => cases h
  | ok value =>
    obtain ⟨name, pos, entries⟩ := value
    simp only [bind, Except.bind, Dns.expectEnd] at h
    by_cases heq : pos = limit
    · simp only [heq, ite_true, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨name, h.1.symm⟩
    · simp only [heq, ite_false] at h
      cases h

theorem decodeNameRData_flat (mk : Dns.Name → Dns.RData) (name : Dns.Name) (hn : name.Valid)
    (before after : Dns.Bytes) (tbl : Dns.Table) :
    ∃ entries, (do
      let (actual, pos, entries) ← Dns.decodeName (before ++ name.flat ++ after) tbl
        (before.length + name.flat.length) before.length
      Dns.expectEnd pos (before.length + name.flat.length)
      pure (mk actual, entries)) = .ok (mk name, entries) := by
  obtain ⟨entries, he⟩ := decodeName_flat_with_limit name hn before after tbl
    (before.length + name.flat.length) (Nat.le_refl _)
  refine ⟨entries, ?_⟩
  simp only [he, bind, Except.bind, Dns.expectEnd, ite_true, pure, Except.pure]

theorem decodeRData_hinfo_append (before data after : Dns.Bytes) (tbl : Dns.Table)
    {rd : Dns.RData} {sourceEntries : Dns.Table}
    (h : Dns.decodeRData data false [] .hinfo 0 data.length = .ok (rd, sourceEntries)) :
    Dns.decodeRData (before ++ data ++ after) false tbl .hinfo before.length
      (before.length + data.length) = .ok (rd, tbl) := by
  simp only [Dns.decodeRData, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i first hfirst
    obtain ⟨cpu, pos1⟩ := first
    simp only at h
    split at h
    · cases h
    · rename_i second hsecond
      obtain ⟨os, pos2⟩ := second
      simp only at h
      by_cases heq : pos2 = data.length
      · simp only [Dns.expectEnd, heq, ite_true, pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        have hfirst' := decodeCharString_append before data after data.length 0 (Nat.le_refl _) hfirst
        have hsecond' := decodeCharString_append before data after data.length pos1 (Nat.le_refl _) hsecond
        simp only [Nat.add_zero] at hfirst'
        simp only [Dns.decodeRData, bind, Except.bind, hfirst', hsecond', Dns.expectEnd,
          heq, ite_true, pure, Except.pure]
      · simp only [Dns.expectEnd, heq, ite_false] at h
        cases h

theorem decodeRData_txt_append (before data after : Dns.Bytes) (tbl : Dns.Table)
    {rd : Dns.RData} {sourceEntries : Dns.Table}
    (h : Dns.decodeRData data false [] .txt 0 data.length = .ok (rd, sourceEntries)) :
    Dns.decodeRData (before ++ data ++ after) false tbl .txt before.length
      (before.length + data.length) = .ok (rd, tbl) := by
  simp only [Dns.decodeRData, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i hnonempty
    split at h
    · cases h
    · rename_i strings hstrings
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      have hstrings' := decodeCharStrings_append before data after data.length 0 (Nat.le_refl _) hstrings
      simp only [Nat.add_zero] at hstrings'
      simp only [Dns.decodeRData, bind, Except.bind]
      rw [ite_eq_right (by omega), hstrings']
      rfl

theorem decodeRData_wks_append (before data after : Dns.Bytes) (tbl : Dns.Table)
    {rd : Dns.RData} {sourceEntries : Dns.Table}
    (h : Dns.decodeRData data false [] .wks 0 data.length = .ok (rd, sourceEntries)) :
    Dns.decodeRData (before ++ data ++ after) false tbl .wks before.length
      (before.length + data.length) = .ok (rd, tbl) := by
  simp only [Dns.decodeRData, Nat.zero_add] at h
  split at h
  · cases h
  · rename_i hspace
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    have ha := be32_append_window before data after 0 (by omega)
    have hp := octet_append_window before data after 4 (by omega)
    have hb := slice_append_window before data after 5 (data.length - 5) (by omega)
    simp only [Nat.add_zero] at ha
    simp only [Dns.decodeRData]
    rw [ite_eq_right (by omega), ha, hp]
    simp only [Nat.add_sub_add_left, hb]
    rfl

theorem decodeNamePair_flat (first second : Dns.Name) (hf : first.Valid) (hs : second.Valid)
    (before trailing after : Dns.Bytes) (tbl : Dns.Table) (limit : Nat)
    (hlimit : before.length + first.flat.length + second.flat.length ≤ limit) :
    ∃ entries1 entries2,
      Dns.decodeName (before ++ first.flat ++ second.flat ++ trailing ++ after) tbl limit before.length =
        .ok (first, before.length + first.flat.length, entries1) ∧
      Dns.decodeName (before ++ first.flat ++ second.flat ++ trailing ++ after) entries1 limit
        (before.length + first.flat.length) =
          .ok (second, before.length + first.flat.length + second.flat.length, entries2) := by
  obtain ⟨entries1, hfirst⟩ := decodeName_flat_with_limit first hf before
    (second.flat ++ trailing ++ after) tbl limit (by omega)
  obtain ⟨entries2, hsecond⟩ := decodeName_flat_with_limit second hs (before ++ first.flat)
    (trailing ++ after) entries1 limit (by simpa only [List.length_append] using hlimit)
  refine ⟨entries1, entries2, ?_, ?_⟩
  · simpa only [List.append_assoc] using hfirst
  · simpa only [List.length_append, List.append_assoc] using hsecond

theorem decodeRData_minfo_flat (first second : Dns.Name) (hf : first.Valid) (hs : second.Valid)
    (before after : Dns.Bytes) (tbl : Dns.Table) :
    ∃ entries, Dns.decodeRData (before ++ flatRData (.minfo first second) ++ after) false tbl .minfo
      before.length (before.length + (flatRData (.minfo first second)).length) =
        .ok (.minfo first second, entries) := by
  obtain ⟨entries1, entries2, hfirst, hsecond⟩ := decodeNamePair_flat first second hf hs before [] after tbl
    (before.length + (flatRData (.minfo first second)).length) (by
      simp only [flatRData, List.length_append]
      omega)
  have hfirst' : Dns.decodeName (before ++ flatRData (.minfo first second) ++ after) tbl
      (before.length + (flatRData (.minfo first second)).length) before.length =
        .ok (first, before.length + first.flat.length, entries1) := by
    simpa only [flatRData, List.append_nil, List.append_assoc] using hfirst
  have hsecond' : Dns.decodeName (before ++ flatRData (.minfo first second) ++ after) entries1
      (before.length + (flatRData (.minfo first second)).length) (before.length + first.flat.length) =
        .ok (second, before.length + first.flat.length + second.flat.length, entries2) := by
    simpa only [flatRData, List.append_nil, List.append_assoc] using hsecond
  refine ⟨entries2, ?_⟩
  simp only [Dns.decodeRData, hfirst', hsecond', bind, Except.bind, Dns.expectEnd]
  rw [ite_eq_left (by simp only [flatRData, List.length_append]; omega)]
  rfl

theorem decodeRData_mx_flat (preference : Fin (2^16)) (name : Dns.Name) (hn : name.Valid)
    (before after : Dns.Bytes) (tbl : Dns.Table) :
    ∃ entries, Dns.decodeRData (before ++ flatRData (.mx preference name) ++ after) false tbl .mx
      before.length (before.length + (flatRData (.mx preference name)).length) =
        .ok (.mx preference name, entries) := by
  obtain ⟨entries, hname⟩ := decodeName_flat_with_limit name hn (before ++ Dns.beBytes 2 preference.val)
    after tbl (before.length + (flatRData (.mx preference name)).length) (by
      simp only [List.length_append, flatRData, beBytes_length]
      omega)
  have hname' : Dns.decodeName (before ++ flatRData (.mx preference name) ++ after) tbl
      (before.length + (flatRData (.mx preference name)).length) (before.length + 2) =
        .ok (name, before.length + 2 + name.flat.length, entries) := by
    simpa only [flatRData, List.append_assoc, List.length_append, beBytes_length] using hname
  have hp := be16_after_prefix before (name.flat ++ after) preference
  have hp' : Dns.be16 (before ++ flatRData (.mx preference name) ++ after) before.length = preference.val := by
    simpa only [flatRData, List.append_assoc] using hp
  refine ⟨entries, ?_⟩
  simp only [Dns.decodeRData, bind, Except.bind]
  rw [ite_eq_right (by simp only [flatRData, List.length_append, beBytes_length]; omega)]
  simp only [hname', Dns.expectEnd]
  rw [ite_eq_left (by simp only [flatRData, List.length_append, beBytes_length]; omega), hp', bits_value]
  rfl

theorem flat32_length (words : List (Fin (2^32))) :
    (words.flatMap fun word => Dns.beBytes 4 word.val).length = 4 * words.length := by
  induction words with
  | nil => rfl
  | cons word words ih =>
    simp only [List.flatMap_cons, List.length_append, beBytes_length, ih, List.length_cons]
    omega

theorem be32_word (before after : Dns.Bytes) (prior later : List (Fin (2^32))) (word : Fin (2^32)) :
    Dns.be32 (before ++ ((prior ++ word :: later).flatMap fun w => Dns.beBytes 4 w.val) ++ after)
      (before.length + 4 * prior.length) = word.val := by
  have hw := be32_after_prefix (before ++ prior.flatMap fun w => Dns.beBytes 4 w.val)
    ((later.flatMap fun w => Dns.beBytes 4 w.val) ++ after) word
  rw [List.length_append, flat32_length] at hw
  simpa only [List.flatMap_append, List.flatMap_cons, List.append_assoc] using hw

theorem decodeRData_soa_flat (first second : Dns.Name) (hf : first.Valid) (hs : second.Valid)
    (serial refresh retry expire minimum : Fin (2^32)) (before after : Dns.Bytes) (tbl : Dns.Table) :
    ∃ entries, Dns.decodeRData
      (before ++ flatRData (.soa first second serial refresh retry expire minimum) ++ after) false tbl .soa
      before.length (before.length + (flatRData (.soa first second serial refresh retry expire minimum)).length) =
        .ok (.soa first second serial refresh retry expire minimum, entries) := by
  let rd := Dns.RData.soa first second serial refresh retry expire minimum
  let msg := before ++ flatRData rd ++ after
  let limit := before.length + (flatRData rd).length
  let nameEnd := before.length + first.flat.length + second.flat.length
  have hlen : (flatRData rd).length = first.flat.length + second.flat.length + 20 := by
    simp only [rd, flatRData, List.length_append, flat32_length, List.length_cons, List.length_nil]
  obtain ⟨entries1, entries2, hfirst, hsecond⟩ := decodeNamePair_flat first second hf hs before
    ([serial, refresh, retry, expire, minimum].flatMap fun w => Dns.beBytes 4 w.val) after tbl limit (by
      simp only [limit, hlen]
      omega)
  have hfirst' : Dns.decodeName msg tbl limit before.length =
      .ok (first, before.length + first.flat.length, entries1) := by
    simpa only [msg, rd, flatRData, List.append_assoc] using hfirst
  have hsecond' : Dns.decodeName msg entries1 limit (before.length + first.flat.length) =
      .ok (second, nameEnd, entries2) := by
    simpa only [msg, rd, flatRData, nameEnd, List.append_assoc] using hsecond
  have hserial : Dns.be32 msg nameEnd = serial.val := by
    simpa [msg, rd, flatRData, nameEnd, List.append_assoc, Nat.add_assoc] using
      be32_word (before ++ first.flat ++ second.flat) after [] [refresh, retry, expire, minimum] serial
  have hrefresh : Dns.be32 msg (nameEnd + 4) = refresh.val := by
    simpa [msg, rd, flatRData, nameEnd, List.append_assoc, Nat.add_assoc] using
      be32_word (before ++ first.flat ++ second.flat) after [serial] [retry, expire, minimum] refresh
  have hretry : Dns.be32 msg (nameEnd + 8) = retry.val := by
    simpa [msg, rd, flatRData, nameEnd, List.append_assoc, Nat.add_assoc] using
      be32_word (before ++ first.flat ++ second.flat) after [serial, refresh] [expire, minimum] retry
  have hexpire : Dns.be32 msg (nameEnd + 12) = expire.val := by
    simpa [msg, rd, flatRData, nameEnd, List.append_assoc, Nat.add_assoc] using
      be32_word (before ++ first.flat ++ second.flat) after [serial, refresh, retry] [minimum] expire
  have hminimum : Dns.be32 msg (nameEnd + 16) = minimum.val := by
    simpa [msg, rd, flatRData, nameEnd, List.append_assoc, Nat.add_assoc] using
      be32_word (before ++ first.flat ++ second.flat) after [serial, refresh, retry, expire] [] minimum
  refine ⟨entries2, ?_⟩
  change Dns.decodeRData msg false tbl .soa before.length limit = _
  simp only [Dns.decodeRData, hfirst', hsecond', bind, Except.bind, Dns.expectEnd]
  rw [ite_eq_left (by simp only [limit, nameEnd, hlen]; omega)]
  simp only [pure, Except.pure, hserial, hrefresh, hretry, hexpire, hminimum, bits_value]

theorem extensionLayout_append (before data after : Dns.Bytes) (fmt : Dns.RDataFormat)
    (start limit : Nat) (hstart : start ≤ limit) (hlimit : limit ≤ data.length)
    {fixed count : Nat} (h : Dns.extensionLayout data fmt start limit = .ok (fixed, count)) :
    Dns.extensionLayout (before ++ data ++ after) fmt (before.length + start)
      (before.length + limit) = .ok (fixed, count) := by
  cases fmt with
  | caa =>
    simp only [Dns.extensionLayout] at h ⊢
    split at h
    · cases h
    · rename_i hvalid
      have ho := octet_append_window before data after (start + 1) (by omega)
      simp only [Nat.add_assoc] at ho ⊢
      rw [ho, ite_eq_right (by omega)]
      exact h
  | a6 =>
    simp only [Dns.extensionLayout] at h ⊢
    split at h
    · cases h
    · rename_i hvalid
      have ho := octet_append_window before data after start (by omega)
      rw [ho, ite_eq_right (by omega)]
      exact h
  | naptr =>
    simp only [Dns.extensionLayout, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i hvalid
      split at h
      · cases h
      · rename_i first hfirst
        obtain ⟨chars1, pos1⟩ := first
        simp only at h
        split at h
        · cases h
        · rename_i second hsecond
          obtain ⟨chars2, pos2⟩ := second
          simp only at h
          split at h
          · cases h
          · rename_i third hthird
            obtain ⟨chars3, pos3⟩ := third
            have hfirst' := decodeCharString_append before data after limit (start + 4) hlimit hfirst
            have hsecond' := decodeCharString_append before data after limit pos1 hlimit hsecond
            have hthird' := decodeCharString_append before data after limit pos2 hlimit hthird
            simp only [Dns.extensionLayout, bind, Except.bind, Nat.add_assoc]
            rw [ite_eq_right (by omega)]
            simp only [hfirst', hsecond', hthird']
            simpa only [pure, Except.pure, Nat.add_sub_add_left] using h
  | _ => simpa only [Dns.extensionLayout] using h

theorem typeBitmaps_append (before data after : Dns.Bytes) (limit pos : Nat) (previous : Option Nat)
    (hlimit : limit ≤ data.length) (h : Dns.typeBitmaps data limit pos previous = true) :
    Dns.typeBitmaps (before ++ data ++ after) (before.length + limit)
      (before.length + pos) previous = true := by
  rw [Dns.typeBitmaps] at h
  split at h
  · rename_i hpos
    dsimp only at h
    split at h
    · rename_i hspan
      have ho := octet_append_window before data after pos (by omega)
      have hn := octet_append_window before data after (pos + 1) (by omega)
      have hl := octet_append_window before data after (pos + 1 + Dns.octet data (pos + 1)) (by omega)
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hp, hlzero⟩, ht⟩ := h
      have ih := typeBitmaps_append before data after limit
        (pos + 2 + Dns.octet data (pos + 1)) (some (Dns.octet data pos)) hlimit ht
      rw [Dns.typeBitmaps, dite_eq_left (by omega)]
      simp only [Nat.add_assoc] at ih hl hlzero ⊢
      rw [hn, ite_eq_left (by omega), ho, hl, ih]
      simp [hp, hlzero]
    · cases h
  · rename_i hpos
    have heq : pos = limit := beq_iff_eq.mp h
    subst heq
    rw [Dns.typeBitmaps, dite_eq_right (by omega)]
    simp
termination_by limit - pos
decreasing_by omega

theorem svcParams_append (before data after : Dns.Bytes) (limit pos : Nat) (previous : Option Nat)
    (hlimit : limit ≤ data.length) (h : Dns.svcParams data limit pos previous = true) :
    Dns.svcParams (before ++ data ++ after) (before.length + limit)
      (before.length + pos) previous = true := by
  rw [Dns.svcParams] at h
  split at h
  · rename_i hpos
    dsimp only at h
    split at h
    · rename_i hspan
      have hk := be16_append_window before data after pos (by omega)
      have hn := be16_append_window before data after (pos + 2) (by omega)
      simp only [Bool.and_eq_true] at h
      obtain ⟨hp, ht⟩ := h
      have ih := svcParams_append before data after limit
        (pos + 4 + Dns.be16 data (pos + 2)) (some (Dns.be16 data pos)) hlimit ht
      rw [Dns.svcParams, dite_eq_left (by omega)]
      simp only [Nat.add_assoc] at ih ⊢
      rw [hn, ite_eq_left (by omega), hk, ih]
      simp [hp]
    · cases h
  · rename_i hpos
    have heq : pos = limit := beq_iff_eq.mp h
    subst heq
    rw [Dns.svcParams, dite_eq_right (by omega)]
    simp
termination_by limit - pos
decreasing_by omega

theorem decodeRDataNames_length {data : Dns.Bytes} {compressed : Bool} {limit : Nat} :
    ∀ (count : Nat) {pos endPos : Nat} {tbl entries : Dns.Table} {names : List Dns.Name},
    Dns.decodeRDataNames data compressed limit count pos tbl = .ok (names, endPos, entries) →
      names.length = count
  | 0, _, _, _, _, _, h => by
    simp only [Dns.decodeRDataNames, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, _⟩ := h
    rfl
  | count + 1, pos, endPos, tbl, entries, names, h => by
    simp only [Dns.decodeRDataNames, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i name _
      obtain ⟨n, p, fields⟩ := name
      simp only at h
      split at h
      · cases h
      · rename_i tail htail
        obtain ⟨ns, endPos', entries'⟩ := tail
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _, _⟩ := h
        simpa using congrArg Nat.succ (decodeRDataNames_length count htail)

theorem decodeRDataNames_flat : ∀ (names : List Dns.Name),
    (∀ name ∈ names, name.Valid) → ∀ (before after : Dns.Bytes) (tbl : Dns.Table) (limit : Nat),
    before.length + (names.flatMap Dns.Name.flat).length ≤ limit →
    ∃ entries, Dns.decodeRDataNames (before ++ names.flatMap Dns.Name.flat ++ after) false limit
      names.length before.length tbl = .ok (names, before.length + (names.flatMap Dns.Name.flat).length, entries)
  | [], _, before, after, tbl, limit, _ => by
    exact ⟨tbl, rfl⟩
  | name :: names, hvalid, before, after, tbl, limit, hlimit => by
    have hnameValid := hvalid name List.mem_cons_self
    have hlen : ((name :: names).flatMap Dns.Name.flat).length =
        name.flat.length + (names.flatMap Dns.Name.flat).length := by simp
    obtain ⟨nameEntries, hname⟩ := decodeName_flat_with_limit name hnameValid before
      (names.flatMap Dns.Name.flat ++ after) [] limit (by rw [hlen] at hlimit; omega)
    obtain ⟨entries, hnames⟩ := decodeRDataNames_flat names
      (fun n hn => hvalid n (List.mem_cons_of_mem _ hn)) (before ++ name.flat) after
      (nameEntries ++ tbl) limit (by
        simp only [List.length_append]
        rw [hlen] at hlimit
        omega)
    have hbytes : before ++ (name :: names).flatMap Dns.Name.flat ++ after =
        (before ++ name.flat) ++ names.flatMap Dns.Name.flat ++ after := by
      simp [List.append_assoc]
    have hbytes' : before ++ name.flat ++ (names.flatMap Dns.Name.flat ++ after) =
        before ++ (name :: names).flatMap Dns.Name.flat ++ after := by
      simp [List.append_assoc]
    rw [hbytes'] at hname
    rw [← hbytes] at hnames
    simp only [List.length_append] at hnames
    refine ⟨entries, ?_⟩
    simp only [Dns.decodeRDataNames, List.length_cons, Bool.false_eq_true, ite_false,
      hname, bind, Except.bind, hnames, pure, Except.pure]
    simp [Nat.add_assoc]

theorem decodeExtension_flat (fmt : Dns.RDataFormat) (fixed suffix : Dns.Bytes)
    (names : List Dns.Name) (hnames : ∀ n ∈ names, n.Valid)
    {sourceEntries : Dns.Table}
    (hload : Dns.decodeExtension (fixed ++ names.flatMap Dns.Name.flat ++ suffix) false [] fmt 0
      (fixed ++ names.flatMap Dns.Name.flat ++ suffix).length =
        .ok (.fields fixed names suffix, sourceEntries))
    (before after : Dns.Bytes) (tbl : Dns.Table) :
    ∃ entries, Dns.decodeExtension (before ++ (fixed ++ names.flatMap Dns.Name.flat ++ suffix) ++ after)
      false tbl fmt before.length (before.length + (fixed ++ names.flatMap Dns.Name.flat ++ suffix).length) =
        .ok (.fields fixed names suffix, entries) := by
  let data := fixed ++ names.flatMap Dns.Name.flat ++ suffix
  change Dns.decodeExtension data false [] fmt 0 data.length = _ at hload
  simp only [Dns.decodeExtension, bind, Except.bind, Nat.zero_add, Bool.false_and] at hload
  split at hload
  · cases hload
  · rename_i layout hlayout
    obtain ⟨prefixLen, count⟩ := layout
    simp only at hload
    split at hload
    · cases hload
    · rename_i hprefix
      split at hload
      · cases hload
      · rename_i decoded hdecoded
        obtain ⟨decodedNames, nameEnd, decodedEntries⟩ := decoded
        have hshape : Dns.slice data 0 prefixLen = fixed ∧ decodedNames = names ∧
            Dns.slice data nameEnd (data.length - nameEnd) = suffix := by
          have hs := hload
          cases fmt <;> simp only [Dns.expectEnd, pure, Except.pure] at hs
          all_goals repeat' split at hs
          all_goals first
            | (simp only [Except.ok.injEq, Prod.mk.injEq, Dns.RData.fields.injEq] at hs; exact hs.1)
            | cases hs
        have hfixedLen : prefixLen = fixed.length := by
          have hlen := congrArg List.length hshape.1
          simpa [Dns.slice, Nat.min_eq_left (Nat.le_of_not_gt hprefix)] using hlen
        have hcount : count = names.length := by
          rw [← hshape.2.1]
          exact (decodeRDataNames_length count hdecoded).symm
        subst prefixLen count
        rw [hshape.2.1] at hdecoded
        obtain ⟨builtEntries, hbuilt⟩ := decodeRDataNames_flat names hnames fixed suffix [] data.length (by
          simp only [data, List.length_append]
          omega)
        rw [hdecoded] at hbuilt
        simp only [Except.ok.injEq, Prod.mk.injEq] at hbuilt
        obtain ⟨_, hend, _⟩ := hbuilt
        subst nameEnd
        have hdataNames : fixed.length + (names.flatMap Dns.Name.flat).length ≤ data.length := by
          simp only [data, List.length_append]
          omega
        obtain ⟨entries, htarget⟩ := decodeRDataNames_flat names hnames (before ++ fixed)
          (suffix ++ after) tbl (before.length + data.length) (by
            simp only [List.length_append]
            omega)
        have htarget' : Dns.decodeRDataNames (before ++ data ++ after) false (before.length + data.length)
            names.length (before.length + fixed.length) tbl =
              .ok (names, before.length + (fixed.length + (names.flatMap Dns.Name.flat).length), entries) := by
          simpa only [data, List.append_assoc, List.length_append, Nat.add_assoc] using htarget
        have hlayout' := extensionLayout_append before data after fmt 0 data.length (by omega) (Nat.le_refl _) hlayout
        simp only [Nat.add_zero] at hlayout'
        have hfixed := slice_append_window before data after 0 fixed.length (by omega)
        simp only [Nat.add_zero] at hfixed
        rw [hshape.1] at hfixed
        have hsuffix := slice_append_window before data after
          (fixed.length + (names.flatMap Dns.Name.flat).length)
          (data.length - (fixed.length + (names.flatMap Dns.Name.flat).length)) (by omega)
        rw [hshape.2.2] at hsuffix
        refine ⟨entries, ?_⟩
        change Dns.decodeExtension (before ++ data ++ after) false tbl fmt before.length
          (before.length + data.length) = _
        simp only [Dns.decodeExtension, bind, Except.bind, Bool.false_and]
        rw [hlayout']
        simp only
        rw [ite_eq_right (by omega), htarget']
        simp only [Nat.add_sub_add_left, hfixed, hsuffix, pure, Except.pure]
        rw [hshape.1, hshape.2.1, hshape.2.2] at hload
        generalize hpdef : fixed.length + (names.flatMap Dns.Name.flat).length = p at *
        simp only [Nat.add_left_cancel_iff]
        cases fmt with
        | nxt =>
          simp only at hload ⊢
          split at hload
          · cases hload
          · rename_i hne
            have hp : p < data.length := by omega
            have ho := octet_append_window before data after p hp
            rw [ite_eq_right hne, ho]
            split at hload
            · rename_i hhigh
              rw [ite_eq_left hhigh]
              split at hload
              · cases hload
              · rename_i hgood
                have he : (before.length + data.length) - 1 = before.length + (data.length - 1) := by omega
                have hlast := octet_append_window before data after (data.length - 1) (by omega)
                have hp3 := octet_append_window before data after (p + 3) (by omega)
                rw [he, hlast]
                have hp3' : Dns.octet (before ++ data ++ after) (before.length + p + 3) =
                    Dns.octet data (p + 3) := by simpa only [Nat.add_assoc] using hp3
                rw [hp3', ite_eq_right hgood]
            · rename_i hhigh
              rw [ite_eq_right hhigh]
        | nsec =>
          simp only at hload ⊢
          split at hload
          · cases hload
          · rename_i hgood
            have hb : Dns.typeBitmaps data data.length p = true := by
              cases he : Dns.typeBitmaps data data.length p <;> simp_all
            have hb' := typeBitmaps_append before data after data.length p none (Nat.le_refl _) hb
            have hne : p ≠ data.length := fun he => hgood (Or.inl he)
            rw [hb', ite_eq_right (by simp [hne])]
        | svcb =>
          simp only at hload ⊢
          split at hload
          · cases hload
          · rename_i hgood
            have hb : Dns.svcParams data data.length p = true := by
              cases he : Dns.svcParams data data.length p <;> simp_all
            have hb' := svcParams_append before data after data.length p none (Nat.le_refl _) hb
            rw [hb', ite_eq_right (by decide)]
        | caa =>
          simp only at hload ⊢
          have he2 : 2 ≤ data.length := by
            simp only [Dns.extensionLayout, Nat.zero_add] at hlayout
            split at hlayout
            · cases hlayout
            · omega
          have hs := slice_append_window before data after 2 (fixed.length - 2) (by omega)
          rw [hs]
          split at hload
          · cases hload
          · rename_i hgood
            rw [ite_eq_right hgood]
        | tsig =>
          simp only at hload ⊢
          split at hload
          · cases hload
          · rename_i hten
            have hmac := be16_append_window before data after (p + 8) (by omega)
            have hmac' : Dns.be16 (before ++ data ++ after) (before.length + p + 8) =
                Dns.be16 data (p + 8) := by simpa only [Nat.add_assoc] using hmac
            rw [ite_eq_right (by omega)]
            simp only [hmac']
            split at hload
            · cases hload
            · rename_i hsix
              have hother := be16_append_window before data after (p + 10 + Dns.be16 data (p + 8) + 4) (by omega)
              have hother' : Dns.be16 (before ++ data ++ after)
                  (before.length + p + 10 + Dns.be16 data (p + 8) + 4) =
                    Dns.be16 data (p + 10 + Dns.be16 data (p + 8) + 4) := by
                simpa only [Nat.add_assoc] using hother
              rw [ite_eq_right (by omega)]
              simp only [hother']
              simp only [Dns.expectEnd] at hload ⊢
              by_cases heq : p + 10 + Dns.be16 data (p + 8) + 6 +
                  Dns.be16 data (p + 10 + Dns.be16 data (p + 8) + 4) = data.length
              ·
                rw [ite_eq_left (by omega)]
                rfl
              · simp only [heq, ite_false] at hload
                cases hload
        | _ => first
          | rfl
          | (simp only [Dns.expectEnd] at hload ⊢
             by_cases heq : p = data.length
             ·
               rw [ite_eq_left (by omega)]
               rfl
             · simp only [heq, ite_false] at hload
               cases hload)

set_option maxHeartbeats 2000000 in
theorem decodeRData_flat (rd : Dns.RData) (fmt : Dns.RDataFormat) (hnames : RDataNamesValid rd)
    {sourceEntries : Dns.Table}
    (hload : Dns.decodeRData (flatRData rd) false [] fmt 0 (flatRData rd).length = .ok (rd, sourceEntries))
    (before after : Dns.Bytes) (tbl : Dns.Table) :
    ∃ entries, Dns.decodeRData (before ++ flatRData rd ++ after) false tbl fmt
      before.length (before.length + (flatRData rd).length) = .ok (rd, entries) := by
  cases fmt with
  | a =>
    have hshape : ∃ addr, rd = .a addr := by
      simp only [Dns.decodeRData, Dns.expectEnd, bind, Except.bind, pure, Except.pure] at hload
      repeat' split at hload
      all_goals first
        | (simp only [Except.ok.injEq, Prod.mk.injEq] at hload; exact ⟨_, hload.1.symm⟩)
        | cases hload
    obtain ⟨addr, rfl⟩ := hshape
    exact ⟨tbl, decodeRData_a_flat addr before after tbl⟩
  | aaaa =>
    have hshape : ∃ addr, rd = .aaaa addr := by
      simp only [Dns.decodeRData, Dns.expectEnd, bind, Except.bind, pure, Except.pure] at hload
      repeat' split at hload
      all_goals first
        | (simp only [Except.ok.injEq, Prod.mk.injEq] at hload; exact ⟨_, hload.1.symm⟩)
        | cases hload
    obtain ⟨addr, rfl⟩ := hshape
    exact ⟨tbl, decodeRData_aaaa_flat addr before after tbl⟩
  | ns =>
    obtain ⟨name, hrd⟩ := singleName_result_shape (mk := Dns.RData.ns) hload
    subst hrd
    exact decodeNameRData_flat .ns name hnames before after tbl
  | md =>
    obtain ⟨name, hrd⟩ := singleName_result_shape (mk := Dns.RData.md) hload
    subst hrd
    exact decodeNameRData_flat .md name hnames before after tbl
  | mf =>
    obtain ⟨name, hrd⟩ := singleName_result_shape (mk := Dns.RData.mf) hload
    subst hrd
    exact decodeNameRData_flat .mf name hnames before after tbl
  | cname =>
    obtain ⟨name, hrd⟩ := singleName_result_shape (mk := Dns.RData.cname) hload
    subst hrd
    exact decodeNameRData_flat .cname name hnames before after tbl
  | mb =>
    obtain ⟨name, hrd⟩ := singleName_result_shape (mk := Dns.RData.mb) hload
    subst hrd
    exact decodeNameRData_flat .mb name hnames before after tbl
  | mg =>
    obtain ⟨name, hrd⟩ := singleName_result_shape (mk := Dns.RData.mg) hload
    subst hrd
    exact decodeNameRData_flat .mg name hnames before after tbl
  | mr =>
    obtain ⟨name, hrd⟩ := singleName_result_shape (mk := Dns.RData.mr) hload
    subst hrd
    exact decodeNameRData_flat .mr name hnames before after tbl
  | ptr =>
    obtain ⟨name, hrd⟩ := singleName_result_shape (mk := Dns.RData.ptr) hload
    subst hrd
    exact decodeNameRData_flat .ptr name hnames before after tbl
  | soa =>
    have hshape : ∃ first second serial refresh retry expire minimum,
        rd = .soa first second serial refresh retry expire minimum := by
      simp only [Dns.decodeRData, Dns.expectEnd, bind, Except.bind, pure, Except.pure] at hload
      repeat' first | dsimp only at hload | split at hload
      all_goals first
        | (simp only [Except.ok.injEq, Prod.mk.injEq] at hload; exact ⟨_, _, _, _, _, _, _, hload.1.symm⟩)
        | cases hload
    obtain ⟨first, second, serial, refresh, retry, expire, minimum, rfl⟩ := hshape
    exact decodeRData_soa_flat first second hnames.1 hnames.2 serial refresh retry expire minimum before after tbl
  | minfo =>
    have hshape : ∃ first second, rd = .minfo first second := by
      simp only [Dns.decodeRData, Dns.expectEnd, bind, Except.bind, pure, Except.pure] at hload
      repeat' first | dsimp only at hload | split at hload
      all_goals first
        | (simp only [Except.ok.injEq, Prod.mk.injEq] at hload; exact ⟨_, _, hload.1.symm⟩)
        | cases hload
    obtain ⟨first, second, rfl⟩ := hshape
    exact decodeRData_minfo_flat first second hnames.1 hnames.2 before after tbl
  | mx =>
    have hshape : ∃ preference name, rd = .mx preference name := by
      simp only [Dns.decodeRData, Dns.expectEnd, bind, Except.bind, pure, Except.pure] at hload
      repeat' first | dsimp only at hload | split at hload
      all_goals first
        | (simp only [Except.ok.injEq, Prod.mk.injEq] at hload; exact ⟨_, _, hload.1.symm⟩)
        | cases hload
    obtain ⟨preference, name, rfl⟩ := hshape
    exact decodeRData_mx_flat preference name hnames before after tbl
  | hinfo => exact ⟨tbl, decodeRData_hinfo_append before (flatRData rd) after tbl hload⟩
  | txt => exact ⟨tbl, decodeRData_txt_append before (flatRData rd) after tbl hload⟩
  | wks => exact ⟨tbl, decodeRData_wks_append before (flatRData rd) after tbl hload⟩
  | null =>
    have hshape : ∃ bytes, rd = .null bytes := by
      simp only [Dns.decodeRData, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hload
      exact ⟨_, hload.1.symm⟩
    obtain ⟨bytes, rfl⟩ := hshape
    exact ⟨tbl, decodeRData_null_flat bytes before after tbl⟩
  | unknown =>
    have hshape : ∃ bytes, rd = .unknown bytes := by
      simp only [Dns.decodeRData, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hload
      exact ⟨_, hload.1.symm⟩
    obtain ⟨bytes, rfl⟩ := hshape
    exact ⟨tbl, decodeRData_unknown_flat bytes before after tbl⟩
  | _ =>
    have hshape : ∃ fixed names suffix, rd = .fields fixed names suffix := by
      simp only [Dns.decodeRData, Dns.decodeExtension, Dns.expectEnd,
        bind, Except.bind, pure, Except.pure] at hload
      repeat' first | dsimp only at hload | split at hload
      all_goals first
        | (simp only [Except.ok.injEq, Prod.mk.injEq] at hload; exact ⟨_, _, _, hload.1.symm⟩)
        | cases hload
    obtain ⟨fixed, names, suffix, rfl⟩ := hshape
    exact decodeExtension_flat _ fixed suffix names hnames hload before after tbl

theorem rdataOnLoad_flat {r : Dns.RR} (h : RDataOnLoad r)
    (before after : Dns.Bytes) (tbl : Dns.Table) :
    ∃ entries, Dns.decodeRData (before ++ flatRData r.rdata ++ after) false tbl
      (Dns.rdataFormat r.type.val r.rclass.val) before.length
        (before.length + (flatRData r.rdata).length) = .ok (r.rdata, entries) := by
  have hnames := rdataOnLoad_names_valid h
  unfold RDataOnLoad at h
  cases hd : Dns.decodeRData (flatRData r.rdata) false []
      (Dns.rdataFormat r.type.val r.rclass.val) 0 (flatRData r.rdata).length with
  | error e => simp [hd] at h
  | ok result =>
    obtain ⟨rd, entries⟩ := result
    have heq : rd = r.rdata := by simpa [hd] using h.2
    subst heq
    exact decodeRData_flat _ _ hnames hd before after tbl

#print axioms beBytes_length
#print axioms beNat_append_byte
#print axioms beNat_beBytes
#print axioms be32_after_prefix
#print axioms readLabels_flat_with_limit
#print axioms decodeName_flat_with_limit
#print axioms octet_append_window
#print axioms slice_append_window
#print axioms be16_append_window
#print axioms be32_append_window
#print axioms decodeCharString_append
#print axioms decodeCharStrings_append
#print axioms decodeRData_a_flat
#print axioms decodeRData_aaaa_flat
#print axioms decodeRData_unknown_flat
#print axioms decodeRData_null_flat
#print axioms singleName_result_shape
#print axioms decodeNameRData_flat
#print axioms decodeRData_hinfo_append
#print axioms decodeRData_txt_append
#print axioms decodeRData_wks_append
#print axioms decodeNamePair_flat
#print axioms decodeRData_minfo_flat
#print axioms decodeRData_mx_flat
#print axioms flat32_length
#print axioms be32_word
#print axioms decodeRData_soa_flat
#print axioms extensionLayout_append
#print axioms typeBitmaps_append
#print axioms svcParams_append
#print axioms decodeRDataNames_length
#print axioms decodeRDataNames_flat
#print axioms decodeExtension_flat
#print axioms decodeRData_flat
#print axioms rdataOnLoad_flat

end DnsEngine.Interface
