import DnsLiteralRecord

namespace DnsEngine.Interface

theorem namePair_literalSpelling (first second : Dns.Name) (hf : first.Valid) (hs : second.Valid)
    (before trailing after : Dns.Bytes) (tbl : Dns.Table) (limit : Nat)
    (hlimit : before.length + first.flat.length + second.flat.length ≤ limit) :
    (first.literalSpelling (before ++ first.flat ++ second.flat ++ trailing ++ after) before.length &&
      match Dns.decodeName (before ++ first.flat ++ second.flat ++ trailing ++ after) tbl limit before.length with
      | .ok (_, pos, _) => second.literalSpelling (before ++ first.flat ++ second.flat ++ trailing ++ after) pos
      | .error _ => false) = true := by
  obtain ⟨_, _, hname, _⟩ := decodeNamePair_flat first second hf hs before trailing after tbl limit hlimit
  have hfirst := name_literalSpelling_flat first hf.1 before (second.flat ++ trailing ++ after)
  have hfirst' : first.literalSpelling (before ++ first.flat ++ second.flat ++ trailing ++ after) before.length = true := by
    simpa only [List.append_assoc] using hfirst
  have hsecond := name_literalSpelling_flat second hs.1 (before ++ first.flat) (trailing ++ after)
  have hsecond' : second.literalSpelling (before ++ first.flat ++ second.flat ++ trailing ++ after)
      (before.length + first.flat.length) = true := by
    simpa only [List.append_assoc, List.length_append] using hsecond
  simp only [hfirst', hname, hsecond', Bool.true_and]

theorem rdata_literalSpelling_flat (rd : Dns.RData) (h : RDataNamesValid rd)
    (before after : Dns.Bytes) (tbl : Dns.Table) :
    rd.literalSpelling (before ++ flatRData rd ++ after) tbl before.length
      (before.length + (flatRData rd).length) = true := by
  cases rd with
  | ns name => exact name_literalSpelling_flat name h.1 before after
  | md name => exact name_literalSpelling_flat name h.1 before after
  | mf name => exact name_literalSpelling_flat name h.1 before after
  | cname name => exact name_literalSpelling_flat name h.1 before after
  | mb name => exact name_literalSpelling_flat name h.1 before after
  | mg name => exact name_literalSpelling_flat name h.1 before after
  | mr name => exact name_literalSpelling_flat name h.1 before after
  | ptr name => exact name_literalSpelling_flat name h.1 before after
  | mx preference name =>
    have hs := name_literalSpelling_flat name h.1 (before ++ Dns.beBytes 2 preference.val) after
    simpa only [flatRData, Dns.RData.literalSpelling, List.length_append, beBytes_length, List.append_assoc] using hs
  | minfo first second =>
    have hs := namePair_literalSpelling first second h.1 h.2 before [] after tbl
      (before.length + (flatRData (.minfo first second)).length) (by
        simp only [flatRData, List.length_append]
        omega)
    simp only [Dns.RData.literalSpelling, flatRData, List.append_assoc, List.append_nil] at hs ⊢
    split at hs <;> simp_all
  | soa first second serial refresh retry expire minimum =>
    have hs := namePair_literalSpelling first second h.1 h.2 before
      ([serial, refresh, retry, expire, minimum].flatMap fun w => Dns.beBytes 4 w.val) after tbl
      (before.length + (flatRData (.soa first second serial refresh retry expire minimum)).length) (by
        simp only [flatRData, List.length_append, flat32_length, List.length_cons, List.length_nil]
        omega)
    simp only [Dns.RData.literalSpelling, flatRData, List.append_assoc] at hs ⊢
    split at hs <;> simp_all
  | _ => rfl

def flatRR (r : Dns.RR) : Dns.Bytes :=
  r.name.flat ++ Dns.beBytes 2 r.type.val ++ Dns.beBytes 2 r.rclass.val ++
    Dns.beBytes 4 r.ttlRaw.val ++ Dns.beBytes 2 (flatRData r.rdata).length ++ flatRData r.rdata

theorem flatRR_length (r : Dns.RR) : (flatRR r).length = r.name.flat.length + 10 + (flatRData r.rdata).length := by
  simp only [flatRR, List.length_append, beBytes_length]

theorem decodeRecord_flatRR (r : Dns.RR) (hn : r.name.Valid) (hrd : RDataOnLoad r)
    (htype : r.type.val ≠ Dns.RRType.opt) (before after : Dns.Bytes) (tbl : Dns.Table) :
    ∃ entries, Dns.decodeRecord (before ++ flatRR r ++ after) false tbl before.length =
      .ok (.rr r, before.length + (flatRR r).length, entries) := by
  let fields := Dns.beBytes 2 r.type.val ++ Dns.beBytes 2 r.rclass.val ++
    Dns.beBytes 4 r.ttlRaw.val ++ Dns.beBytes 2 (flatRData r.rdata).length ++ flatRData r.rdata
  let msg := before ++ flatRR r ++ after
  let ownerEnd := before.length + r.name.flat.length
  let dataStart := ownerEnd + 10
  let dataEnd := dataStart + (flatRData r.rdata).length
  obtain ⟨ownerEntries, howner⟩ := decodeName_flat_with_limit r.name hn before (fields ++ after) tbl msg.length (by
    simp only [msg, List.length_append, flatRR_length]
    omega)
  have howner' : Dns.decodeName msg tbl msg.length before.length = .ok (r.name, ownerEnd, ownerEntries) := by
    simpa only [msg, flatRR, fields, ownerEnd, List.append_assoc] using howner
  have ht : Dns.be16 msg ownerEnd = r.type.val := by
    have ht := be16_after_prefix (before ++ r.name.flat)
      (Dns.beBytes 2 r.rclass.val ++ Dns.beBytes 4 r.ttlRaw.val ++
        Dns.beBytes 2 (flatRData r.rdata).length ++ flatRData r.rdata ++ after) r.type
    simpa only [msg, flatRR, ownerEnd, List.length_append, List.append_assoc] using ht
  have hc : Dns.be16 msg (ownerEnd + 2) = r.rclass.val := by
    have hc := be16_after_prefix (before ++ r.name.flat ++ Dns.beBytes 2 r.type.val)
      (Dns.beBytes 4 r.ttlRaw.val ++ Dns.beBytes 2 (flatRData r.rdata).length ++ flatRData r.rdata ++ after) r.rclass
    simpa only [msg, flatRR, ownerEnd, List.length_append, beBytes_length, List.append_assoc, Nat.add_assoc] using hc
  have httl : Dns.be32 msg (ownerEnd + 4) = r.ttlRaw.val := by
    have hh := be32_after_prefix (before ++ r.name.flat ++ Dns.beBytes 2 r.type.val ++ Dns.beBytes 2 r.rclass.val)
      (Dns.beBytes 2 (flatRData r.rdata).length ++ flatRData r.rdata ++ after) r.ttlRaw
    simpa [msg, flatRR, ownerEnd, List.length_append, beBytes_length, List.append_assoc, Nat.add_assoc] using hh
  have hsize : (flatRData r.rdata).length < 2^16 := hrd.1
  have hrdlen : Dns.be16 msg (ownerEnd + 8) = (flatRData r.rdata).length := by
    have hh := be16_after_prefix
      (before ++ r.name.flat ++ Dns.beBytes 2 r.type.val ++ Dns.beBytes 2 r.rclass.val ++ Dns.beBytes 4 r.ttlRaw.val)
      (flatRData r.rdata ++ after) ⟨(flatRData r.rdata).length, hsize⟩
    simpa [msg, flatRR, ownerEnd, List.length_append, beBytes_length, List.append_assoc, Nat.add_assoc] using hh
  obtain ⟨entries, hdata⟩ := rdataOnLoad_flat hrd
    (before ++ r.name.flat ++ Dns.beBytes 2 r.type.val ++ Dns.beBytes 2 r.rclass.val ++
      Dns.beBytes 4 r.ttlRaw.val ++ Dns.beBytes 2 (flatRData r.rdata).length) after ownerEntries
  have hdata' : Dns.decodeRData msg false ownerEntries (Dns.rdataFormat r.type.val r.rclass.val)
      dataStart dataEnd = .ok (r.rdata, entries) := by
    simpa [msg, flatRR, dataStart, dataEnd, ownerEnd, List.length_append,
      beBytes_length, List.append_assoc, Nat.add_assoc] using hdata
  dsimp only [dataStart, dataEnd] at hdata'
  refine ⟨entries, ?_⟩
  change Dns.decodeRecord msg false tbl before.length = _
  simp only [Dns.decodeRecord, howner', bind, Except.bind]
  rw [ite_eq_right (by simp only [msg, flatRR_length, List.length_append, ownerEnd]; omega)]
  rw [ht, hc, httl, hrdlen]
  rw [ite_eq_right (by simp only [msg, flatRR_length, List.length_append, ownerEnd]; omega), ite_eq_right htype]
  simp only [hdata', pure, Except.pure, bits_value]
  have hfields : Dns.RR.mk r.name r.type r.rclass r.ttlRaw r.rdata = r := by cases r; rfl
  rw [hfields]
  have hp : ownerEnd + 10 + (flatRData r.rdata).length = before.length + (flatRR r).length := by
    simp only [flatRR_length, ownerEnd]
    omega
  rw [hp]

theorem flatRR_spelling (r : Dns.RR) (hn : r.name.Valid) (hrd : RDataOnLoad r)
    (before after : Dns.Bytes) (tbl : Dns.Table) :
    ∃ ownerEntries,
      Dns.decodeName (before ++ flatRR r ++ after) tbl (before ++ flatRR r ++ after).length before.length =
        .ok (r.name, before.length + r.name.flat.length, ownerEntries) ∧
      r.name.literalSpelling (before ++ flatRR r ++ after) before.length = true ∧
      r.rdata.literalSpelling (before ++ flatRR r ++ after) ownerEntries
        (before.length + r.name.flat.length + 10) (before.length + (flatRR r).length) = true := by
  let fields := Dns.beBytes 2 r.type.val ++ Dns.beBytes 2 r.rclass.val ++
    Dns.beBytes 4 r.ttlRaw.val ++ Dns.beBytes 2 (flatRData r.rdata).length
  obtain ⟨ownerEntries, howner⟩ := decodeName_flat_with_limit r.name hn before
    (fields ++ flatRData r.rdata ++ after) tbl (before ++ flatRR r ++ after).length (by
      simp only [List.length_append, flatRR_length]
      omega)
  have hs := name_literalSpelling_flat r.name hn.1 before (fields ++ flatRData r.rdata ++ after)
  have hd := rdata_literalSpelling_flat r.rdata (rdataOnLoad_names_valid hrd)
    (before ++ r.name.flat ++ fields) after ownerEntries
  refine ⟨ownerEntries, ?_, ?_, ?_⟩
  · simpa only [flatRR, fields, List.append_assoc] using howner
  · simpa only [flatRR, fields, List.append_assoc] using hs
  · simpa only [flatRR, fields, List.append_assoc, List.length_append,
      beBytes_length, Nat.add_assoc] using hd

theorem flatRRs_correct (rs : List Dns.RR)
    (hrs : ∀ r ∈ rs, r.name.Valid ∧ RDataOnLoad r ∧ r.type.val ≠ Dns.RRType.opt)
    (before after : Dns.Bytes) (tbl : Dns.Table) :
    ∃ entries,
      Dns.decodeRecords (before ++ rs.flatMap flatRR ++ after) false rs.length tbl before.length =
        .ok (rs.map .rr, before.length + (rs.flatMap flatRR).length, entries) ∧
      Dns.recordSpellings (before ++ rs.flatMap flatRR ++ after) (rs.map .rr) tbl before.length = true := by
  induction rs generalizing before tbl with
  | nil => exact ⟨tbl, by simp [Dns.decodeRecords, pure, Except.pure], rfl⟩
  | cons r rs ih =>
    obtain ⟨hn, hrd, ht⟩ := hrs r List.mem_cons_self
    obtain ⟨firstEntries, hfirst⟩ := decodeRecord_flatRR r hn hrd ht before
      (rs.flatMap flatRR ++ after) tbl
    obtain ⟨ownerEntries, howner, hnameSpell, hdataSpell⟩ := flatRR_spelling r hn hrd before
      (rs.flatMap flatRR ++ after) tbl
    obtain ⟨entries, hrest, hspellRest⟩ := ih (fun s hs => hrs s (List.mem_cons_of_mem r hs))
      (before ++ flatRR r) firstEntries
    have hfirst' : Dns.decodeRecord (before ++ (r :: rs).flatMap flatRR ++ after) false
        tbl before.length = .ok (.rr r, (before ++ flatRR r).length, firstEntries) := by
      simpa only [List.flatMap_cons, List.append_assoc, List.length_append] using hfirst
    refine ⟨entries, ?_, ?_⟩
    · simp only [List.length_cons, Dns.decodeRecords, hfirst', bind, Except.bind]
      have hh := hrest
      simp only [List.append_assoc] at hh
      simp only [List.flatMap_cons, List.append_assoc]
      rw [hh]
      simp only [pure, Except.pure, List.map_cons, List.length_append, Nat.add_assoc]
    · have ho : Dns.decodeName (before ++ (r :: rs).flatMap flatRR ++ after) tbl
          (before ++ (r :: rs).flatMap flatRR ++ after).length before.length =
          .ok (r.name, before.length + r.name.flat.length, ownerEntries) := by
        simpa only [List.flatMap_cons, List.append_assoc] using howner
      simp only [List.map_cons, Dns.recordSpellings, hfirst', ho]
      have hn' : r.name.literalSpelling (before ++ (r :: rs).flatMap flatRR ++ after) before.length = true := by
        simpa only [List.flatMap_cons, List.append_assoc] using hnameSpell
      have hd' : r.rdata.literalSpelling (before ++ (r :: rs).flatMap flatRR ++ after) ownerEntries
          (before.length + r.name.flat.length + 10) (before ++ flatRR r).length = true := by
        simpa only [List.flatMap_cons, List.append_assoc, List.length_append] using hdataSpell
      rw [hn', hd']
      simpa only [List.flatMap_cons, List.append_assoc, Bool.true_and] using hspellRest

theorem flatQuestions_correct (qs : List Dns.Question)
    (hqs : ∀ q ∈ qs, q.qname.Valid) (before after : Dns.Bytes) (tbl : Dns.Table) :
    ∃ entries,
      Dns.decodeQuestions (before ++ qs.flatMap flatQuestion ++ after) qs.length tbl before.length =
        .ok (qs, before.length + (qs.flatMap flatQuestion).length, entries) ∧
      Dns.questionSpellings (before ++ qs.flatMap flatQuestion ++ after) qs tbl before.length =
        some (before.length + (qs.flatMap flatQuestion).length, entries) := by
  induction qs generalizing before tbl with
  | nil => exact ⟨tbl, by simp [Dns.decodeQuestions, pure, Except.pure], by simp [Dns.questionSpellings]⟩
  | cons q qs ih =>
    have hq := hqs q List.mem_cons_self
    obtain ⟨firstEntries, hfirst⟩ := decodeQuestion_flat q hq before
      (qs.flatMap flatQuestion ++ after) tbl
    obtain ⟨entries, hrest, hspellRest⟩ := ih (fun r hr => hqs r (List.mem_cons_of_mem q hr))
      (before ++ flatQuestion q) firstEntries
    have hfirst' : Dns.decodeQuestion (before ++ (q :: qs).flatMap flatQuestion ++ after)
        tbl before.length = .ok (q, (before ++ flatQuestion q).length, firstEntries) := by
      simpa only [List.flatMap_cons, List.append_assoc, List.length_append] using hfirst
    have hspell := name_literalSpelling_flat q.qname hq.1 before
      (Dns.beBytes 2 q.qtype.val ++ Dns.beBytes 2 q.qclass.val ++ qs.flatMap flatQuestion ++ after)
    have hspell' : q.qname.literalSpelling
        (before ++ (q :: qs).flatMap flatQuestion ++ after) before.length = true := by
      simpa only [List.flatMap_cons, flatQuestion, List.append_assoc] using hspell
    refine ⟨entries, ?_, ?_⟩
    · simp only [List.length_cons, Dns.decodeQuestions, hfirst', bind, Except.bind]
      have hh := hrest
      simp only [List.append_assoc] at hh
      simp only [List.flatMap_cons, List.append_assoc]
      rw [hh]
      simp only [pure, Except.pure, List.length_append, Nat.add_assoc]
    · simp only [Dns.questionSpellings, hspell', hfirst', ↓reduceIte]
      simpa only [List.flatMap_cons, List.append_assoc, List.length_append, Nat.add_assoc] using hspellRest

#print axioms flatQuestions_correct
#print axioms flatRR_spelling
#print axioms flatRRs_correct
#print axioms namePair_literalSpelling
#print axioms rdata_literalSpelling_flat
#print axioms flatRR_length
#print axioms decodeRecord_flatRR

end DnsEngine.Interface
