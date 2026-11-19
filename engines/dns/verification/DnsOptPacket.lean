import DnsLiteralPacket
import DnsLiteralOpt

namespace DnsEngine.Interface

theorem decodeRecords_append {msg : Dns.Bytes} : ∀ {n : Nat} {tbl tbl' : Dns.Table}
    {pos middle : Nat} {xs : List Dns.AdditionalRecord},
    Dns.decodeRecords msg false n tbl pos = .ok (xs, middle, tbl') →
    ∀ {k : Nat} {tbl'' : Dns.Table} {finish : Nat} {ys : List Dns.AdditionalRecord},
      Dns.decodeRecords msg false k tbl' middle = .ok (ys, finish, tbl'') →
      Dns.decodeRecords msg false (n+k) tbl pos = .ok (xs++ys, finish, tbl'')
  | 0, tbl, tbl', pos, middle, xs, hx, k, tbl'', finish, ys, hy => by
    simp only [Dns.decodeRecords, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    simpa using hy
  | n+1, tbl, tbl', pos, middle, xs, hx, k, tbl'', finish, ys, hy => by
    simp only [Dns.decodeRecords, bind, Except.bind] at hx
    split at hx
    · cases hx
    · rename_i first hfirst
      obtain ⟨r,p,entries⟩ := first
      simp only at hx
      split at hx
      · cases hx
      · rename_i rest hrest
        obtain ⟨tail,p',entries'⟩ := rest
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl,rfl,rfl⟩ := hx
        have hh := decodeRecords_append hrest hy
        rw [Nat.add_right_comm n 1 k]
        simp only [Dns.decodeRecords, hfirst, hh, bind, Except.bind, pure, Except.pure, List.cons_append]

theorem recordSpellings_append {msg : Dns.Bytes} : ∀ {xs : List Dns.AdditionalRecord}
    {tbl tbl' : Dns.Table} {pos middle : Nat},
    Dns.decodeRecords msg false xs.length tbl pos = .ok (xs,middle,tbl') →
    ∀ ys, Dns.recordSpellings msg (xs++ys) tbl pos =
      (Dns.recordSpellings msg xs tbl pos && Dns.recordSpellings msg ys tbl' middle)
  | [], tbl, tbl', pos, middle, hx, ys => by
    simp only [List.length_nil, Dns.decodeRecords, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hx
    obtain ⟨_,rfl,rfl⟩ := hx
    simp [Dns.recordSpellings]
  | x::xs, tbl, tbl', pos, middle, hx, ys => by
    simp only [List.length_cons, Dns.decodeRecords, bind, Except.bind] at hx
    split at hx
    · cases hx
    · rename_i first hfirst
      obtain ⟨r,p,entries⟩ := first
      simp only at hx
      split at hx
      · cases hx
      · rename_i rest hrest
        obtain ⟨tail,p',entries'⟩ := rest
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, List.cons.injEq] at hx
        obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := hx
        have hh := recordSpellings_append hrest ys
        simp only [List.cons_append, Dns.recordSpellings, hfirst]
        split <;> simp_all [Bool.and_assoc]

theorem flatOptList_correct (opt : Option Dns.Opt) (ho : ∀o, opt = some o → o.options = [])
    (before after : Dns.Bytes) (tbl : Dns.Table) :
    ∃ entries,
      Dns.decodeRecords (before ++ opt.toList.flatMap flatEmptyOpt ++ after) false opt.toList.length tbl before.length =
        .ok (opt.toList.map .opt, before.length + (opt.toList.flatMap flatEmptyOpt).length, entries) ∧
      Dns.recordSpellings (before ++ opt.toList.flatMap flatEmptyOpt ++ after) (opt.toList.map .opt) tbl before.length = true := by
  cases opt with
  | none => exact ⟨tbl, by simp [Dns.decodeRecords, pure, Except.pure], rfl⟩
  | some o =>
    obtain ⟨entries, hrecord⟩ := decodeRecord_flatEmptyOpt o (ho o rfl) before after tbl
    have hroot : Dns.Name.Valid [] := by constructor <;> simp [Dns.Name.wireLength]
    obtain ⟨ownerEntries, howner⟩ := decodeName_flat_with_limit [] hroot before
      (Dns.beBytes 2 Dns.RRType.opt ++ Dns.beBytes 2 o.udpPayloadSize.val ++
        Dns.beBytes 4 (optTtl o) ++ Dns.beBytes 2 0 ++ after) tbl
      (before ++ flatEmptyOpt o ++ after).length (by
        simp only [List.length_append, flatEmptyOpt_length, Dns.Name.flat]
        simp
        omega)
    have howner' : Dns.decodeName (before ++ flatEmptyOpt o ++ after) tbl
        (before ++ flatEmptyOpt o ++ after).length before.length =
        .ok ([], before.length + 1, ownerEntries) := by
      simpa [flatEmptyOpt, List.append_assoc, Dns.Name.flat] using howner
    refine ⟨entries, ?_, ?_⟩
    · simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.map_nil, List.length_cons, List.length_nil,
        Dns.decodeRecords, hrecord, bind, Except.bind, pure, Except.pure]
    · simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.map_nil, Dns.recordSpellings, hrecord, howner', Bool.true_and]

theorem flatAdditional_correct (rs : List Dns.RR) (opt : Option Dns.Opt)
    (hrs : ∀r ∈ rs, r.name.Valid ∧ RDataOnLoad r ∧ r.type.val ≠ Dns.RRType.opt)
    (ho : ∀o, opt = some o → o.options = []) (before after : Dns.Bytes) (tbl : Dns.Table) :
    ∃ entries,
      Dns.decodeRecords (before ++ rs.flatMap flatRR ++ opt.toList.flatMap flatEmptyOpt ++ after) false
        (rs.length + opt.toList.length) tbl before.length =
        .ok (rs.map .rr ++ opt.toList.map .opt,
          before.length + (rs.flatMap flatRR ++ opt.toList.flatMap flatEmptyOpt).length, entries) ∧
      Dns.recordSpellings (before ++ rs.flatMap flatRR ++ opt.toList.flatMap flatEmptyOpt ++ after)
        (rs.map .rr ++ opt.toList.map .opt) tbl before.length = true := by
  obtain ⟨rrEntries, hrr, hrrSpell⟩ := flatRRs_correct rs hrs before
    (opt.toList.flatMap flatEmptyOpt ++ after) tbl
  obtain ⟨entries, hopt, hoptSpell⟩ := flatOptList_correct opt ho
    (before ++ rs.flatMap flatRR) after rrEntries
  simp only [List.append_assoc, List.length_append] at hrr hrrSpell hopt hoptSpell
  have hdecoded := decodeRecords_append hrr hopt
  refine ⟨entries, ?_, ?_⟩
  · simpa only [List.append_assoc, List.length_append, Nat.add_assoc] using hdecoded
  · have hrr' : Dns.decodeRecords (before ++ (rs.flatMap flatRR ++ (opt.toList.flatMap flatEmptyOpt ++ after)))
        false (rs.map Dns.AdditionalRecord.rr).length tbl before.length =
        .ok (rs.map .rr, before.length + (rs.flatMap flatRR).length, rrEntries) := by
      simpa only [List.length_map] using hrr
    have hspell := recordSpellings_append hrr' (opt.toList.map .opt)
    rw [hrrSpell] at hspell
    simpa only [List.append_assoc, hoptSpell, Bool.true_and] using hspell

theorem optCount_rr_option (rs : List Dns.RR) (opt : Option Dns.Opt) :
    Dns.optCount (rs.map .rr ++ opt.toList.map .opt) = opt.toList.length := by
  induction rs with
  | nil => cases opt <;> rfl
  | cons r rs ih => simpa [Dns.optCount] using ih

def flatOptMessage (h : Dns.Header) (qs : List Dns.Question) (an ns ar : List Dns.RR)
    (opt : Option Dns.Opt) : Dns.Bytes :=
  flatHeader h qs.length an.length ns.length (ar.length + opt.toList.length) ++
    qs.flatMap flatQuestion ++ an.flatMap flatRR ++ ns.flatMap flatRR ++
    ar.flatMap flatRR ++ opt.toList.flatMap flatEmptyOpt

theorem flatOptMessage_length (h : Dns.Header) (qs : List Dns.Question) (an ns ar : List Dns.RR)
    (opt : Option Dns.Opt) :
    (flatOptMessage h qs an ns ar opt).length = 12 + (qs.flatMap flatQuestion).length +
      (an.flatMap flatRR).length + (ns.flatMap flatRR).length + (ar.flatMap flatRR).length +
      11 * opt.toList.length := by
  cases opt <;> simp [flatOptMessage, List.length_append, flatHeader_length, flatEmptyOpt_length, Nat.add_assoc]

theorem flatOptMessage_minimum_bound (h : Dns.Header) (qs : List Dns.Question) (opt : Option Dns.Opt)
    (hqs : ∀q ∈ qs, q.qname.Valid) (hq : qs.length ≤ 1) :
    (flatOptMessage h qs [] [] [] opt).length ≤ 282 := by
  have hb := flatOrdinaryMessage_minimum_bound h qs hqs hq
  simp only [flatOrdinaryMessage_length, List.flatMap_nil, List.length_nil, Nat.add_zero] at hb
  simp only [flatOptMessage_length, List.flatMap_nil, List.length_nil, Nat.add_zero]
  have ho : opt.toList.length ≤ 1 := by cases opt <;> simp
  omega

theorem optMessage_decode (h : Dns.Header) (qs : List Dns.Question) (an ns ar : List Dns.RR)
    (opt : Option Dns.Opt) (hqs : ∀q ∈ qs, q.qname.Valid)
    (hrs : ∀r ∈ an ++ ns ++ ar, r.name.Valid ∧ RDataOnLoad r ∧ r.type.val ≠ Dns.RRType.opt)
    (ho : ∀o, opt = some o → o.options = [])
    (hqd : qs.length < 2^16) (han : an.length < 2^16)
    (hns : ns.length < 2^16) (har : ar.length + opt.toList.length < 2^16) :
    Dns.decode (flatOptMessage h qs an ns ar opt) =
      .ok ⟨h, qs, an, ns, ar.map .rr ++ opt.toList.map .opt⟩ := by
  let header := flatHeader h qs.length an.length ns.length (ar.length + opt.toList.length)
  let msg := flatOptMessage h qs an ns ar opt
  obtain ⟨qentries, hq, _⟩ := flatQuestions_correct qs hqs header
    (an.flatMap flatRR ++ ns.flatMap flatRR ++ ar.flatMap flatRR ++ opt.toList.flatMap flatEmptyOpt) []
  obtain ⟨aentries, ha, _⟩ := flatRRs_correct an
    (fun r hr => hrs r (List.mem_append_left _ (List.mem_append_left _ hr)))
    (header ++ qs.flatMap flatQuestion)
    (ns.flatMap flatRR ++ ar.flatMap flatRR ++ opt.toList.flatMap flatEmptyOpt) qentries
  obtain ⟨nentries, hn, _⟩ := flatRRs_correct ns
    (fun r hr => hrs r (List.mem_append_left _ (List.mem_append_right _ hr)))
    (header ++ qs.flatMap flatQuestion ++ an.flatMap flatRR)
    (ar.flatMap flatRR ++ opt.toList.flatMap flatEmptyOpt) aentries
  obtain ⟨rentries, hr, _⟩ := flatAdditional_correct ar opt
    (fun r hr => hrs r (List.mem_append_right _ hr)) ho
    (header ++ qs.flatMap flatQuestion ++ an.flatMap flatRR ++ ns.flatMap flatRR) [] nentries
  have hcounts := flatHeader_counts h ⟨qs.length,hqd⟩ ⟨an.length,han⟩ ⟨ns.length,hns⟩
    ⟨ar.length + opt.toList.length,har⟩
    (qs.flatMap flatQuestion ++ an.flatMap flatRR ++ ns.flatMap flatRR ++
      ar.flatMap flatRR ++ opt.toList.flatMap flatEmptyOpt)
  have hheader := decodeHeader_flat h qs.length an.length ns.length (ar.length + opt.toList.length)
    (qs.flatMap flatQuestion ++ an.flatMap flatRR ++ ns.flatMap flatRR ++
      ar.flatMap flatRR ++ opt.toList.flatMap flatEmptyOpt)
  have hlen : 12 ≤ msg.length := by
    simp only [msg, flatOptMessage, List.length_append, flatHeader_length]
    omega
  simp only [List.append_assoc, header, List.length_append, flatHeader_length, Nat.add_assoc] at hq ha hn hr
  simp only [List.append_nil] at hr
  have hcounts' : Dns.be16 msg 4 = qs.length ∧ Dns.be16 msg 6 = an.length ∧
      Dns.be16 msg 8 = ns.length ∧ Dns.be16 msg 10 = ar.length + opt.toList.length := by
    simpa only [msg, flatOptMessage, List.append_assoc] using hcounts
  change Dns.decodeWith false msg = _
  simp only [Dns.decodeWith, ite_eq_right (Nat.not_lt.mpr hlen)]
  rcases hcounts' with ⟨hqd', han', hns', har'⟩
  simp only [hqd', han', hns', har']
  simp only [msg, flatOptMessage, List.append_assoc] at hq ha hn hr hheader ⊢
  simp only [hq, ha, hn, hr, plainRRs_map_rr, optCount_rr_option, bind, Except.bind]
  have hoptcount : opt.toList.length ≤ 1 := by cases opt <;> simp
  rw [ite_eq_right (by omega)]
  simp [List.length_append, flatHeader_length, hheader, pure, Except.pure]

theorem optMessage_spelling (h : Dns.Header) (qs : List Dns.Question) (an ns ar : List Dns.RR)
    (opt : Option Dns.Opt) (hqs : ∀q ∈ qs, q.qname.Valid)
    (hrs : ∀r ∈ an ++ ns ++ ar, r.name.Valid ∧ RDataOnLoad r ∧ r.type.val ≠ Dns.RRType.opt)
    (ho : ∀o, opt = some o → o.options = []) :
    Dns.Message.literalSpelling ⟨h, qs, an, ns, ar.map .rr ++ opt.toList.map .opt⟩
      (flatOptMessage h qs an ns ar opt) = true := by
  let header := flatHeader h qs.length an.length ns.length (ar.length + opt.toList.length)
  obtain ⟨qentries, _, hq⟩ := flatQuestions_correct qs hqs header
    (an.flatMap flatRR ++ ns.flatMap flatRR ++ ar.flatMap flatRR ++ opt.toList.flatMap flatEmptyOpt) []
  obtain ⟨_, _, hr⟩ := flatAdditional_correct (an ++ ns ++ ar) opt hrs ho
    (header ++ qs.flatMap flatQuestion) [] qentries
  simp only [header, flatHeader_length, List.append_assoc] at hq
  simp only [Dns.Message.literalSpelling, flatOptMessage, List.append_assoc, hq]
  simpa only [header, List.map_append, List.flatMap_append, List.append_nil, List.append_assoc,
    List.length_append, flatHeader_length] using hr

theorem optMessage_encodes (h : Dns.Header) (qs : List Dns.Question) (an ns ar : List Dns.RR)
    (opt : Option Dns.Opt) (hqs : ∀q ∈ qs, q.qname.Valid)
    (hrs : ∀r ∈ an ++ ns ++ ar, r.name.Valid ∧ RDataOnLoad r ∧ r.type.val ≠ Dns.RRType.opt)
    (ho : ∀o, opt = some o → o.options = [])
    (hqd : qs.length < 2^16) (han : an.length < 2^16)
    (hns : ns.length < 2^16) (har : ar.length + opt.toList.length < 2^16)
    (hs : Dns.SenderRules ⟨h, qs, an, ns, ar.map .rr ++ opt.toList.map .opt⟩) :
    Dns.Encodes ⟨h, qs, an, ns, ar.map .rr ++ opt.toList.map .opt⟩
      (flatOptMessage h qs an ns ar opt) := by
  exact ⟨⟨_, optMessage_decode h qs an ns ar opt hqs hrs ho hqd han hns har, rfl⟩,
    optMessage_spelling h qs an ns ar opt hqs hrs ho, hs⟩

#print axioms optCount_rr_option
#print axioms flatOptMessage_length
#print axioms flatOptMessage_minimum_bound
#print axioms optMessage_decode
#print axioms optMessage_spelling
#print axioms optMessage_encodes
#print axioms flatOptList_correct
#print axioms flatAdditional_correct
#print axioms decodeRecords_append
#print axioms recordSpellings_append

/-- The header of a standalone record context: a response with every
field zero. -/
def contextHeader : Dns.Header := ⟨0, true, 0, false, false, false, false, 0, 0⟩

/-- A record that loads (`RDataOnLoad`, a valid owner, not OPT) and meets
the sender's per-record rules has a checked RDATA layout and an actual
encoding context: the message that carries it alone in the additional
section (RFC 1035 sections 3.3, 3.4, 4.1.3; RFC 6891 section 6.1.1). -/
theorem rr_wireValid {r : Dns.RR}
    (hload : r.name.Valid ∧ RDataOnLoad r ∧ r.type.val ≠ Dns.RRType.opt)
    (httl : r.ttlRaw.val < 2 ^ 31) (hq : Dns.RRType.isQueryOnly r.type.val = false)
    (hsrv : r.type.val = 33 →
      ∃ fixed n, r.rdata = .fields fixed [n] [] ∧ fixed.length = 6 ∧ n.Valid)
    (hcls : r.rclass.val = Dns.RRClass.any → Dns.isTsigOrSig0 (.rr r) = true) :
    r.WireValid := by
  refine ⟨?_, ?_⟩
  · obtain ⟨_, hl, _⟩ := hload
    refine ⟨flatRData r.rdata, [], 0, (flatRData r.rdata).length, ?_⟩
    have hm := hl.2
    revert hm
    cases Dns.decodeRData (flatRData r.rdata) false [] (Dns.rdataFormat r.type.val r.rclass.val)
      0 (flatRData r.rdata).length with
    | error _ => intro hm; exact hm.elim
    | ok p =>
      obtain ⟨rd, _⟩ := p
      intro hm
      subst hm
      simp
  · let m : Dns.Message :=
      ⟨contextHeader, [], [], [], [r].map .rr ++ (none : Option Dns.Opt).toList.map .opt⟩
    have hs : Dns.SenderRules m := by
      refine ⟨(show (0 : Nat) < 4 by decide), Or.inl ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [m, Dns.Message.rcode, Dns.Message.opt?, contextHeader]
      · intro x hx
        simp [m, Dns.Message.records, Dns.Message.additionalRRs] at hx
        subst hx
        exact httl
      · intro x hx
        simp [m, Dns.Message.records, Dns.Message.additionalRRs] at hx
        subst hx
        exact hq
      · intro x hx
        simp [m, Dns.Message.records, Dns.Message.additionalRRs] at hx
        subst hx
        exact hsrv
      · intro a ha x hx hc
        simp [m] at ha
        subst ha
        cases hx
        exact hcls hc
      · intro x hx
        simp [m] at hx
      · intro o ho
        simp [m, Dns.Message.opt?] at ho
      · intro pre x post he _
        have hl := congrArg List.length he
        simp only [m, List.map_cons, List.map_nil, Option.toList_none, List.append_nil,
          List.length_cons, List.length_nil, List.length_append] at hl
        have hpost : post.length = 0 := by omega
        exact List.eq_nil_of_length_eq_zero hpost
      · intro _
        simp [m]
    have he := optMessage_encodes contextHeader [] [] [] [r] none (by simp)
      (by intro x hx; simp at hx; subst hx; exact hload) (by simp)
      (by decide) (by decide) (by decide) (by simp) hs
    exact ⟨m, _, he, by simp [m, Dns.Message.records, Dns.Message.additionalRRs]⟩

/-- `rr_wireValid` for a record of a message that meets the sender rules. -/
theorem sender_record_wireValid {m : Dns.Message} (hs : Dns.SenderRules m) {r : Dns.RR}
    (hr : r ∈ m.records)
    (hload : r.name.Valid ∧ RDataOnLoad r ∧ r.type.val ≠ Dns.RRType.opt) :
    r.WireValid := by
  obtain ⟨_, _, httl, hq, hsrv, hadd, hans, _⟩ := hs
  refine rr_wireValid hload (httl r hr) (hq r hr) (hsrv r hr) ?_
  intro hc
  simp only [Dns.Message.records, List.mem_append] at hr
  rcases hr with (ha | ha) | ha
  · exact absurd hc (hans r (List.mem_append_left _ ha))
  · exact absurd hc (hans r (List.mem_append_right _ ha))
  · simp only [Dns.Message.additionalRRs, List.mem_filterMap] at ha
    obtain ⟨a, hmem, hx⟩ := ha
    cases a with
    | opt _ => cases hx
    | rr x =>
      cases hx
      exact hadd _ hmem r rfl hc

#print axioms rr_wireValid
#print axioms sender_record_wireValid

end DnsEngine.Interface
