import DnsMessage.RecordLoop

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsMessage

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)


namespace DnsMessageInternal

theorem parse_record_sections (msg : Slice U8) (hmax : msg.val.length + 65600 ≤ Usize.max)
    (h12 : ¬ msg.val.length < 12) (hdr : dns_message.Header) :
    let c0 := Dns.be16 wire(msg.val) 4
    let c1 := Dns.be16 wire(msg.val) 6
    let c2 := Dns.be16 wire(msg.val) 8
    let c3 := Dns.be16 wire(msg.val) 10
    ∀ (lS : List Nat) (posS : Usize) (mS : RM) (tblS : Dns.Table) (evsQ : List dns_message.Event)
      (qs : List Dns.Question) (secS : Nat),
      c1 > 0 ∨ c2 > 0 ∨ c3 > 0 →
      1 ≤ secS → secS ≤ 3 →
      (c1 > 0 → secS = 1) →
      (c1 = 0 → c2 > 0 → secS = 2) →
      (c1 = 0 → c2 = 0 → c3 > 0 → secS = 3) →
      msg.val.length - posS.val + 1 ≤ lS.length →
      Dns.decodeQuestions wire(msg.val) c0 [] 12 = .ok (qs, posS.val, tblS) →
      evsQ.length = qs.length → QuestionsMatch msg evsQ qs →
      Ready msg mS tblS posS secS 0 c1 c2 c3 false →
      ∃ posF pF evsR errOpt,
        List.foldlM (parseStep msg) (posS, mS, .Header hdr :: evsQ, none, false) lS =
          ok (posF, pF, .Header hdr :: (evsQ ++ evsR), errOpt, true) ∧
        (∀ e ∈ evsR, match e with | .Record _ _ => True | _ => False) ∧
        dns_message.ReadMessage.opt_present pF =
          ok (decide ((Dns.optScan true wire(msg.val)).count > 0)) ∧
        (match Dns.decodeLenient wire(msg.val) with
         | .ok m =>
           errOpt = none ∧ posF.val = msg.val.length ∧
           ∃ evsAn evsNs evsAr,
             evsR = evsAn ++ evsNs ++ evsAr ∧
             RecordsMatch msg .Answer evsAn (m.answer.map .rr) ∧
             RecordsMatch msg .Authority evsNs (m.authority.map .rr) ∧
             RecordsMatch msg .Additional evsAr m.additional ∧
             Dns.plainRRs (m.answer.map .rr) = .ok m.answer ∧
             Dns.plainRRs (m.authority.map .rr) = .ok m.authority ∧
             Dns.optCount m.additional ≤ 1
         | .error _ => errOpt.isSome = true ∨ posF.val ≠ msg.val.length) ∧
        (∀ o, Dns.recoveredOpt true wire(msg.val) = some o →
          dns_message.ReadMessage.opt_present pF = ok true ∧
          FirstOptRec msg evsR o) := by
  intro c0 c1 c2 c3
  have hc1_lt : c1 < 2 ^ 16 := be16_lt wire(msg.val) 6
  have hc2_lt : c2 < 2 ^ 16 := be16_lt wire(msg.val) 8
  have hc3_lt : c3 < 2 ^ 16 := be16_lt wire(msg.val) 10
  intro lS posS mS tblS evsQ qs secS hposR hs1S hs3S h1S h2S h3S hfuelS hdqS hlenQ hqmS hreadyS
  -- Step 3 helper: run Additional (when `c3 > 0`), given `an` and `ns` already decoded & plain!
  have hrun_add :
      ∀ (l3 : List Nat) (pos3 : Usize) (m3 : RM) (tbl3 : Dns.Table)
        (evsAn evsNs : List dns_message.Event) (an : List Dns.RR) (ns : List Dns.RR),
        c3 > 0 → msg.val.length - pos3.val + 1 ≤ l3.length →
        (∀ e ∈ evsAn, match e with | .Record _ _ => True | _ => False) →
        (∀ e ∈ evsNs, match e with | .Record _ _ => True | _ => False) →
        RecordsMatch msg .Answer evsAn (an.map .rr) →
        RecordsMatch msg .Authority evsNs (ns.map .rr) →
        (∃ anRaw pos2 tbl2, Dns.decodeRecords wire(msg.val) true c1 tblS posS.val = .ok (anRaw, pos2, tbl2) ∧
          Dns.plainRRs anRaw = .ok an ∧
          ∃ nsRaw, Dns.decodeRecords wire(msg.val) true c2 tbl2 pos2 = .ok (nsRaw, pos3.val, tbl3) ∧
            Dns.plainRRs nsRaw = .ok ns) →
        Ready msg m3 tbl3 pos3 3 0 0 0 c3 false →
        ∃ posF pF evsAr errOpt,
          List.foldlM (parseStep msg) (pos3, m3, .Header hdr :: (evsQ ++ evsAn ++ evsNs), none, false) l3 =
            ok (posF, pF, .Header hdr :: (evsQ ++ evsAn ++ evsNs ++ evsAr), errOpt, true) ∧
          (∀ e ∈ evsAr, match e with | .Record _ _ => True | _ => False) ∧
          dns_message.ReadMessage.opt_present pF =
            ok (decide ((Dns.optScan true wire(msg.val)).count > 0)) ∧
          (match Dns.decodeLenient wire(msg.val) with
           | .ok m =>
             errOpt = none ∧ posF.val = msg.val.length ∧
             RecordsMatch msg .Answer evsAn (m.answer.map .rr) ∧
             RecordsMatch msg .Authority evsNs (m.authority.map .rr) ∧
             RecordsMatch msg .Additional evsAr m.additional ∧
             Dns.plainRRs (m.answer.map .rr) = .ok m.answer ∧
             Dns.plainRRs (m.authority.map .rr) = .ok m.authority ∧
             Dns.optCount m.additional ≤ 1
           | .error _ => errOpt.isSome = true ∨ posF.val ≠ msg.val.length) ∧
          (∀ o, Dns.recoveredOpt true wire(msg.val) = some o →
            dns_message.ReadMessage.opt_present pF = ok true ∧
            FirstOptRec msg evsAr o) := by
    intro l3 pos3 m3 tbl3 evsAn evsNs an ns hc3p hfuel3 hrecAn hrecNs hrmAn hrmNs hprev hready3
    obtain ⟨anRaw, pos2, tbl2, han, hpan, nsRaw, hns, hpns⟩ := hprev
    have han0 : Dns.optCount anRaw = 0 := (plainRRs_ok_iff anRaw).mp ⟨an, hpan⟩
    have hns0 : Dns.optCount nsRaw = 0 := (plainRRs_ok_iff nsRaw).mp ⟨ns, hpns⟩
    have hsc1 := scanSection_of_ok wire(msg.val) true false c1 tblS posS.val anRaw pos2 tbl2 han
    have hsc2 := scanSection_of_ok wire(msg.val) true false c2 tbl2 pos2 nsRaw pos3.val tbl3 hns
    have hoptScan_eq : (Dns.optScan true wire(msg.val)).count =
        (Dns.scanSection wire(msg.val) true true c3 tbl3 pos3.val).1 := by
      unfold Dns.optScan
      simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
        show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
        show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
        hdqS]
      cases hs1' : Dns.scanSection wire(msg.val) true false c1 tblS posS.val with
      | mk n1 r1 =>
        cases r1 with
        | mk x1 o1 =>
          rw [hs1'] at hsc1; simp at hsc1; obtain ⟨rfl, rfl⟩ := hsc1
          dsimp only
          cases hs2' : Dns.scanSection wire(msg.val) true false c2 tbl2 pos2 with
          | mk n2 r2 =>
            cases r2 with
            | mk x2 o2 =>
              rw [hs2'] at hsc2; simp at hsc2; obtain ⟨rfl, rfl⟩ := hsc2
              simp [han0, hns0]
    have hrecOpt_eq : Dns.recoveredOpt true wire(msg.val) =
        if (Dns.scanSection wire(msg.val) true true c3 tbl3 pos3.val).1 = 1 then
          Dns.recoverAdditionalOpt wire(msg.val) true c3 tbl3 pos3.val
        else none := by
      unfold Dns.recoveredOpt
      simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
        show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
        show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
        hdqS, han, hns, hoptScan_eq]
    have hdec_eq : Dns.decodeLenient wire(msg.val) =
        (match Dns.decodeRecords wire(msg.val) true c3 tbl3 pos3.val with
         | .error e => .error e
         | .ok (ar, p4, _) =>
           if Dns.optCount ar > 1 then .error .multipleOpt
           else if p4 ≠ msg.val.length then .error .trailingOctets
           else .ok { header := Dns.decodeHeader wire(msg.val), question := qs,
                      answer := an, authority := ns, additional := ar }) := by
      unfold Dns.decodeLenient Dns.decodeWith
      simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
        show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
        show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
        hdqS, han, hpan, hns, hpns, Bind.bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw]
      cases Dns.decodeRecords wire(msg.val) true c3 tbl3 pos3.val with
      | error _ => rfl
      | ok v => obtain ⟨ar, p4, _⟩ := v; rfl
    have hloop3 := records_loop msg hmax 3 (by decide) (le_refl _) c3 l3 pos3 m3 tbl3
      (.Header hdr :: (evsQ ++ evsAn ++ evsNs)) 0 0 c3 false hc3_lt (by decide) (by decide) hc3_lt
      rfl (fun _ => rfl) (fun _ => rfl) (fun h => by omega) hfuel3 (fun _ => hready3) hc3p
    cases har : Dns.decodeRecords wire(msg.val) true c3 tbl3 pos3.val with
    | error err3 =>
      rw [har] at hloop3
      obtain ⟨posF, pF, evsAr, errF, hfoldF, hoptF, hrecOpt3, hallRecAr⟩ := hloop3
      refine ⟨posF, pF, evsAr, some errF, ?_, hallRecAr, ?_, ?_, ?_⟩
      · simpa [List.append_assoc] using hfoldF
      · rw [hoptScan_eq]; simpa using hoptF
      · rw [hdec_eq, har]; left; rfl
      · intro o ho
        rw [hrecOpt_eq] at ho
        by_cases hsc1 : (Dns.scanSection wire(msg.val) true true c3 tbl3 pos3.val).1 = 1
        · rw [ite_eq_left hsc1] at ho
          refine ⟨?_, hrecOpt3 rfl rfl hsc1 o ho⟩
          simpa [hsc1] using hoptF
        · rw [ite_eq_right hsc1] at ho; cases ho
    | ok rar =>
      obtain ⟨ar, p4, tbl4⟩ := rar
      rw [har] at hloop3
      have hsc3 := scanSection_of_ok wire(msg.val) true true c3 tbl3 pos3.val ar p4 tbl4 har
      by_cases hmult : Dns.optCount ar > 1
      · simp only [show ¬ (3 < 3) by decide, false_and, false_or, Bool.false_eq_true, ↓reduceIte,
          Nat.zero_add, hmult] at hloop3
        obtain ⟨posF, pF, evsAr, errF, hfoldF, hoptT, hallRecAr⟩ := hloop3
        refine ⟨posF, pF, evsAr, some errF, ?_, hallRecAr, ?_, ?_, ?_⟩
        · simpa [List.append_assoc] using hfoldF
        · rw [hoptScan_eq, hsc3.1]; simpa [show Dns.optCount ar > 0 by omega] using hoptT
        · rw [hdec_eq, har]; simp [hmult]
        · intro o ho
          rw [hrecOpt_eq, hsc3.1] at ho
          simp [show Dns.optCount ar ≠ 1 by omega] at ho
      · simp only [show ¬ (3 < 3) by decide, false_and, false_or, Bool.false_eq_true, ↓reduceIte,
          Nat.zero_add, hmult, Bool.false_or] at hloop3
        obtain ⟨hp4_le, lRem, evsAr, posE, mE, hrmAr, hposE, hrecOpt3, hcases⟩ := hloop3
        rcases hcases with ⟨-, hfoldE, hoptE⟩ | ⟨himp, -⟩
        · refine ⟨posE, mE, evsAr, none, ?_, recordsMatch_all_rec msg .Additional evsAr ar hrmAr, ?_, ?_, ?_⟩
          · simpa [List.append_assoc] using hfoldE
          · rw [hoptScan_eq, hsc3.1]; exact hoptE
          · rw [hdec_eq, har]; simp only [hmult, ↓reduceIte]
            by_cases htr : p4 = msg.val.length
            · simp only [htr, ne_eq, not_true_eq_false, ↓reduceIte]
              have hpan' : Dns.plainRRs (an.map .rr) = .ok an := by
                rw [← plainRRs_map_rr anRaw an hpan]; exact hpan
              have hpns' : Dns.plainRRs (ns.map .rr) = .ok ns := by
                rw [← plainRRs_map_rr nsRaw ns hpns]; exact hpns
              exact ⟨by simp, by rw [hposE, htr], hrmAn, hrmNs, hrmAr, hpan', hpns', by omega⟩
            · simp only [htr, ne_eq, not_false_eq_true, ↓reduceIte]
              right; rw [hposE]; exact htr
          · intro o ho
            rw [hrecOpt_eq, hsc3.1] at ho
            by_cases h1 : Dns.optCount ar = 1
            · rw [ite_eq_left h1] at ho
              exact ⟨by simpa [h1] using hoptE, hrecOpt3 (by simp) (by simp) o ho⟩
            · rw [ite_eq_right h1] at ho; cases ho
        · simp at himp
  -- Step 2 helper: run Authority + Additional (when `c2 > 0 ∨ c3 > 0`), given `an` already decoded & plain!
  have hrun_ns :
      ∀ (l2 : List Nat) (pos2 : Usize) (m2 : RM) (tbl2 : Dns.Table) (sec2 : Nat)
        (evsAn : List dns_message.Event) (an : List Dns.RR),
        c2 > 0 ∨ c3 > 0 → 2 ≤ sec2 → sec2 ≤ 3 →
        (c2 > 0 → sec2 = 2) → (c2 = 0 → c3 > 0 → sec2 = 3) →
        msg.val.length - pos2.val + 1 ≤ l2.length →
        (∀ e ∈ evsAn, match e with | .Record _ _ => True | _ => False) →
        RecordsMatch msg .Answer evsAn (an.map .rr) →
        (∃ anRaw, Dns.decodeRecords wire(msg.val) true c1 tblS posS.val = .ok (anRaw, pos2.val, tbl2) ∧
          Dns.plainRRs anRaw = .ok an) →
        Ready msg m2 tbl2 pos2 sec2 0 0 c2 c3 false →
        ∃ posF pF evs23 errOpt,
          List.foldlM (parseStep msg) (pos2, m2, .Header hdr :: (evsQ ++ evsAn), none, false) l2 =
            ok (posF, pF, .Header hdr :: (evsQ ++ evsAn ++ evs23), errOpt, true) ∧
          (∀ e ∈ evs23, match e with | .Record _ _ => True | _ => False) ∧
          dns_message.ReadMessage.opt_present pF =
            ok (decide ((Dns.optScan true wire(msg.val)).count > 0)) ∧
          (match Dns.decodeLenient wire(msg.val) with
           | .ok m =>
             errOpt = none ∧ posF.val = msg.val.length ∧
             ∃ evsNs evsAr,
               evs23 = evsNs ++ evsAr ∧
               RecordsMatch msg .Answer evsAn (m.answer.map .rr) ∧
               RecordsMatch msg .Authority evsNs (m.authority.map .rr) ∧
               RecordsMatch msg .Additional evsAr m.additional ∧
               Dns.plainRRs (m.answer.map .rr) = .ok m.answer ∧
               Dns.plainRRs (m.authority.map .rr) = .ok m.authority ∧
               Dns.optCount m.additional ≤ 1
           | .error _ => errOpt.isSome = true ∨ posF.val ≠ msg.val.length) ∧
          (∀ o, Dns.recoveredOpt true wire(msg.val) = some o →
            dns_message.ReadMessage.opt_present pF = ok true ∧
            FirstOptRec msg evs23 o) := by
    intro l2 pos2 m2 tbl2 sec2 evsAn an hpos23 hs2a hs2b hc2s hc3s hfuel2 hrecAn hrmAn hprevAn hready2
    obtain ⟨anRaw, han, hpan⟩ := hprevAn
    have han0 : Dns.optCount anRaw = 0 := (plainRRs_ok_iff anRaw).mp ⟨an, hpan⟩
    have hsc1 := scanSection_of_ok wire(msg.val) true false c1 tblS posS.val anRaw pos2.val tbl2 han
    by_cases hc20 : c2 = 0
    · have hc3p : c3 > 0 := by omega
      have hsec3 : sec2 = 3 := hc3s hc20 hc3p
      subst hsec3
      have hready3 : Ready msg m2 tbl2 pos2 3 0 0 0 c3 false := by simpa [hc20] using hready2
      obtain ⟨posF, pF, evsAr, errOpt, hfold, hallAr, hopt, hdec, hrec⟩ :=
        hrun_add l2 pos2 m2 tbl2 evsAn [] an [] hc3p hfuel2 hrecAn (fun _ h => by cases h) hrmAn trivial
          ⟨anRaw, pos2.val, tbl2, han, hpan, [], by simp [hc20, Dns.decodeRecords, pure, Except.pure], rfl⟩ hready3
      refine ⟨posF, pF, evsAr, errOpt, by simpa using hfold, hallAr, hopt, ?_, hrec⟩
      cases hd : Dns.decodeLenient wire(msg.val) with
      | error _ => rw [hd] at hdec; exact hdec
      | ok m =>
        rw [hd] at hdec
        obtain ⟨he, hp, h1, h2, h3, h4, h5, h6⟩ := hdec
        exact ⟨he, hp, [], evsAr, rfl, h1, h2, h3, h4, h5, h6⟩
    · have hc2p : c2 > 0 := by omega
      have hsec2 : sec2 = 2 := hc2s hc2p
      subst hsec2
      have hloop2 := records_loop msg hmax 2 (by decide) (by decide) c2 l2 pos2 m2 tbl2
        (.Header hdr :: (evsQ ++ evsAn)) 0 c2 c3 false hc2_lt (by decide) hc2_lt hc3_lt
        rfl (fun _ => rfl) (fun h => by omega) (fun _ => rfl) hfuel2 (fun _ => hready2) hc2p
      cases hns : Dns.decodeRecords wire(msg.val) true c2 tbl2 pos2.val with
      | error err2 =>
        rw [hns] at hloop2
        obtain ⟨posF, pF, evsNs, errF, hfoldF, hoptF, -, hallRecNs⟩ := hloop2
        have hsc2e := scanSection_of_error wire(msg.val) true false c2 tbl2 pos2.val err2 hns
        refine ⟨posF, pF, evsNs, some errF, by simpa [List.append_assoc] using hfoldF, hallRecNs, ?_, ?_, ?_⟩
        · unfold Dns.optScan
          simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
            show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
            show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl, hdqS]
          cases hs1' : Dns.scanSection wire(msg.val) true false c1 tblS posS.val with
          | mk n1 r1 =>
            cases r1 with
            | mk x1 o1 =>
              rw [hs1'] at hsc1; simp at hsc1; obtain ⟨rfl, rfl⟩ := hsc1
              cases hs2' : Dns.scanSection wire(msg.val) true false c2 tbl2 pos2.val with
              | mk n2 r2 =>
                cases r2 with
                | mk x2 o2 =>
                  rw [hs2'] at hsc2e; simp at hsc2e; subst hsc2e
                  simpa [han0, hs2'] using hoptF
        · unfold Dns.decodeLenient Dns.decodeWith
          simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
            show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
            show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
            hdqS, han, hpan, hns, Bind.bind, Except.bind]
          left; rfl
        · intro o ho
          unfold Dns.recoveredOpt at ho
          simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
            show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
            show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
            hdqS, han, hns] at ho
          cases ho
      | ok rns =>
        obtain ⟨nsRaw, p3, tbl3⟩ := rns
        rw [hns] at hloop2
        have hsc2 := scanSection_of_ok wire(msg.val) true false c2 tbl2 pos2.val nsRaw p3 tbl3 hns
        by_cases hopt2 : Dns.optCount nsRaw > 0
        · simp only [show (2 : Nat) < 3 by decide, true_and, hopt2, true_or, ↓reduceIte] at hloop2
          obtain ⟨posF, pF, evsNs, errF, hfoldF, hoptT, hallRecNs⟩ := hloop2
          have hpns_err : ∃ err, Dns.plainRRs nsRaw = .error err := by
            cases hp : Dns.plainRRs nsRaw with
            | error e => exact ⟨e, rfl⟩
            | ok ps =>
              have := (plainRRs_ok_iff nsRaw).mp ⟨ps, hp⟩; omega
          have hoptScan_pos : (Dns.optScan true wire(msg.val)).count > 0 := by
            unfold Dns.optScan
            simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
              show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
              show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl, hdqS]
            cases hs1' : Dns.scanSection wire(msg.val) true false c1 tblS posS.val with
            | mk n1 r1 =>
              cases r1 with
              | mk x1 o1 =>
                rw [hs1'] at hsc1; simp at hsc1; obtain ⟨rfl, rfl⟩ := hsc1
                dsimp only
                cases hs2' : Dns.scanSection wire(msg.val) true false c2 tbl2 pos2.val with
                | mk n2 r2 =>
                  cases r2 with
                  | mk x2 o2 =>
                    rw [hs2'] at hsc2; simp at hsc2; obtain ⟨rfl, rfl⟩ := hsc2
                    dsimp only
                    cases Dns.scanSection wire(msg.val) true true c3 tbl3 p3 with
                    | mk n3 r3 => cases r3; simp; omega
          refine ⟨posF, pF, evsNs, some errF, by simpa [List.append_assoc] using hfoldF, hallRecNs,
            by simpa [hoptScan_pos] using hoptT, ?_, ?_⟩
          · obtain ⟨e, he⟩ := hpns_err
            unfold Dns.decodeLenient Dns.decodeWith
            simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
              show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
              show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
              hdqS, han, hpan, hns, he, Bind.bind, Except.bind]
            left; rfl
          · intro o ho
            unfold Dns.recoveredOpt at ho
            simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
              show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
              show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
              hdqS, han, hns] at ho
            by_cases hcnt1 : (Dns.optScan true wire(msg.val)).count = 1
            · rw [ite_eq_left hcnt1] at ho
              have hsc3_0 : (Dns.scanSection wire(msg.val) true true c3 tbl3 p3).1 = 0 := by
                have hos := optScan_of_sections wire(msg.val) (by simp; omega) qs posS.val tblS hdqS anRaw pos2.val tbl2 han nsRaw p3 tbl3 hns
                rw [hos] at hcnt1; dsimp only [c3]; omega
              rw [recoverAdditionalOpt_none_of_scan0 wire(msg.val) true true c3 tbl3 p3 hsc3_0] at ho
              cases ho
            · rw [ite_eq_right hcnt1] at ho; cases ho
        · have hns0 : Dns.optCount nsRaw = 0 := by omega
          obtain ⟨ns, hpns⟩ := (plainRRs_ok_iff nsRaw).mpr hns0
          have hns_map : nsRaw = ns.map .rr := plainRRs_map_rr nsRaw ns hpns
          simp only [show (2 : Nat) < 3 by decide, true_and, hopt2, false_or, show (2 : Nat) ≠ 3 by decide,
            false_and, ↓reduceIte, Bool.false_or, decide_false] at hloop2
          obtain ⟨hp3_le, lRem, evsNs, posE, mE, hrmNs, hposE, -, hcases⟩ := hloop2
          have hrmNs' : RecordsMatch msg .Authority evsNs (ns.map .rr) := by
            simpa [DnsRData.secOf, hns_map] using hrmNs
          have hallRecNs := recordsMatch_all_rec msg .Authority evsNs (ns.map .rr) hrmNs'
          rcases hcases with ⟨hdone2, hfoldE, hoptE⟩ | ⟨hmore2, hfuel3, hfoldE, secNext, hgt2, hle3, -, -, h23, hready3⟩
          · have hc30 : c3 = 0 := by simp at hdone2; exact hdone2
            refine ⟨posE, mE, evsNs, none, by simpa [List.append_assoc] using hfoldE, hallRecNs, ?_, ?_, ?_⟩
            · have hos := optScan_of_sections wire(msg.val) (by simp; omega) qs posS.val tblS hdqS anRaw pos2.val tbl2 han nsRaw p3 tbl3 hns
              rw [hos]; simpa [han0, hns0, show Dns.be16 wire(msg.val) 10 = 0 from hc30, Dns.scanSection] using hoptE
            · unfold Dns.decodeLenient Dns.decodeWith
              simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
                show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
                show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
                hdqS, han, hpan, hns, hpns, hc30, Dns.decodeRecords, Dns.optCount, List.filter_nil,
                List.length_nil, show ¬ (0 > 1) by decide, Bind.bind, Except.bind, pure, Except.pure,
                throw, throwThe, MonadExceptOf.throw]
              by_cases htr : p3 = msg.val.length
              · simp only [htr, ne_eq, not_true_eq_false, ↓reduceIte]
                have hpan' : Dns.plainRRs (an.map .rr) = .ok an := by rw [← plainRRs_map_rr anRaw an hpan]; exact hpan
                have hpns' : Dns.plainRRs (ns.map .rr) = .ok ns := by rw [← hns_map]; exact hpns
                exact ⟨by simp, by rw [hposE, htr], evsNs, [], by simp, hrmAn, hrmNs', trivial, hpan', hpns', by decide⟩
              · simp only [htr, ne_eq, not_false_eq_true, ↓reduceIte]
                right; rw [hposE]; exact htr
            · intro o ho
              unfold Dns.recoveredOpt at ho
              simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
                show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
                show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
                hdqS, han, hns, hc30, Dns.recoverAdditionalOpt] at ho
              simp at ho
          · have hc3p : c3 > 0 := by omega
            have hsec3 : secNext = 3 := h23 (by simp) hc3p
            subst hsec3
            have hready3' : Ready msg mE tbl3 posE 3 0 0 0 c3 false := by simpa using hready3
            obtain ⟨posF, pF, evsAr, errOpt, hfold3, hallAr, hopt3, hdec3, hrec3⟩ :=
              hrun_add lRem posE mE tbl3 evsAn evsNs an ns hc3p (by rw [hposE]; exact hfuel3)
                hrecAn hallRecNs hrmAn hrmNs' ⟨anRaw, pos2.val, tbl2, han, hpan, nsRaw, by rw [hposE]; exact hns, hpns⟩ hready3'
            refine ⟨posF, pF, evsNs ++ evsAr, errOpt, ?_, ?_, hopt3, ?_, ?_⟩
            · rw [hfoldE]; simpa [List.append_assoc] using hfold3
            · intro e he
              rcases List.mem_append.mp he with h | h
              · exact hallRecNs e h
              · exact hallAr e h
            · cases hd : Dns.decodeLenient wire(msg.val) with
              | error _ => rw [hd] at hdec3; exact hdec3
              | ok m =>
                rw [hd] at hdec3
                obtain ⟨he, hp, h1, h2, h3, h4, h5, h6⟩ := hdec3
                exact ⟨he, hp, evsNs, evsAr, rfl, h1, h2, h3, h4, h5, h6⟩
            · intro o ho
              obtain ⟨hoptT, hfirst⟩ := hrec3 o ho
              exact ⟨hoptT, firstOptRec_append msg evsNs evsAr o
                (recordsMatch_notAdditionalOpt msg .Authority (by intro h; cases h) evsNs _ hrmNs') hfirst⟩
  -- Step 1: run Answer (or skip straight to `hrun_ns` when `c1 = 0`)!
  by_cases hc10 : c1 = 0
  · have hpos23 : c2 > 0 ∨ c3 > 0 := by omega
    have hs2a : 2 ≤ secS := by
      by_cases hc2p : c2 > 0
      · rw [h2S hc10 hc2p]
      · rw [h3S hc10 (by omega) (by omega)]; decide
    have hready2 : Ready msg mS tblS posS secS 0 0 c2 c3 false := by simpa [hc10] using hreadyS
    obtain ⟨posF, pF, evs23, errOpt, hfold, hall23, hopt, hdec, hrec⟩ :=
      hrun_ns lS posS mS tblS secS [] [] hpos23 hs2a hs3S (h2S hc10) (h3S hc10) hfuelS
        (fun _ h => by cases h) trivial
        ⟨[], by simp [hc10, Dns.decodeRecords, pure, Except.pure], rfl⟩ hready2
    refine ⟨posF, pF, evs23, errOpt, by simpa using hfold, hall23, hopt, ?_, hrec⟩
    cases hd : Dns.decodeLenient wire(msg.val) with
    | error _ => rw [hd] at hdec; exact hdec
    | ok m =>
      rw [hd] at hdec
      obtain ⟨he, hp, evsNs, evsAr, hevs, h1, h2, h3, h4, h5, h6⟩ := hdec
      exact ⟨he, hp, [], evsNs, evsAr, by simpa using hevs, h1, h2, h3, h4, h5, h6⟩
  · have hc1p : c1 > 0 := by omega
    have hsec1 : secS = 1 := h1S hc1p
    subst hsec1
    have hloop1 := records_loop msg hmax 1 (le_refl _) (by decide) c1 lS posS mS tblS
      (.Header hdr :: evsQ) c1 c2 c3 false hc1_lt hc1_lt hc2_lt hc3_lt
      rfl (fun h => by omega) (fun h => by omega) (fun _ => rfl) hfuelS (fun _ => hreadyS) hc1p
    cases han : Dns.decodeRecords wire(msg.val) true c1 tblS posS.val with
    | error err1 =>
      rw [han] at hloop1
      obtain ⟨posF, pF, evsAn, errF, hfoldF, hoptF, -, hallRecAn⟩ := hloop1
      have hsc1e := scanSection_of_error wire(msg.val) true false c1 tblS posS.val err1 han
      refine ⟨posF, pF, evsAn, some errF, by simpa [List.append_assoc] using hfoldF, hallRecAn, ?_, ?_, ?_⟩
      · unfold Dns.optScan
        simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
          show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
          show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl, hdqS]
        cases hs1' : Dns.scanSection wire(msg.val) true false c1 tblS posS.val with
        | mk n1 r1 =>
          cases r1 with
          | mk x1 o1 =>
            rw [hs1'] at hsc1e; simp at hsc1e; subst hsc1e
            simpa [hs1'] using hoptF
      · unfold Dns.decodeLenient Dns.decodeWith
        simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
          show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
          show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
          hdqS, han, Bind.bind, Except.bind]
        left; rfl
      · intro o ho
        unfold Dns.recoveredOpt at ho
        simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
          show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
          show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
          hdqS, han] at ho
        cases ho
    | ok ran =>
      obtain ⟨anRaw, p2, tbl2⟩ := ran
      rw [han] at hloop1
      have hsc1 := scanSection_of_ok wire(msg.val) true false c1 tblS posS.val anRaw p2 tbl2 han
      by_cases hopt1 : Dns.optCount anRaw > 0
      · simp only [show (1 : Nat) < 3 by decide, true_and, hopt1, true_or, ↓reduceIte] at hloop1
        obtain ⟨posF, pF, evsAn, errF, hfoldF, hoptT, hallRecAn⟩ := hloop1
        have hpan_err : ∃ err, Dns.plainRRs anRaw = .error err := by
          cases hp : Dns.plainRRs anRaw with
          | error e => exact ⟨e, rfl⟩
          | ok ps =>
            have := (plainRRs_ok_iff anRaw).mp ⟨ps, hp⟩; omega
        have hoptScan_pos : (Dns.optScan true wire(msg.val)).count > 0 := by
          unfold Dns.optScan
          simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
            show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
            show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl, hdqS]
          cases hs1' : Dns.scanSection wire(msg.val) true false c1 tblS posS.val with
          | mk n1 r1 =>
            cases r1 with
            | mk x1 o1 =>
              rw [hs1'] at hsc1; simp at hsc1; obtain ⟨rfl, rfl⟩ := hsc1
              dsimp only
              cases Dns.scanSection wire(msg.val) true false c2 tbl2 p2 with
              | mk n2 r2 =>
                cases r2 with
                | mk x2 o2 =>
                  cases o2 with
                  | none => simp; omega
                  | some pt =>
                    dsimp only
                    cases Dns.scanSection wire(msg.val) true true c3 pt.2 pt.1 with
                    | mk n3 r3 => cases r3; simp; omega
        refine ⟨posF, pF, evsAn, some errF, by simpa [List.append_assoc] using hfoldF, hallRecAn,
          by simpa [hoptScan_pos] using hoptT, ?_, ?_⟩
        · obtain ⟨e, he⟩ := hpan_err
          unfold Dns.decodeLenient Dns.decodeWith
          simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
            show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
            show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
            hdqS, han, he, Bind.bind, Except.bind]
          left; rfl
        · intro o ho
          unfold Dns.recoveredOpt at ho
          simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
            show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
            show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
            hdqS, han] at ho
          cases hns : Dns.decodeRecords wire(msg.val) true c2 tbl2 p2 with
          | error _ => rw [hns] at ho; cases ho
          | ok rns =>
            obtain ⟨nsRaw, p3, tbl3⟩ := rns
            rw [hns] at ho; dsimp only at ho
            by_cases hcnt1 : (Dns.optScan true wire(msg.val)).count = 1
            · rw [ite_eq_left hcnt1] at ho
              have hsc3_0 : (Dns.scanSection wire(msg.val) true true c3 tbl3 p3).1 = 0 := by
                have hos := optScan_of_sections wire(msg.val) (by simp; omega) qs posS.val tblS hdqS anRaw p2 tbl2 han nsRaw p3 tbl3 hns
                rw [hos] at hcnt1; dsimp only [c3]; omega
              rw [recoverAdditionalOpt_none_of_scan0 wire(msg.val) true true c3 tbl3 p3 hsc3_0] at ho
              cases ho
            · rw [ite_eq_right hcnt1] at ho; cases ho
      · have han0 : Dns.optCount anRaw = 0 := by omega
        obtain ⟨an, hpan⟩ := (plainRRs_ok_iff anRaw).mpr han0
        have han_map : anRaw = an.map .rr := plainRRs_map_rr anRaw an hpan
        simp only [show (1 : Nat) < 3 by decide, true_and, hopt1, false_or, show (1 : Nat) ≠ 3 by decide,
          false_and, ↓reduceIte, Bool.false_or, decide_false] at hloop1
        obtain ⟨hp2_le, lRem, evsAn, posE, mE, hrmAn, hposE, -, hcases⟩ := hloop1
        have hrmAn' : RecordsMatch msg .Answer evsAn (an.map .rr) := by
          simpa [DnsRData.secOf, han_map] using hrmAn
        have hallRecAn := recordsMatch_all_rec msg .Answer evsAn (an.map .rr) hrmAn'
        rcases hcases with ⟨hdone1, hfoldE, hoptE⟩ | ⟨hmore1, hfuel2, hfoldE, secNext, hgt1, hle3, h12, h13, -, hready2⟩
        · have ⟨hc20, hc30⟩ : c2 = 0 ∧ c3 = 0 := by simp at hdone1; exact hdone1
          refine ⟨posE, mE, evsAn, none, by simpa [List.append_assoc] using hfoldE, hallRecAn, ?_, ?_, ?_⟩
          · have hos := optScan_of_sections wire(msg.val) (by simp; omega) qs posS.val tblS hdqS anRaw p2 tbl2 han [] p2 tbl2
              (by simp [show Dns.be16 wire(msg.val) 8 = 0 from hc20, Dns.decodeRecords, pure, Except.pure])
            rw [hos, han0]
            simpa [show Dns.be16 wire(msg.val) 10 = 0 from hc30, Dns.optCount, Dns.scanSection] using hoptE
          · unfold Dns.decodeLenient Dns.decodeWith
            simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
              show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
              show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
              hdqS, han, hpan, hc20, hc30, Dns.decodeRecords, Dns.plainRRs, Dns.optCount, List.filter_nil,
              List.length_nil, show ¬ (0 > 1) by decide, Bind.bind, Except.bind, pure, Except.pure,
              throw, throwThe, MonadExceptOf.throw]
            by_cases htr : p2 = msg.val.length
            · simp only [htr, ne_eq, not_true_eq_false, ↓reduceIte]
              have hpan' : Dns.plainRRs (an.map .rr) = .ok an := by rw [← han_map]; exact hpan
              exact ⟨by simp, by rw [hposE, htr], evsAn, [], [], by simp, hrmAn', trivial, trivial, hpan', rfl, by decide⟩
            · simp only [htr, ne_eq, not_false_eq_true, ↓reduceIte]
              right; rw [hposE]; exact htr
          · intro o ho
            unfold Dns.recoveredOpt at ho
            simp only [List.length_map, show ¬ msg.val.length < 12 by omega, ↓reduceIte,
              show Dns.be16 wire(msg.val) 4 = c0 from rfl, show Dns.be16 wire(msg.val) 6 = c1 from rfl,
              show Dns.be16 wire(msg.val) 8 = c2 from rfl, show Dns.be16 wire(msg.val) 10 = c3 from rfl,
              hdqS, han, hc20, hc30, Dns.decodeRecords, Dns.recoverAdditionalOpt, pure, Except.pure] at ho
            simp at ho
        · have hpos23 : c2 > 0 ∨ c3 > 0 := by omega
          have hready2' : Ready msg mE tbl2 posE secNext 0 0 c2 c3 false := by simpa using hready2
          obtain ⟨posF, pF, evs23, errOpt, hfold2, hall23, hopt2, hdec2, hrec2⟩ :=
            hrun_ns lRem posE mE tbl2 secNext evsAn an hpos23 (by omega) hle3 (h12 (by simp)) (h13 (by simp))
              (by rw [hposE]; exact hfuel2) hallRecAn hrmAn' ⟨anRaw, by rw [hposE]; exact han, hpan⟩ hready2'
          refine ⟨posF, pF, evsAn ++ evs23, errOpt, ?_, ?_, hopt2, ?_, ?_⟩
          · rw [hfoldE]; simpa [List.append_assoc] using hfold2
          · intro e he
            rcases List.mem_append.mp he with h | h
            · exact hallRecAn e h
            · exact hall23 e h
          · cases hd : Dns.decodeLenient wire(msg.val) with
            | error _ => rw [hd] at hdec2; exact hdec2
            | ok m =>
              rw [hd] at hdec2
              obtain ⟨he, hp, evsNs, evsAr, hevs, h1, h2, h3, h4, h5, h6⟩ := hdec2
              exact ⟨he, hp, evsAn, evsNs, evsAr, by rw [hevs, List.append_assoc], h1, h2, h3, h4, h5, h6⟩
          · intro o ho
            obtain ⟨hoptT, hfirst⟩ := hrec2 o ho
            exact ⟨hoptT, firstOptRec_append msg evsAn evs23 o
              (recordsMatch_notAdditionalOpt msg .Answer (by intro h; cases h) evsAn _ hrmAn') hfirst⟩

end DnsMessageInternal

end DnsMessage
