import DnsEncRData
import DnsEncSender
import DnsEncAccept
import DnsEncLogicRec

/-! # One record's check in `Message::emitter`, against `recCheck`

`check_record` on a record whose name and RDATA the encoder's walks accept
(`RecHyp`, the record-level part of `hr`) returns `Ok` exactly when `recCheck`
passes it, and the state it leaves mirrors `recCheck`'s state. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncCheck

open DnsEncWalk DnsEncAccept DnsEncSender

/-- `Seen` mirrors `St`. -/
def Mirror (seen : dns_message.Seen) (st : St) : Prop :=
  seen.opt = st.opt ∧ seen.opt_ttl.val = st.optTtl ∧ seen.meta = st.metaSeen

/-- The section of `sec` (1 answer, 2 authority, 3 additional). -/
def SecOf (sct : dns_message.Section) (sec : Nat) : Prop :=
  (sct = .Answer ∧ sec = 1) ∨ (sct = .Authority ∧ sec = 2) ∨
    (sct = .Additional ∧ sec = 3)

/-- What `hr` says of one record of section `sec`. -/
def RecHyp (bytes : Slice U8) (sec : Nat) (r : dns_message.Record) : Prop :=
  r.name.wire.end.val ≤ bytes.length ∧
  (∃ n t, Dns.decodeName (spec bytes) [] r.name.wire.end.val r.name.wire.start.val =
    .ok (n, r.name.wire.end.val, t) ∧ (r.kind.val = 41 → sec = 3 → n = [])) ∧
  r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
  (r.kind.val = 41 → sec = 3 → ∃ os, Dns.decodeOptions (spec bytes) r.data.end.val
    r.data.start.val = .ok os) ∧
  (r.kind.val ≠ 41 → ∃ rd t, Dns.decodeRData (spec bytes) false []
    (Dns.rdataFormat r.kind.val r.class.val) r.data.start.val r.data.end.val = .ok (rd, t) ∧
    Dns.slice (spec bytes) r.data.start.val (r.data.end.val - r.data.start.val) =
      Dns.flatRData rd)

/-! ## Facts about the fields -/

theorem spec_len (bytes : Slice U8) : (spec bytes).length = bytes.length := by
  simp [spec, Slice.length]

theorem start_eq (r : dns_message.Record) (hm : r.data.start.val ≤ Usize.max) :
    (⟨BitVec.ofNat _ r.data.start.val⟩ : Usize) = r.data.start :=
  (rd_usize_eq (x := r.data.start) hm rfl).symm

theorem kind41_of (r : dns_message.Record) (h : r.kind.val = 41) : r.kind = 41#u16 :=
  (UScalar.eq_equiv _ _).2 (by rw [h]; rfl)

theorem kind_ne41 (r : dns_message.Record) (h : r.kind.val ≠ 41) : ¬ r.kind = 41#u16 :=
  fun e => h (by rw [e]; rfl)

/-- A SIG RDATA is at least 2 octets: its format is 18 octets and a name. -/
theorem sig_size {bytes : Slice U8} {r : dns_message.Record} {rd : Dns.RData} {t : Dns.Table}
    (hk : r.kind.val = 24) (hse : r.data.start.val ≤ r.data.end.val)
    (he : r.data.end.val ≤ bytes.length)
    (hd : Dns.decodeRData (spec bytes) false [] (Dns.rdataFormat r.kind.val r.class.val)
      r.data.start.val r.data.end.val = .ok (rd, t))
    (hsl : Dns.slice (spec bytes) r.data.start.val (r.data.end.val - r.data.start.val) =
      Dns.flatRData rd) :
    2 ≤ r.data.end.val - r.data.start.val := by
  have hfmt : Dns.rdataFormat r.kind.val r.class.val = .sig := by
    rw [hk]; rfl
  have hf := DnsEncFlat.decodeRData_fits (spec bytes) false _ hd hse
    (by rw [spec_len]; exact he)
  rw [hfmt] at hf
  obtain ⟨f, ns, t', hrd, hf18, hns⟩ := fits_sig hf
  have hsz : r.data.end.val - r.data.start.val = (Dns.flatRData rd).length := by
    have hl := congrArg List.length hsl
    rw [DnsEncFlatRData.slice_length (spec bytes) (p := r.data.start.val)
      (n := r.data.end.val - r.data.start.val) (by rw [spec_len]; omega)] at hl
    exact hl
  rw [hrd] at hsz
  simp only [Dns.flatRData] at hsz
  obtain ⟨a, b, rest, hfe⟩ : ∃ a b rest, f = a :: b :: rest := by
    rcases f with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hf18
    · simp at hf18
    · exact ⟨a, b, rest, rfl⟩
  subst hfe
  simp at hsz
  omega

/-- The record's SIG(0) test, `sig0`, when its first two octets are in `bytes`. -/
theorem sig0_isSig0 (record : dns_message.Record) (bytes : Slice U8)
    (h2 : record.kind.val = 24 → record.data.start.val + 2 ≤ bytes.length) :
    dns_message.sig0 record bytes = ok (isSig0 bytes record) := by
  by_cases hk : record.kind.val = 24
  · rw [sig0_spec record bytes (h2 hk)]
    congr 1
    show decide (record.kind.val = 24 ∧ Dns.octet (spec bytes) record.data.start.val = 0 ∧
      Dns.octet (spec bytes) (record.data.start.val + 1) = 0) = _
    unfold isSig0
    by_cases hA : Dns.octet (spec bytes) record.data.start.val = 0 <;>
      by_cases hB : Dns.octet (spec bytes) (record.data.start.val + 1) = 0 <;>
      simp [hk, hA, hB]
  · have hk' : record.kind ≠ 24#u16 := fun e => hk (by rw [e]; rfl)
    have hb : (record.kind != 24#u16) = true := bne_iff_ne.2 hk'
    unfold dns_message.sig0
    simp [hb, isSig0, hk]

theorem sig_pre {bytes : Slice U8} {sec : Nat} {r : dns_message.Record}
    (hyp : RecHyp bytes sec r) : r.kind.val = 24 → r.data.start.val + 2 ≤ bytes.length := by
  intro hk
  obtain ⟨-, -, hse, he, -, hrd⟩ := hyp
  obtain ⟨rd, t, hd, hsl⟩ := hrd (by omega)
  have := sig_size hk hse he hd hsl
  omega

/-! ## The passing conditions of the two kinds of record -/

/-- A non-OPT record passes `sender_record` with the state's meta flag unset,
TTL below 2^31, no query-only TYPE, CLASS ANY and TYPE TSIG only in the
additional section (RFC 1035 3.2.3, RFC 6891 6.1.1, RFC 2845, RFC 2931). -/
def PassN (sct : dns_message.Section) (bytes : Slice U8) (st : St)
    (record : dns_message.Record) : Prop :=
  st.metaSeen = false ∧ record.ttl.val < 2 ^ 31 ∧
  Dns.RRType.isQueryOnly record.kind.val = false ∧
  (sct ≠ .Additional → record.kind.val ≠ 250 ∧ record.class.val ≠ 255) ∧
  (sct = .Additional → record.kind.val = 250 → record.class.val = 255 ∧ record.ttl.val = 0) ∧
  (sct = .Additional → record.class.val = 255 → record.kind.val = 250 ∨ isSig0 bytes record = true)

/-- An OPT record passes: additional section, no OPT before, Z clear, options
accepted (RFC 6891 6.1.1, 6.1.2). -/
def PassOpt (sct : dns_message.Section) (bytes : Slice U8) (st : St)
    (record : dns_message.Record) : Prop :=
  sct = .Additional ∧ st.opt = false ∧ st.metaSeen = false ∧
  record.ttl.val % 2 ^ 15 = 0 ∧ optCodesOk bytes record = true

theorem rec_nonopt_iff (record : dns_message.Record) (bytes : Slice U8) (sec : Nat)
    (sct : dns_message.Section) (hsec : sct = .Additional ↔ sec = 3)
    (_hs : sec = 1 ∨ sec = 2 ∨ sec = 3) (st : St) (hk : record.kind.val ≠ 41)
    (hsz : record.data.end.val - record.data.start.val < 2 ^ 16) :
    (recCheck bytes sec st record = none ↔ ¬ PassN sct bytes st record) ∧
    (∀ st', recCheck bytes sec st record = some st' →
      PassN sct bytes st record ∧ st'.opt = st.opt ∧ st'.optTtl = st.optTtl ∧
      st'.metaSeen = decide (sct = .Additional ∧
        (record.kind.val = 250 ∨ isSig0 bytes record = true))) := by
  have hbig : ¬ (65536 ≤ record.data.end.val - record.data.start.val) := by omega
  clear hsz
  have part1 : recCheck bytes sec st record = none ↔ ¬ PassN sct bytes st record := by
    unfold recCheck PassN
    by_cases hM : st.metaSeen = true
    · simp_all [Dns.RRType.isQueryOnly]
    by_cases hT : 2 ^ 31 ≤ record.ttl.val
    · simp_all [Dns.RRType.isQueryOnly]
    by_cases hQ : 251 ≤ record.kind.val ∧ record.kind.val ≤ 255
    · simp_all [Dns.RRType.isQueryOnly]
    by_cases hA : sec = 3
    · by_cases hK : record.kind.val = 250
      · by_cases hC : record.class.val = 255
        · by_cases hZ : record.ttl.val = 0
          · simp_all [Dns.RRType.isQueryOnly]
          · simp_all [Dns.RRType.isQueryOnly]
        · simp_all [Dns.RRType.isQueryOnly]
      · by_cases hS : isSig0 bytes record = true
        · simp_all [Dns.RRType.isQueryOnly]
        · by_cases hC : record.class.val = 255
          · simp_all [Dns.RRType.isQueryOnly]
          · simp_all [Dns.RRType.isQueryOnly]
    · by_cases hK : record.kind.val = 250
      · simp_all [Dns.RRType.isQueryOnly]
      · by_cases hC : record.class.val = 255
        · simp_all [Dns.RRType.isQueryOnly]
        · simp_all [Dns.RRType.isQueryOnly]
  refine ⟨part1, ?_⟩
  intro st' h
  have hk' : (record.kind.val == 41) = false := by simpa using hk
  have hP : PassN sct bytes st record := by
    by_contra hc
    rw [part1.2 hc] at h
    cases h
  refine ⟨hP, ?_⟩
  unfold recCheck at h
  dsimp only at h
  simp only [hk', Bool.false_eq_true, ↓reduceIte] at h
  split_ifs at h <;> (rcases Option.some.inj h with rfl; refine ⟨?_, ?_, ?_⟩ <;> simp_all [PassN])

/-- An OPT record's check, `recCheck`, passes exactly `PassOpt`. -/
theorem rec41_iff (record : dns_message.Record) (bytes : Slice U8) (sec : Nat)
    (sct : dns_message.Section) (hsec : sct = .Additional ↔ sec = 3)
    (_hs : sec = 1 ∨ sec = 2 ∨ sec = 3) (st : St) (hk : record.kind.val = 41)
    (hsz : record.data.end.val - record.data.start.val < 2 ^ 16) :
    (recCheck bytes sec st record = none ↔ ¬ PassOpt sct bytes st record) ∧
    (∀ st', recCheck bytes sec st record = some st' →
      PassOpt sct bytes st record ∧ st'.opt = true ∧ st'.optTtl = record.ttl.val ∧
      st'.metaSeen = st.metaSeen) := by
  have hbig : ¬ (65536 ≤ record.data.end.val - record.data.start.val) := by omega
  clear hsz
  have part1 : recCheck bytes sec st record = none ↔ ¬ PassOpt sct bytes st record := by
    unfold recCheck PassOpt
    by_cases hA : sec = 3 <;> by_cases hO : st.opt = true <;> by_cases hM : st.metaSeen = true <;>
      by_cases hZ : record.ttl.val % 2 ^ 15 = 0 <;>
      by_cases hC : optCodesOk bytes record = true <;> simp_all
  refine ⟨part1, ?_⟩
  intro st' h
  have hk41 : (record.kind.val == 41) = true := by simpa using hk
  have hP : PassOpt sct bytes st record := by
    by_contra hc
    rw [part1.2 hc] at h
    cases h
  refine ⟨hP, ?_⟩
  unfold recCheck at h
  dsimp only at h
  simp only [hk41, ↓reduceIte] at h
  split_ifs at h
  rcases Option.some.inj h with rfl
  exact ⟨rfl, rfl, rfl⟩

theorem size_gt : ∀ x : Usize,
    (x > core.convert.num.FromUsizeU16.from core.num.U16.MAX) ↔ 65535 < x.val := by
  intro x
  have hi : (core.convert.num.FromUsizeU16.from core.num.U16.MAX).val = 65535 := by
    rw [core.convert.num.FromUsizeU16.from_val_eq]; rfl
  rw [gt_iff_lt, UScalar.lt_equiv, hi]

theorem sec_eq_of (sct : dns_message.Section) (sec : Nat) (hs : SecOf sct sec) :
    (sct = .Additional ↔ sec = 3) := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem sec_small (sct : dns_message.Section) (sec : Nat) (hs : SecOf sct sec) :
    sec = 1 ∨ sec = 2 ∨ sec = 3 := by
  rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp

theorem check_record_nonopt (record : dns_message.Record) (sct : dns_message.Section)
    (sec : Nat) (hs : SecOf sct sec) (seen : dns_message.Seen) (st : St)
    (hm : Mirror seen st) (bytes : Slice U8) (ch : dns_message.Chains)
    (hmax : bytes.length + 65600 ≤ Usize.max)
    (hyp : RecHyp bytes sec record) (hk : record.kind.val ≠ 41) :
    ∃ res seen', dns_message.check_record record sct seen bytes ch = ok (res, seen', ch) ∧
      (recCheck bytes sec st record = none → ∃ e, res = .Err e) ∧
      (∀ st', recCheck bytes sec st record = some st' → res = .Ok () ∧ Mirror seen' st') := by
  have hsecEq := sec_eq_of sct sec hs
  have hs3 := sec_small sct sec hs
  have hsig := sig_pre hyp
  obtain ⟨hend, ⟨n, t, hd, -⟩, hse, he, -, hrd⟩ := hyp
  obtain ⟨rd, t', hdr, hsl⟩ := hrd hk
  obtain ⟨sz, -, hexp⟩ := DnsEncName.expand_field_flat record.name bytes ch hd hend
  have hsmax : record.data.start.val ≤ Usize.max := by omega
  have hkk := kind_ne41 record hk
  obtain ⟨r0, hnew, hpath⟩ := DnsEncWalk.walkPath_all record.kind record.class bytes _ _
    hdr hsl hse he hmax hk
  rw [start_eq record hsmax] at hnew
  obtain ⟨w, hck, -, hw⟩ := rdata_check_path record bytes ch r0 hnew hpath hse he hmax
  have hwsz : w.size.val = record.data.end.val - record.data.start.val := hw.1
  have hrm : U16.rMax = 65535 := rfl
  have h16 : (2:Nat) ^ 16 = 65536 := by norm_num
  by_cases hbig : 65535 < record.data.end.val - record.data.start.val
  · have hbig4 : 65536 ≤ record.data.end.val - record.data.start.val := by omega
    have hb3 : ¬ (w.size.val ≤ 65535) := by omega
    refine ⟨.Err dns_message.Error.Length, seen, ?_, fun _ => ⟨_, rfl⟩, ?_⟩
    · unfold dns_message.check_record
      rw [hexp]
      simp [hkk, hck, hrm, hb3, lift, bind_ok, Library.result_branch_ok]
    · intro st' h
      unfold recCheck at h
      simp [hbig4] at h
  · have hsz : record.data.end.val - record.data.start.val < 2 ^ 16 := by omega
    have hle : w.size.val ≤ 65535 := by omega
    obtain ⟨r2, seen1, hsr, hso, hot, hiff, hmeta⟩ :=
      sender_record_spec record sct seen bytes false (isSig0 bytes record)
        (fun h => absurd h hk) (sig0_isSig0 record bytes hsig)
    have hiffP : r2 = .Ok () ↔ PassN sct bytes st record := by
      rw [hiff, hm.2.2]
      simp [PassN, hk]
    refine ⟨r2, seen1, ?_, ?_, ?_⟩
    · unfold dns_message.check_record
      rw [hexp]
      simp [hkk, hck, hrm, hle, hsr, lift, bind_ok, Library.result_branch_ok]
    · intro hnone
      have hnP := ((rec_nonopt_iff record bytes sec sct hsecEq hs3 st hk hsz).1).1 hnone
      rcases r2 with u | e
      · exact absurd (hiffP.1 rfl) hnP
      · exact ⟨e, rfl⟩
    · intro st' hsome
      obtain ⟨hP, hopt, httl, hmet⟩ := (rec_nonopt_iff record bytes sec sct hsecEq hs3 st
        hk hsz).2 st' hsome
      have hr2 : r2 = .Ok () := hiffP.2 hP
      refine ⟨hr2, ?_, ?_, ?_⟩
      · rw [hso, hm.1, hopt]
      · rw [hot, hm.2.1, httl]
      · have hm1 := hmeta hr2
        rw [hm1, hmet]
        simp [hk]

theorem check_record_41 (record : dns_message.Record) (sct : dns_message.Section)
    (sec : Nat) (hs : SecOf sct sec) (seen : dns_message.Seen) (st : St)
    (hm : Mirror seen st) (bytes : Slice U8) (ch : dns_message.Chains)
    (hmax : bytes.length + 65600 ≤ Usize.max)
    (hyp : RecHyp bytes sec record) (hk : record.kind.val = 41) :
    ∃ res seen', dns_message.check_record record sct seen bytes ch = ok (res, seen', ch) ∧
      (recCheck bytes sec st record = none → ∃ e, res = .Err e) ∧
      (∀ st', recCheck bytes sec st record = some st' → res = .Ok () ∧ Mirror seen' st') := by
  have hsecEq := sec_eq_of sct sec hs
  have hs3 := sec_small sct sec hs
  obtain ⟨hend, ⟨n, t, hd, hroot⟩, hse, he, hopt, -⟩ := hyp
  obtain ⟨sz, hszv, hexp⟩ := DnsEncName.expand_field_flat record.name bytes ch hd hend
  have hkk := kind41_of record hk
  have hsmax : record.data.start.val ≤ Usize.max := by omega
  by_cases hsec3 : sct = .Additional
  · have h3 : sec = 3 := hsecEq.1 hsec3
    subst hsec3
    obtain ⟨os, hdo⟩ := hopt hk h3
    have hn : n = [] := hroot hk h3
    have hsz1 : sz = 1#usize := UScalar.eq_of_val_eq (by rw [hszv, hn]; rfl)
    have hsz1v : sz.val = 1 := by rw [hszv, hn]; rfl
    have hcodes : optCodesOk bytes record = os.all (fun op => op.code.val != 65535) := by
      unfold optCodesOk; rw [hdo]
    by_cases hopt' : st.opt = true
    · refine ⟨.Err (.Opt .Multiple), seen, ?_, fun _ => ⟨_, rfl⟩, ?_⟩
      · unfold dns_message.check_record
        rw [hexp]
        simp [hk, hm.1, hopt', lift, bind_ok, Library.result_branch_ok]
      · intro st' h
        unfold recCheck at h
        simp [hk, h3, hopt'] at h
    · have hopt'' : st.opt = false := by simpa using hopt'
      obtain ⟨r0, hnew, hpath⟩ := DnsEncWalk.walkPath_opt record.class bytes _ _ hdo hse he hmax
      rw [start_eq record hsmax, ← hkk] at hnew
      obtain ⟨w, hck, -, hw⟩ := rdata_check_path record bytes ch r0 hnew hpath hse he hmax
      have hwsz : w.size.val = record.data.end.val - record.data.start.val := hw.1
      have hrm : U16.rMax = 65535 := rfl
      have h16 : (2:Nat) ^ 16 = 65536 := by norm_num
      by_cases hbig : 65535 < record.data.end.val - record.data.start.val
      · have hbig4 : 65536 ≤ record.data.end.val - record.data.start.val := by omega
        have hb4 : 65535 < w.size.val := by omega
        have hb5 : ¬ (w.size.val ≤ U16.rMax) := by
          have : U16.rMax = 65535 := rfl
          omega
        refine ⟨.Err dns_message.Error.Length, { seen with opt := true, opt_ttl := record.ttl },
          ?_, fun _ => ⟨_, rfl⟩, ?_⟩
        · unfold dns_message.check_record
          rw [hexp]
          simp [hkk, hsz1v, hm.1, hopt'', hck, hb5, lift, bind_ok,
            Library.result_branch_ok]
        · intro st' h
          unfold recCheck at h
          simp [hbig4] at h
      · have hsz : record.data.end.val - record.data.start.val < 2 ^ 16 := by omega
        have hle : ¬ (65535 < w.size.val) := by omega
        have hle2 : ¬ (U16.rMax < w.size.val) := by
          have : U16.rMax = 65535 := rfl
          omega
        obtain ⟨r2, seen1, hsr, hso, hot, hiff, hmeta⟩ :=
          sender_record_spec record dns_message.Section.Additional { seen with opt := true, opt_ttl := record.ttl }
            bytes (os.all (fun op => op.code.val != 65535)) (isSig0 bytes record)
            (fun _ => check_options_spec bytes record.data hdo hse he hmax)
            (sig0_isSig0 record bytes (fun h => absurd (hk.symm.trans h) (by norm_num)))
        have hiffP : r2 = .Ok () ↔ PassOpt dns_message.Section.Additional bytes st record := by
          rw [hiff]
          simp [PassOpt, hopt'', hm.2.2, hcodes, hk]
        have hrec := rec41_iff record bytes sec dns_message.Section.Additional hsecEq hs3 st hk hsz
        refine ⟨r2, seen1, ?_, ?_, ?_⟩
        · unfold dns_message.check_record
          rw [hexp]
          simp [hkk, hsz1v, hm.1, hopt'', hck, hle2, hsr, lift, bind_ok,
            Library.result_branch_ok]
        · intro hnone
          have hnP := hrec.1.1 hnone
          rcases r2 with u | e
          · exact absurd (hiffP.1 rfl) hnP
          · exact ⟨e, rfl⟩
        · intro st' hsome
          obtain ⟨hP, hopt2, httl, hmet⟩ := hrec.2 st' hsome
          have hr2 : r2 = .Ok () := hiffP.2 hP
          refine ⟨hr2, ?_, ?_, ?_⟩
          · simp [hso, hopt2]
          · simp [hot, httl]
          · have hm1 := hmeta hr2
            rw [hm1, hmet, hP.2.2.1]
            simp [hk]
  · have hsc : sct = .Answer ∨ sct = .Authority := by
      cases sct <;> simp_all
    have hs3ne : sec ≠ 3 := fun h => hsec3 (hsecEq.2 h)
    refine ⟨.Err (.Opt .OutsideAdditional), seen, ?_, fun _ => ⟨_, rfl⟩, ?_⟩
    · unfold dns_message.check_record
      rw [hexp]
      rcases hsc with rfl | rfl <;> simp [hkk, lift, bind_ok, Library.result_branch_ok]
    · intro st' h
      unfold recCheck at h
      simp [hk, hs3ne] at h

theorem check_record_spec (record : dns_message.Record) (sct : dns_message.Section)
    (sec : Nat) (hs : SecOf sct sec) (seen : dns_message.Seen) (st : St)
    (hm : Mirror seen st) (bytes : Slice U8) (ch : dns_message.Chains)
    (hmax : bytes.length + 65600 ≤ Usize.max)
    (hyp : RecHyp bytes sec record) :
    ∃ res seen', dns_message.check_record record sct seen bytes ch = ok (res, seen', ch) ∧
      (recCheck bytes sec st record = none → ∃ e, res = .Err e) ∧
      (∀ st', recCheck bytes sec st record = some st' → res = .Ok () ∧ Mirror seen' st') := by
  by_cases hk : record.kind.val = 41
  · exact check_record_41 record sct sec hs seen st hm bytes ch hmax hyp hk
  · exact check_record_nonopt record sct sec hs seen st hm bytes ch hmax hyp hk

end DnsEncCheck
