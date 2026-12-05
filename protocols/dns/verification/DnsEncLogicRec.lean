import DnsEncAccept
import DnsEncFlat

/-! # One record's checks against the RFC spec, and the section folds

`recCheck` is one record's check in `Message::emitter`. For a record that
stands for an RR (`RMean`) or an additional record (`AMean`), it passes
exactly when the spec's per-record conditions hold; the folds over a
section then pass exactly when every record does, with the OPT and
TSIG/SIG(0) placement rules as closed forms (`Ok3`). -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncAccept

open DnsEncWalk

/-! ## Facts about the borrowed fields -/

theorem spec_length (bytes : Slice U8) : (spec bytes).length = bytes.length := by
  simp [spec, Slice.length]

theorem size_eq {bytes : Slice U8} {r : dns_message.Record} {x : Dns.RR}
    (h : RMean bytes r x) :
    r.data.end.val - r.data.start.val = (Dns.flatRData x.rdata).length := by
  obtain ⟨_, _, _, _, _, hse, he, _, hsl⟩ := h
  have hlen : r.data.start.val + (r.data.end.val - r.data.start.val) ≤ (spec bytes).length := by
    rw [spec_length]; omega
  have := congrArg List.length hsl
  rw [DnsEncFlatRData.slice_length _ hlen] at this
  exact this

theorem rrfits_iff {bytes : Slice U8} {r : dns_message.Record} {x : Dns.RR}
    (h : RMean bytes r x) :
    Dns.Wire.RRFits x ↔ x.type.val ≠ 41 ∧ (Dns.flatRData x.rdata).length < 2 ^ 16 := by
  obtain ⟨h1, ⟨tn, hn⟩, h3, h4, h5, h6, h7, ⟨td, hd⟩, h9⟩ := h
  have hv : x.name.Valid :=
    (DnsEncFlat.decodeName_nil (spec bytes) _ _ hn (by rw [spec_length]; exact h1)).2.2.2
  have hf : Dns.Wire.RData.Fits (Dns.rdataFormat x.type.val x.rclass.val) x.rdata := by
    rw [h3, h4]
    exact DnsEncFlat.decodeRData_fits (spec bytes) false _ hd h6
      (by rw [spec_length]; exact h7)
  unfold Dns.Wire.RRFits
  constructor
  · rintro ⟨_, h41, _, hl⟩
    exact ⟨h41, hl⟩
  · rintro ⟨h41, hl⟩
    exact ⟨hv, h41, hf, hl⟩

theorem fits_sig {rd : Dns.RData} (hf : Dns.Wire.RData.Fits .sig rd) :
    ∃ f ns t, rd = .fields f ns t ∧ f.length = 18 ∧ ns.length = 1 := by
  obtain ⟨f, ns, t, rfl⟩ : ∃ f ns t, rd = .fields f ns t := by
    cases rd <;> first | exact ⟨_, _, _, rfl⟩ | (simp [Dns.Wire.RData.Fits] at hf)
  simp only [Dns.Wire.RData.Fits] at hf
  obtain ⟨_, hl, _⟩ := hf
  have hl' : f.length = 18 ∧ ns.length = 1 := hl
  exact ⟨f, ns, t, rfl, hl'.1, hl'.2⟩

theorem u8_toNat_zero_iff (c : UInt8) : c.toNat = 0 ↔ c = 0 := by
  constructor
  · intro h
    exact UInt8.toNat_inj.mp (by simpa using h)
  · rintro rfl
    rfl

/-- A SIG(0)-shaped test on the RDATA's first two octets, as `isSig0` reads
them, is the spec's test (RFC 2931 3.1, RFC 8945 4.1). -/
theorem isSig0_iff {bytes : Slice U8} {r : dns_message.Record} {x : Dns.RR}
    (h : RMean bytes r x) :
    isSig0 bytes r = true ↔
      (x.type.val == 24 && (x.rdata.extensionBytes.any fun d => d.take 2 == [0, 0])) = true := by
  have hsz := size_eq h
  obtain ⟨h1, ⟨tn, hn⟩, h3, h4, h5, h6, h7, ⟨td, hd⟩, h9⟩ := h
  by_cases h24 : x.type.val = 24
  · have hk : r.kind.val = 24 := by rw [← h3]; exact h24
    have hfmt : Dns.rdataFormat r.kind.val r.class.val = .sig := by
      rw [hk]; rfl
    have hf := DnsEncFlat.decodeRData_fits (spec bytes) false _ hd h6
      (by rw [spec_length]; exact h7)
    rw [hfmt] at hf
    obtain ⟨f, ns, t, hrd, hf18, hns⟩ := fits_sig hf
    rw [hrd] at h9 hsz
    simp only [Dns.flatRData] at h9 hsz
    obtain ⟨a, b, rest, hfe⟩ : ∃ a b rest, f = a :: b :: rest := by
      rcases f with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp at hf18
      · simp at hf18
      · exact ⟨a, b, rest, rfl⟩
    subst hfe
    have hlen2 : 2 ≤ r.data.end.val - r.data.start.val := by
      simp at hsz; omega
    have e0 : Dns.octet (spec bytes) r.data.start.val = a.toNat := by
      have e := DnsEncFlatRData.octet_slice (B := spec bytes) (p := r.data.start.val)
        (n := r.data.end.val - r.data.start.val) (i := 0) (by omega)
        (by rw [spec_length]; omega)
      rw [h9, Nat.add_zero] at e
      rw [← e]
      simp [Dns.octet]
    have e1 : Dns.octet (spec bytes) (r.data.start.val + 1) = b.toNat := by
      have e := DnsEncFlatRData.octet_slice (B := spec bytes) (p := r.data.start.val)
        (n := r.data.end.val - r.data.start.val) (i := 1) (by omega)
        (by rw [spec_length]; omega)
      rw [h9] at e
      rw [← e]
      simp [Dns.octet]
    unfold isSig0
    rw [← h3, e0, e1, hrd]
    simp [Dns.RData.extensionBytes, List.cons_append, beq_iff_eq, h24, u8_toNat_zero_iff]
  · have hfalse : (x.type.val == 24 && (x.rdata.extensionBytes.any fun d => d.take 2 == [0, 0]))
        = false := by simp [h24]
    rw [hfalse]
    unfold isSig0
    have hk : r.kind.val ≠ 24 := by rw [← h3]; exact h24
    simp [hk]

/-- An additional record is an OPT record. -/
def isOptA : Dns.AdditionalRecord → Bool
  | .opt _ => true
  | .rr _ => false

/-! ## One record's check -/

/-- A record's state after a passing check keeps the state's opt flag unless
the record is an OPT record, and its metaSeen flag is set exactly for TYPE 250
or a SIG(0) record. -/
theorem rec3_flags {bytes : Slice U8} {r : dns_message.Record} {st s : St}
    (hs : recCheck bytes 3 st r = some s) :
    st.metaSeen = false ∧ s.opt = (st.opt || (r.kind.val == 41)) ∧
      s.metaSeen = (r.kind.val == 250 || isSig0 bytes r) := by
  unfold recCheck at hs
  dsimp only at hs
  repeat' split at hs
  all_goals (try obtain ⟨-, rfl⟩ := hs)
  all_goals (try simp_all [isSig0])

/-- The state after a section 1 or 2 record is the state before it. -/
theorem recCheck12_state {bytes : Slice U8} {sec : Nat} (hs : sec ≠ 3) {st s : St}
    {r : dns_message.Record} (h : recCheck bytes sec st r = some s) : s = st := by
  have hadd : (sec == 3) = false := by simp [hs]
  unfold recCheck at h
  simp only [hadd] at h
  repeat' split at h
  all_goals (try cases h)
  all_goals (try simp_all)

/-- Section 1 and 2 records: the check passes exactly for the RR conditions
of `Pass12` (RFC 1035 4.1.3, 3.2.3-3.2.5; RFC 6891 6.1.1; RFC 8945 4.1). -/
def Pass12 (x : Dns.RR) : Prop :=
  Dns.Wire.RRFits x ∧ x.ttlRaw.val < 2 ^ 31 ∧ Dns.RRType.isQueryOnly x.type.val = false ∧
    x.type.val ≠ 250 ∧ x.rclass.val ≠ 255

theorem recCheck12 {bytes : Slice U8} {sec : Nat} (hs : sec ≠ 3) {st : St}
    {r : dns_message.Record} {x : Dns.RR} (h : RMean bytes r x) (hm : st.metaSeen = false) :
    (recCheck bytes sec st r).isSome = true ↔ Pass12 x := by
  have hadd : (sec == 3) = false := by simp [hs]
  have hsz := size_eq h
  have hfit := rrfits_iff h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  unfold Pass12
  rw [hfit]
  unfold recCheck
  simp only [hm, hadd, hsz, ← h3, ← h4, ← h5]
  repeat' split
  all_goals (try simp_all [Dns.RRType.isQueryOnly])
  all_goals (try omega)

/-- Section 3 records that stand for an RR: the check passes exactly for
`RrPass` (RFC 6891 6.1.1, RFC 8945 4.1, RFC 2931 3.1). -/
def RrPass (x : Dns.RR) : Prop :=
  Dns.Wire.RRFits x ∧ x.ttlRaw.val < 2 ^ 31 ∧ Dns.RRType.isQueryOnly x.type.val = false ∧
    (x.type.val = 250 → x.rclass.val = 255 ∧ x.ttlRaw.val = 0) ∧
    (Dns.isTsigOrSig0 (.rr x) = false → x.rclass.val ≠ 255)

theorem rec3_rr {bytes : Slice U8} {r : dns_message.Record} {x : Dns.RR} {st : St}
    (h : RMean bytes r x) (hk : r.kind.val ≠ 41) :
    (recCheck bytes 3 st r).isSome = true ↔ st.metaSeen = false ∧ RrPass x := by
  have hsz := size_eq h
  have hfit := rrfits_iff h
  have hI := isSig0_iff h
  have hI2 : isSig0 bytes r =
      (x.type.val == 24 && (x.rdata.extensionBytes.any fun d => d.take 2 == [0, 0])) :=
    Bool.eq_iff_iff.mpr hI
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  unfold RrPass
  rw [hfit]
  unfold recCheck
  rw [hI2]
  have hk' : x.type.val ≠ 41 := by rw [h3]; exact hk
  simp only [Dns.isTsigOrSig0, hsz, ← h3, ← h4, ← h5]
  repeat' split
  all_goals (try simp_all [Dns.RRType.isQueryOnly])
  all_goals (try omega)

/-! ## OPT and the additional section -/

theorem rec3_opt {bytes : Slice U8} {r : dns_message.Record} {o : Dns.Opt} {st : St}
    (h : AMean bytes r (.opt o)) :
    (recCheck bytes 3 st r).isSome = true ↔
      st.metaSeen = false ∧ st.opt = false ∧ Dns.Wire.OptFits o ∧ o.z.val = 0 ∧
        ∀ op ∈ o.options, op.code.val ≠ 65535 := by
  simp only [AMean] at h
  obtain ⟨hk, _, _, _, _, _, _, hz, hse, hle, hdo⟩ := h
  obtain ⟨hflat, hdat⟩ := DnsEncFlat.decodeOptions_nil (spec bytes) hdo hse
    (by rw [spec_length]; exact hle)
  have hlen : (o.options.flatMap Dns.Encode.option).length =
      r.data.end.val - r.data.start.val := by
    rw [hflat, DnsEncFlatRData.slice_length _ (by rw [spec_length]; omega)]
  have hcodes : optCodesOk bytes r = true ↔ ∀ op ∈ o.options, op.code.val ≠ 65535 := by
    unfold optCodesOk
    rw [hdo]
    simp [List.all_eq_true]
  have hOF : Dns.Wire.OptFits o ↔ (o.options.flatMap Dns.Encode.option).length < 2 ^ 16 :=
    ⟨fun h => h.2, fun h => ⟨hdat, h⟩⟩
  rw [hOF]
  unfold recCheck
  rw [← hlen, ← hz]
  generalize (o.options.flatMap Dns.Encode.option).length = L at hlen hOF ⊢
  cases hb : optCodesOk bytes r
  · have hc : ¬ ∀ op ∈ o.options, ¬ op.code.val = 65535 := fun h' => by
      have := hcodes.mpr (fun op hop => h' op hop)
      rw [hb] at this
      exact absurd this (by decide)
    have hcF : (∀ op ∈ o.options, ¬ op.code.val = 65535) = False := eq_false hc
    simp [hcF, hk]
  · have hc : ∀ op ∈ o.options, ¬ op.code.val = 65535 := fun op hop => hcodes.mp hb op hop
    have hcT : (∀ op ∈ o.options, ¬ op.code.val = 65535) = True := eq_true hc
    simp only [hcT, and_true, hk]
    repeat' split
    all_goals (try simp_all)

theorem flags_match {bytes : Slice U8} {r : dns_message.Record} {a : Dns.AdditionalRecord}
    {st s : St} (h : AMean bytes r a) (hs : recCheck bytes 3 st r = some s) :
    s.opt = (st.opt || isOptA a) ∧ s.metaSeen = Dns.isTsigOrSig0 a := by
  obtain ⟨hm, hop, hmeta⟩ := rec3_flags hs
  cases a with
  | rr x =>
    simp only [AMean] at h
    obtain ⟨hk, hR⟩ := h
    have hI2 : isSig0 bytes r =
        (x.type.val == 24 && (x.rdata.extensionBytes.any fun d => d.take 2 == [0, 0])) :=
      Bool.eq_iff_iff.mpr (isSig0_iff hR)
    have hkt : (r.kind.val == 250) = (x.type.val == 250) := by rw [hR.2.2.1]
    simp only [Dns.isTsigOrSig0, isOptA]
    have hk' : (r.kind.val == 41) = false := by simp [hk]
    rw [hk'] at hop
    refine ⟨by simpa using hop, ?_⟩
    rw [hmeta, hI2, hkt]
  | opt o =>
    simp only [AMean] at h
    obtain ⟨hk, _⟩ := h
    have hk' : (r.kind.val == 41) = true := by simp [hk]
    rw [hk'] at hop
    have hs24 : isSig0 bytes r = false := by
      unfold isSig0; simp [hk]
    rw [hs24] at hmeta
    constructor
    · simp [isOptA, hop]
    · rw [hmeta]
      simp [Dns.isTsigOrSig0, hk]

/-- The spec's conditions for one additional record in its section. -/
def PassA : Dns.AdditionalRecord → Prop
  | .opt o => Dns.Wire.OptFits o ∧ o.z.val = 0 ∧ ∀ op ∈ o.options, op.code.val ≠ 65535
  | .rr x => RrPass x

theorem rec3_iff {bytes : Slice U8} {r : dns_message.Record} {a : Dns.AdditionalRecord} {st : St}
    (h : AMean bytes r a) :
    (recCheck bytes 3 st r).isSome = true ↔
      st.metaSeen = false ∧ (isOptA a = true → st.opt = false) ∧ PassA a := by
  cases a with
  | rr x =>
    simp only [AMean] at h
    have hr := rec3_rr (st := st) h.2 h.1
    simp only [isOptA, PassA]
    constructor
    · intro hc
      exact ⟨(hr.mp hc).1, fun h' => by simp at h', (hr.mp hc).2⟩
    · intro hc
      exact hr.mpr ⟨hc.1, hc.2.2⟩
  | opt o =>
    have hr := rec3_opt (st := st) h
    simp only [isOptA, PassA]
    constructor
    · intro hc
      obtain ⟨h1, h2, h3, h4, h5⟩ := hr.mp hc
      exact ⟨h1, fun _ => h2, h3, h4, h5⟩
    · intro hc
      exact hr.mpr ⟨hc.1, hc.2.1 trivial, hc.2.2⟩

/-- The placement and count rules of the additional section, xs `Ok3`. -/
def MetaLast (xs : List Dns.AdditionalRecord) : Prop :=
  ∀ pre x post, xs = pre ++ x :: post → Dns.isTsigOrSig0 x = true → post = []

/-- The additional section passes from state `(o, m)` (opt flag, metaSeen flag):
each record passes its section's conditions, a record after a TSIG or SIG(0)
record cannot pass, and OPT is met at most once. -/
def Ok3 : Bool → Bool → List Dns.AdditionalRecord → Prop
  | _, _, [] => True
  | o, m, a :: xs =>
    m = false ∧ (isOptA a = true → o = false) ∧ PassA a ∧
      Ok3 (o || isOptA a) (Dns.isTsigOrSig0 a) xs

theorem metaLast_nil : MetaLast [] := by
  intro pre x post h
  cases pre <;> simp at h

theorem metaLast_cons (a : Dns.AdditionalRecord) (xs : List Dns.AdditionalRecord) :
    MetaLast (a :: xs) ↔ (Dns.isTsigOrSig0 a = true → xs = []) ∧ MetaLast xs := by
  constructor
  · intro h
    refine ⟨fun hm => h [] a xs rfl hm, ?_⟩
    intro pre x post hp hm
    exact h (a :: pre) x post (by simp [hp]) hm
  · rintro ⟨h1, h2⟩ pre x post hp hm
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact h1 hm
    | cons b pre' =>
      simp only [List.cons_append, List.cons.injEq] at hp
      exact h2 pre' x post (by rw [hp.2]) hm

theorem optCount_cons (a : Dns.AdditionalRecord) (xs : List Dns.AdditionalRecord) :
    Dns.optCount (a :: xs) = Dns.optCount xs + (if isOptA a = true then 1 else 0) := by
  cases a <;> simp [Dns.optCount, isOptA]

theorem additionalPasses_iff : ∀ (xs : List Dns.AdditionalRecord) (o m : Bool),
    Ok3 o m xs ↔ ((m = true → xs = []) ∧ (o = true → Dns.optCount xs = 0) ∧
      (∀ a ∈ xs, PassA a) ∧ MetaLast xs ∧ Dns.optCount xs ≤ 1)
  | [], o, m => by
    simp [Ok3, metaLast_nil, Dns.optCount]
  | a :: xs, o, m => by
    have ih := additionalPasses_iff xs (o || isOptA a) (Dns.isTsigOrSig0 a)
    simp only [Ok3]
    rw [ih, metaLast_cons, optCount_cons]
    have hc1 : Dns.optCount xs = 0 → Dns.optCount xs ≤ 1 := fun h => by omega
    cases a with
    | opt oo => cases m <;> cases o <;> simp [isOptA, PassA, Dns.isTsigOrSig0]; all_goals tauto
    | rr xx => cases m <;> cases o <;> simp [isOptA, PassA, Dns.isTsigOrSig0]; all_goals tauto

theorem additionalPasses_start (xs : List Dns.AdditionalRecord) :
    Ok3 false false xs ↔ ((∀ a ∈ xs, PassA a) ∧ MetaLast xs ∧ Dns.optCount xs ≤ 1) := by
  rw [additionalPasses_iff]
  simp

/-! ## The section folds -/

/-- A section 1 or 2 fold passes exactly when every record passes `Pass12`
(the state is unchanged, RFC 1035 4.1.3). -/
theorem fold12 {bytes : Slice U8} {sec : Nat} (hs : sec ≠ 3) {rs : List dns_message.Record}
    {xs : List Dns.RR} (h : List.Forall₂ (RMean bytes) rs xs) :
    ∀ (st : St), st.metaSeen = false →
      ((rs.foldlM (recCheck bytes sec) st).isSome = true ↔ ∀ x ∈ xs, Pass12 x) := by
  induction h with
  | nil => intro st _; simp
  | @cons r x rs' xs' hr _ ih =>
    intro st hm
    have hA := recCheck12 hs hr hm
    rw [List.foldlM_cons]
    cases hc : recCheck bytes sec st r with
    | none =>
      rw [hc] at hA
      have hP : ¬ Pass12 x := fun hp => by
        have := hA.mpr hp
        simp at this
      show Option.isSome (none : Option St) = true ↔ _
      constructor
      · intro h'
        exact absurd h' (by decide)
      · intro hall
        exact absurd (hall x List.mem_cons_self) hP
    | some s1 =>
      have hs1 : s1 = st := recCheck12_state hs hc
      have hP : Pass12 x := by
        rw [hc] at hA
        exact hA.mp rfl
      show (rs'.foldlM (recCheck bytes sec) s1).isSome = true ↔ _
      rw [hs1, ih st hm, List.forall_mem_cons]
      exact ⟨fun h' => ⟨hP, h'⟩, fun h' => h'.2⟩

/-- A section 3 fold passes exactly when `Ok3` holds from its initial flags. -/
theorem fold3 {bytes : Slice U8} {rs : List dns_message.Record}
    {xs : List Dns.AdditionalRecord} (h : List.Forall₂ (AMean bytes) rs xs) :
    ∀ (st : St), ((rs.foldlM (recCheck bytes 3) st).isSome = true ↔
      Ok3 st.opt st.metaSeen xs) := by
  induction h with
  | nil => intro st; simp [Ok3]
  | @cons r a rs' xs' hr _ ih =>
    intro st
    have hA := rec3_iff (st := st) hr
    rw [List.foldlM_cons]
    cases hc : recCheck bytes 3 st r with
    | none =>
      rw [hc] at hA
      have hN : ¬ (st.metaSeen = false ∧ (isOptA a = true → st.opt = false) ∧ PassA a) :=
        fun hp => by
          have := hA.mpr hp
          simp at this
      show Option.isSome (none : Option St) = true ↔ _
      constructor
      · intro h'
        exact absurd h' (by decide)
      · intro hO
        simp only [Ok3] at hO
        exact absurd ⟨hO.1, hO.2.1, hO.2.2.1⟩ hN
    | some s1 =>
      have hcond : st.metaSeen = false ∧ (isOptA a = true → st.opt = false) ∧ PassA a := by
        rw [hc] at hA
        exact hA.mp rfl
      obtain ⟨hF1, hF2⟩ := flags_match hr hc
      have IH := ih s1
      rw [hF1, hF2] at IH
      show (rs'.foldlM (recCheck bytes 3) s1).isSome = true ↔ _
      rw [IH]
      simp only [Ok3]
      exact ⟨fun h' => ⟨hcond.1, hcond.2.1, hcond.2.2, h'⟩, fun h' => h'.2.2.2⟩

/-! ## The state the folds end in -/

theorem fold_state12 {bytes : Slice U8} {sec : Nat} (hs : sec ≠ 3) :
    ∀ (rs : List dns_message.Record) (st s : St),
      rs.foldlM (recCheck bytes sec) st = some s → s = st
  | [], st, s, h => by
    simp at h
    exact h.symm
  | r :: rs, st, s, h => by
    rw [List.foldlM_cons] at h
    cases hc : recCheck bytes sec st r with
    | none =>
      rw [hc] at h
      exact absurd h (by simp)
    | some s1 =>
      rw [hc] at h
      have h' : List.foldlM (recCheck bytes sec) s1 rs = some s := h
      exact (fold_state12 hs rs s1 s h').trans (recCheck12_state hs hc)

theorem rec_opt_pres {bytes : Slice U8} {r : dns_message.Record} {st s : St}
    (h : recCheck bytes 3 st r = some s) (ho : st.opt = true) :
    s.opt = true ∧ s.optTtl = st.optTtl := by
  unfold recCheck at h
  dsimp only at h
  repeat' split at h
  all_goals (try obtain ⟨-, rfl⟩ := h)
  all_goals (try simp_all)

theorem rec3_optTtl {bytes : Slice U8} {r : dns_message.Record} {st s : St}
    (h : recCheck bytes 3 st r = some s) (hk : r.kind.val = 41) :
    s.optTtl = r.ttl.val := by
  unfold recCheck at h
  dsimp only at h
  repeat' split at h
  all_goals (try obtain ⟨-, rfl⟩ := h)
  all_goals (try simp_all)

theorem fold_opt_pres {bytes : Slice U8} :
    ∀ (rs : List dns_message.Record) (st s : St), st.opt = true →
      rs.foldlM (recCheck bytes 3) st = some s → s.opt = true ∧ s.optTtl = st.optTtl
  | [], st, s, ho, h => by
    simp at h
    subst h
    exact ⟨ho, rfl⟩
  | r :: rs, st, s, ho, h => by
    rw [List.foldlM_cons] at h
    cases hc : recCheck bytes 3 st r with
    | none =>
      rw [hc] at h
      exact absurd h (by simp)
    | some s1 =>
      rw [hc] at h
      have h' : List.foldlM (recCheck bytes 3) s1 rs = some s := h
      obtain ⟨h1, h2⟩ := rec_opt_pres hc ho
      obtain ⟨h3, h4⟩ := fold_opt_pres rs s1 s h1 h'
      exact ⟨h3, h4.trans h2⟩

/-- The OPT record of an additional section, as `Message.opt?` finds it. -/
def optOfA : Dns.AdditionalRecord → Option Dns.Opt
  | .opt o => some o
  | .rr _ => none

theorem fold3_state {bytes : Slice U8} {rs : List dns_message.Record}
    {xs : List Dns.AdditionalRecord} (h : List.Forall₂ (AMean bytes) rs xs) :
    ∀ (st s : St), rs.foldlM (recCheck bytes 3) st = some s →
      s.opt = (st.opt || (xs.findSome? optOfA).isSome) ∧
        (∀ o, xs.findSome? optOfA = some o → st.opt = false →
          s.optTtl / 2 ^ 24 = o.extendedRcode.val) := by
  induction h with
  | nil =>
    intro st s hs'
    simp at hs'
    subst hs'
    simp [List.findSome?]
  | @cons r a rs' xs' hr _ ih =>
    intro st s hs'
    rw [List.foldlM_cons] at hs'
    cases hc : recCheck bytes 3 st r with
    | none =>
      rw [hc] at hs'
      exact absurd hs' (by simp)
    | some s1 =>
      rw [hc] at hs'
      have h' : List.foldlM (recCheck bytes 3) s1 rs' = some s := hs'
      obtain ⟨hF1, _⟩ := flags_match hr hc
      obtain ⟨IH1, IH2⟩ := ih s1 s h'
      have hpass := (rec3_iff (st := st) hr).mp (by rw [hc]; rfl)
      cases a with
      | opt o =>
        have hr' := hr
        simp only [AMean] at hr'
        have hk : r.kind.val = 41 := hr'.1
        have hsopt : s1.opt = true := by
          rw [hF1]; simp [isOptA]
        have hTtl := rec3_optTtl hc hk
        have hstF : st.opt = false := hpass.2.1 (by simp [isOptA])
        have hfind : (Dns.AdditionalRecord.opt o :: xs').findSome? optOfA = some o := by
          simp [List.findSome?, optOfA]
        constructor
        · rw [IH1, hsopt]
          simp [hfind, hstF]
        · intro o' ho' _
          rw [hfind] at ho'
          cases ho'
          have hS := fold_opt_pres rs' s1 s hsopt h'
          have hext : o.extendedRcode.val = r.ttl.val / 2 ^ 24 := hr'.2.2.2.2.1
          rw [hS.2, hTtl, hext]
      | rr x =>
        have hfind : (Dns.AdditionalRecord.rr x :: xs').findSome? optOfA =
            xs'.findSome? optOfA := by
          simp [List.findSome?, optOfA]
        have hopt : s1.opt = st.opt := by
          rw [hF1]; simp [isOptA]
        constructor
        · rw [IH1, hopt, hfind]
        · intro o' ho' hst'
          rw [hfind] at ho'
          exact IH2 o' ho' (by rw [hopt]; exact hst')

end DnsEncAccept
