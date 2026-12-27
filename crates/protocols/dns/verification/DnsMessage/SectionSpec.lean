import DnsMessage.Header

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsMessage

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)


/-! ## Section-scanning helpers (`plainRRs`, `optCount`, `scanSection`, `recoverAdditionalOpt`) -/

theorem plainRRs_ok_iff : ∀ (rs : List Dns.AdditionalRecord),
    (∃ ps, Dns.plainRRs rs = .ok ps) ↔ Dns.optCount rs = 0 := by
  intro rs; induction rs with
  | nil => simp [Dns.plainRRs, Dns.optCount, pure, Except.pure]
  | cons r rest ih =>
    cases r with
    | opt o =>
      simp [Dns.plainRRs, Dns.optCount, throw, throwThe, MonadExceptOf.throw]
    | rr rr =>
      have hopt_cons : Dns.optCount (.rr rr :: rest) = Dns.optCount rest := by
        simp [Dns.optCount]
      rw [hopt_cons, ← ih]
      simp only [Dns.plainRRs, Bind.bind, Except.bind, pure, Except.pure]
      cases Dns.plainRRs rest <;> simp

theorem plainRRs_map_rr : ∀ (rs : List Dns.AdditionalRecord) (ps : List Dns.RR),
    Dns.plainRRs rs = .ok ps → rs = ps.map .rr := by
  intro rs; induction rs with
  | nil => intro ps h; simp [Dns.plainRRs, pure, Except.pure] at h; subst h; rfl
  | cons r rest ih =>
    intro ps h
    cases r with
    | opt _ => simp [Dns.plainRRs, throw, throwThe, MonadExceptOf.throw] at h
    | rr rr =>
      simp only [Dns.plainRRs, Bind.bind, Except.bind, pure, Except.pure] at h
      cases h' : Dns.plainRRs rest with
      | error _ => rw [h'] at h; cases h
      | ok ps' =>
        rw [h'] at h; simp only [Except.ok.injEq] at h; subst h
        simp [ih ps' h']

theorem scanSection_of_ok (M : Dns.Bytes) (opq inAdd : Bool) :
    ∀ (k : Nat) (tbl : Dns.Table) (pos : Nat) (rs : List Dns.AdditionalRecord) (e : Nat) (tbl' : Dns.Table),
      Dns.decodeRecords M opq k tbl pos = .ok (rs, e, tbl') →
      (Dns.scanSection M opq inAdd k tbl pos).1 = Dns.optCount rs ∧
      (Dns.scanSection M opq inAdd k tbl pos).2.2 = some (e, tbl') := by
  intro k; induction k with
  | zero =>
    intro tbl pos rs e tbl' h
    simp only [Dns.decodeRecords, Dns.scanSection, Dns.optCount, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro tbl pos rs e tbl' h
    simp only [Dns.decodeRecords, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeRecord M opq tbl pos with
    | error _ => rw [h1] at h; cases h
    | ok r1 =>
      obtain ⟨rec, p1, t1⟩ := r1
      rw [h1] at h; simp only at h
      cases h2 : Dns.decodeRecords M opq k t1 p1 with
      | error _ => rw [h2] at h; cases h
      | ok r2 =>
        obtain ⟨rs2, e2, t2⟩ := r2
        rw [h2] at h; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have ⟨hc, hrest⟩ := ih t1 p1 rs2 e2 t2 h2
        unfold Dns.scanSection
        rw [h1]
        cases rec <;> simp [Dns.optCount, hc, hrest]

theorem scanSection_of_error (M : Dns.Bytes) (opq inAdd : Bool) :
    ∀ (k : Nat) (tbl : Dns.Table) (pos : Nat) (err : Dns.DecodeError),
      Dns.decodeRecords M opq k tbl pos = .error err →
      (Dns.scanSection M opq inAdd k tbl pos).2.2 = none := by
  intro k; induction k with
  | zero => intro tbl pos err h; simp [Dns.decodeRecords, pure, Except.pure] at h
  | succ k ih =>
    intro tbl pos err h
    simp only [Dns.decodeRecords, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeRecord M opq tbl pos with
    | error e1 => unfold Dns.scanSection; rw [h1]
    | ok r1 =>
      obtain ⟨rec, p1, t1⟩ := r1
      rw [h1] at h; simp only at h
      cases h2 : Dns.decodeRecords M opq k t1 p1 with
      | ok _ => rw [h2] at h; simp [pure, Except.pure] at h
      | error e2 =>
        have hnone := ih t1 p1 e2 h2
        unfold Dns.scanSection; rw [h1]
        cases rec <;> simp [hnone]

theorem recoverAdditionalOpt_none_of_scan0 (M : Dns.Bytes) (opq inAdd : Bool) :
    ∀ (k : Nat) (tbl : Dns.Table) (pos : Nat),
      (Dns.scanSection M opq inAdd k tbl pos).1 = 0 →
      Dns.recoverAdditionalOpt M opq k tbl pos = none := by
  intro k; induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro tbl pos h
    unfold Dns.scanSection at h
    unfold Dns.recoverAdditionalOpt
    cases h1 : Dns.decodeRecord M opq tbl pos with
    | error _ => rfl
    | ok r1 =>
      obtain ⟨rec, p1, t1⟩ := r1
      rw [h1] at h; dsimp only at h
      cases rec with
      | opt _ => simp at h
      | rr _ => exact ih t1 p1 h


/-- Predicate that a single `dns_message.Record` event carries the fields of `o : Dns.Opt`. -/
def OptRecMatches (msg : Slice U8) (rec : dns_message.Record) (o : Dns.Opt) : Prop :=
  rec.kind = 41#u16 ∧
  rec.class.val = o.udpPayloadSize.val ∧
  rec.ttl.val / 2 ^ 24 % 256 = o.extendedRcode.val ∧
  rec.ttl.val / 2 ^ 16 % 256 = o.version.val ∧
  (rec.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk ∧
  rec.ttl.val % 2 ^ 15 = o.z.val ∧
  Dns.decodeOptions wire(msg.val) rec.data.end.val rec.data.start.val = .ok o.options

/-- Whether an event is anything but an OPT record (TYPE 41) of the additional section. -/
def NotAdditionalOpt : dns_message.Event → Prop
  | .Record .Additional r => r.kind ≠ 41#u16
  | _ => True

theorem notAdditionalOpt_of_kind (s : dns_message.Section) (rec : dns_message.Record)
    (h : rec.kind ≠ 41#u16) : NotAdditionalOpt (.Record s rec) := by
  cases s <;> simp [NotAdditionalOpt, h]

/-- The first OPT record of the additional section among the events `evs`
carries the fields of `o`. -/
def FirstOptRec (msg : Slice U8) (evs : List dns_message.Event) (o : Dns.Opt) : Prop :=
  ∃ pre rec post, evs = pre ++ .Record .Additional rec :: post ∧
    (∀ e ∈ pre, NotAdditionalOpt e) ∧ OptRecMatches msg rec o

theorem firstOptRec_head (msg : Slice U8) (rec : dns_message.Record) (evs : List dns_message.Event)
    (o : Dns.Opt) (h : OptRecMatches msg rec o) : FirstOptRec msg (.Record .Additional rec :: evs) o :=
  ⟨[], rec, evs, rfl, (fun _ h => by cases h), h⟩

theorem firstOptRec_append (msg : Slice U8) (pre evs : List dns_message.Event) (o : Dns.Opt)
    (hpre : ∀ e ∈ pre, NotAdditionalOpt e) (h : FirstOptRec msg evs o) :
    FirstOptRec msg (pre ++ evs) o := by
  obtain ⟨pre', rec, post, rfl, hpre', hm⟩ := h
  refine ⟨pre ++ pre', rec, post, by simp, fun e he => ?_, hm⟩
  rcases List.mem_append.mp he with h | h
  · exact hpre e h
  · exact hpre' e h

theorem firstOptRec_cons (msg : Slice U8) (e : dns_message.Event) (evs : List dns_message.Event)
    (o : Dns.Opt) (he : NotAdditionalOpt e) (h : FirstOptRec msg evs o) :
    FirstOptRec msg (e :: evs) o :=
  firstOptRec_append msg [e] evs o (fun x hx => by rw [List.mem_singleton.mp hx]; exact he) h


/-! ## `Dns.RR.RDataValid` for every RR in a `Dns.decode`-valid message -/

theorem rdata_beq_refl (d : Dns.RData) : (d == d) = true := by
  cases d <;> simp [BEq.beq]

theorem be16_lt (M : Dns.Bytes) (i : Nat) : Dns.be16 M i < 2 ^ 16 := by
  unfold Dns.be16 Dns.beNat Dns.slice
  cases h0 : (M.drop i) with
  | nil => decide
  | cons a rest =>
    cases rest with
    | nil =>
      simp only [List.take, List.foldl]
      have := a.toNat_lt; omega
    | cons b _ =>
      simp only [List.take, List.foldl]
      have := a.toNat_lt; have := b.toNat_lt; omega

theorem decodeRecords_rdataValid (M : Dns.Bytes) :
    ∀ (k : Nat) (tbl : Dns.Table) (pos : Nat) (rs : List Dns.AdditionalRecord) (e : Nat) (tbl' : Dns.Table),
      Dns.decodeRecords M false k tbl pos = .ok (rs, e, tbl') →
      ∀ r, .rr r ∈ rs → r.RDataValid := by
  intro k; induction k with
  | zero =>
    intro tbl pos rs e tbl' h r hr
    simp only [Dns.decodeRecords, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h; cases hr
  | succ k ih =>
    intro tbl pos rs e tbl' h r hr
    simp only [Dns.decodeRecords, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeRecord M false tbl pos with
    | error _ => rw [h1] at h; cases h
    | ok r1 =>
      obtain ⟨rec, p1, t1⟩ := r1
      rw [h1] at h; simp only at h
      cases h2 : Dns.decodeRecords M false k t1 p1 with
      | error _ => rw [h2] at h; cases h
      | ok r2 =>
        obtain ⟨rs2, e2, t2⟩ := r2
        rw [h2] at h; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rcases List.mem_cons.mp hr with rfl | hr2
        · unfold Dns.decodeRecord at h1
          cases hdn : Dns.decodeName M tbl M.length pos with
          | error _ => rw [hdn] at h1; simp [Bind.bind, Except.bind] at h1
          | ok rdn =>
            obtain ⟨n, eN, tN⟩ := rdn
            rw [hdn] at h1; simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h1
            by_cases h10 : eN + 10 > M.length
            · rw [ite_eq_left h10] at h1; cases h1
            rw [ite_eq_right h10] at h1
            by_cases hrend : eN + 10 + Dns.be16 M (eN + 8) > M.length
            · rw [ite_eq_left hrend] at h1; cases h1
            rw [ite_eq_right hrend] at h1
            by_cases hoptk : Dns.be16 M eN = Dns.RRType.opt
            · rw [ite_eq_left (by simp [hoptk])] at h1
              by_cases hrt : Dns.octet M pos = 0
              · rw [ite_eq_right (by simp [hrt])] at h1
                cases hdo : Dns.decodeOptions M _ _ <;> rw [hdo] at h1 <;> simp [pure, Except.pure] at h1
              · rw [ite_eq_left (by simp [hrt])] at h1; cases h1
            · rw [ite_eq_right (by simp [hoptk])] at h1
              cases hdrd : Dns.decodeRData M false tN
                (Dns.rdataFormat (Dns.be16 M eN) (Dns.be16 M (eN + 2)))
                (eN + 10) (eN + 10 + Dns.be16 M (eN + 8)) with
              | error _ => rw [hdrd] at h1; simp at h1
              | ok vrd =>
                obtain ⟨rd, tR⟩ := vrd
                rw [hdrd] at h1; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
                  Dns.AdditionalRecord.rr.injEq] at h1
                obtain ⟨rfl, -, -⟩ := h1
                have hbt : (Dns.bits 16 (Dns.be16 M eN)).val = Dns.be16 M eN := by
                  have hlt := be16_lt M eN; simp [Dns.bits, Nat.mod_eq_of_lt (by omega : Dns.be16 M eN < 65536)]
                have hbc : (Dns.bits 16 (Dns.be16 M (eN + 2))).val = Dns.be16 M (eN + 2) := by
                  have hlt := be16_lt M (eN + 2); simp [Dns.bits, Nat.mod_eq_of_lt (by omega : Dns.be16 M (eN + 2) < 65536)]
                exact ⟨M, tN, eN + 10, eN + 10 + Dns.be16 M (eN + 8), by rw [hbt, hbc, hdrd]; exact rdata_beq_refl rd⟩
        · exact ih t1 p1 rs2 e2 t2 h2 r hr2

theorem decode_rr_rdataValid (M : Dns.Bytes) (m : Dns.Message)
    (h : Dns.decode M = .ok m) :
    ∀ r ∈ m.records, r.RDataValid := by
  unfold Dns.decode Dns.decodeWith at h
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  by_cases h12 : M.length < 12
  · rw [ite_eq_left h12] at h; cases h
  rw [ite_eq_right h12] at h
  cases hq : Dns.decodeQuestions M (Dns.be16 M 4) [] 12 with
  | error _ => rw [hq] at h; cases h
  | ok rq =>
    obtain ⟨qs, p1, t1⟩ := rq; rw [hq] at h; simp only at h
    cases han : Dns.decodeRecords M false (Dns.be16 M 6) t1 p1 with
    | error _ => rw [han] at h; cases h
    | ok ran =>
      obtain ⟨anRaw, p2, t2⟩ := ran; rw [han] at h; simp only at h
      cases hpan : Dns.plainRRs anRaw with
      | error _ => rw [hpan] at h; cases h
      | ok an =>
        rw [hpan] at h; simp only at h
        cases hns : Dns.decodeRecords M false (Dns.be16 M 8) t2 p2 with
        | error _ => rw [hns] at h; cases h
        | ok rns =>
          obtain ⟨nsRaw, p3, t3⟩ := rns; rw [hns] at h; simp only at h
          cases hpns : Dns.plainRRs nsRaw with
          | error _ => rw [hpns] at h; cases h
          | ok ns =>
            rw [hpns] at h; simp only at h
            cases har : Dns.decodeRecords M false (Dns.be16 M 10) t3 p3 with
            | error _ => rw [har] at h; cases h
            | ok rar =>
              obtain ⟨ar, p4, t4⟩ := rar; rw [har] at h; simp only at h
              by_cases hoc : Dns.optCount ar > 1
              · rw [ite_eq_left hoc] at h; cases h
              rw [ite_eq_right hoc] at h
              by_cases htr : p4 ≠ M.length
              · rw [ite_eq_left htr] at h; cases h
              rw [ite_eq_right htr] at h
              simp only [Except.ok.injEq] at h; subst h
              intro r hr
              simp [Dns.Message.records, Dns.Message.additionalRRs] at hr
              rcases hr with hmem | hmem | ⟨arE, harE, hmap⟩
              · have := plainRRs_map_rr anRaw an hpan
                exact decodeRecords_rdataValid M _ _ _ _ _ _ han r (by rw [this]; exact List.mem_map_of_mem hmem)
              · have := plainRRs_map_rr nsRaw ns hpns
                exact decodeRecords_rdataValid M _ _ _ _ _ _ hns r (by rw [this]; exact List.mem_map_of_mem hmem)
              · cases arE with
                | opt _ => cases hmap
                | rr rr =>
                  simp only [Option.some.injEq] at hmap; subst hmap
                  exact decodeRecords_rdataValid M _ _ _ _ _ _ har rr harE

/-- Clean helper for `Dns.optScan` once Question, Answer, and Authority sections decode cleanly. -/
theorem optScan_of_sections (M : Dns.Bytes) (h12 : ¬ M.length < 12)
    (qs : List Dns.Question) (p1 : Nat) (t1 : Dns.Table)
    (hq : Dns.decodeQuestions M (Dns.be16 M 4) [] 12 = .ok (qs, p1, t1))
    (anRaw : List Dns.AdditionalRecord) (p2 : Nat) (t2 : Dns.Table)
    (han : Dns.decodeRecords M true (Dns.be16 M 6) t1 p1 = .ok (anRaw, p2, t2))
    (nsRaw : List Dns.AdditionalRecord) (p3 : Nat) (t3 : Dns.Table)
    (hns : Dns.decodeRecords M true (Dns.be16 M 8) t2 p2 = .ok (nsRaw, p3, t3)) :
    (Dns.optScan true M).count =
      Dns.optCount anRaw + Dns.optCount nsRaw +
        (Dns.scanSection M true true (Dns.be16 M 10) t3 p3).1 := by
  have hsc1 := scanSection_of_ok M true false (Dns.be16 M 6) t1 p1 anRaw p2 t2 han
  have hsc2 := scanSection_of_ok M true false (Dns.be16 M 8) t2 p2 nsRaw p3 t3 hns
  unfold Dns.optScan
  simp only [h12, ↓reduceIte, hq]
  cases hs1 : Dns.scanSection M true false (Dns.be16 M 6) t1 p1 with
  | mk n1 r1 =>
    cases r1 with
    | mk x1 o1 =>
      rw [hs1] at hsc1; simp only at hsc1; obtain ⟨rfl, rfl⟩ := hsc1
      dsimp only
      cases hs2 : Dns.scanSection M true false (Dns.be16 M 8) t2 p2 with
      | mk n2 r2 =>
        cases r2 with
        | mk x2 o2 =>
          rw [hs2] at hsc2; simp only at hsc2; obtain ⟨rfl, rfl⟩ := hsc2
          rfl


end DnsMessage
