import DnsEngine.Lemmas.Responder.Lookup

/-! # The rows the zone lookup stages stand for RRs of the zones

`Server::follow` builds the reply in two arenas: the octets of every name and
RDATA in the stage, after the question, and one row per record in the
sections arena, pointing into the stage. This file states what those rows
are, as the spec's RRs, and that each comes from the zones.

* `Secs`: the answer, authority, glue and other address RRs of a reply.
* `Built`: the reply's rows stand for `Secs`, each written in full in the
  stage's staged octets (`DnsResponderFinish.RowFlat`), in the places
  `finish` reads them from.
* `FromZones`: an RR the lookup takes from the zones held: a held RR, with
  a followed name as its owner (a wildcard's answer, RFC 4592 3.3.1); a held
  SOA with another TTL (a negative answer's, RFC 2308 3); or a CNAME made
  from a held DNAME (RFC 6672 3.1).
* `stage_prefix`, `push_built`, `add_built`: what staging octets, putting a
  row in a section, and adding a zone row do to `Built`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish

namespace DnsResponderLookupBuilt

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

/-- The RRs of a reply's sections: answer, authority, the in-domain glue and
the other addresses of the additional section. -/
structure Secs where
  an : List Dns.RR
  ns : List Dns.RR
  gl : List Dns.RR
  ex : List Dns.RR

/-- A reply with no record yet. -/
def Secs.empty : Secs := ⟨[], [], [], []⟩

/-- `x` at the end of the section `part`. -/
def Secs.add (L : Secs) (part : responder.resolve.Part) (x : Dns.RR) : Secs :=
  match part with
  | .Answer => { L with an := L.an ++ [x] }
  | .Authority => { L with ns := L.ns ++ [x] }
  | .Glue => { L with gl := L.gl ++ [x] }
  | .Extra => { L with ex := L.ex ++ [x] }

/-- Every RR of the reply. -/
def Secs.all (L : Secs) : List Dns.RR := L.an ++ L.ns ++ L.gl ++ L.ex

/-- The sections after `part` are still empty: a record put at the end of
`part` moves no other row. -/
def Secs.Open (L : Secs) (part : responder.resolve.Part) : Prop :=
  match part with
  | .Answer => L.ns = [] ∧ L.gl = [] ∧ L.ex = []
  | .Authority => L.gl = [] ∧ L.ex = []
  | .Glue => L.ex = []
  | .Extra => True

/-- 1 when the reply has OPT: its row sits between the authority and the
additional rows. -/
def optN (rp : responder.write.Reply) : Nat := if rp.opt then 1 else 0

/-- The rows of the reply `rp` of server `s` stand for the RRs `L`, each
written in full in the stage's first `staged` octets: answers at the front,
then authority, then (after the OPT row's place) glue and other
addresses. -/
def Built (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (L : Secs) : Prop :=
  ∃ st rows, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st ∧
    MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows ∧
    rp.staged.val ≤ st.length ∧
    L.an.length = rp.answers.val ∧ L.ns.length = rp.authorities.val ∧
    L.gl.length = rp.glue.val ∧ L.ex.length = rp.extra.val ∧
    rp.answers.val + rp.authorities.val + optN rp + rp.glue.val + rp.extra.val ≤ rows.length ∧
    List.Forall₂ (RowFlat (st.val.take rp.staged.val)) (rows.val.slice 0 rp.answers.val) L.an ∧
    List.Forall₂ (RowFlat (st.val.take rp.staged.val))
      (rows.val.slice rp.answers.val (rp.answers.val + rp.authorities.val)) L.ns ∧
    List.Forall₂ (RowFlat (st.val.take rp.staged.val))
      (rows.val.slice (rp.answers.val + rp.authorities.val + optN rp)
        (rp.answers.val + rp.authorities.val + optN rp + rp.glue.val)) L.gl ∧
    List.Forall₂ (RowFlat (st.val.take rp.staged.val))
      (rows.val.slice (rp.answers.val + rp.authorities.val + optN rp + rp.glue.val)
        (rp.answers.val + rp.authorities.val + optN rp + rp.glue.val + rp.extra.val)) L.ex

/-- An RR the lookup takes from the RRs `held`: a held RR whose owner may be
another name (the query name a wildcard answers, RFC 4592 3.3.1, "set the
owner of the RR to be QNAME"); a held SOA whose TTL may be another (the
negative answer's, RFC 2308 3); or a CNAME with the class and TTL of a held
DNAME (RFC 6672 3.1, "A CNAME RR with Time to Live (TTL) equal to the
corresponding DNAME RR is synthesized"). -/
def FromZones (held : List Dns.RR) (x : Dns.RR) : Prop :=
  (∃ a ∈ held, x = { a with «name» := x.name }) ∨
  (∃ a ∈ held, a.type.val = Dns.RRType.soa ∧ x.ttlRaw.val ≤ a.ttlRaw.val ∧ x = { a with ttlRaw := x.ttlRaw }) ∨
  (∃ d ∈ held, d.type.val = 39 ∧ x.type.val = Dns.RRType.cname ∧ x.rclass = d.rclass ∧
    x.ttlRaw = d.ttlRaw ∧ ∃ n, x.rdata = .cname n ∧ n.Valid)

/-! ## Lists -/

theorem slice_set_end {α : Type} (l : List α) (a b : Nat) (x : α) (hab : a ≤ b) (hb : b < l.length) :
    (l.set b x).slice a (b + 1) = l.slice a b ++ [x] := by
  rw [slice_append _ a b (b + 1) hab (by omega), slice_set_mid _ b a b x (le_refl b)]
  congr 1
  rw [slice_set_split _ b (b + 1) x (by omega) (by simp; omega)]
  simp [List.slice]

theorem slice_empty {α : Type} (l : List α) (a : Nat) : l.slice a (a + 0) = [] := by
  simp [List.slice]

theorem forall₂_nil_iff {α β : Type} {R : α → β → Prop} {l : List β} :
    List.Forall₂ R ([] : List α) l ↔ l = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact List.Forall₂.nil

theorem forall₂_mono {α β : Type} {R R' : α → β → Prop} (hR : ∀ a b, R a b → R' a b) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ R' l₁ l₂
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (hR _ _ h) (forall₂_mono hR t)

theorem forall₂_prefix {a b : List Std.U8} (hab : a <+: b) {rs : List fictionet_proto_dns.dns_message.Record}
    {xs : List Dns.RR} (h : List.Forall₂ (RowFlat a) rs xs) : List.Forall₂ (RowFlat b) rs xs :=
  forall₂_mono (fun _ _ hr => rowFlat_prefix hab hr) h

theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} {a : α} {b : β}
    (h : List.Forall₂ R l₁ l₂) (hab : R a b) : List.Forall₂ R (l₁ ++ [a]) (l₂ ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih

/-! ## Staging octets -/

/-- `stage` copies `len` octets of `x` from `fr` to the end of the staged
octets: the staged octets grow by them, or nothing changes. -/
theorem stage_prefix (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (x : Slice U8) (fr len : Usize)
    (st : Slice U8) (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hstg : rp.staged.val ≤ st.length)
    {o : Option Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.write.Server.stage MI s rp x fr len = ok (o, s', rp')) :
    ∃ t st', s' = { s with arenas := { s.arenas with stage := t } } ∧
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st' ∧ st'.length = st.length ∧
      ((o = none ∧ rp' = rp ∧ st'.val.take rp.staged.val = st.val.take rp.staged.val) ∨
       (o = some rp.staged ∧ fr.val + len.val ≤ x.length ∧ rp.staged.val + len.val ≤ st.length ∧
        ∃ i : Usize, i.val = rp.staged.val + len.val ∧ rp' = { rp with staged := i } ∧
        st'.val.take i.val = st.val.take rp.staged.val ++ (x.val.drop fr.val).take len.val)) := by
  obtain ⟨out, back, hm, hr, hback⟩ := hlaw.2.2.2.2.1 s.arenas.stage
  rw [hst, ok.injEq] at hr; subst hr
  obtain ⟨b, out1, hc, hiff, hb1, hb0⟩ := DnsResponderEcho.copy_spec x st fr len rp.staged
    (slice_len_le st) (slice_len_le x)
  unfold responder.write.Server.stage at h
  obtain ⟨⟨a1, a2⟩, hm1, h⟩ := bind_eq_ok h
  rw [hm, ok.injEq, Prod.mk.injEq] at hm1
  obtain ⟨rfl, rfl⟩ := hm1
  obtain ⟨⟨b, out1⟩, hc1, h⟩ := bind_eq_ok h
  rw [hc, ok.injEq, Prod.mk.injEq] at hc1
  obtain ⟨rfl, rfl⟩ := hc1
  cases b
  · simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [hb0 rfl]
    exact ⟨back st, st, rfl, hback st rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · have hfit := hiff.mp rfl
    simp only [uncurry_apply_pair, ↓reduceIte] at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    have hiv := DnsResponderStore.add_val hi
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hl1 : out1.length = st.length := by
      simp only [Slice.length]; rw [hb1 rfl]
      exact DnsResponderEcho.copied_length _ _ _ _ _ (by simpa [Slice.length] using hfit.1)
        (by simpa [Slice.length] using hfit.2)
    refine ⟨back out1, out1, rfl, hback out1 hl1, hl1, Or.inr ⟨rfl, hfit.1, hfit.2, i, hiv, rfl, ?_⟩⟩
    rw [hb1 rfl, hiv]
    unfold DnsResponderEcho.copied
    have h1 : (st.val.take rp.staged.val).length = rp.staged.val := by
      simp only [List.length_take, Slice.length] at hstg ⊢; omega
    have h2 : ((x.val.drop fr.val).take len.val).length = len.val := by
      simp only [List.length_take, List.length_drop, Slice.length] at hfit ⊢; omega
    rw [List.take_append_of_le_length (by simp only [List.length_append]; omega)]
    rw [List.take_of_length_le (by simp only [List.length_append]; omega)]

/-- `stage_octets`: `stage` from the octets arena. -/
theorem stage_octets_prefix (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (fr len : Usize)
    (st : Slice U8) (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (hstg : rp.staged.val ≤ st.length) (oc : Slice U8)
    (hoc : MI.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref s.arenas.octets = ok oc)
    {o : Option Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.write.Server.stage_octets MI s rp fr len = ok (o, s', rp')) :
    ∃ t st', s' = { s with arenas := { s.arenas with stage := t } } ∧
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st' ∧ st'.length = st.length ∧
      ((o = none ∧ rp' = rp ∧ st'.val.take rp.staged.val = st.val.take rp.staged.val) ∨
       (o = some rp.staged ∧ fr.val + len.val ≤ oc.length ∧ rp.staged.val + len.val ≤ st.length ∧
        ∃ i : Usize, i.val = rp.staged.val + len.val ∧ rp' = { rp with staged := i } ∧
        st'.val.take i.val = st.val.take rp.staged.val ++ (oc.val.drop fr.val).take len.val)) := by
  unfold responder.write.Server.stage_octets at h
  obtain ⟨x, hx, h⟩ := bind_eq_ok h
  rw [hoc, ok.injEq] at hx; subst hx
  have h' : responder.write.Server.stage MI s rp oc fr len = ok (o, s', rp') := by
    unfold responder.write.Server.stage; exact h
  exact stage_prefix MI hlaw s rp oc fr len st hst hstg h'

/-! ## Putting a row -/

theorem put_rows (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (n : Usize) (rec : fictionet_proto_dns.dns_message.Record)
    (rows : Slice fictionet_proto_dns.dns_message.Record)
    (hrows : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows)
    {b : Bool} {s' : responder.Server M Z R B O S X}
    (h : responder.write.Server.put MI s n rec = ok (b, s')) :
    ∃ t2, s' = { s with arenas := { s.arenas with sections := t2 } } ∧
      (b = true → n.val < rows.length ∧
        MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref t2 = ok (rows.set n rec)) := by
  obtain ⟨rows', back, hm, hr, hback⟩ := hlaw.2.2.2.2.2 s.arenas.sections
  rw [hrows, ok.injEq] at hr; subst hr
  unfold responder.write.Server.put at h
  obtain ⟨⟨a1, a2⟩, hm1, h⟩ := bind_eq_ok h
  rw [hm, ok.injEq, Prod.mk.injEq] at hm1
  obtain ⟨rfl, rfl⟩ := hm1
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨back rows, rfl, fun hb => by cases hb⟩
  · obtain ⟨rows1, hu, h⟩ := bind_eq_ok h
    obtain ⟨hlt, rfl⟩ := update_ok hu
    rw [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨back (rows.set n rec), rfl, fun _ => ⟨hlt,
      hback _ (by simp [Slice.set, Slice.setAtNat, Slice.length])⟩⟩

theorem optN_le (rp : responder.write.Reply) : optN rp ≤ 1 := by unfold optN; split <;> omega

theorem additional_val (rp : responder.write.Reply) {i : Usize}
    (h : responder.write.Reply.additional rp = ok i) : i.val = optN rp + rp.glue.val + rp.extra.val := by
  unfold responder.write.Reply.additional at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  have e1 := DnsResponderStore.add_val hb
  have e2 := DnsResponderStore.add_val h
  have : o.val = optN rp := by
    unfold optN; split at ho <;> rename_i hopt <;> simp only [ok.injEq] at ho <;> subst ho <;> simp [hopt]
  omega

theorem records_val (rp : responder.write.Reply) {i : Usize} (h : responder.write.Reply.records rp = ok i) :
    i.val = rp.answers.val + rp.authorities.val + optN rp + rp.glue.val + rp.extra.val := by
  unfold responder.write.Reply.records at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  have := DnsResponderStore.add_val ha
  have := additional_val rp hc
  have := DnsResponderStore.add_val h
  omega

/-- Where `push` puts a record of `part`: after the rows of the sections up
to `part`. -/
def posOf (part : responder.resolve.Part) (rp : responder.write.Reply) : Nat :=
  match part with
  | .Answer => rp.answers.val
  | .Authority => rp.answers.val + rp.authorities.val
  | .Glue => rp.answers.val + rp.authorities.val + optN rp + rp.glue.val
  | .Extra => rp.answers.val + rp.authorities.val + optN rp + rp.glue.val + rp.extra.val

/-- The reply with one more record in `part`, `i` its new count. -/
def bump (part : responder.resolve.Part) (rp : responder.write.Reply) (i : Usize) : responder.write.Reply :=
  match part with
  | .Answer => { rp with answers := i }
  | .Authority => { rp with authorities := i }
  | .Glue => { rp with glue := i }
  | .Extra => { rp with extra := i }

/-- The count of `part`. -/
def countOf (part : responder.resolve.Part) (rp : responder.write.Reply) : Nat :=
  match part with
  | .Answer => rp.answers.val
  | .Authority => rp.authorities.val
  | .Glue => rp.glue.val
  | .Extra => rp.extra.val

/-- `push`: `Full`, or the record in row `posOf`, with room for it. -/
theorem push_spec (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (part : responder.resolve.Part) (rec : fictionet_proto_dns.dns_message.Record)
    (rows : Slice fictionet_proto_dns.dns_message.Record)
    (hrows : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows)
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.push MI s rp part rec = ok (r, s', rp')) :
    ∃ t2, s' = { s with arenas := { s.arenas with sections := t2 } } ∧
      ((∃ e, r = .Err e) ∧ rp' = rp ∨
       r = .Ok () ∧ ∃ i : Usize, i.val = countOf part rp + 1 ∧ rp' = bump part rp i ∧
        posOf part rp < rows.length ∧
        rp.answers.val + rp.authorities.val + optN rp + rp.glue.val + rp.extra.val + 1 ≤ rows.length ∧
        ∃ n : Usize, n.val = posOf part rp ∧
          MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref t2 = ok (rows.set n rec)) := by
  unfold responder.resolve.Server.push at h
  obtain ⟨opt, hopt, h⟩ := bind_eq_ok h
  obtain ⟨sec, hsec, h⟩ := bind_eq_ok h
  rw [hrows, ok.injEq] at hsec; subst hsec
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
  have hiv := records_val rp hi
  have hi1v := DnsResponderStore.add_val hi1
  have hi3v := DnsResponderStore.add_val hi3
  have hoptv : opt.val = optN rp := by
    unfold optN; split at hopt <;> rename_i ho <;> simp only [ok.injEq] at hopt <;> subst hopt <;>
      simp [ho]
  have hi2v : i2.val = 1 - optN rp := by
    have := DnsResponderStore.sub_val hi2
    have := optN_le rp
    have h1 : (1#usize : Usize).val = 1 := rfl
    rw [← hoptv]; omega
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨s.arenas.sections, rfl, Or.inl ⟨⟨(), rfl⟩, rfl⟩⟩
  rename_i hroom
  have hroom' : i3.val ≤ rows.length := by
    simp only [gt_iff_lt, UScalar.lt_equiv, Slice.len_val, not_lt] at hroom; exact hroom
  have hol := optN_le rp
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  have hnv : n.val = posOf part rp := by
    cases part <;> simp only [posOf] at hn ⊢
    · simp only [ok.injEq] at hn; rw [hn]
    · exact DnsResponderStore.add_val hn
    · obtain ⟨a, ha, hn⟩ := bind_eq_ok hn
      obtain ⟨b, hb, hn⟩ := bind_eq_ok hn
      have := DnsResponderStore.add_val ha
      have := DnsResponderStore.add_val hb
      have := DnsResponderStore.add_val hn
      omega
    · obtain ⟨a, ha, hn⟩ := bind_eq_ok hn
      obtain ⟨b, hb, hn⟩ := bind_eq_ok hn
      obtain ⟨c, hc, hn⟩ := bind_eq_ok hn
      have := DnsResponderStore.add_val ha
      have := DnsResponderStore.add_val hb
      have := DnsResponderStore.add_val hc
      have := DnsResponderStore.add_val hn
      omega
  obtain ⟨⟨b, s1⟩, hput, h⟩ := bind_eq_ok h
  obtain ⟨t2, rfl, hput'⟩ := put_rows MI hlaw s n rec rows hrows hput
  simp only [uncurry_apply_pair] at h
  by_cases hbt : b = true
  · subst hbt
    obtain ⟨hnl, hrows'⟩ := hput' rfl
    simp only [↓reduceIte] at h
    have hpos : posOf part rp < rows.length := by rw [← hnv]; exact hnl
    have hcnt : rp.answers.val + rp.authorities.val + optN rp + rp.glue.val + rp.extra.val + 1 ≤
        rows.length := by
      have h1 : (1#usize : Usize).val = 1 := rfl
      omega
    cases part <;> simp only at h <;>
    · obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨t2, rfl, Or.inr ⟨rfl, i4, DnsResponderStore.add_val hi4, rfl, hpos, hcnt, n, hnv, hrows'⟩⟩
  · simp only [hbt, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨t2, rfl, Or.inl ⟨⟨(), rfl⟩, rfl⟩⟩

theorem optN_bump (part : responder.resolve.Part) (rp : responder.write.Reply) (i : Usize) :
    optN (bump part rp i) = optN rp := by cases part <;> rfl

theorem staged_bump (part : responder.resolve.Part) (rp : responder.write.Reply) (i : Usize) :
    (bump part rp i).staged = rp.staged := by cases part <;> rfl

/-- The rows of a reply after the record `rec`, standing for `x`, is put in
row `posOf part`. -/
theorem built_set (P : List Std.U8) (rows : Slice fictionet_proto_dns.dns_message.Record)
    (rp : responder.write.Reply) (L : Secs) (part : responder.resolve.Part)
    (rec : fictionet_proto_dns.dns_message.Record) (x : Dns.RR) (n i : Usize)
    (hA : L.an.length = rp.answers.val) (hN : L.ns.length = rp.authorities.val)
    (hG : L.gl.length = rp.glue.val) (hE : L.ex.length = rp.extra.val)
    (fA : List.Forall₂ (RowFlat P) (rows.val.slice 0 rp.answers.val) L.an)
    (fN : List.Forall₂ (RowFlat P) (rows.val.slice rp.answers.val (rp.answers.val + rp.authorities.val)) L.ns)
    (fG : List.Forall₂ (RowFlat P) (rows.val.slice (rp.answers.val + rp.authorities.val + optN rp)
        (rp.answers.val + rp.authorities.val + optN rp + rp.glue.val)) L.gl)
    (fE : List.Forall₂ (RowFlat P) (rows.val.slice (rp.answers.val + rp.authorities.val + optN rp + rp.glue.val)
        (rp.answers.val + rp.authorities.val + optN rp + rp.glue.val + rp.extra.val)) L.ex)
    (hopen : L.Open part) (hx : RowFlat P rec x)
    (hn : n.val = posOf part rp) (hi : i.val = countOf part rp + 1)
    (hcnt : rp.answers.val + rp.authorities.val + optN rp + rp.glue.val + rp.extra.val + 1 ≤ rows.length) :
    let rp' := bump part rp i
    let L' := L.add part x
    let rows' := rows.val.set n.val rec
    L'.an.length = rp'.answers.val ∧ L'.ns.length = rp'.authorities.val ∧
    L'.gl.length = rp'.glue.val ∧ L'.ex.length = rp'.extra.val ∧
    rp'.answers.val + rp'.authorities.val + optN rp' + rp'.glue.val + rp'.extra.val ≤ rows.length ∧
    List.Forall₂ (RowFlat P) (rows'.slice 0 rp'.answers.val) L'.an ∧
    List.Forall₂ (RowFlat P) (rows'.slice rp'.answers.val (rp'.answers.val + rp'.authorities.val)) L'.ns ∧
    List.Forall₂ (RowFlat P) (rows'.slice (rp'.answers.val + rp'.authorities.val + optN rp')
        (rp'.answers.val + rp'.authorities.val + optN rp' + rp'.glue.val)) L'.gl ∧
    List.Forall₂ (RowFlat P) (rows'.slice (rp'.answers.val + rp'.authorities.val + optN rp' + rp'.glue.val)
        (rp'.answers.val + rp'.authorities.val + optN rp' + rp'.glue.val + rp'.extra.val)) L'.ex := by
  have hrl : rows.length = rows.val.length := rfl
  intro rp' L' rows'
  have ho : optN rp' = optN rp := optN_bump part rp i
  rw [ho]
  cases part with
  | Answer =>
    obtain ⟨hn0, hg0, he0⟩ := hopen
    simp only [posOf] at hn; simp only [countOf] at hi
    have e1 : rp'.answers = i := rfl
    have e2 : rp'.authorities = rp.authorities := rfl
    have e3 : rp'.glue = rp.glue := rfl
    have e4 : rp'.extra = rp.extra := rfl
    have e5 : L'.an = L.an ++ [x] := rfl
    have e6 : L'.ns = L.ns := rfl
    have e7 : L'.gl = L.gl := rfl
    have e8 : L'.ex = L.ex := rfl
    rw [e1, e2, e3, e4, e5, e6, e7, e8, hn0, hg0, he0]
    rw [hn0] at hN; rw [hg0] at hG; rw [he0] at hE
    simp only [List.length_nil, List.length_append, List.length_singleton] at hN hG hE ⊢
    refine ⟨by omega, ?_, ?_, ?_, by omega, ?_, ?_, ?_, ?_⟩
    any_goals omega
    · show List.Forall₂ _ (rows'.slice 0 i.val) _
      simp only [rows']
      rw [hi, hn, slice_set_end _ 0 _ _ (by omega) (by omega)]
      exact forall₂_snoc fA hx
    all_goals simp [List.slice, ← hN, ← hG, ← hE]
  | Authority =>
    obtain ⟨hg0, he0⟩ := hopen
    simp only [posOf] at hn; simp only [countOf] at hi
    have e1 : rp'.answers = rp.answers := rfl
    have e2 : rp'.authorities = i := rfl
    have e3 : rp'.glue = rp.glue := rfl
    have e4 : rp'.extra = rp.extra := rfl
    have e5 : L'.an = L.an := rfl
    have e6 : L'.ns = L.ns ++ [x] := rfl
    have e7 : L'.gl = L.gl := rfl
    have e8 : L'.ex = L.ex := rfl
    rw [e1, e2, e3, e4, e5, e6, e7, e8, hg0, he0]
    rw [hg0] at hG; rw [he0] at hE
    simp only [List.length_nil, List.length_append, List.length_singleton] at hG hE ⊢
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · simp only [rows']; rw [slice_set_before _ _ _ _ (by omega)]; exact fA
    · simp only [rows']
      have e : rp.answers.val + i.val = n.val + 1 := by omega
      rw [e, slice_set_end _ _ _ _ (by omega : rp.answers.val ≤ n.val) (by omega)]
      rw [show n.val = rp.answers.val + rp.authorities.val by omega]
      exact forall₂_snoc fN hx
    all_goals simp [List.slice, ← hG, ← hE]
  | Glue =>
    have he0 : L.ex = [] := hopen
    simp only [posOf] at hn; simp only [countOf] at hi
    have e1 : rp'.answers = rp.answers := rfl
    have e2 : rp'.authorities = rp.authorities := rfl
    have e3 : rp'.glue = i := rfl
    have e4 : rp'.extra = rp.extra := rfl
    have e5 : L'.an = L.an := rfl
    have e6 : L'.ns = L.ns := rfl
    have e7 : L'.gl = L.gl ++ [x] := rfl
    have e8 : L'.ex = L.ex := rfl
    rw [e1, e2, e3, e4, e5, e6, e7, e8, he0]
    rw [he0] at hE
    simp only [List.length_nil, List.length_append, List.length_singleton] at hE ⊢
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · simp only [rows']; rw [slice_set_before _ _ _ _ (by omega)]; exact fA
    · simp only [rows']; rw [slice_set_mid _ _ _ _ _ (by omega)]; exact fN
    · simp only [rows']
      have e : rp.answers.val + rp.authorities.val + optN rp + i.val = n.val + 1 := by omega
      rw [e, slice_set_end _ _ _ _ (by omega : rp.answers.val + rp.authorities.val + optN rp ≤ n.val)
        (by omega)]
      rw [show n.val = rp.answers.val + rp.authorities.val + optN rp + rp.glue.val by omega]
      exact forall₂_snoc fG hx
    · simp [List.slice, ← hE]
  | Extra =>
    simp only [posOf] at hn; simp only [countOf] at hi
    have e1 : rp'.answers = rp.answers := rfl
    have e2 : rp'.authorities = rp.authorities := rfl
    have e3 : rp'.glue = rp.glue := rfl
    have e4 : rp'.extra = i := rfl
    have e5 : L'.an = L.an := rfl
    have e6 : L'.ns = L.ns := rfl
    have e7 : L'.gl = L.gl := rfl
    have e8 : L'.ex = L.ex ++ [x] := rfl
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    simp only [List.length_nil, List.length_append, List.length_singleton]
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · simp only [rows']; rw [slice_set_before _ _ _ _ (by omega)]; exact fA
    · simp only [rows']; rw [slice_set_mid _ _ _ _ _ (by omega)]; exact fN
    · simp only [rows']; rw [slice_set_mid _ _ _ _ _ (by omega)]; exact fG
    · simp only [rows']
      have e : rp.answers.val + rp.authorities.val + optN rp + rp.glue.val + i.val = n.val + 1 := by omega
      rw [e, slice_set_end _ _ _ _
        (by omega : rp.answers.val + rp.authorities.val + optN rp + rp.glue.val ≤ n.val) (by omega)]
      rw [show n.val = rp.answers.val + rp.authorities.val + optN rp + rp.glue.val + rp.extra.val by omega]
      exact forall₂_snoc fE hx

/-- `push` puts the record `rec`, which stands for `x`, at the end of the
section `part`, when the sections after it are empty; or it ends with
`Full`. -/
theorem push_built (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (L : Secs)
    (part : responder.resolve.Part) (rec : fictionet_proto_dns.dns_message.Record) (x : Dns.RR)
    (hb : Built MI s rp L) (hopen : L.Open part)
    (hx : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      RowFlat (st.val.take rp.staged.val) rec x)
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.push MI s rp part rec = ok (r, s', rp')) :
    rp'.staged = rp.staged ∧ rp'.rcode = rp.rcode ∧ rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
    (r = .Ok () → Built MI s' rp' (L.add part x)) := by
  obtain ⟨st, rows, hst, hrows, hstg, hA, hN, hG, hE, hcnt, fA, fN, fG, fE⟩ := hb
  obtain ⟨t2, rfl, hcase⟩ := push_spec MI hlaw s rp part rec rows hrows h
  rcases hcase with ⟨⟨e, rfl⟩, rfl⟩ | ⟨rfl, i, hi, rfl, hpos, hcnt', n, hn, hrows'⟩
  · exact ⟨rfl, rfl, rfl, rfl, fun hr => by cases hr⟩
  have hfl : ∀ q : responder.write.Reply, (bump part rp i).rcode = rp.rcode ∧ (bump part rp i).aa = rp.aa ∧
      (bump part rp i).blocked = rp.blocked := fun _ => by cases part <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hfl rp
  refine ⟨staged_bump part rp i, h1, h2, h3, fun _ => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := built_set (st.val.take rp.staged.val) rows rp L part rec x n i
    hA hN hG hE fA fN fG fE hopen (hx st hst) hn hi hcnt'
  have hv' : (rows.set n rec).val = rows.val.set n.val rec := by simp [Slice.set, Slice.setAtNat]
  have hl' : (rows.set n rec).length = rows.length := by simp [Slice.set, Slice.setAtNat, Slice.length]
  refine ⟨st, rows.set n rec, hst, hrows', by rw [staged_bump]; exact hstg, a1, a2, a3, a4, by rw [hl']; exact a5,
    ?_, ?_, ?_, ?_⟩ <;> (simp only [hv', staged_bump]; assumption)

/-! ## Adding a zone row -/

theorem wireOf_append (a b : List Std.U8) : wireOf (a ++ b) = wireOf a ++ wireOf b := by
  simp [wireOf]

theorem wireOf_length (a : List Std.U8) : (wireOf a).length = a.length := by simp [wireOf]

theorem wireOf_seg (oc : List Std.U8) (a l : Nat) :
    wireOf ((oc.drop a).take l) = Dns.slice (wireOf oc) a l := by
  simp [wireOf, Dns.slice, List.map_take, List.map_drop]

theorem at_mid (P Q T : List Std.U8) : Dns.Wire.At (wireOf (P ++ Q ++ T)) P.length (wireOf Q) :=
  ⟨wireOf T, by rw [wireOf_append, wireOf_append, List.append_assoc, ← wireOf_length P,
    List.drop_left]⟩

/-- A zone row, its owner (or another name) and RDATA staged: the record
pointing at them is written in full. -/
theorem rowFlat_staged {o : Dns.Bytes} {lim : Nat} {zs : List responder.ZoneRow}
    {row : responder.RecordRow} {y : Dns.RR} (hrow : DnsResponderStore.RowOk o lim zs row y)
    (hlim : lim ≤ o.length) (P : List Std.U8) (m : Dns.Name) (a : Nat) (hm : m.Valid)
    (hat : Dns.Wire.At (wireOf P) a m.flat)
    (D : List Std.U8) (hD : wireOf D = Dns.slice o row.data.val row.data_len.val)
    (rec : fictionet_proto_dns.dns_message.Record) (hk : rec.kind = row.kind) (hc : rec.class = row.class)
    (ht : rec.ttl = row.ttl) (hns : rec.name.wire.start.val = a)
    (hne : rec.name.wire.end.val = a + m.flat.length) (hds : rec.data.start.val = P.length)
    (hde : rec.data.end.val = P.length + row.data_len.val) :
    RowFlat (P ++ D) rec { y with «name» := m } := by
  obtain ⟨hty, hcl, htt⟩ := DnsResponderStore.rrOf_fields hrow.rr
  have hfits := (DnsResponderStore.rowOk_rrFits hrow hlim).1
  have hdl : (Dns.flatRData y.rdata).length = row.data_len.val := by
    have := congrArg List.length hrow.flat
    have hd := hrow.data
    simp only [Dns.slice, List.length_take, List.length_drop] at this
    omega
  have hDl : D.length = row.data_len.val := by
    have := congrArg List.length hD
    rw [wireOf_length] at this
    rw [this]
    have hd := hrow.data
    simp only [Dns.slice, List.length_take, List.length_drop]
    omega
  refine ⟨by rw [hk]; exact hrow.kind.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm, ?_⟩
  · show y.type.val = rec.kind.val; rw [hty, hk]; rfl
  · show y.rclass.val = rec.class.val; rw [hcl, hc]; rfl
  · show y.ttlRaw.val = rec.ttl.val; rw [htt, ht]; rfl
  · show rec.name.wire.end.val = rec.name.wire.start.val + m.flat.length; omega
  · show Dns.Wire.At _ rec.name.wire.start.val m.flat
    rw [hns]; exact at_prefix (List.prefix_append P D) hat
  · show rec.data.end.val = rec.data.start.val + (Dns.flatRData y.rdata).length; omega
  · show Dns.Wire.At _ rec.data.start.val (Dns.flatRData y.rdata)
    rw [hds]
    have := at_mid P D []
    rw [List.append_nil, hD, hrow.flat] at this
    exact this
  · show rec.data.end.val ≤ (P ++ D).length; simp only [List.length_append]; omega
  · exact hfits.2.2.1

/-- More octets staged keep every row written in full. -/
theorem built_grow (MI : responder.Memory M Z R B O S X) {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L) (t : S) (st st' : Slice U8)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (ht : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st') (hl : st'.length = st.length)
    (i : Usize) (Q : List Std.U8) (hQ : st'.val.take i.val = st.val.take rp.staged.val ++ Q)
    (hi : i.val ≤ st.length) :
    Built MI { s with arenas := { s.arenas with stage := t } } { rp with staged := i } L := by
  obtain ⟨st0, rows, hst0, hrows, hstg, hA, hN, hG, hE, hcnt, fA, fN, fG, fE⟩ := hb
  rw [hst, ok.injEq] at hst0; subst hst0
  have hp : st.val.take rp.staged.val <+: st'.val.take i.val := by rw [hQ]; exact List.prefix_append _ _
  exact ⟨st', rows, ht, hrows, by rw [hl]; exact hi, hA, hN, hG, hE, hcnt, forall₂_prefix hp fA,
    forall₂_prefix hp fN, forall₂_prefix hp fG, forall₂_prefix hp fE⟩

/-- The owner a staged zone row gets: its own, or the staged name `m`. -/
def ownerName (owner : responder.resolve.Owner) (own m : Dns.Name) : Dns.Name :=
  match owner with
  | .Own => own
  | .Staged _ _ => m

theorem held_of_row (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (j : Nat) (hj : j < (recordRows MI s).length)
    {y : Dns.RR} (hy : rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y) :
    y ∈ (dataOf MI s).held := by
  simp only [dataOf, List.mem_filterMap]
  exact ⟨_, List.getElem_mem hj, hy⟩

/-- `add` stages zone row `i` (its owner, or the staged name `m` it is
given) and puts its record at the end of `part`; or it ends with `Full`.
The record stands for the row's RR with that owner, and the RDATA it staged
is at `d`, right before the end of the staged octets. -/
theorem add_built (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (rp : responder.write.Reply) (L : Secs)
    (part : responder.resolve.Part) (i : Usize) (owner : responder.resolve.Owner) (m : Dns.Name)
    (hi : i.val < s.records_len.val) (hb : Built MI s rp L) (hopen : L.Open part)
    (hown : ∀ a l, owner = .Staged a l → m.Valid ∧ l.val = m.flat.length ∧
      ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        Dns.Wire.At (wireOf (st.val.take rp.staged.val)) a.val m.flat)
    {r : core.result.Result Usize responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.add MI s rp part i owner = ok (r, s', rp')) :
    rp'.rcode = rp.rcode ∧ rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
    ∀ d, r = .Ok d → ∃ (hil : i.val < (recordRows MI s).length) (y : Dns.RR),
      rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hil) = some y ∧
      Built MI s' rp' (L.add part { y with «name» := ownerName owner y.name m }) ∧
      d.val + ((recordRows MI s)[i.val]'hil).data_len.val = rp'.staged.val ∧
      ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s'.arenas.stage = ok st →
        Dns.Wire.At (wireOf (st.val.take rp'.staged.val)) d.val (Dns.flatRData y.rdata) := by
  obtain ⟨hil, y, hrec, hrow⟩ := DnsResponderStore.row_view MI hlaw (hg.toW MI none) i hi
  obtain ⟨oc, hoc, hov⟩ := DnsResponderStore.octets_ok MI hlaw s
  have hoc' : MI.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref s.arenas.octets = ok oc := hoc
  have hlim : s.octets_len.val ≤ (octetsOf MI s).length := hg.sizes.octets
  have hheld := held_of_row MI s i.val hil hrow.rr
  have hb0 := hb
  obtain ⟨st, rows, hst, hrows, hstg, -⟩ := hb
  unfold responder.resolve.Server.add at h
  obtain ⟨row', hrow', h⟩ := bind_eq_ok h
  rw [hrec, ok.injEq] at hrow'; subst hrow'
  have hseg : ∀ fr len : Usize, wireOf ((oc.val.drop fr.val).take len.val) =
      Dns.slice (octetsOf MI s) fr.val len.val := fun fr len => by rw [hov, wireOf_seg]
  have hstl : (st.val.take rp.staged.val).length = rp.staged.val := by
    simp only [List.length_take, Slice.length] at hstg ⊢; omega
  -- after `push`: the result of `add`
  have finish : ∀ (s2 : responder.Server M Z R B O S X) (rp2 : responder.write.Reply) (x : Dns.RR)
      (rec : fictionet_proto_dns.dns_message.Record) (dd : Usize) (P D : List Std.U8) (st2 : Slice U8),
      Built MI s2 rp2 L →
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s2.arenas.stage = ok st2 →
      st2.val.take rp2.staged.val = P ++ D → dd.val = P.length →
      wireOf D = Dns.flatRData y.rdata → RowFlat (P ++ D) rec x →
      (x = { y with «name» := ownerName owner y.name m }) →
      dd.val + ((recordRows MI s)[i.val]'hil).data_len.val = rp2.staged.val →
      ∀ {r3 s3 rp3}, responder.resolve.Server.push MI s2 rp2 part rec = ok (r3, s3, rp3) →
      ∀ {res}, (do
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok dd, s3, rp3)
          | core.ops.control_flow.ControlFlow.Break residual => do
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Std.Usize (core.convert.FromSame responder.resolve.Full) residual
            ok (r1, s3, rp3)) = ok res →
      res.2.2.rcode = rp2.rcode ∧ res.2.2.aa = rp2.aa ∧ res.2.2.blocked = rp2.blocked ∧
      ∀ d, res.1 = .Ok d → ∃ (hil : i.val < (recordRows MI s).length) (y' : Dns.RR),
        rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hil) = some y' ∧
        Built MI res.2.1 res.2.2 (L.add part { y' with «name» := ownerName owner y'.name m }) ∧
        d.val + ((recordRows MI s)[i.val]'hil).data_len.val = res.2.2.staged.val ∧
        ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref res.2.1.arenas.stage = ok st →
          Dns.Wire.At (wireOf (st.val.take res.2.2.staged.val)) d.val (Dns.flatRData y'.rdata) := by
    intro s2 rp2 x rec dd P D st2 hb2 hst2 hP hdd hD hx hxe hdl r3 s3 rp3 h3 res hres
    have hx2 : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s2.arenas.stage = ok st →
        RowFlat (st.val.take rp2.staged.val) rec x := by
      intro st' h'; rw [hst2, ok.injEq] at h'; subst h'; rw [hP]; exact hx
    obtain ⟨e1, e2, e3, e4, hpush⟩ := push_built MI hlaw s2 rp2 L part rec x hb2 hopen hx2 h3
    obtain ⟨cf, hcf, hres⟩ := bind_eq_ok hres
    split at hres
    · rw [ok.injEq] at hres; subst hres
      have hr3 := branch_cont hcf
      refine ⟨e2, e3, e4, fun d hd => ?_⟩
      simp only [core.result.Result.Ok.injEq] at hd; subst hd
      refine ⟨hil, y, hrow.rr, hxe ▸ hpush hr3, by rw [e1]; exact hdl, fun st' h' => ?_⟩
      have hs3 : s3.arenas.stage = s2.arenas.stage := by
        obtain ⟨-, rows0, -, hrows0, -⟩ := hb2
        obtain ⟨t2, rfl, -⟩ := push_spec MI hlaw s2 rp2 part rec _ hrows0 h3
        rfl
      rw [hs3, hst2, ok.injEq] at h'; subst h'
      rw [e1, hP, hdd]
      have := at_mid P D []
      rwa [List.append_nil, hD] at this
    · obtain ⟨r1, hr1, hres⟩ := bind_eq_ok hres
      obtain ⟨e, rfl⟩ := from_residual_err hr1
      rw [ok.injEq] at hres; subst hres
      exact ⟨e2, e3, e4, fun d hd => by cases hd⟩
  have hoD : (Dns.flatRData y.rdata) = Dns.slice (octetsOf MI s) ((recordRows MI s)[i.val]'hil).data.val
      ((recordRows MI s)[i.val]'hil).data_len.val := hrow.flat.symm
  have hdlen : (Dns.flatRData y.rdata).length = ((recordRows MI s)[i.val]'hil).data_len.val := by
    have := congrArg List.length hrow.flat
    have hd := hrow.data
    simp only [Dns.slice, List.length_take, List.length_drop] at this
    omega
  cases owner with
  | Own =>
    obtain ⟨⟨o1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    obtain ⟨t1, st1, hs1, ht1, hl1, hc1⟩ := stage_octets_prefix MI hlaw s rp _ _ st hst hstg oc hoc' h1
    subst hs1
    rcases hc1 with ⟨ho1, hrp1, -⟩ | ⟨ho1, hfit1, hroom1, i1, hi1, hrp1, hP1⟩
    · subst ho1; rw [hrp1] at h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hr, -, hrp⟩ := h
      subst hr hrp
      exact ⟨rfl, rfl, rfl, fun d hd => by cases hd⟩
    subst ho1 hrp1
    simp only at h
    obtain ⟨e1, he1, h⟩ := bind_eq_ok h
    obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    obtain ⟨t2, st2, hs2, ht2, hl2, hc2⟩ := stage_octets_prefix MI hlaw
      { s with arenas := { s.arenas with stage := t1 } } { rp with staged := i1 } _ _ st1 ht1
      (by rw [hl1, hi1]; exact hroom1) oc hoc' h2
    subst hs2
    rcases hc2 with ⟨ho2, hrp2, -⟩ | ⟨ho2, hfit2, hroom2, i2, hi2, hrp2, hP2⟩
    · subst ho2; rw [hrp2] at h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hr, -, hrp⟩ := h
      subst hr hrp
      exact ⟨rfl, rfl, rfl, fun d hd => by cases hd⟩
    subst ho2 hrp2
    simp only at h
    obtain ⟨e2, he2, h⟩ := bind_eq_ok h
    obtain ⟨⟨r3, s3, rp3⟩, h3, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    have hb1 := built_grow MI hb0 t1 st st1 hst ht1 hl1 i1 _ hP1 (by rw [hi1]; exact hroom1)
    have hb2 := built_grow MI hb1 t2 st1 st2 ht1 ht2 hl2 i2 _ hP2 (by rw [hi2]; exact hroom2)
    simp only at hb2
    have hP : st2.val.take i2.val = (st.val.take rp.staged.val ++
        (oc.val.drop ((recordRows MI s)[i.val]'hil).owner.val).take
          ((recordRows MI s)[i.val]'hil).owner_len.val) ++
        (oc.val.drop ((recordRows MI s)[i.val]'hil).data.val).take
          ((recordRows MI s)[i.val]'hil).data_len.val := by
      rw [hP2]; rw [hP1]
    have hown' : Dns.Wire.At (wireOf (st.val.take rp.staged.val ++
        (oc.val.drop ((recordRows MI s)[i.val]'hil).owner.val).take
          ((recordRows MI s)[i.val]'hil).owner_len.val)) rp.staged.val y.name.flat := by
      have := at_mid (st.val.take rp.staged.val) ((oc.val.drop ((recordRows MI s)[i.val]'hil).owner.val).take
          ((recordRows MI s)[i.val]'hil).owner_len.val) []
      rw [List.append_nil, hseg, hrow.owner.2.2.2, hstl] at this
      exact this
    have he1v := DnsResponderStore.add_val he1
    have he2v := DnsResponderStore.add_val he2
    have hlen1 : (st.val.take rp.staged.val ++
        (oc.val.drop ((recordRows MI s)[i.val]'hil).owner.val).take
          ((recordRows MI s)[i.val]'hil).owner_len.val).length = i1.val := by
      rw [List.length_append, hstl, List.length_take, List.length_drop, hi1]
      simp only [Slice.length] at hfit1; omega
    have hx := rowFlat_staged hrow hlim _ y.name rp.staged.val hrow.owner.1 hown' _
      (hseg _ _)
      ({ «name» := { wire := { start := rp.staged, «end» := e1 } },
         kind := ((recordRows MI s)[i.val]'hil).kind, «class» := ((recordRows MI s)[i.val]'hil).«class»,
         ttl := ((recordRows MI s)[i.val]'hil).ttl, data := { start := i1, «end» := e2 } })
      rfl rfl rfl rfl (by show e1.val = _; rw [he1v, hrow.owner.2.1]) (by show i1.val = _; rw [hlen1])
      (by show e2.val = _; rw [he2v, hlen1])
    exact finish _ _ y _ _ _ _ st2 hb2 ht2 hP hlen1.symm (by rw [hseg, ← hoD]) hx rfl
      (by show i1.val + _ = i2.val; rw [hi2]) h3 h
  | Staged a l =>
    obtain ⟨hmv, hml, hmat⟩ := hown a l rfl
    obtain ⟨e1, he1, h⟩ := bind_eq_ok h
    obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    obtain ⟨t2, st2, hs2, ht2, hl2, hc2⟩ := stage_octets_prefix MI hlaw s rp _ _ st hst hstg oc hoc' h2
    subst hs2
    rcases hc2 with ⟨ho2, hrp2, -⟩ | ⟨ho2, hfit2, hroom2, i2, hi2, hrp2, hP2⟩
    · subst ho2; rw [hrp2] at h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hr, -, hrp⟩ := h
      subst hr hrp
      exact ⟨rfl, rfl, rfl, fun d hd => by cases hd⟩
    subst ho2 hrp2
    simp only at h
    obtain ⟨e2, he2, h⟩ := bind_eq_ok h
    obtain ⟨⟨r3, s3, rp3⟩, h3, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    have hb2 := built_grow MI hb0 t2 st st2 hst ht2 hl2 i2 _ hP2 (by rw [hi2]; exact hroom2)
    have he1v := DnsResponderStore.add_val he1
    have he2v := DnsResponderStore.add_val he2
    have hx := rowFlat_staged hrow hlim _ m a.val hmv (hmat st hst) _
      (hseg _ _)
      ({ «name» := { wire := { start := a, «end» := e1 } },
         kind := ((recordRows MI s)[i.val]'hil).kind, «class» := ((recordRows MI s)[i.val]'hil).«class»,
         ttl := ((recordRows MI s)[i.val]'hil).ttl, data := { start := rp.staged, «end» := e2 } })
      rfl rfl rfl rfl (by show e1.val = _; rw [he1v, hml]) (by show rp.staged.val = _; rw [hstl])
      (by show e2.val = _; rw [he2v, hstl])
    exact finish _ _ _ _ _ _ _ st2 hb2 ht2 hP2 hstl.symm (by rw [hseg, ← hoD]) hx rfl
      (by show rp.staged.val + _ = i2.val; rw [hi2]) h3 h

/-! ## The lookup's invariant -/

/-- Every RR of the reply comes from the RRs `held`, and every glue and other
address RR is an A or AAAA RR. -/
def AllFrom (held : List Dns.RR) (L : Secs) : Prop :=
  (∀ x ∈ L.all, FromZones held x) ∧
    ∀ x ∈ L.gl ++ L.ex, x.type.val = Dns.RRType.a ∨ x.type.val = Dns.RRType.aaaa

/-- The order of the sections. -/
def rank (part : responder.resolve.Part) : Nat :=
  match part with
  | .Answer => 0
  | .Authority => 1
  | .Glue => 2
  | .Extra => 3

theorem open_mono {L : Secs} {p q : responder.resolve.Part} (h : L.Open p) (hpq : rank p ≤ rank q) :
    L.Open q := by
  cases p <;> cases q <;> simp only [rank] at hpq <;> simp only [Secs.Open] at h ⊢ <;>
    first | omega | tauto

theorem open_add {L : Secs} {p : responder.resolve.Part} (x : Dns.RR) (h : L.Open p) :
    (L.add p x).Open p := by
  cases p <;> simp only [Secs.Open, Secs.add] at h ⊢ <;> exact h

theorem all_add (L : Secs) (p : responder.resolve.Part) (x : Dns.RR) (y : Dns.RR) :
    y ∈ (L.add p x).all ↔ y ∈ L.all ∨ y = x := by
  cases p <;> simp [Secs.all, Secs.add] <;> tauto

theorem allFrom_add {held : List Dns.RR} {L : Secs} {p : responder.resolve.Part} {x : Dns.RR}
    (h : AllFrom held L) (hx : FromZones held x)
    (ha : 2 ≤ rank p → x.type.val = Dns.RRType.a ∨ x.type.val = Dns.RRType.aaaa) :
    AllFrom held (L.add p x) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rcases (all_add L p x y).mp hy with hy | rfl
    · exact h.1 y hy
    · exact hx
  · have key : y ∈ L.gl ++ L.ex ∨ (y = x ∧ 2 ≤ rank p) := by
      cases p <;> simp [Secs.add, rank] at hy ⊢ <;> tauto
    rcases key with hy | ⟨rfl, h2⟩
    · exact h.2 y hy
    · exact ha h2

/-- The added row's kind for `allFrom_add`: an A or AAAA row when the
section is the glue or the other addresses. -/
def AddrRow (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (part : responder.resolve.Part) (i : Usize) : Prop :=
  2 ≤ rank part → ∀ hil : i.val < (recordRows MI s).length,
    ((recordRows MI s)[i.val]'hil).kind.val = 1 ∨ ((recordRows MI s)[i.val]'hil).kind.val = 28

theorem addrRow_low {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {part : responder.resolve.Part} (i : Usize) (h : rank part ≤ 1) : AddrRow MI s part i :=
  fun h2 => absurd h2 (by omega)

theorem addrRow_type {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {part : responder.resolve.Part} {i : Usize} (h : AddrRow MI s part i)
    (hil : i.val < (recordRows MI s).length) {y : Dns.RR}
    (hy : rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hil) = some y) (n : Dns.Name) :
    2 ≤ rank part → ({ y with «name» := n } : Dns.RR).type.val = Dns.RRType.a ∨
      ({ y with «name» := n } : Dns.RR).type.val = Dns.RRType.aaaa := by
  intro h2
  obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hy
  show y.type.val = 1 ∨ y.type.val = 28
  rw [hty, DnsResponderStore.fin16_val]
  exact h h2 hil

/-- What holds between the lookup's steps: the store invariant, the same RRs
held, and rows standing for RRs from them, the sections after `ph` empty. -/
structure Inv (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (ph : responder.resolve.Part) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) :
    Prop where
  good : DnsResponderStore.StoreGood MI config s
  data : (dataOf MI s).held = held
  rows : ∃ L, Built MI s rp L ∧ AllFrom held L ∧ L.Open ph

theorem Inv.mono {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {p q : responder.resolve.Part} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (h : Inv MI config held p s rp) (hpq : rank p ≤ rank q) : Inv MI config held q s rp := by
  obtain ⟨g, d, L, hb, hf, ho⟩ := h
  exact ⟨g, d, L, hb, hf, open_mono ho hpq⟩

/-- Rewriting the stage and sections in place keeps the store invariant and
the data held. -/
theorem keeps_good (MI : responder.Memory M Z R B O S X) {k : Nat} {config : responder.Config}
    {s s' : responder.Server M Z R B O S X} (hk : Keeps MI k s s')
    (hg : DnsResponderStore.StoreGood MI config s) :
    DnsResponderStore.StoreGood MI config s' ∧ dataOf MI s' = dataOf MI s := by
  obtain ⟨t, t2, rfl, hst, hsec⟩ := hk
  refine ⟨DnsResponderStore.StoreGood.frame MI hg t t2 s.scratch (fun st h => ?_) hsec, rfl⟩
  obtain ⟨st', h', hl, -⟩ := hst st h
  exact ⟨st', h', hl⟩

theorem stageLen_of (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) : ∃ L, StageLen MI s L := by
  obtain ⟨st, -, -, hst, -⟩ := hlaw.2.2.2.2.1 s.arenas.stage
  exact ⟨st.length, fun x hx => by rw [hst, ok.injEq] at hx; subst hx; rfl⟩

/-- The invariant does not read the reply's RCODE, AA or Blocked flag. -/
theorem Inv.head {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (h : Inv MI config held ph s rp) (c : U16) (a b : Bool) :
    Inv MI config held ph s { rp with rcode := c, aa := a, blocked := b } := by
  obtain ⟨g, d, L, hb, hf, ho⟩ := h
  have hb' : Built MI s { rp with rcode := c, aa := a, blocked := b } L := hb
  exact ⟨g, d, L, hb', hf, ho⟩

/-- The test `addresses_of_loop` makes of a row before adding it: kind A, or
AAAA when IPv6 addresses are asked, so `AddrRow` in any section. -/
theorem addrRow_of_test (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (part : responder.resolve.Part) (i : Usize)
    (hi : i.val < s.records_len.val) {row : responder.RecordRow}
    (hrow : responder.store.Server.record MI s i = ok row) {six : Bool} {cls : U16}
    (hc : (((row.kind = responder.store.A) || (six && (row.kind = responder.store.AAAA))) &&
      (row.class = cls)) = true) : AddrRow MI s part i := by
  intro _ hil
  obtain ⟨hil', hrec⟩ := DnsResponderStore.record_ok_row MI hlaw s hg.sizes.records i hi
  rw [hrec, ok.injEq] at hrow
  have hr : (recordRows MI s)[i.val]'hil = row := hrow
  rw [hr]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨hk | ⟨-, hk⟩, -⟩
  · left; rw [hk]; unfold responder.store.A; rfl
  · right; rw [hk]; unfold responder.store.AAAA; rfl

/-- `add` keeps the invariant, the record added at the end of `part`. -/
theorem add_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (part : responder.resolve.Part) (hph : rank ph ≤ rank part) (i : Usize)
    (owner : responder.resolve.Owner) (m : Dns.Name) (hi : i.val < s.records_len.val)
    (hown : ∀ a l, owner = .Staged a l → m.Valid ∧ l.val = m.flat.length ∧
      ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        Dns.Wire.At (wireOf (st.val.take rp.staged.val)) a.val m.flat)
    (hk : AddrRow MI s part i)
    {r : core.result.Result Usize responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.add MI s rp part i owner = ok (r, s', rp')) :
    Moves MI rp.staged.val s rp s' rp' ∧ rp'.rcode = rp.rcode ∧ rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
    ∀ d, r = .Ok d → Inv MI config held part s' rp' ∧
      ∃ (hil : i.val < (recordRows MI s).length) (y : Dns.RR),
        rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hil) = some y ∧
        d.val + ((recordRows MI s)[i.val]'hil).data_len.val = rp'.staged.val ∧
        ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s'.arenas.stage = ok st →
          Dns.Wire.At (wireOf (st.val.take rp'.staged.val)) d.val (Dns.flatRData y.rdata) := by
  obtain ⟨hg, hd, L, hb, hf, ho⟩ := hI
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨hmv, -⟩ := add_moves MI hlaw s rp part i owner rp.staged.val le_rfl Ls hLs h
  obtain ⟨hg', hd'⟩ := keeps_good MI hmv.keeps hg
  obtain ⟨e1, e2, e3, hadd⟩ := add_built MI hlaw hg rp L part i owner m hi hb (open_mono ho hph) hown h
  refine ⟨hmv, e1, e2, e3, fun d hdd => ?_⟩
  obtain ⟨hil, y, hy, hb', hdl, hat⟩ := hadd d hdd
  refine ⟨⟨hg', by rw [hd', hd], _, hb', allFrom_add hf ?_ (addrRow_type hk hil hy _), open_add _ (open_mono ho hph)⟩,
    hil, y, hy, hdl, hat⟩
  have hyh := held_of_row MI s i.val hil hy
  rw [hd] at hyh
  exact Or.inl ⟨y, hyh, rfl⟩

/-- The last authority row, rewritten with another TTL, stands for its RR
with that TTL. -/
theorem built_ttl (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {ns0 : List Dns.RR} {x : Dns.RR}
    {L : Secs} (hb : Built MI s rp { L with ns := ns0 ++ [x] }) (hg : L.gl = []) (he : L.ex = [])
    (n : Usize) (hn : n.val + 1 = rp.answers.val + rp.authorities.val) (t : U32)
    {r1 : fictionet_proto_dns.dns_message.Record} (hr1 : responder.write.Server.row MI s n = ok r1)
    {b : Bool} {s' : responder.Server M Z R B O S X}
    (h : responder.write.Server.put MI s n { r1 with ttl := t } = ok (b, s')) :
    Built MI s' rp { L with ns := ns0 ++ [{ x with ttlRaw := fin32 t }] } := by
  obtain ⟨st, rows, hst, hrows, hstg, hA, hN, hG, hE, hcnt, fA, fN, fG, fE⟩ := hb
  simp only at hA hN hG hE fA fN fG fE
  rw [hg] at hG fG; rw [he] at hE fE
  simp only [List.length_nil, List.length_append, List.length_singleton] at hN hG hE
  have hnl : n.val < rows.length := by omega
  rw [row_spec MI s rows hrows n hnl, ok.injEq] at hr1; subst hr1
  obtain ⟨t2, rfl, hput⟩ := put_rows MI hlaw s n _ rows hrows h
  have hrl : rows.length = rows.val.length := rfl
  have hsplit : rows.val.slice rp.answers.val (rp.answers.val + rp.authorities.val) =
      rows.val.slice rp.answers.val n.val ++ [rows.val[n.val]'(by omega)] := by
    rw [← hn, slice_append _ _ n.val _ (by omega) (by omega), slice_cons_at _ n.val _ (by omega) (by omega)]
    simp [List.slice]
  rw [hsplit] at fN
  obtain ⟨fN0, fNx⟩ := forall₂_split _ _ _ _ (by
    have := fN.length_eq; simp only [List.length_append, List.length_singleton] at this
    omega) fN
  have hx : RowFlat (st.val.take rp.staged.val) (rows.val[n.val]'(by omega)) x := by
    cases fNx with | cons h _ => exact h
  -- `put` succeeds: `n` is a row
  have hbt : b = true := by
    unfold responder.write.Server.put at h
    obtain ⟨rows', back, hm, hr, -⟩ := hlaw.2.2.2.2.2 s.arenas.sections
    rw [hrows, ok.injEq] at hr; subst hr
    obtain ⟨⟨a1, a2⟩, hm1, h⟩ := bind_eq_ok h
    rw [hm, ok.injEq, Prod.mk.injEq] at hm1
    obtain ⟨rfl, rfl⟩ := hm1
    simp only [uncurry_apply_pair] at h
    have : ¬ n ≥ Slice.len rows := by scalar_tac
    simp only [this, ↓reduceIte] at h
    obtain ⟨rows1, -, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  subst hbt
  obtain ⟨-, hrows'⟩ := hput rfl
  have hv' : (rows.set n { rows.val[n.val]'(by omega) with ttl := t }).val =
      rows.val.set n.val { rows.val[n.val]'(by omega) with ttl := t } := by simp [Slice.set, Slice.setAtNat]
  have hl' : (rows.set n { rows.val[n.val]'(by omega) with ttl := t }).length = rows.length := by
    simp [Slice.set, Slice.setAtNat, Slice.length]
  refine ⟨st, _, hst, hrows', hstg, by simpa using hA, by simp; omega, by simp [hg]; omega,
    by simp [he]; omega, by rw [hl']; exact hcnt, ?_, ?_, ?_, ?_⟩
  · rw [hv', slice_set_before _ _ _ _ (by omega)]; exact fA
  · rw [hv', ← hn, slice_set_end _ _ _ _ (by omega) (by omega)]
    refine forall₂_snoc ?_ ?_
    · exact fN0
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hx
      exact ⟨h1, h2, h3, rfl, h5, h6, h7, h8, h9, h10, h11⟩
  · simp only [hg]; rw [← hG]; simp [List.slice]
  · simp only [he]; rw [← hE]; simp [List.slice]

theorem allFrom_ns {held : List Dns.RR} {L : Secs} {ns0 : List Dns.RR} {x : Dns.RR}
    (h : AllFrom held { L with ns := ns0 }) (hx : FromZones held x) :
    AllFrom held { L with ns := ns0 ++ [x] } := by
  refine ⟨fun y hy => ?_, fun y hy => h.2 y hy⟩
  simp only [Secs.all, List.mem_append, List.mem_singleton] at hy
  rcases hy with ((hy | hy | rfl) | hy) | hy
  · exact h.1 y (by simp [Secs.all, hy])
  · exact h.1 y (by simp [Secs.all, hy])
  · exact hx
  · exact h.1 y (by simp [Secs.all, hy])
  · exact h.1 y (by simp [Secs.all, hy])

/-- The TTL `negative` gives the zone's SOA row: the row's own when it is
below the clamped MINIMUM, else the clamped MINIMUM (RFC 2308 5), so never
above the row's. -/
theorem soa_ttl_le (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) {j : Usize} (hj : j.val < s.records_len.val)
    (hil : j.val < (recordRows MI s).length) {y : Dns.RR}
    (hy : rrOf (octetsOf MI s) ((recordRows MI s)[j.val]'hil) = some y) {row : responder.RecordRow}
    (hrow : responder.store.Server.record MI s j = ok row) {clamped ttl : U32}
    (httl : (if row.ttl < clamped then ok row.ttl else ok clamped : Result U32) = ok ttl) :
    (fin32 ttl).val ≤ y.ttlRaw.val := by
  obtain ⟨hil', hrec⟩ := DnsResponderStore.record_ok_row MI hlaw s hg.sizes.records j hj
  rw [hrec, ok.injEq] at hrow
  obtain ⟨-, -, htt⟩ := DnsResponderStore.rrOf_fields hy
  rw [htt]
  show ttl.val ≤ ((recordRows MI s)[j.val]'hil).ttl.val
  have hr : ((recordRows MI s)[j.val]'hil) = row := hrow
  rw [hr]
  split at httl <;> simp only [ok.injEq] at httl <;> subst httl
  · exact le_refl _
  · rename_i hlt; have := hlt; scalar_tac

/-- `negative`: the zone's SOA, with the negative answer's TTL, at the end
of the authority section, and `rcode`; or `Full`. -/
theorem negative_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (hph : rank ph ≤ rank .Authority) (z : Usize) (hz : z.val < s.zones_len.val) (rcode : U16)
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.negative MI s rp z rcode = ok (r, s', rp')) :
    Moves MI rp.staged.val s rp s' rp' ∧
    (r = .Ok () → Inv MI config held .Authority s' rp' ∧ rp'.rcode = rcode ∧ rp'.aa = rp.aa ∧
      rp'.blocked = rp.blocked) := by
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hmv := negative_moves MI hlaw s rp z rcode rp.staged.val le_rfl Ls hLs h
  refine ⟨hmv, fun hr => ?_⟩
  obtain ⟨hg, hd, L, hb, hf, ho⟩ := hI
  have ho' : L.Open .Authority := open_mono ho hph
  obtain ⟨hg0, he0⟩ := ho'
  obtain ⟨hzl, hzr⟩ := DnsResponderStore.zone_view MI hlaw (hg.toW MI none) z hz
  obtain ⟨rs, hrs, hrz, hrk, -, -⟩ := (hg.zoneRowsOk z.val hzl).soa
  have hsoa : ((DnsResponderRun.zoneRows MI s)[z.val]'hzl).soa.val < s.records_len.val := by
    have := (List.getElem?_eq_some_iff.mp hrs).1
    rw [DnsResponderStore.recordRows_length MI (hg.toW MI none)] at this; exact this
  unfold responder.resolve.Server.negative at h
  obtain ⟨zr, hzr', h⟩ := bind_eq_ok h
  rw [hzr, ok.injEq] at hzr'; subst hzr'
  obtain ⟨row, hrow, h⟩ := bind_eq_ok h
  obtain ⟨oc, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨mn, -, h⟩ := bind_eq_ok h
  obtain ⟨cl, -, h⟩ := bind_eq_ok h
  obtain ⟨ttl, httl, h⟩ := bind_eq_ok h
  obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  have hb' : Built MI s { rp with rcode := rcode } L := hb
  obtain ⟨e1, e2, e3, hadd⟩ := add_built MI hlaw hg { rp with rcode := rcode } L .Authority _ .Own [] hsoa hb'
    ⟨hg0, he0⟩ (fun a l h => by cases h) h1
  obtain ⟨Ls1, hLs1⟩ := stageLen_of MI hlaw s
  obtain ⟨hm1, -⟩ := add_moves MI hlaw s { rp with rcode := rcode } .Authority _ .Own 0 (Nat.zero_le _) Ls1 hLs1 h1
  obtain ⟨hg1, hd1⟩ := keeps_good MI hm1.keeps hg
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  split at h
  · have hr1 := branch_cont hcf
    obtain ⟨hil, y, hy, hb1, -, -⟩ := hadd _ hr1
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    obtain ⟨⟨b, s2⟩, hp, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    have hi2v := DnsResponderStore.add_val hi2
    have hnv := DnsResponderStore.sub_val hn
    have h1v : (1#usize : Usize).val = 1 := rfl
    have hbN : Built MI s1 rp1 { L with ns := L.ns ++ [{ y with «name» := y.name }] } := by
      have := hb1; simp only [Secs.add] at this; exact this
    have hb2 := built_ttl MI hlaw hbN hg0 he0 n (by omega) ttl hr2 hp
    have hk2 := put_keeps MI hlaw s1 n _ 0 hp
    obtain ⟨hg2, hd2⟩ := keeps_good MI (hm1.keeps.trans hk2) hg
    have hyh := held_of_row MI s _ hil hy
    have hty : y.type.val = Dns.RRType.soa := by
      obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hy
      have : (recordRows MI s)[((DnsResponderRun.zoneRows MI s)[z.val]'hzl).soa.val]'hil = rs :=
        Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans hrs)
      rw [hty, DnsResponderStore.fin16_val, this]; exact hrk
    refine ⟨⟨hg2, by rw [hd2, hd], _, hb2, allFrom_ns ?_ ?_, hg0, he0⟩, e1, e2, e3⟩
    · exact ⟨fun x hx => hf.1 x (by simpa [Secs.all] using hx), fun x hx => hf.2 x (by simpa using hx)⟩
    · rw [hd] at hyh
      exact Or.inr (Or.inl ⟨y, hyh, hty, soa_ttl_le MI hlaw hg hsoa hil hy hrow httl, rfl⟩)
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    obtain ⟨e, rfl⟩ := from_residual_err hr2
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    cases hr

/-! ## Additional addresses and referrals -/

/-- What a pass of the lookup keeps of the reply's header fields. -/
def SameHead (rp rp' : responder.write.Reply) : Prop :=
  rp'.rcode = rp.rcode ∧ rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked

theorem SameHead.refl (rp : responder.write.Reply) : SameHead rp rp := ⟨rfl, rfl, rfl⟩

theorem SameHead.trans {a b c : responder.write.Reply} (h1 : SameHead a b) (h2 : SameHead b c) :
    SameHead a c := ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem addresses_of_loop_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (t : Usize) (six : Bool) (cls : U16)
    (part : responder.resolve.Part) :
    ∀ n ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held ph s rp → rank ph ≤ rank part →
      responder.resolve.Server.addresses_of_loop MI s rp t six cls part i = ok (r, s', rp') →
      SameHead rp rp' ∧ (r = .Ok () → Inv MI config held part s' rp') := by
  intro n
  induction n with
  | zero =>
    intro ph s rp i r s' rp' hn hI hph h
    rw [responder.resolve.Server.addresses_of_loop] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨SameHead.refl rp, fun _ => hI.mono hph⟩
  | succ n ih =>
    intro ph s rp i r s' rp' hn hI hph h
    rw [responder.resolve.Server.addresses_of_loop] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      obtain ⟨row, hrow, h⟩ := bind_eq_ok h
      split at h
      · rename_i hcond
        obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨st, -, h⟩ := bind_eq_ok h
        obtain ⟨b, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨b1, -, h⟩ := bind_eq_ok h
          obtain ⟨b2, -, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨hm1, e1, e2, e3, hadd⟩ := add_inv MI hlaw hI part hph i .Own [] hi (fun a l h => by cases h)
              (addrRow_of_test MI hlaw hI.good part i hi hrow hcond) h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              obtain ⟨I1, -⟩ := hadd _ (branch_cont hcf)
              obtain ⟨hs, hr⟩ := ih part s1 rp1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) I1 le_rfl h
              exact ⟨SameHead.trans ⟨e1, e2, e3⟩ hs, hr⟩
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              obtain ⟨e, rfl⟩ := from_residual_err hr2
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨⟨e1, e2, e3⟩, fun h => by cases h⟩
          · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            exact ih ph s rp i1 r s' rp' (by omega) hI hph h
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih ph s rp i1 r s' rp' (by omega) hI hph h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih ph s rp i1 r s' rp' (by omega) hI hph h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨SameHead.refl rp, fun _ => hI.mono hph⟩

/-- The section `addresses_of` puts addresses in. -/
def addrPart (glue : Bool) : responder.resolve.Part := if glue then .Glue else .Extra

theorem addresses_of_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (t : Usize) (six : Bool) (cls : U16) (glue : Bool) (hph : rank ph ≤ rank (addrPart glue)) {r s' rp'}
    (h : responder.resolve.Server.addresses_of MI s rp t six cls glue = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → Inv MI config held (addrPart glue) s' rp') := by
  unfold responder.resolve.Server.addresses_of at h
  obtain ⟨part, hpart, h⟩ := bind_eq_ok h
  have hp : part = addrPart glue := by
    unfold addrPart; split at hpart <;> rename_i hg <;> simp only [ok.injEq] at hpart <;> subst hpart <;> simp [hg]
  subst hp
  exact addresses_of_loop_inv MI hlaw t six cls _ _ ph s rp 0#usize r s' rp' le_rfl hI hph h

/-- The section a pass of `addresses` adds to. -/
def pickPart (pick : responder.resolve.Pick) : responder.resolve.Part :=
  match pick with
  | .Glue => .Glue
  | _ => .Extra

theorem addresses_loop_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (upto : Usize) (pick : responder.resolve.Pick) :
    ∀ m ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (n : Usize) r s' rp',
      upto.val - n.val ≤ m → Inv MI config held ph s rp → rank ph ≤ rank (pickPart pick) →
      responder.resolve.Server.addresses_loop MI s rp upto pick n = ok (r, s', rp') →
      SameHead rp rp' ∧ (r = .Ok () → Inv MI config held (pickPart pick) s' rp') := by
  intro m
  induction m with
  | zero =>
    intro ph s rp n r s' rp' hn hI hph h
    rw [responder.resolve.Server.addresses_loop.eq_def] at h
    simp only [lt_false (by omega : upto.val ≤ n.val), ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨SameHead.refl rp, fun _ => hI.mono hph⟩
  | succ m ih =>
    intro ph s rp n r s' rp' hn hI hph h
    rw [responder.resolve.Server.addresses_loop.eq_def] at h
    split at h
    · obtain ⟨row, -, h⟩ := bind_eq_ok h
      obtain ⟨st, -, h⟩ := bind_eq_ok h
      obtain ⟨o, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
        have := add_one_val hn1
        exact ih ph s rp n1 r s' rp' (by omega) hI hph h
      · obtain ⟨b, -, h⟩ := bind_eq_ok h
        obtain ⟨taken, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨glue, hglue, h⟩ := bind_eq_ok h
          have hgp : addrPart glue = pickPart pick := by
            cases pick <;> simp only [ok.injEq] at hglue <;> subst hglue <;> rfl
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hs1, hI1⟩ := addresses_of_inv MI hlaw hI _ _ _ glue (by rw [hgp]; exact hph) h1
          obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
            have := add_one_val hn1
            have I1 := hI1 (branch_cont hcf)
            rw [hgp] at I1
            obtain ⟨hs, hr⟩ := ih _ s1 rp1 n1 r s' rp' (by omega) I1 le_rfl h
            exact ⟨hs1.trans hs, hr⟩
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨hs1, fun h => by cases h⟩
        · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
          have := add_one_val hn1
          exact ih ph s rp n1 r s' rp' (by omega) hI hph h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨SameHead.refl rp, fun _ => hI.mono hph⟩

theorem addresses_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (fr upto : Usize) (pick : responder.resolve.Pick) (hph : rank ph ≤ rank (pickPart pick)) {r s' rp'}
    (h : responder.resolve.Server.addresses MI s rp fr upto pick = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → Inv MI config held (pickPart pick) s' rp') :=
  addresses_loop_inv MI hlaw upto pick _ ph s rp fr r s' rp' le_rfl hI hph h

theorem additional_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    {r s' rp'} (h : responder.resolve.Server.additional MI s rp = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → Inv MI config held .Extra s' rp') := by
  unfold responder.resolve.Server.additional at h
  exact addresses_inv MI hlaw hI _ _ .All (by cases ph <;> simp [rank, pickPart]) h

/-- The end of `referral`: the glue, then the other addresses. -/
theorem referral_tail_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (hph : rank ph ≤ rank .Glue) (fr upto : Usize) {r1 s1 rp1}
    (h1 : responder.resolve.Server.addresses MI s rp fr upto .Glue = ok (r1, s1, rp1)) {res}
    (h : (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        responder.resolve.Server.addresses MI s1 rp1 fr upto responder.resolve.Pick.NotGlue
      | core.ops.control_flow.ControlFlow.Break residual =>
        do
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
          (core.convert.FromSame responder.resolve.Full) residual
        ok (r2, s1, rp1)) = ok res) :
    SameHead rp res.2.2 ∧ (res.1 = .Ok () → Inv MI config held .Extra res.2.1 res.2.2) := by
  obtain ⟨hs1, hI1⟩ := addresses_inv MI hlaw hI fr upto .Glue hph h1
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨hs2, hI2⟩ := addresses_inv MI hlaw (hI1 (branch_cont hcf)) fr upto .NotGlue (by simp [rank, pickPart]) h
    exact ⟨hs1.trans hs2, hI2⟩
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    obtain ⟨e, rfl⟩ := from_residual_err hr2
    rw [ok.injEq] at h; subst h
    exact ⟨hs1, fun h => by cases h⟩

theorem referral_loop_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z owner : Usize) :
    ∀ n ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held ph s rp → rank ph ≤ rank .Authority →
      responder.resolve.Server.referral_loop MI s rp z owner i = ok (r, s', rp') →
      SameHead rp rp' ∧ (r = .Ok () → Inv MI config held .Extra s' rp') := by
  intro n
  induction n with
  | zero =>
    intro ph s rp i r s' rp' hn hI hph h
    rw [responder.resolve.Server.referral_loop] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    obtain ⟨upto, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    exact referral_tail_inv MI hlaw hI (by cases ph <;> simp_all [rank]) _ _ h1 h
  | succ n ih =>
    intro ph s rp i r s' rp' hn hI hph h
    rw [responder.resolve.Server.referral_loop] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      obtain ⟨row, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨b, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hm1, e1, e2, e3, hadd⟩ := add_inv MI hlaw hI .Authority hph i .Own [] hi
            (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            obtain ⟨I1, -⟩ := hadd _ (branch_cont hcf)
            obtain ⟨hs, hr⟩ := ih .Authority s1 rp1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) I1 le_rfl h
            exact ⟨SameHead.trans ⟨e1, e2, e3⟩ hs, hr⟩
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨⟨e1, e2, e3⟩, fun h => by cases h⟩
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih ph s rp i1 r s' rp' (by omega) hI hph h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih ph s rp i1 r s' rp' (by omega) hI hph h
    · obtain ⟨upto, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      exact referral_tail_inv MI hlaw hI (by cases ph <;> simp_all [rank]) _ _ h1 h

theorem referral_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (hph : rank ph ≤ rank .Authority) (z cut : Usize) {r s' rp'}
    (h : responder.resolve.Server.referral MI s rp z cut = ok (r, s', rp')) :
    rp'.rcode = responder.write.NOERROR ∧ rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
      (r = .Ok () → Inv MI config held .Extra s' rp') := by
  unfold responder.resolve.Server.referral at h
  obtain ⟨rr, -, h⟩ := bind_eq_ok h
  have hI' := hI.head responder.write.NOERROR rp.aa rp.blocked
  obtain ⟨⟨e1, e2, e3⟩, hr⟩ := referral_loop_inv MI hlaw z rr.owner _ ph s _ 0#usize r s' rp' le_rfl hI' hph h
  exact ⟨e1, e2, e3, hr⟩

/-! ## The rows the lookup finds -/

open DnsResponderStore in
/-- `dname_above` found row `d`: a DNAME of zone `z` the name is strictly
below. -/
theorem dname_above_some (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (z : Usize) (x : Slice U8)
    (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) (d : Usize)
    (h : responder.store.Server.dname_above MI s z x a = ok (some d)) :
    ∃ (hj : d.val < (recordRows MI s).length) (y : Dns.RR), d.val < s.records_len.val ∧
      rrOf (octetsOf MI s) ((recordRows MI s)[d.val]'hj) = some y ∧
      ((recordRows MI s)[d.val]'hj).zone = z ∧ ((recordRows MI s)[d.val]'hj).kind = responder.store.DNAME ∧
      Dns.Name.AtOrBelow n y.name ∧ ¬ Dns.Name.Equiv n y.name := by
  have hg' := hg.toW MI none
  obtain ⟨o, ho, -, hhit⟩ := scan_hit s.records_len.val
    (responder.store.Server.dname_above_loop MI s z x a) none
    (fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ ((recordRows MI s)[j]'hj).kind = responder.store.DNAME ∧
      Dns.Name.AtOrBelow n y.name ∧ ¬ Dns.Name.Equiv n y.name)
    (fun j v => (∀ e, v = some e → e.val = j) ∧ ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ ((recordRows MI s)[j]'hj).kind = responder.store.DNAME ∧
      Dns.Name.AtOrBelow n y.name ∧ ¬ Dns.Name.Equiv n y.name)
    (by
      intro i hi
      obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg' i hi
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      have hf := responder.store.Server.dname_above_loop.eq_1 MI s z x a i
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, bind_ok] at hf
      obtain ⟨i1, hi1, hnext⟩ := next_ok (responder.store.Server.dname_above_loop MI s z x a) i
        (records_room hi)
      split at hf
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨b, hb, hbv⟩ := DnsResponderNames.strictly_below_rfc x oc a _ n y.name _ _ hv
          hy.owner.1 hx (drop_of_nameAt oc hov hy.owner)
        simp only [hoc, hb, bind_ok] at hf
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hf
          right
          refine ⟨?_, i1, hi1, hf.trans hnext⟩
          rintro ⟨h, y', hy', -, -, he⟩
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact absurd (hbv.mpr he) (by simp)
        · simp only [↓reduceIte] at hf
          left
          have hP : ∃ hj : i.val < (recordRows MI s).length, ∃ y,
              rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hj) = some y ∧
              ((recordRows MI s)[i.val]'hj).zone = z ∧
              ((recordRows MI s)[i.val]'hj).kind = responder.store.DNAME ∧
              Dns.Name.AtOrBelow n y.name ∧ ¬ Dns.Name.Equiv n y.name :=
            ⟨hil, y, hy.rr, hc.1, hc.2, hbv.mp rfl⟩
          exact ⟨hP, some i, hf, by simp, fun e he => by simp only [Option.some.injEq] at he; rw [he], hP⟩
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
        right
        refine ⟨?_, i1, hi1, hf.trans hnext⟩
        rintro ⟨h, y', -, hz, hk, -⟩
        exact hc hz hk)
    (by
      intro i hi
      have hf := responder.store.Server.dname_above_loop.eq_1 MI s z x a i
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp only [this, ↓reduceIte] at hf
      exact hf)
    (s.records_len.val + 1) 0#usize (by omega)
  have ho' : responder.store.Server.dname_above MI s z x a = ok o := ho
  rw [h, ok.injEq] at ho'; subst ho'
  obtain ⟨j, -, hjl, hd, hj, y, hy, hz, hk, hb, hne⟩ := hhit (by simp)
  have := hd d rfl
  subst this
  exact ⟨hj, y, hjl, hy, hz, hk, hb, hne⟩

open DnsResponderStore in
/-- `first_at` found row `c`: a row of zone `z` (of TYPE `k` when given)
owned by the name. -/
theorem first_at_some (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (z : Usize) (x : Slice U8)
    (a : Usize) (k : Option U16) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) (c : Usize)
    (h : responder.store.Server.first_at MI s z x a k = ok (some c)) :
    ∃ (hj : c.val < (recordRows MI s).length) (y : Dns.RR), c.val < s.records_len.val ∧
      rrOf (octetsOf MI s) ((recordRows MI s)[c.val]'hj) = some y ∧
      ((recordRows MI s)[c.val]'hj).zone = z ∧ (∀ kk, k = some kk → ((recordRows MI s)[c.val]'hj).kind = kk) ∧
      Dns.Name.Equiv y.name n := by
  have hg' := hg.toW MI none
  obtain ⟨o, ho, -, hhit⟩ := scan_hit s.records_len.val
    (responder.store.Server.first_at_loop MI s z x a k) none
    (fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ (∀ kk, k = some kk → ((recordRows MI s)[j]'hj).kind = kk) ∧
      Dns.Name.Equiv y.name n)
    (fun j v => (∀ e, v = some e → e.val = j) ∧ ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ (∀ kk, k = some kk → ((recordRows MI s)[j]'hj).kind = kk) ∧
      Dns.Name.Equiv y.name n)
    (by
      intro i hi
      obtain ⟨hil, y, b, hrec, hy, hown, hb⟩ := owned_by_spec MI hlaw hg' i hi x a n rest hv hx
      have hf := responder.store.Server.first_at_loop.eq_1 MI s z x a k i
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, bind_ok] at hf
      rw [hf]
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hnext : ∃ i2 : Usize, i2.val = i.val + 1 ∧
          (do let i3 ← i + 1#usize; responder.store.Server.first_at_loop MI s z x a k i3) =
            responder.store.Server.first_at_loop MI s z x a k i2 :=
        ⟨i1, by scalar_tac, by simp only [hi1, bind_ok]⟩
      have hit : ∀ (hP : ∃ hj : i.val < (recordRows MI s).length, ∃ y,
          rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hj) = some y ∧
          ((recordRows MI s)[i.val]'hj).zone = z ∧
          (∀ kk, k = some kk → ((recordRows MI s)[i.val]'hj).kind = kk) ∧ Dns.Name.Equiv y.name n),
          (∃ v, (ok (some i) : Result (Option Usize)) = ok v ∧ v ≠ none ∧
            ((∀ e, v = some e → e.val = i.val) ∧ ∃ hj : i.val < (recordRows MI s).length, ∃ y,
              rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hj) = some y ∧
              ((recordRows MI s)[i.val]'hj).zone = z ∧
              (∀ kk, k = some kk → ((recordRows MI s)[i.val]'hj).kind = kk) ∧ Dns.Name.Equiv y.name n)) :=
        fun hP => ⟨some i, rfl, by simp, fun e he => by simp only [Option.some.injEq] at he; rw [he], hP⟩
      by_cases hz : ((recordRows MI s)[i.val]'hil).zone = z
      · rw [ite_t hz]
        cases k with
        | none =>
          simp only [bind_ok, hown, Bool.true_and]
          cases b
          · right
            refine ⟨?_, hnext⟩
            rintro ⟨h, y', hy', -, -, he⟩
            rw [hy.rr, Option.some.injEq] at hy'; subst hy'
            exact absurd (hb.mpr he) (by simp)
          · left
            have hP := (⟨hil, y, hy.rr, hz, by simp, hb.mp rfl⟩ : ∃ hj : i.val < (recordRows MI s).length, ∃ y,
              rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hj) = some y ∧
              ((recordRows MI s)[i.val]'hj).zone = z ∧
              (∀ kk, (none : Option U16) = some kk → ((recordRows MI s)[i.val]'hj).kind = kk) ∧
              Dns.Name.Equiv y.name n)
            exact ⟨hP, by simpa using hit hP⟩
        | some kk =>
          simp only [bind_ok, hown]
          by_cases hk : ((recordRows MI s)[i.val]'hil).kind = kk
          · simp only [show (((recordRows MI s)[i.val]'hil).kind = kk) = True from eq_true hk,
              decide_true, Bool.true_and]
            cases b
            · right
              refine ⟨?_, hnext⟩
              rintro ⟨h, y', hy', -, -, he⟩
              rw [hy.rr, Option.some.injEq] at hy'; subst hy'
              exact absurd (hb.mpr he) (by simp)
            · left
              have hP := (⟨hil, y, hy.rr, hz, by simp [hk], hb.mp rfl⟩ : ∃ hj : i.val < (recordRows MI s).length,
                ∃ y, rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hj) = some y ∧
                ((recordRows MI s)[i.val]'hj).zone = z ∧
                (∀ k2, some kk = some k2 → ((recordRows MI s)[i.val]'hj).kind = k2) ∧
                Dns.Name.Equiv y.name n)
              exact ⟨hP, by simpa using hit hP⟩
          · simp only [show (((recordRows MI s)[i.val]'hil).kind = kk) = False from eq_false hk,
              decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            right
            refine ⟨?_, hnext⟩
            rintro ⟨h, y', -, -, hkk, -⟩
            exact hk (hkk kk rfl)
      · rw [ite_f hz]
        right
        refine ⟨?_, hnext⟩
        rintro ⟨h, y', -, hz', -⟩
        exact hz hz')
    (by
      intro i hi
      rw [responder.store.Server.first_at_loop]
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp [this])
    (s.records_len.val + 1) 0#usize (by omega)
  have ho' : responder.store.Server.first_at MI s z x a k = ok o := ho
  rw [h, ok.injEq] at ho'; subst ho'
  obtain ⟨j, -, hjl, hd, hj, y, hy, hz, hk, he⟩ := hhit (by simp)
  have := hd c rfl
  subst this
  exact ⟨hj, y, hjl, hy, hz, hk, he⟩

/-! ## Names in the stage and the lookup's steps -/

/-- The stage holds a valid name at `a`, of `l` octets, inside the staged
octets. -/
def NameIn (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (a l : Usize) : Prop :=
  ∃ m : Dns.Name, m.Valid ∧ l.val = m.flat.length ∧
    ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      Dns.Wire.At (wireOf (st.val.take rp.staged.val)) a.val m.flat

theorem at_take_mono {x : List Std.U8} {k k' p : Nat} {b : Dns.Bytes} (hk : k ≤ k')
    (h : Dns.Wire.At (wireOf (x.take k)) p b) : Dns.Wire.At (wireOf (x.take k')) p b := by
  apply at_prefix _ h
  have : x.take k = (x.take k').take k := by rw [List.take_take, Nat.min_eq_left hk]
  rw [this]; exact List.take_prefix _ _

theorem NameIn.moves {MI : responder.Memory M Z R B O S X} {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} {a l : Usize} (h : NameIn MI s rp a l)
    (hm : Moves MI rp.staged.val s rp s' rp') (hlaw : DnsResponderArena.MemoryLawful MI) :
    NameIn MI s' rp' a l := by
  obtain ⟨m, hv, hl, hat⟩ := h
  refine ⟨m, hv, hl, fun st' h' => ?_⟩
  obtain ⟨st, -, -, hst, -⟩ := hlaw.2.2.2.2.1 s.arenas.stage
  obtain ⟨st'', h'', -, htk⟩ := hm.keeps.stage hst
  rw [h', ok.injEq] at h''; subst h''
  have h1 := hat st hst
  rw [← htk] at h1
  exact at_take_mono hm.staged h1

/-- A name in the staged octets, read as `zones_same_name_rfc` asks. -/
theorem drop_of_at {x : List Std.U8} {k a : Nat} {b : Dns.Bytes}
    (h : Dns.Wire.At (wireOf (x.take k)) a b) :
    ∃ rest, (x.drop a).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = b ++ rest := by
  obtain ⟨post, hp⟩ := h
  by_cases ha : a ≤ (x.take k).length
  · refine ⟨post ++ (wireOf (x.drop k)), ?_⟩
    have e : x = x.take k ++ x.drop k := (List.take_append_drop k x).symm
    conv_lhs => rw [e]
    rw [List.drop_append_of_le_length ha, List.map_append]
    have : (List.map (fun c : Std.U8 => UInt8.ofBitVec c.bv) ((x.take k).drop a)) = b ++ post := by
      simpa [wireOf, List.map_drop] using hp
    rw [this, List.append_assoc]; rfl
  · have h0 : (wireOf (x.take k)).drop a = [] := by
      simp only [wireOf, List.drop_eq_nil_iff, List.length_map]; omega
    rw [h0] at hp
    have hb : b = [] := (List.append_eq_nil_iff.mp hp.symm).1
    subst hb
    exact ⟨_, rfl⟩

/-- What one step of the lookup leaves: when the answer is complete, the
invariant; when it goes on to the name at `a`, the invariant with nothing
past the answer section, and the name in the stage. -/
def StepOk (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (r : core.result.Result responder.resolve.Step responder.resolve.Full) : Prop :=
  (r = .Ok .Done → Inv MI config held .Extra s rp) ∧
  (∀ a l, r = .Ok (.Next a l) → Inv MI config held .Answer s rp ∧ NameIn MI s rp a l)

theorem stepOk_err (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (e : responder.resolve.Full) :
    StepOk MI config held s rp (.Err e) := ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩

theorem stepOk_res (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    {r : core.result.Result Never responder.resolve.Full}
    {r1 : core.result.Result responder.resolve.Step responder.resolve.Full}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _
      (core.convert.FromSame responder.resolve.Full) r = ok r1) : StepOk MI config held s rp r1 := by
  obtain ⟨e, rfl⟩ := from_residual_err h; exact stepOk_err MI config held s rp e

theorem stepOk_done (MI : responder.Memory M Z R B O S X) {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (h : Inv MI config held ph s rp) : StepOk MI config held s rp (.Ok .Done) :=
  ⟨fun _ => h.mono (by cases ph <;> simp [rank]), fun _ _ h => (by cases h)⟩

/-- `add_once` adds zone row `d` to the answer unless it is there. -/
theorem add_once_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (d : Usize) (hd : d.val < s.records_len.val) {r s' rp'}
    (h : responder.resolve.Server.add_once MI s rp d = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → Inv MI config held .Answer s' rp') := by
  unfold responder.resolve.Server.add_once at h
  obtain ⟨row, -, h⟩ := bind_eq_ok h
  suffices H : ∀ m (n : Usize) r s' rp', rp.answers.val - n.val ≤ m →
      responder.resolve.Server.add_once_loop MI s rp d row n = ok (r, s', rp') →
      SameHead rp rp' ∧ (r = .Ok () → Inv MI config held .Answer s' rp') from H _ 0#usize r s' rp' le_rfl h
  intro m
  induction m with
  | zero =>
    intro n r s' rp' hn h
    rw [responder.resolve.Server.add_once_loop] at h
    simp only [lt_false (by omega : rp.answers.val ≤ n.val), ↓reduceIte] at h
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨-, e1, e2, e3, hadd⟩ := add_inv MI hlaw hI .Answer le_rfl d .Own [] hd (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
    simp only [uncurry_apply_pair] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨⟨e1, e2, e3⟩, fun _ => (hadd _ (branch_cont hcf)).1⟩
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      obtain ⟨e, rfl⟩ := from_residual_err hr2
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨⟨e1, e2, e3⟩, fun h => by cases h⟩
  | succ m ih =>
    intro n r s' rp' hn h
    rw [responder.resolve.Server.add_once_loop] at h
    split at h
    · obtain ⟨r1, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨SameHead.refl rp, fun _ => hI⟩
      · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
        have := add_one_val hn1
        exact ih n1 r s' rp' (by omega) h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨-, e1, e2, e3, hadd⟩ := add_inv MI hlaw hI .Answer le_rfl d .Own [] hd (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨⟨e1, e2, e3⟩, fun _ => (hadd _ (branch_cont hcf)).1⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        obtain ⟨e, rfl⟩ := from_residual_err hr2
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨⟨e1, e2, e3⟩, fun h => by cases h⟩

theorem node_loop0_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ : Usize) (qtype : U16) (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held .Answer s rp → z.val < s.zones_len.val →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      StepOk MI config held s' rp' r := by
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hI hz h
    rw [responder.resolve.Server.node_loop0] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    split at h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨-, hn1⟩ := negative_inv MI hlaw hI (by simp [rank]) z hz _ h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_done MI (hn1 (branch_cont hcf)).1
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_res MI config held _ _ hr2
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨-, hn1⟩ := additional_inv MI hlaw hI h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_done MI (hn1 (branch_cont hcf))
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_res MI config held _ _ hr2
  | succ n ih =>
    intro s rp added i r s' rp' hn hI hz h
    rw [responder.resolve.Server.node_loop0] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      obtain ⟨row, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨st, -, h⟩ := bind_eq_ok h
        obtain ⟨b1, -, h⟩ := bind_eq_ok h
        split at h
        · split at h
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨hm1, -, -, -, hadd⟩ := add_inv MI hlaw hI .Answer le_rfl i .Own [] hi
              (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
            obtain ⟨hg1, hd1⟩ := keeps_good MI hm1.keeps hI.good
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, -, -⟩ := hm1.keeps; rfl
              exact ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega)
                (hadd _ (branch_cont hcf)).1 (by rw [hzl]; exact hz) h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact stepOk_res MI config held _ _ hr2
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨-, hadd⟩ := add_once_inv MI hlaw hI i hi h1
            have hmv := add_once_moves MI hlaw 0 _ s rp i (Nat.zero_le _) (stageLen_of MI hlaw s).choose_spec h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, -, -⟩ := hmv.keeps; rfl
              exact ih s1 rp1 a1 i1 r s' rp' (by rw [hmv.keeps.records_len]; omega)
                (hadd (branch_cont hcf)) (by rw [hzl]; exact hz) h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact stepOk_res MI config held _ _ hr2
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp added i1 r s' rp' (by omega) hI hz h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) hI hz h
    · split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨-, hn1⟩ := negative_inv MI hlaw hI (by simp [rank]) z hz _ h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_done MI (hn1 (branch_cont hcf)).1
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_res MI config held _ _ hr2
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨-, hn1⟩ := additional_inv MI hlaw hI h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_done MI (hn1 (branch_cont hcf))
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_res MI config held _ _ hr2

theorem node_loop1_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ : Usize) (qtype : U16) (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held .Answer s rp → z.val < s.zones_len.val →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      StepOk MI config held s' rp' r := by
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hI hz h
    rw [responder.resolve.Server.node_loop1] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    split at h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨-, hn1⟩ := negative_inv MI hlaw hI (by simp [rank]) z hz _ h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_done MI (hn1 (branch_cont hcf)).1
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_res MI config held _ _ hr2
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨-, hn1⟩ := additional_inv MI hlaw hI h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_done MI (hn1 (branch_cont hcf))
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_res MI config held _ _ hr2
  | succ n ih =>
    intro s rp added i r s' rp' hn hI hz h
    rw [responder.resolve.Server.node_loop1] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      obtain ⟨row, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨st, -, h⟩ := bind_eq_ok h
        obtain ⟨b1, -, h⟩ := bind_eq_ok h
        split at h
        · split at h
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨hm1, -, -, -, hadd⟩ := add_inv MI hlaw hI .Answer le_rfl i .Own [] hi
              (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
            obtain ⟨hg1, hd1⟩ := keeps_good MI hm1.keeps hI.good
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, -, -⟩ := hm1.keeps; rfl
              exact ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega)
                (hadd _ (branch_cont hcf)).1 (by rw [hzl]; exact hz) h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact stepOk_res MI config held _ _ hr2
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨-, hadd⟩ := add_once_inv MI hlaw hI i hi h1
            have hmv := add_once_moves MI hlaw 0 _ s rp i (Nat.zero_le _) (stageLen_of MI hlaw s).choose_spec h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, -, -⟩ := hmv.keeps; rfl
              exact ih s1 rp1 a1 i1 r s' rp' (by rw [hmv.keeps.records_len]; omega)
                (hadd (branch_cont hcf)) (by rw [hzl]; exact hz) h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact stepOk_res MI config held _ _ hr2
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp added i1 r s' rp' (by omega) hI hz h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) hI hz h
    · split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨-, hn1⟩ := negative_inv MI hlaw hI (by simp [rank]) z hz _ h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_done MI (hn1 (branch_cont hcf)).1
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_res MI config held _ _ hr2
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨-, hn1⟩ := additional_inv MI hlaw hI h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_done MI (hn1 (branch_cont hcf))
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_res MI config held _ _ hr2

theorem rdataFormat_cname (c : Nat) : Dns.rdataFormat 5 c = .cname := by
  unfold Dns.rdataFormat; simp [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname]

/-- A held CNAME's RDATA is a valid name. -/
theorem cname_target {o : Dns.Bytes} {lim : Nat} {zs : List responder.ZoneRow} {row : responder.RecordRow}
    {y : Dns.RR} (hrow : DnsResponderStore.RowOk o lim zs row y) (hlim : lim ≤ o.length)
    (hk : row.kind = responder.store.CNAME) :
    ∃ t : Dns.Name, y.rdata = .cname t ∧ t.Valid ∧ y.type.val = Dns.RRType.cname := by
  obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hrow.rr
  have h5 : y.type.val = 5 := by rw [hty, DnsResponderStore.fin16_val, hk]; exact DnsResponderStore.CNAME_val
  have hfits := (DnsResponderStore.rowOk_rrFits hrow hlim).1.2.2.1
  rw [h5, rdataFormat_cname] at hfits
  cases hr : y.rdata
  case cname t => rw [hr] at hfits; exact ⟨t, rfl, hfits, h5⟩
  case fields f ns tl =>
    rw [hr] at hfits
    obtain ⟨-, hl, -⟩ := hfits
    simp [Dns.Wire.ExtLayout] at hl
  all_goals (rw [hr] at hfits; simp only [Dns.Wire.RData.Fits] at hfits)

/-- The name a CNAME row staged by `add` leads to: its RDATA, in the stage. -/
theorem cname_next (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    (hg : DnsResponderStore.StoreGood MI config s) (c d : Usize) (hil : c.val < (recordRows MI s).length)
    (hc : c.val < s.records_len.val) (y : Dns.RR)
    (hy : rrOf (octetsOf MI s) ((recordRows MI s)[c.val]'hil) = some y)
    (hk : ((recordRows MI s)[c.val]'hil).kind = responder.store.CNAME)
    (hdl : d.val + ((recordRows MI s)[c.val]'hil).data_len.val = rp1.staged.val)
    (hat : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s1.arenas.stage = ok st →
      Dns.Wire.At (wireOf (st.val.take rp1.staged.val)) d.val (Dns.flatRData y.rdata)) :
    NameIn MI s1 rp1 d ((recordRows MI s)[c.val]'hil).data_len := by
  obtain ⟨hil', y', hrec, hrow⟩ := DnsResponderStore.row_view MI hlaw (hg.toW MI none) c hc
  rw [hrow.rr, Option.some.injEq] at hy; subst hy
  obtain ⟨t, ht, htv, -⟩ := cname_target hrow hg.sizes.octets hk
  have hdlen : (Dns.flatRData y'.rdata).length = ((recordRows MI s)[c.val]'hil).data_len.val := by
    have := congrArg List.length hrow.flat
    have hd := hrow.data
    have := hg.sizes.octets
    simp only [Dns.slice, List.length_take, List.length_drop] at *
    omega
  refine ⟨t, htv, ?_, fun st h => ?_⟩
  · rw [← hdlen, ht]; rfl
  · have := hat st h; rw [ht] at this; exact this

/-- `node`: the name's CNAME, then the name it leads to; or the RRs the
QTYPE selects there and their addresses, or NODATA. -/
theorem node_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (hn : NameIn MI s rp at_ len) {r s' rp'}
    (h : responder.resolve.Server.node MI s rp z at_ len = ok (r, s', rp')) :
    StepOk MI config held s' rp' r := by
  unfold responder.resolve.Server.node at h
  obtain ⟨bb, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨st, hst, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    split at h
    · exact node_loop0_inv MI hlaw z at_ _ _ _ s rp 0#i32 0#usize r s' rp' le_rfl hI hz h
    · rename_i c
      obtain ⟨m, hmv, -, hmat⟩ := hn
      obtain ⟨rest, hrest⟩ := drop_of_at (hmat st hst)
      obtain ⟨hil, y, hc, hy, -, hk, -⟩ := first_at_some MI hlaw hI.good z st at_ _ m rest hmv hrest c ho
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨hm1, -, -, -, hadd⟩ := add_inv MI hlaw hI .Answer le_rfl c .Own [] hc (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rename_i val
        have hr1 := branch_cont hcf
        obtain ⟨I1, hil', y', hy', hdl, hat⟩ := hadd val hr1
        obtain ⟨row, hrow, h⟩ := bind_eq_ok h
        rw [hm1.keeps.record] at hrow
        obtain ⟨hil2, -, hrec, -⟩ := DnsResponderStore.row_view MI hlaw (hI.good.toW MI none) c hc
        rw [hrec, ok.injEq] at hrow; subst hrow
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hy, Option.some.injEq] at hy'; subst hy'
        refine ⟨fun h => (by cases h), fun a l hal => ?_⟩
        simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
        obtain ⟨rfl, rfl⟩ := hal
        exact ⟨I1, cname_next MI hlaw hI.good c val hil hc y hy (hk _ rfl) hdl hat⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_res MI config held _ _ hr2
  · exact node_loop1_inv MI hlaw z at_ _ _ _ s rp 0#i32 0#usize r s' rp' le_rfl hI hz h

theorem nameIn_owner {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {a l : Usize} (h : NameIn MI s rp a l) :
    ∃ m : Dns.Name, ∀ a' l', responder.resolve.Owner.Staged a l = .Staged a' l' → m.Valid ∧
      l'.val = m.flat.length ∧ ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        Dns.Wire.At (wireOf (st.val.take rp.staged.val)) a'.val m.flat := by
  obtain ⟨m, hv, hl, hat⟩ := h
  exact ⟨m, fun a' l' he => by
    simp only [responder.resolve.Owner.Staged.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hv, hl, hat⟩⟩

theorem wildcard_loop_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ len star : Usize) (qtype : U16) (cname : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (next : Option (Usize × Usize))
      (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held .Answer s rp → z.val < s.zones_len.val →
      NameIn MI s rp at_ len → (∀ a l, next = some (a, l) → NameIn MI s rp a l) →
      responder.resolve.Server.wildcard_loop MI s rp z at_ len star qtype cname next added i = ok (r, s', rp') →
      StepOk MI config held s' rp' r := by
  intro n
  induction n with
  | zero =>
    intro s rp next added i r s' rp' hn hI hz hat hnext h
    rw [responder.resolve.Server.wildcard_loop.eq_def] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    split at h
    · split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨-, hn1⟩ := negative_inv MI hlaw hI (by simp [rank]) z hz _ h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_done MI (hn1 (branch_cont hcf)).1
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_res MI config held _ _ hr2
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨-, hn1⟩ := additional_inv MI hlaw hI h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_done MI (hn1 (branch_cont hcf))
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_res MI config held _ _ hr2
    · rename_i pp
      obtain ⟨pa, pl⟩ := pp
      have h' : core.result.Result.Ok (responder.resolve.Step.Next pa pl) = r ∧ s = s' ∧ rp = rp' := by
        simpa using h
      obtain ⟨rfl, rfl, rfl⟩ := h'
      refine ⟨fun h => (by cases h), fun a l hal => ?_⟩
      simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
      obtain ⟨rfl, rfl⟩ := hal
      exact ⟨hI, hnext _ _ rfl⟩
  | succ n ih =>
    intro s rp next added i r s' rp' hn hI hz hat hnext h
    rw [responder.resolve.Server.wildcard_loop.eq_def] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      obtain ⟨row, hrow, h⟩ := bind_eq_ok h
      obtain ⟨hil2, -, hrec, -⟩ := DnsResponderStore.row_view MI hlaw (hI.good.toW MI none) i hi
      rw [hrec, ok.injEq] at hrow; subst hrow
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨st, -, h⟩ := bind_eq_ok h
        obtain ⟨b1, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨m, hown⟩ := nameIn_owner hat
          obtain ⟨hm1, -, -, -, hadd⟩ := add_inv MI hlaw hI .Answer le_rfl i _ m hi hown (addrRow_low _ (by simp [rank])) h1
          have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, -, -⟩ := hm1.keeps; rfl
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · rename_i val
            obtain ⟨I1, hil, y, hy, hdl, hat1⟩ := hadd val (branch_cont hcf)
            obtain ⟨a1, -, h⟩ := bind_eq_ok h
            obtain ⟨nx, hnx, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            refine ih s1 rp1 nx a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) I1
              (by rw [hzl]; exact hz) (hat.moves hm1 hlaw) ?_ h
            intro a l hal
            split at hnx
            · rename_i hc
              simp only [ok.injEq] at hnx; subst hnx
              simp only [Option.some.injEq, Prod.mk.injEq] at hal
              obtain ⟨rfl, rfl⟩ := hal
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              exact cname_next MI hlaw hI.good i val hil hi y hy hc.1.1 hdl hat1
            · simp only [ok.injEq] at hnx; subst hnx
              exact (hnext a l hal).moves hm1 hlaw
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact stepOk_res MI config held _ _ hr2
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp next added i1 r s' rp' (by omega) hI hz hat hnext h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp next added i1 r s' rp' (by omega) hI hz hat hnext h
    · split at h
      · split at h
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨-, hn1⟩ := negative_inv MI hlaw hI (by simp [rank]) z hz _ h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact stepOk_done MI (hn1 (branch_cont hcf)).1
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact stepOk_res MI config held _ _ hr2
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨-, hn1⟩ := additional_inv MI hlaw hI h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact stepOk_done MI (hn1 (branch_cont hcf))
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact stepOk_res MI config held _ _ hr2
      · rename_i pp
        obtain ⟨pa, pl⟩ := pp
        have h' : core.result.Result.Ok (responder.resolve.Step.Next pa pl) = r ∧ s = s' ∧ rp = rp' := by
          simpa using h
        obtain ⟨rfl, rfl, rfl⟩ := h'
        refine ⟨fun h => (by cases h), fun a l hal => ?_⟩
        simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
        obtain ⟨rfl, rfl⟩ := hal
        exact ⟨hI, hnext _ _ rfl⟩

/-! ## Staging names -/

theorem moves_mono {MI : responder.Memory M Z R B O S X} {k k' : Nat} {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} (h : Moves MI k s rp s' rp') (hk : k' ≤ k) : Moves MI k' s rp s' rp' :=
  ⟨h.keeps.mono hk, le_trans hk h.staged, h.qname_len, h.echo, h.qtype, h.qclass, h.opt, h.room⟩

/-- A step that rewrites only the stage, keeps its staged octets and stages
no fewer, and changes only how many octets are staged, keeps the
invariant. -/
theorem inv_restage {MI : responder.Memory M Z R B O S X} (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (t : S) (i : Usize) (hm : Moves MI rp.staged.val s rp { s with arenas := { s.arenas with stage := t } }
      { rp with staged := i })
    (hle : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st → i.val ≤ st.length) :
    Inv MI config held ph { s with arenas := { s.arenas with stage := t } } { rp with staged := i } := by
  obtain ⟨hg, hd, L, hb, hf, ho⟩ := hI
  obtain ⟨hg', hd'⟩ := keeps_good MI hm.keeps hg
  refine ⟨hg', by rw [hd', hd], L, ?_, hf, ho⟩
  obtain ⟨st, rows, hst, hrows, hstg, hA, hN, hG, hE, hcnt, fA, fN, fG, fE⟩ := hb
  obtain ⟨st', hst', hl, htk⟩ := hm.keeps.stage hst
  have hi := hm.staged
  have hp : st.val.take rp.staged.val <+: st'.val.take i.val := by
    rw [← htk]
    have : st'.val.take rp.staged.val = (st'.val.take i.val).take rp.staged.val := by
      rw [List.take_take, Nat.min_eq_left (by simpa using hi)]
    rw [this]; exact List.take_prefix _ _
  exact ⟨st', rows, hst', hrows, by rw [hl]; exact hle st hst, hA, hN, hG, hE, hcnt, forall₂_prefix hp fA,
    forall₂_prefix hp fN, forall₂_prefix hp fG, forall₂_prefix hp fE⟩

/-- `stage_again` rewrites only the stage, and only how many octets are
staged. -/
theorem stage_again_shape (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (fr len : Usize)
    {o : Option Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.write.Server.stage_again MI s rp fr len = ok (o, s', rp')) :
    ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }) := by
  obtain ⟨out, back, hm, hr, hback⟩ := hlaw.2.2.2.2.1 s.arenas.stage
  unfold responder.write.Server.stage_again at h
  obtain ⟨⟨a1, a2⟩, hm1, h⟩ := bind_eq_ok h
  rw [hm, ok.injEq, Prod.mk.injEq] at hm1
  obtain ⟨rfl, rfl⟩ := hm1
  simp only [uncurry_apply_pair] at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨i3, -, h⟩ := bind_eq_ok h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨out1, -, h⟩ := bind_eq_ok h
    obtain ⟨i4, -, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, rfl, Or.inr ⟨i4, rfl, rfl⟩⟩

theorem stage_shape (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (x : Slice U8) (fr len : Usize)
    {o : Option Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.write.Server.stage MI s rp x fr len = ok (o, s', rp')) :
    ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }) := by
  obtain ⟨st, -, -, hst, -⟩ := hlaw.2.2.2.2.1 s.arenas.stage
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hstg : rp.staged.val ≤ st.length ∨ st.length < rp.staged.val := le_or_gt _ _
  unfold responder.write.Server.stage at h
  obtain ⟨⟨a1, a2⟩, hm1, h⟩ := bind_eq_ok h
  obtain ⟨⟨b, out1⟩, hc1, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨i, -, h⟩ := bind_eq_ok h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, rfl, Or.inr ⟨i, rfl, rfl⟩⟩
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem reply_staged_self (rp : responder.write.Reply) : ({ rp with staged := rp.staged } : responder.write.Reply) = rp := rfl

/-- `stage` or `stage_again` keeps the invariant. -/
theorem inv_staged {MI : responder.Memory M Z R B O S X} (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} (hI : Inv MI config held ph s rp)
    {o : Option Usize}
    (hshape : ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }))
    (hm : Moves MI rp.staged.val s rp s' rp')
    (hle : ∀ a, o = some a → ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      rp'.staged.val ≤ st.length) :
    Inv MI config held ph s' rp' := by
  obtain ⟨t, rfl, hc⟩ := hshape
  rcases hc with ⟨ho, hrp⟩ | ⟨i, ho, hrp⟩
  · rw [hrp] at hm ⊢
    have hle' : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        rp.staged.val ≤ st.length := by
      intro st hst
      obtain ⟨-, -, L, ⟨st0, rows, hst', -, hstg, -⟩, -⟩ := hI
      rw [hst, ok.injEq] at hst'; subst hst'; exact hstg
    exact inv_restage hlaw hI t rp.staged hm hle'
  · rw [hrp] at hm hle ⊢
    exact inv_restage hlaw hI t i hm (hle _ ho)

/-! ## Names that do not exist -/

/-- `nxdomain`: NXDOMAIN with the zone's SOA (Blocked for a blocked name), or
the name handed back. -/
theorem nxdomain_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.nxdomain MI s rp z at_ len ask = ok (r, s', rp')) :
    StepOk MI config held s' rp' r := by
  unfold responder.resolve.Server.nxdomain at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  have tail : ∀ (rp0 : responder.write.Reply), Inv MI config held .Answer s rp0 → ∀ {r1 s1 rp1},
      responder.resolve.Server.negative MI s rp0 z responder.write.NXDOMAIN = ok (r1, s1, rp1) →
      ∀ {res}, (do
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok responder.resolve.Step.Done, s1, rp1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          do
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            responder.resolve.Step (core.convert.FromSame responder.resolve.Full) residual
          ok (r1, s1, rp1)) = ok res → StepOk MI config held res.2.1 res.2.2 res.1 := by
    intro rp0 hI0 r1 s1 rp1 h1 res h
    obtain ⟨-, hn1⟩ := negative_inv MI hlaw hI0 (by simp [rank]) z hz _ h1
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq] at h; subst h
      exact stepOk_done MI (hn1 (branch_cont hcf)).1
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      rw [ok.injEq] at h; subst h
      exact stepOk_res MI config held _ _ hr2
  split at h
  · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    exact tail _ (hI.head rp.rcode rp.aa true) h1 h
  · obtain ⟨b1, -, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      exact tail _ hI h1 h

theorem stage_le {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {L : Nat}
    (hL : StageLen MI s L) {n : Nat} (h : n ≤ L) :
    ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st → n ≤ st.length :=
  fun st hst => by rw [hL st hst]; exact h

/-- `closest`: the wildcard below the closest encloser, or NXDOMAIN. -/
theorem closest_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (z : Usize) (hz : z.val < s.zones_len.val) (nm : Usize × Usize) (hn : NameIn MI s rp nm.1 nm.2)
    (ancestor : Usize) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.closest MI s rp z nm ancestor ask = ok (r, s', rp')) :
    StepOk MI config held s' rp' r := by
  obtain ⟨at_, len⟩ := nm
  unfold responder.resolve.Server.closest at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨rest, -, h⟩ := bind_eq_ok h
  obtain ⟨x, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨o1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨hm1, ho1, -⟩ := stage_len_moves MI hlaw s rp x _ _ rp.staged.val le_rfl Ls hLs h1
  have hsh1 := stage_shape MI hlaw s rp x _ _ h1
  have I1 := inv_staged hlaw hI hsh1 hm1 (fun a ha => stage_le hLs (by rw [(ho1 a ha).2.1]; exact (ho1 a ha).2.2))
  have hL1 := hm1.keeps.stageLen hLs hlaw
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact stepOk_err MI config held _ _ _
  · obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨hm2, ho2, -⟩ := stage_again_moves MI hlaw s1 rp1 _ _ rp1.staged.val le_rfl Ls hL1 h2
    have hsh2 := stage_again_shape MI hlaw s1 rp1 _ _ h2
    have I2 := inv_staged hlaw I1 hsh2 hm2 (fun a ha => stage_le hL1 (by rw [(ho2 a ha).2.1]; exact (ho2 a ha).2.2))
    have hn2 := (hn.moves hm1 hlaw).moves hm2 hlaw
    simp only [uncurry_apply_pair] at h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact stepOk_err MI config held _ _ _
    · obtain ⟨st2, -, h⟩ := bind_eq_ok h
      obtain ⟨b2, -, h⟩ := bind_eq_ok h
      have hz2 : z.val < s2.zones_len.val := by
        obtain ⟨t, t2, rfl, -, -⟩ := (hm1.trans (moves_mono hm2 hm1.staged)).keeps; exact hz
      split at h
      · unfold responder.resolve.Server.wildcard at h
        obtain ⟨bb, -, h⟩ := bind_eq_ok h
        exact wildcard_loop_inv MI hlaw z at_ len rp.staged rp2.qtype _ _ s2 rp2 none 0#i32 0#usize r s' rp'
          le_rfl I2 hz2 hn2 (fun _ _ h => by cases h) h
      · have hm12 := hm1.trans (moves_mono hm2 hm1.staged)
        obtain ⟨t1, hs1, hc1⟩ := hsh1
        obtain ⟨t2, hs2, hc2⟩ := hsh2
        have e : ({ rp2 with staged := rp.staged } : responder.write.Reply) = rp := by
          rcases hc1 with ⟨-, e1⟩ | ⟨i1, -, e1⟩ <;> rcases hc2 with ⟨-, e2⟩ | ⟨i2, -, e2⟩ <;>
            rw [e2, e1]
        have es : s2 = { s with arenas := { s.arenas with stage := t2 } } := by rw [hs2, hs1]
        rw [e] at h
        have hm2' : Moves MI rp.staged.val s rp { s with arenas := { s.arenas with stage := t2 } }
            { rp with staged := rp.staged } := by
          rw [← es]; exact ⟨hm12.keeps, le_rfl, rfl, rfl, rfl, rfl, rfl, hm12.keeps.room (le_refl _)⟩
        have I3 := inv_restage hlaw hI t2 rp.staged hm2' (fun st hst => by
          obtain ⟨-, -, L, ⟨st0, rows, hst', -, hstg, -⟩, -⟩ := hI
          rw [hst, ok.injEq] at hst'; subst hst'; exact hstg)
        rw [← es] at I3
        exact nxdomain_inv MI hlaw I3 z at_ len hz2 ask h

theorem absent_loop_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    (s : responder.Server M Z R B O S X) (z at_ len : Usize) (ask : responder.Ask)
    (stage : Slice U8) (labels : Usize) (hz : z.val < s.zones_len.val) :
    ∀ m (rp : responder.write.Reply) (j : Usize) r s' rp', labels.val + 1 - j.val ≤ m →
      Inv MI config held .Answer s rp → NameIn MI s rp at_ len →
      responder.resolve.Server.absent_loop MI s.zones_len s.records_len s.blocked_len s.octets_len s.config
        s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections
        s.scratch rp z at_ len ask stage labels j = ok (r, s', rp') →
      StepOk MI config held s' rp' r := by
  intro m
  induction m with
  | zero =>
    intro rp j r s' rp' hn hI hat h
    rw [responder.resolve.Server.absent_loop] at h
    have : ¬ j ≤ labels := by scalar_tac
    simp only [this, ↓reduceIte] at h
    exact nxdomain_inv MI hlaw hI z at_ len hz ask h
  | succ m ih =>
    intro rp j r s' rp' hn hI hat h
    rw [responder.resolve.Server.absent_loop] at h
    split at h
    · obtain ⟨anc, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · exact closest_inv MI hlaw hI z hz (at_, len) hat anc ask h
      · obtain ⟨j1, hj1, h⟩ := bind_eq_ok h
        have := add_one_val hj1
        exact ih rp j1 r s' rp' (by omega) hI hat h
    · exact nxdomain_inv MI hlaw hI z at_ len hz ask h

/-- `absent`: the closest encloser's wildcard, or NXDOMAIN. -/
theorem absent_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (hat : NameIn MI s rp at_ len) (ask : responder.Ask)
    {r s' rp'} (h : responder.resolve.Server.absent MI s rp z at_ len ask = ok (r, s', rp')) :
    StepOk MI config held s' rp' r := by
  unfold responder.resolve.Server.absent at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨labels, -, h⟩ := bind_eq_ok h
  exact absent_loop_inv MI hlaw s z at_ len ask st labels hz _ rp 1#usize r s' rp' le_rfl hI hat h

/-! ## Names in place: `zones::skip` -/

theorem ok_of_spec' {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem usize_add_ok' (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ z : Std.Usize, a + b = ok z ∧ z.val = a.val + b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec' (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

/-- An octet as the spec's. -/
def u8b (b : Std.U8) : UInt8 := UInt8.ofBitVec b.bv

theorem u8b_toNat (b : Std.U8) : (u8b b).toNat = b.val := rfl

theorem name_flat_cons' (l : Dns.Label) (ls : Dns.Name) :
    Dns.Name.flat (l :: ls) = l.length.toUInt8 :: (l ++ Dns.Name.flat ls) := by
  simp [Dns.Name.flat]

theorem skip_loop_spec (x : Slice Std.U8) :
    ∀ (m : Nat) (n : Dns.Name) (here k nlim : Std.Usize) (rest : Dns.Bytes),
      k.val + m = nlim.val →
      m ≤ n.length →
      (∀ l ∈ n, Dns.Label.Valid l) →
      (x.val.drop here.val).map u8b = Dns.Name.flat n ++ rest →
      ∃ pos, zones.skip_loop x nlim here k = ok pos ∧
        (x.val.drop pos.val).map u8b = Dns.Name.flat (n.drop m) ++ rest := by
  intro m
  induction m with
  | zero =>
    intro n here k nlim rest hkm _ _ hx
    have hge : ¬ (k < nlim) := by scalar_tac
    refine ⟨here, ?_, by simpa using hx⟩
    unfold zones.skip_loop; simp [hge]
  | succ m ih =>
    intro n here k nlim rest hkm hle hv hx
    cases n with
    | nil => simp at hle
    | cons l ls =>
      have hl := hv l (List.mem_cons_self ..)
      have hlt_k : k < nlim := by scalar_tac
      have hx' : (x.val.drop here.val).map u8b =
          l.length.toUInt8 :: (l ++ (Dns.Name.flat ls ++ rest)) := by
        rw [hx, name_flat_cons', List.cons_append, List.append_assoc]
      have hstep : here.val + (l.length + 1) ≤ x.val.length := by
        have := congrArg List.length hx'
        simp [List.length_map, List.length_drop] at this; omega
      have hlt_x : here < Slice.len x := by scalar_tac
      have hx_lt : here.val < x.val.length := by scalar_tac
      have hoct : message.octet x here = ok (x.val[here.val]'hx_lt) := by
        unfold message.octet
        simp [hlt_x, Slice.index_usize, List.getElem?_eq_getElem hx_lt]
      have hxtag : (x.val[here.val]'hx_lt).val = l.length := by
        rw [List.drop_eq_getElem_cons hx_lt, List.map_cons] at hx'
        have := congrArg List.head? hx'; simp at this
        have hl' := hl; simp only [Dns.Label.Valid] at hl'
        have hmod : l.length.toUInt8.toNat = l.length := by
          simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : l.length < 256)]
        have hval := congrArg UInt8.toNat this
        rwa [u8b_toNat, hmod] at hval
      have htag_cast : (UScalar.cast .Usize (x.val[here.val]'hx_lt)).val = l.length := by
        have : (UScalar.cast .Usize (x.val[here.val]'hx_lt)).val = (x.val[here.val]'hx_lt).val := by scalar_tac
        omega
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok' (UScalar.cast .Usize (x.val[here.val]'hx_lt)) 1#usize (by
        have := hl.2; scalar_tac)
      obtain ⟨here1, hhere1, hhere1v⟩ := usize_add_ok' here i2 (by simp at hi2v; scalar_tac)
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok' k 1#usize (by scalar_tac)
      have hx_next : (x.val.drop here1.val).map u8b = Dns.Name.flat ls ++ rest := by
        have hd := congrArg (List.drop (l.length + 1)) hx'
        rw [← List.map_drop, List.drop_drop] at hd
        simp only [List.drop_succ_cons, List.drop_append_of_le_length (le_refl _),
          List.drop_length, List.nil_append] at hd
        have hsum : here1.val = here.val + (l.length + 1) := by simp at hi2v hhere1v; omega
        rw [hsum, hd]
      obtain ⟨pos, hpos, hpos_drop⟩ := ih ls here1 k1 nlim rest
        (by simp at hk1v; omega) (by simp at hle; omega)
        (fun a ha => hv a (List.mem_cons_of_mem _ ha)) hx_next
      refine ⟨pos, ?_, by simpa using hpos_drop⟩
      unfold zones.skip_loop
      simp [hlt_k, hoct, lift, bind_ok, hi2, hhere1, hk1, hpos]

/-- `zones::skip`: past the first `k` labels of a name in place. -/
theorem skip_spec (x : Slice Std.U8) (a k : Std.Usize) (n : Dns.Name) (rest : Dns.Bytes)
    (hk : k.val ≤ n.length) (hv : ∀ l ∈ n, Dns.Label.Valid l)
    (hx : (x.val.drop a.val).map u8b = Dns.Name.flat n ++ rest) :
    ∃ pos, zones.skip x a k = ok pos ∧ (x.val.drop pos.val).map u8b = Dns.Name.flat (n.drop k.val) ++ rest := by
  obtain ⟨pos, h, hd⟩ := skip_loop_spec x k.val n a 0#usize k rest (by simp) hk hv hx
  exact ⟨pos, by unfold zones.skip; exact h, hd⟩

theorem rdataFormat_dname (c : Nat) : Dns.rdataFormat 39 c = .dname := by
  unfold Dns.rdataFormat
  simp [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa,
    Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr,
    Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa]

/-- A held DNAME's RDATA is one valid name, its target (RFC 6672 2.1). -/
theorem dname_target {o : Dns.Bytes} {lim : Nat} {zs : List responder.ZoneRow} {row : responder.RecordRow}
    {y : Dns.RR} (hrow : DnsResponderStore.RowOk o lim zs row y) (hlim : lim ≤ o.length)
    (hk : row.kind = responder.store.DNAME) :
    ∃ t : Dns.Name, y.rdata = .fields [] [t] [] ∧ t.Valid ∧ y.type.val = 39 := by
  obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hrow.rr
  have h39 : y.type.val = 39 := by rw [hty, DnsResponderStore.fin16_val, hk]; exact DnsResponderStore.DNAME_val
  have hfits := (DnsResponderStore.rowOk_rrFits hrow hlim).1.2.2.1
  rw [h39, rdataFormat_dname] at hfits
  cases hr : y.rdata
  case fields f ns tl =>
    rw [hr] at hfits
    obtain ⟨hv, hl, ht⟩ := hfits
    simp only [Dns.Wire.ExtLayout] at hl
    obtain ⟨rfl, hl1⟩ := hl
    simp only [Dns.Wire.ExtTail] at ht
    subst ht
    match ns, hl1, hv with
    | [t], _, hv => exact ⟨t, rfl, hv t (List.mem_singleton_self _), h39⟩
  all_goals (rw [hr] at hfits; simp only [Dns.Wire.RData.Fits] at hfits)

/-! ## `stage_again`'s copy -/

theorem stage_again_loop_content (fr len at_ : Usize) (out0 : Slice U8) (hfr : fr.val + len.val ≤ at_.val)
    (ho : at_.val + len.val ≤ out0.length) :
    ∀ (k : Nat) (i : Usize) (out : Slice U8), len.val - i.val = k → i.val ≤ len.val →
      out.val = DnsResponderEcho.copied out0.val out0.val fr.val at_.val i.val →
      ∃ out', responder.write.Server.stage_again_loop fr len at_ out i = ok out' ∧
        out'.val = DnsResponderEcho.copied out0.val out0.val fr.val at_.val len.val := by
  have hmax := slice_len_le out0
  intro k
  induction k with
  | zero =>
    intro i out hk hi hout
    have hil : i.val = len.val := by omega
    have hlt : ¬ i < len := by scalar_tac
    refine ⟨out, ?_, by rw [hout, hil]⟩
    rw [responder.write.Server.stage_again_loop]
    simp [hlt]
  | succ k ih =>
    intro i out hk hi hout
    have hlt : i < len := by scalar_tac
    have hlen : out.val.length = out0.val.length := by
      rw [hout]; exact DnsResponderEcho.copied_length _ _ _ _ _ (by simp [Slice.length] at ho; omega)
        (by simp [Slice.length] at ho; omega)
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok' fr i (by scalar_tac)
    have hxi : i1.val < out.val.length := by rw [hlen]; simp [Slice.length] at ho; omega
    obtain ⟨b, hb, hbv⟩ := ok_of_spec' (Slice.index_usize_spec out i1 (by simp [Slice.length]; omega))
    obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok' at_ i (by scalar_tac)
    obtain ⟨sl, hs, hsv⟩ := ok_of_spec' (Slice.update_spec out i3 b (by
      simp [Slice.length] at ho ⊢; omega))
    obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok' i 1#usize (by scalar_tac)
    have hb' : b = out0.val[fr.val + i.val]'(by simp [Slice.length] at ho; omega) := by
      rw [hbv]
      have hol : fr.val + i.val < out0.val.length := by simp [Slice.length] at ho; omega
      rw [List.getElem_of_eq hout, DnsResponderEcho.copied_getElem _ _ _ _ _ (by simp [Slice.length] at ho; omega)
        (by simp [Slice.length] at ho; omega)]
      have hc : ¬ (at_.val ≤ i1.val ∧ i1.val < at_.val + i.val) := by omega
      simp only [hc, ↓reduceDIte]
      congr 1
    have hsv' : sl.val = DnsResponderEcho.copied out0.val out0.val fr.val at_.val i4.val := by
      rw [hsv, Slice.set_val_eq, hout, hb', hi3v, hi4v]
      exact DnsResponderEcho.copied_set out0.val out0.val fr.val at_.val i.val (by
        simp [Slice.length] at ho; omega) (by simp [Slice.length] at ho; omega)
    obtain ⟨out', hl, hv⟩ := ih i4 sl (by simp at hi4v; omega) (by simp at hi4v; omega) hsv'
    refine ⟨out', ?_, hv⟩
    rw [responder.write.Server.stage_again_loop]
    simp only [hlt, ↓reduceIte, hi1, bind_ok, hb, hi3, hs, hi4]
    exact hl

/-- `stage_again` copies `len` staged octets from `fr` to the end of the
staged octets, when they fit. -/
theorem stage_again_prefix (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (fr len : Usize)
    (st : Slice U8) (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    {a : Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.write.Server.stage_again MI s rp fr len = ok (some a, s', rp')) :
    ∃ (t : S) (st' : Slice U8) (i : Usize), s' = { s with arenas := { s.arenas with stage := t } } ∧
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st' ∧ st'.length = st.length ∧
      a = rp.staged ∧ rp' = { rp with staged := i } ∧ i.val = rp.staged.val + len.val ∧
      fr.val + len.val ≤ rp.staged.val ∧ i.val ≤ st.length ∧
      st'.val.take i.val = st.val.take rp.staged.val ++ (st.val.drop fr.val).take len.val := by
  obtain ⟨out, back, hm, hr, hback⟩ := hlaw.2.2.2.2.1 s.arenas.stage
  rw [hst, ok.injEq] at hr; subst hr
  unfold responder.write.Server.stage_again at h
  obtain ⟨⟨a1, a2⟩, hm1, h⟩ := bind_eq_ok h
  rw [hm, ok.injEq, Prod.mk.injEq] at hm1
  obtain ⟨rfl, rfl⟩ := hm1
  simp only [uncurry_apply_pair] at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
  have hiv := DnsResponderStore.sub_val hi
  have hi3v := DnsResponderStore.sub_val hi3
  split at h
  · simp at h
  · rename_i hg
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hg
    obtain ⟨⟨⟨hg1, hg2⟩, hg3⟩, hg4⟩ := hg
    have h1 : fr.val ≤ rp.staged.val := by scalar_tac
    have h2 : len.val ≤ i.val := by scalar_tac
    have h3 : rp.staged.val ≤ st.length := by have := (UScalar.le_equiv _ _).mp hg3; simpa [Slice.len_val] using this
    have h4 : len.val ≤ i3.val := by scalar_tac
    simp only [Slice.len_val] at hi3v
    obtain ⟨out1, hl, h⟩ := bind_eq_ok h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    have hi4v := DnsResponderStore.add_val hi4
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨ha, rfl, rfl⟩ := h
    simp only [Option.some.injEq] at ha
    obtain ⟨out', hl', hv'⟩ := stage_again_loop_content fr len rp.staged st (by omega) (by omega) len.val 0#usize st
      (by simp) (by simp) (by simp [DnsResponderEcho.copied])
    rw [hl, ok.injEq] at hl'; subst hl'
    have hl1 : out1.length = st.length := by
      simp only [Slice.length]; rw [hv']
      exact DnsResponderEcho.copied_length _ _ _ _ _ (by simp [Slice.length] at *; omega)
        (by simp [Slice.length] at *; omega)
    refine ⟨back out1, out1, i4, rfl, hback out1 hl1, hl1, ha.symm, rfl, hi4v, by omega, by omega, ?_⟩
    rw [hv', hi4v]
    unfold DnsResponderEcho.copied
    have hst1 : (st.val.take rp.staged.val).length = rp.staged.val := by
      simp only [List.length_take, Slice.length] at h3 ⊢; omega
    have hst2 : ((st.val.drop fr.val).take len.val).length = len.val := by
      simp only [List.length_take, List.length_drop, Slice.length] at h3 ⊢; omega
    have hlen12 : rp.staged.val + len.val ≤ (st.val.take rp.staged.val ++ (st.val.drop fr.val).take len.val).length := by
      rw [List.length_append, hst1, hst2]
    rw [List.take_append_of_le_length hlen12]
    exact List.take_of_length_le (by rw [List.length_append, hst1, hst2])

/-! ## Names spliced -/

/-- The labels of a name, each with its length octet, without the root. -/
def encs (n : Dns.Name) : Dns.Bytes := (n.map (fun l => l.length.toUInt8 :: l)).flatten

theorem flat_eq (n : Dns.Name) : n.flat = encs n ++ [0] := rfl

theorem flat_append (a b : Dns.Name) : (a ++ b).flat = encs a ++ b.flat := by
  simp [flat_eq, encs, List.map_append, List.flatten_append, List.append_assoc]

theorem flat_split (n : Dns.Name) (k : Nat) : n.flat = encs (n.take k) ++ Dns.Name.flat (n.drop k) := by
  conv_lhs => rw [← List.take_append_drop k n]
  exact flat_append _ _

theorem valid_append {a b : Dns.Name} (ha : ∀ l ∈ a, Dns.Label.Valid l) (hb : ∀ l ∈ b, Dns.Label.Valid l)
    (hw : (a ++ b).flat.length ≤ 255) : (a ++ b).Valid := by
  refine ⟨fun l hl => ?_, by rw [← Dns.Wire.length_flat]; exact hw⟩
  rcases List.mem_append.mp hl with h | h
  · exact ha l h
  · exact hb l h

theorem map_drop_u8 (x : List Std.U8) (a : Nat) :
    (x.drop a).map u8b = (wireOf x).drop a := by simp [wireOf, List.map_drop]; rfl

/-! ## DNAME -/

/-- `dname` for the DNAME row `d` and the name at `at_`: the DNAME, then a
CNAME from the name to the name the DNAME's target makes of it. Completion
keeps the answer-only invariant, including on substitution overflow. -/
theorem dname_answer_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (d at_ len : Usize) (hd : d.val < s.records_len.val)
    (hdk : ∀ hj : d.val < (recordRows MI s).length, ((recordRows MI s)[d.val]'hj).kind = responder.store.DNAME)
    (hn : NameIn MI s rp at_ len) {r s' rp'}
    (h : responder.resolve.Server.dname MI s rp d at_ len = ok (r, s', rp')) :
    (r = .Ok .Done → Inv MI config held .Answer s' rp') ∧
    (∀ a l, r = .Ok (.Next a l) → Inv MI config held .Answer s' rp' ∧ NameIn MI s' rp' a l) := by
  obtain ⟨hil, y, hrec, hrow⟩ := DnsResponderStore.row_view MI hlaw (hI.good.toW MI none) d hd
  obtain ⟨t, hyt, htv, hy39⟩ := dname_target hrow hI.good.sizes.octets (hdk hil)
  have hyh := held_of_row MI s _ hil hrow.rr
  rw [hI.data] at hyh
  unfold responder.resolve.Server.dname at h
  obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨-, hadd1⟩ := add_once_inv MI hlaw hI d hd h1
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hm1 := add_once_moves MI hlaw rp.staged.val Ls s rp d le_rfl hLs h1
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  split at h
  swap
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨_, rfl⟩ := from_residual_err hr2
    constructor
    · intro impossible
      cases impossible
    · intro _ _ impossible
      cases impossible
  have I1 := hadd1 (branch_cont hcf)
  have hn1 := hn.moves hm1 hlaw
  obtain ⟨row, hrow1, h⟩ := bind_eq_ok h
  rw [hm1.keeps.record, hrec, ok.injEq] at hrow1; subst hrow1
  obtain ⟨st1, hst1, h⟩ := bind_eq_ok h
  obtain ⟨oc, hoc, h⟩ := bind_eq_ok h
  obtain ⟨above, -, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  obtain ⟨pre, hpre, h⟩ := bind_eq_ok h
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
  have hi3v := DnsResponderStore.add_val hi3
  -- the name at `at_`, its labels and the octets of its first `i1` labels
  obtain ⟨n0, hn0v, hn0l, hn0at⟩ := hn1
  obtain ⟨rest, hrest⟩ := drop_of_at (hn0at st1 hst1)
  obtain ⟨iv, hiv, hivv⟩ := DnsEngineNames.zones_labels_rfc st1 at_ n0 rest hn0v hrest
  rw [hi, ok.injEq] at hiv; subst hiv
  have hi1v := DnsResponderStore.sub_val hi1
  obtain ⟨pos, hpos, hposd⟩ := skip_spec st1 at_ i1 n0 rest (by omega) hn0v.1 hrest
  rw [hi2, ok.injEq] at hpos; subst hpos
  have hprev := DnsResponderStore.sub_val hpre
  have hflat := flat_split n0 i1.val
  have hfl0 : 0 < (Dns.Name.flat (n0.drop i1.val)).length := by simp [flat_eq]
  have hpre_len : pre.val = (encs (n0.take i1.val)).length := by
    have e1 := congrArg List.length hrest
    have e2 := congrArg List.length hposd
    rw [hflat] at e1
    simp only [List.length_map, List.length_drop, List.length_append] at e1 e2
    omega
  have hA : wireOf ((st1.val.drop at_.val).take pre.val) = encs (n0.take i1.val) := by
    have : wireOf ((st1.val.drop at_.val).take pre.val) =
        ((st1.val.drop at_.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv)).take pre.val := by
      simp [wireOf, List.map_take]
    rw [this, hrest, hflat, List.append_assoc, hpre_len, List.take_left]
  have hov : octetsOf MI s = wireOf oc.val := by
    obtain ⟨oc', hoc', hov⟩ := DnsResponderStore.octets_ok MI hlaw s
    have hoc1 : responder.store.Server.octets MI s1 = responder.store.Server.octets MI s := by
      obtain ⟨t1, t2, he, -, -⟩ := hm1.keeps; rw [he]; rfl
    rw [hoc1, hoc', ok.injEq] at hoc; rw [hov, hoc]
  have hB : wireOf ((oc.val.drop ((recordRows MI s)[d.val]'hil).data.val).take
      ((recordRows MI s)[d.val]'hil).data_len.val) = t.flat := by
    rw [wireOf_seg, ← hov, hrow.flat, hyt]
    simp [Dns.flatRData]
  have htl : t.flat.length = ((recordRows MI s)[d.val]'hil).data_len.val := by
    rw [← hB, wireOf_length, List.length_take, List.length_drop]
    have := hrow.data; have := hI.good.sizes.octets
    have : (octetsOf MI s).length = oc.val.length := by rw [hov, wireOf_length]
    omega
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun _ => I1.head _ _ _, fun _ _ impossible => by cases impossible⟩
  rename_i hg3
  have hi3le : i3.val ≤ 255 := by
    simp only [responder.names.NAME_MAX, gt_iff_lt, not_lt] at hg3; scalar_tac
  obtain ⟨Ls1, hLs1⟩ := stageLen_of MI hlaw s1
  obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    constructor
    · intro impossible
      cases impossible
    · intro _ _ impossible
      cases impossible
  rename_i nm
  obtain ⟨t2, st2, i', hs2, hst2, hl2, hnm, hrp2, hi'v, hfit2, hi'le, hP2⟩ :=
    stage_again_prefix MI hlaw s1 rp1 at_ pre st1 hst1 h2
  obtain ⟨hm2, -, -⟩ := stage_again_moves MI hlaw s1 rp1 at_ pre rp1.staged.val le_rfl Ls1 hLs1 h2
  have I2 := inv_staged hlaw I1 (stage_again_shape MI hlaw s1 rp1 at_ pre h2) hm2
    (fun a ha st h' => by rw [hst1, ok.injEq] at h'; subst h'; rw [hrp2]; exact hi'le)
  subst hs2 hrp2 hnm
  obtain ⟨⟨o3, s3, rp3⟩, h3, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  have hoc2 : MI.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref
      ({ s1 with arenas := { s1.arenas with stage := t2 } } : responder.Server M Z R B O S X).arenas.octets =
      ok oc := hoc
  obtain ⟨t3, st3, hs3, hst3, hl3, hc3⟩ := stage_octets_prefix MI hlaw _ _ _ _ st2 hst2
    (by rw [hl2]; exact hi'le) oc hoc2 h3
  have hm3 := (stage_octets_moves MI hlaw _ { rp1 with staged := i' } _ _ i'.val le_rfl _
    (hm2.keeps.stageLen hLs1 hlaw) h3).1
  rcases hc3 with ⟨ho3, hrp3, -⟩ | ⟨ho3, hfit3, hroom3, i'', hi''v, hrp3, hP3⟩
  · subst ho3
    simp [core.option.Option.is_none] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    constructor
    · intro impossible
      cases impossible
    · intro _ _ impossible
      cases impossible
  subst ho3
  simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte] at h
  have I3 := inv_restage hlaw I2 t3 i'' (by rw [← hrp3]; exact hs3 ▸ hm3) (fun st h' => by
    rw [hst2, ok.injEq] at h'; subst h'; rw [hi''v]; exact hroom3)
  subst hs3 hrp3
  obtain ⟨e4, he4, h⟩ := bind_eq_ok h
  obtain ⟨e5, he5, h⟩ := bind_eq_ok h
  obtain ⟨e6, he6, h⟩ := bind_eq_ok h
  obtain ⟨⟨r4, s4, rp4⟩, h4, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  have he4v := DnsResponderStore.add_val he4
  have he5v := DnsResponderStore.add_val he5
  have he6v := DnsResponderStore.add_val he6
  -- the staged octets
  obtain ⟨-, -, L1, ⟨st1', rows1, hst1', -, hstg1, -⟩, -⟩ := I1
  rw [hst1, ok.injEq] at hst1'; subst hst1'
  have hP1l : (st1.val.take rp1.staged.val).length = rp1.staged.val := by
    simp only [List.length_take, Slice.length] at hstg1 ⊢; omega
  set SA := (st1.val.drop at_.val).take pre.val with hAdef
  set SB := (oc.val.drop ((recordRows MI s)[d.val]'hil).data.val).take
    ((recordRows MI s)[d.val]'hil).data_len.val with hBdef
  have hP : st3.val.take i''.val = st1.val.take rp1.staged.val ++ (SA ++ SB) := by
    rw [hP3, hP2, List.append_assoc]
  set m' : Dns.Name := n0.take i1.val ++ t with hm'
  have hm'flat : m'.flat = wireOf (SA ++ SB) := by
    rw [hm', flat_append, wireOf_append, hA, hB]
  have hm'len : m'.flat.length = i3.val := by
    rw [hm'flat, wireOf_length, List.length_append, hAdef, hBdef, ← wireOf_length, hA, ← wireOf_length (List.take _ _), hB,
      htl, ← hpre_len, hi3v]
  have hm'v : m'.Valid := by
    refine valid_append (fun l hl => hn0v.1 l (List.mem_of_mem_take hl)) htv.1 (by rw [← hm', hm'len]; exact hi3le)
  have hatm : Dns.Wire.At (wireOf (st3.val.take i''.val)) rp1.staged.val m'.flat := by
    rw [hP, hm'flat]
    have := at_mid (st1.val.take rp1.staged.val) (SA ++ SB) []
    rwa [List.append_nil, hP1l] at this
  have hp13 : st1.val.take rp1.staged.val <+: st3.val.take i''.val := by rw [hP]; exact List.prefix_append _ _
  have hi''v' : i''.val = rp1.staged.val + i3.val := by simp only at hi''v; rw [hi''v, hi'v, hi3v]; omega
  let x : Dns.RR := ⟨n0, fin16 responder.store.CNAME, fin16 ((recordRows MI s)[d.val]'hil).«class»,
    fin32 ((recordRows MI s)[d.val]'hil).ttl, .cname m'⟩
  have hx : ∀ st : Slice U8, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t3 = ok st →
      RowFlat (st.val.take i''.val)
        { «name» := { wire := { start := at_, «end» := e4 } }, kind := responder.store.CNAME,
          «class» := ((recordRows MI s)[d.val]'hil).«class», ttl := ((recordRows MI s)[d.val]'hil).ttl,
          data := { start := rp1.staged, «end» := e6 } } x := by
    intro st h'
    rw [hst3, ok.injEq] at h'; subst h'
    refine ⟨by rw [DnsResponderStore.CNAME_val]; decide, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, hn0v, ?_⟩
    · show e4.val = at_.val + n0.flat.length; rw [he4v, hn0l]
    · show Dns.Wire.At _ at_.val n0.flat; exact at_prefix hp13 (hn0at st1 hst1)
    · show e6.val = rp1.staged.val + (Dns.flatRData (.cname m')).length
      show e6.val = rp1.staged.val + m'.flat.length
      rw [he6v, he5v, hm'len, hi3v]; omega
    · show Dns.Wire.At _ rp1.staged.val (Dns.flatRData (.cname m')); exact hatm
    · show e6.val ≤ (st3.val.take i''.val).length
      rw [hP, List.length_append, hP1l, ← wireOf_length (SA ++ SB), ← hm'flat, hm'len, he6v, he5v, hi3v]; omega
    · show Dns.Wire.RData.Fits (Dns.rdataFormat (fin16 responder.store.CNAME).val _) (.cname m')
      rw [DnsResponderStore.fin16_val, DnsResponderStore.CNAME_val, rdataFormat_cname]; exact hm'v
  have g3 := I3.good
  have d3 := I3.data
  obtain ⟨-, -, L3, hb3, hf3, ho3⟩ := I3
  obtain ⟨e1, -, -, -, hpush⟩ := push_built MI hlaw _ _ L3 .Answer _ x hb3 ho3 hx h4
  have hm4 := push_moves MI hlaw _ _ .Answer _ 0 (Nat.zero_le _) h4
  obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
  split at h
  swap
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨_, rfl⟩ := from_residual_err hr2
    constructor
    · intro impossible
      cases impossible
    · intro _ _ impossible
      cases impossible
  obtain ⟨g4, d4⟩ := keeps_good MI hm4.keeps g3
  have hfx : FromZones held x := by
    obtain ⟨-, hcl, htt⟩ := DnsResponderStore.rrOf_fields hrow.rr
    refine Or.inr (Or.inr ⟨y, hyh, hy39, ?_, ?_, ?_, m', rfl, hm'v⟩)
    · show (fin16 responder.store.CNAME).val = 5
      rw [DnsResponderStore.fin16_val, DnsResponderStore.CNAME_val]
    · show fin16 _ = y.rclass; rw [hcl]
    · show fin32 _ = y.ttlRaw; rw [htt]
  have hs4 : s4.arenas.stage = t3 := by
    obtain ⟨-, rows3, -, hrows3, -⟩ := hb3
    obtain ⟨t4, rfl, -⟩ := push_spec MI hlaw _ _ .Answer _ rows3 hrows3 h4
    rfl
  have answerInv : Inv MI config held .Answer s4 rp4 :=
    ⟨g4, by rw [d4, d3], _, hpush (branch_cont hcf1),
      allFrom_add hf3 hfx (by simp [rank]), open_add _ ho3⟩
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun _ => answerInv, fun _ _ impossible => by cases impossible⟩
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨fun h => (by cases h), fun a l hal => ?_⟩
    simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
    obtain ⟨rfl, rfl⟩ := hal
    refine ⟨answerInv,
      m', hm'v, hm'len.symm, fun st h' => ?_⟩
    rw [hs4, hst3, ok.injEq] at h'; subst h'
    rw [e1]; exact hatm

theorem dname_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (d at_ len : Usize) (hd : d.val < s.records_len.val)
    (hdk : ∀ hj : d.val < (recordRows MI s).length, ((recordRows MI s)[d.val]'hj).kind = responder.store.DNAME)
    (hn : NameIn MI s rp at_ len) {r s' rp'}
    (h : responder.resolve.Server.dname MI s rp d at_ len = ok (r, s', rp')) :
    StepOk MI config held s' rp' r := by
  obtain ⟨done, next⟩ := dname_answer_inv MI hlaw hI d at_ len hd hdk hn h
  exact ⟨fun complete => (done complete).mono (by simp [rank]), next⟩

/-! ## One name -/

theorem best_zone_lt (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (x : Slice U8) (a : Usize) (cls : U16) (b : Usize)
    (h : responder.store.Server.best_zone MI s x a cls = ok (some b)) : b.val < s.zones_len.val := by
  have hg' := hg.toW MI none
  obtain ⟨hb, -⟩ := DnsResponderStore.best_zone_spec MI hlaw hg' x a cls _ none 0#usize 0#usize _ le_rfl
    (fun _ h => by cases h) h b rfl
  rw [DnsResponderStore.zoneRows_length MI hg'] at hb; exact hb

private theorem ds_zone_loop_lt (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (best : Usize) (hb : best.val < s.zones_len.val)
    (a : Usize) (stage : Slice U8) (cls : U16) (outer z : Usize) (fuel : Nat)
    (hbound : s.zones_len.val ≤ outer.val + fuel)
    (h : responder.resolve.Server.ds_zone_loop MI s.zones_len s.records_len s.blocked_len
      s.octets_len s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
      s.arenas.stage s.arenas.sections s.scratch best a stage cls outer = ok z) :
    z.val < s.zones_len.val := by
  induction fuel generalizing outer with
  | zero =>
    have hstop : ¬ outer < s.zones_len := by simp only [UScalar.lt_equiv]; omega
    rw [responder.resolve.Server.ds_zone_loop.eq_1] at h
    simp only [hstop, ↓reduceIte, ok.injEq] at h
    exact h ▸ hb
  | succ fuel ih =>
    rw [responder.resolve.Server.ds_zone_loop.eq_1] at h
    by_cases hlt : outer < s.zones_len
    · have hlt' : outer.val < s.zones_len.val := by simpa only [UScalar.lt_equiv] using hlt
      let loop := responder.resolve.Server.ds_zone_loop MI s.zones_len s.records_len s.blocked_len
        s.octets_len s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
        s.arenas.stage s.arenas.sections s.scratch best a stage cls
      obtain ⟨next, hn, hnext⟩ := DnsResponderStore.next_ok loop outer
        (DnsResponderStore.records_room hlt')
      have hcontinue : (do let i ← outer + 1#usize; loop i) = ok z → z.val < s.zones_len.val := by
        rw [hnext]
        exact ih next (by omega)
      simp only [hlt, ↓reduceIte] at h
      split at h
      · obtain ⟨zone, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨cut, -, h⟩ := bind_eq_ok h
          cases cut with
          | none => exact hcontinue h
          | some i =>
            obtain ⟨owns, -, h⟩ := bind_eq_ok h
            split at h
            · rw [ok.injEq] at h
              exact h ▸ hlt'
            · exact hcontinue h
        · exact hcontinue h
      · exact hcontinue h
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      exact h ▸ hb

theorem ds_zone_lt (MI : responder.Memory M Z R B O S X)
    {s : responder.Server M Z R B O S X} (best : Usize) (hb : best.val < s.zones_len.val)
    (qtype : U16) (a : Usize) (z : Usize)
    (h : responder.resolve.Server.ds_zone MI s best qtype a = ok z) : z.val < s.zones_len.val := by
  unfold responder.resolve.Server.ds_zone at h
  split at h
  · rw [ok.injEq] at h
    exact h ▸ hb
  · obtain ⟨stage, -, h⟩ := bind_eq_ok h
    obtain ⟨zone, -, h⟩ := bind_eq_ok h
    obtain ⟨octets, -, h⟩ := bind_eq_ok h
    obtain ⟨same, -, h⟩ := bind_eq_ok h
    split at h
    · exact ds_zone_loop_lt MI s best hb a stage zone.class 0#usize z s.zones_len.val (by omega) h
    · rw [ok.injEq] at h
      exact h ▸ hb

theorem NameIn.head {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {a l : Usize} (h : NameIn MI s rp a l) (c : U16) (aa b : Bool) :
    NameIn MI s { rp with rcode := c, aa := aa, blocked := b } a l := h

/-- One name of the answer (RFC 1034 4.3.2 steps 2 and 3) keeps the
invariant. -/
theorem one_name_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (at_ len : Usize) (hn : NameIn MI s rp at_ len) (first : Bool) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (r, s', rp')) :
    StepOk MI config held s' rp' r := by
  unfold responder.resolve.Server.one_name at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact stepOk_done MI (Inv.head hI responder.write.SERVFAIL rp.aa rp.blocked)
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  obtain ⟨zone, hzone, h⟩ := bind_eq_ok h
  obtain ⟨m, hmv, hml, hmat⟩ := hn
  obtain ⟨rest, hrest⟩ := drop_of_at (hmat st hst)
  split at h
  · split at h
    · obtain ⟨⟨s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      unfold responder.resolve.Server.outside at h1
      obtain ⟨st1, -, h1⟩ := bind_eq_ok h1
      obtain ⟨b1, -, h1⟩ := bind_eq_ok h1
      split at h1
      · simp only [ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact stepOk_done MI (hI.head _ rp.aa true)
      · simp only [ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact stepOk_done MI (hI.head _ rp.aa rp.blocked)
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact stepOk_done MI hI
  rename_i best
  have hbz := best_zone_lt MI hlaw hI.good st at_ _ best hzone
  obtain ⟨z, hz, h⟩ := bind_eq_ok h
  have hzl := ds_zone_lt MI best hbz _ _ z hz
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  have hn : NameIn MI s rp at_ len := ⟨m, hmv, hml, hmat⟩
  have hb1 : ∀ (b1 : Bool), Inv MI config held .Answer s { rp with aa := b1 } := fun b1 =>
    hI.head rp.rcode b1 rp.blocked
  split at h
  · obtain ⟨b1, -, h⟩ := bind_eq_ok h
    obtain ⟨b2, -, h⟩ := bind_eq_ok h
    split at h
    · exact node_inv MI hlaw (hb1 b1) z at_ len hzl (hn.head rp.rcode b1 rp.blocked) h
    · obtain ⟨b3, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨-, hn1⟩ := negative_inv MI hlaw (hb1 b1) (by simp [rank]) z hzl _ h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_done MI (hn1 (branch_cont hcf)).1
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_res MI config held _ _ hr2
      · obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
        split at h
        · exact absent_inv MI hlaw (hb1 b1) z at_ len hzl (hn.head rp.rcode b1 rp.blocked) ask h
        · rename_i d
          obtain ⟨hj, y, hdl, -, -, hk, -⟩ := dname_above_some MI hlaw hI.good z st at_ m rest hmv hrest d ho1
          exact dname_inv MI hlaw (hb1 b1) d at_ len hdl (fun hj' => hk) (hn.head rp.rcode b1 rp.blocked) h
  · obtain ⟨b1, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨b2, -, h⟩ := bind_eq_ok h
      exact node_inv MI hlaw (hb1 b2) z at_ len hzl (hn.head rp.rcode b2 rp.blocked) h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨-, -, -, hn1⟩ := referral_inv MI hlaw hI (by simp [rank]) z _ h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_done MI (hn1 (branch_cont hcf))
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_res MI config held _ _ hr2

/-! ## The lookup -/

theorem follow_loop_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (ask : responder.Ask) (turns : Usize) :
    ∀ m (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ len : Usize) (first : Bool)
      (turn : Usize) r s' rp', turns.val - turn.val ≤ m → Inv MI config held .Answer s rp →
      NameIn MI s rp at_ len →
      responder.resolve.Server.follow_loop MI s rp ask at_ len first turns turn = ok (r, s', rp') →
      r = .Ok .Done → Inv MI config held .Extra s' rp' := by
  intro m
  induction m with
  | zero =>
    intro s rp at_ len first turn r s' rp' hn hI hat h hr
    rw [responder.resolve.Server.follow_loop] at h
    simp only [lt_false (by omega : turns.val ≤ turn.val), ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    cases hr
  | succ m ih =>
    intro s rp at_ len first turn r s' rp' hn hI hat h hr
    rw [responder.resolve.Server.follow_loop] at h
    split at h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have hs1 := one_name_inv MI hlaw hI at_ len hat first ask h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rename_i val
        have hr1 := branch_cont hcf
        split at h
        · rename_i nx nl
          obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
          have := add_one_val ht1
          obtain ⟨I1, hn1⟩ := hs1.2 nx nl hr1
          exact ih s1 rp1 nx nl false t1 r s' rp' (by omega) I1 hn1 h hr
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact hs1.1 hr1
        · rename_i ma ml
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          cases hr
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨e, rfl⟩ := from_residual_err hr2
        cases hr
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      cases hr

/-- A reply with no record yet stands for no RR. -/
theorem built_empty (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (st : Slice U8)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (rows : Slice fictionet_proto_dns.dns_message.Record)
    (hrows : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows)
    (hstg : rp.staged.val ≤ st.length) (h1 : 1 ≤ rows.length)
    (hA : rp.answers.val = 0) (hN : rp.authorities.val = 0) (hG : rp.glue.val = 0) (hE : rp.extra.val = 0) :
    Built MI s rp Secs.empty := by
  have := optN_le rp
  refine ⟨st, rows, hst, hrows, hstg, by simp [Secs.empty, hA], by simp [Secs.empty, hN],
    by simp [Secs.empty, hG], by simp [Secs.empty, hE], by omega, ?_, ?_, ?_, ?_⟩ <;>
    simp [Secs.empty, hA, hN, hG, hE, List.slice]

/-- The shared invariant of the zone lookup: when `Server::follow` completes
an answer from a reply with no record yet whose question's name is staged at
the stage's front, the store invariant still holds and the reply's rows
stand for RRs (`Built`) each from the zones held (`FromZones`): a held RR
with a followed name as owner, a held SOA with the negative TTL, or a CNAME
made from a held DNAME. -/
theorem follow_from_zones (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (rp : responder.write.Reply) (ask : responder.Ask)
    (hb : Built MI s rp Secs.empty) (hq : NameIn MI s rp 0#usize rp.qname_len)
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.resolve.Server.follow MI s rp ask = ok (.Ok .Done, s', rp')) :
    DnsResponderStore.StoreGood MI config s' ∧ (dataOf MI s').held = (dataOf MI s).held ∧
      ∃ L, Built MI s' rp' L ∧ AllFrom (dataOf MI s).held L := by
  unfold responder.resolve.Server.follow at h
  obtain ⟨sec, -, h⟩ := bind_eq_ok h
  obtain ⟨turns, -, h⟩ := bind_eq_ok h
  have I0 : Inv MI config (dataOf MI s).held .Answer s rp :=
    ⟨hg, rfl, Secs.empty, hb, ⟨fun x hx => by simp [Secs.all, Secs.empty] at hx, fun x hx => by simp [Secs.empty] at hx⟩, ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨g, d, L, hb', hf, -⟩ := follow_loop_inv MI hlaw ask turns _ s rp 0#usize rp.qname_len true 0#usize _ s' rp'
    le_rfl I0 hq h rfl
  exact ⟨g, d, L, hb', hf⟩

end DnsResponderLookupBuilt

#print axioms DnsResponderLookupBuilt.follow_from_zones
