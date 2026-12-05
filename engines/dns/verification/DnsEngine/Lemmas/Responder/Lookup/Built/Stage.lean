import DnsEngine.Lemmas.Responder.Lookup.Frame.Follow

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
structure BuiltAt (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (L : Secs)
    (st : Slice U8) (rows : Slice fictionet_proto_dns.dns_message.Record) : Prop where
  stage_ref : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st
  sections_ref : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows
  staged_le : rp.staged.val ≤ st.length
  answers_len : L.an.length = rp.answers.val
  authorities_len : L.ns.length = rp.authorities.val
  glue_len : L.gl.length = rp.glue.val
  extra_len : L.ex.length = rp.extra.val
  sections_fit : rp.answers.val + rp.authorities.val + optN rp + rp.glue.val + rp.extra.val ≤ rows.length
  answers_flat : List.Forall₂ (RowFlat (st.val.take rp.staged.val)) (rows.val.slice 0 rp.answers.val) L.an
  authorities_flat : List.Forall₂ (RowFlat (st.val.take rp.staged.val))
    (rows.val.slice rp.answers.val (rp.answers.val + rp.authorities.val)) L.ns
  glue_flat : List.Forall₂ (RowFlat (st.val.take rp.staged.val))
    (rows.val.slice (rp.answers.val + rp.authorities.val + optN rp)
      (rp.answers.val + rp.authorities.val + optN rp + rp.glue.val)) L.gl
  extra_flat : List.Forall₂ (RowFlat (st.val.take rp.staged.val))
    (rows.val.slice (rp.answers.val + rp.authorities.val + optN rp + rp.glue.val)
      (rp.answers.val + rp.authorities.val + optN rp + rp.glue.val + rp.extra.val)) L.ex

def Built (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (L : Secs) : Prop :=
  ∃ st rows, BuiltAt MI s rp L st rows

theorem Built.withHead {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} {L : Secs} (hb : Built MI s rp L)
    (hs : rp'.staged = rp.staged) (ha : rp'.answers = rp.answers)
    (hn : rp'.authorities = rp.authorities) (ho : rp'.opt = rp.opt)
    (hg : rp'.glue = rp.glue) (he : rp'.extra = rp.extra) :
    Built MI s rp' L := by
  obtain ⟨st, rows, hba⟩ := hb
  have hop : optN rp' = optN rp := by simp [optN, ho]
  exact ⟨st, rows, {
    stage_ref := hba.stage_ref, sections_ref := hba.sections_ref,
    staged_le := hs ▸ hba.staged_le, answers_len := ha ▸ hba.answers_len,
    authorities_len := hn ▸ hba.authorities_len, glue_len := hg ▸ hba.glue_len,
    extra_len := he ▸ hba.extra_len,
    sections_fit := by rw [ha, hn, hop, hg, he]; exact hba.sections_fit,
    answers_flat := by rw [hs, ha]; exact hba.answers_flat,
    authorities_flat := by rw [hs, ha, hn]; exact hba.authorities_flat,
    glue_flat := by rw [hs, ha, hn, hop, hg]; exact hba.glue_flat,
    extra_flat := by rw [hs, ha, hn, hop, hg, he]; exact hba.extra_flat }⟩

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
  obtain ⟨out, back, hm, _hr7⟩ := hlaw.stage s.arenas.stage; obtain ⟨hr, hback⟩ := _hr7
  rw [hst, ok.injEq] at hr; subst hr
  obtain ⟨b, out1, hc, _hr6⟩ := DnsResponderEcho.copy_spec x st fr len rp.staged
    (slice_len_le st) (slice_len_le x)
  obtain ⟨hiff, hb1, hb0⟩ := _hr6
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
    exact ⟨back st, st, rfl, ⟨hback st rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩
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
    refine ⟨back out1, out1, rfl, ⟨hback out1 hl1, hl1, Or.inr ⟨rfl, hfit.1, hfit.2, ⟨i, hiv, rfl, ?_⟩⟩⟩⟩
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
  obtain ⟨rows', back, hm, _hr5⟩ := hlaw.sections s.arenas.sections; obtain ⟨hr, hback⟩ := _hr5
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
      exact ⟨t2, rfl, Or.inr ⟨rfl, i4, DnsResponderStore.add_val hi4, ⟨rfl, hpos, hcnt, ⟨n, hnv, hrows'⟩⟩⟩⟩
  · simp only [hbt, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨t2, rfl, Or.inl ⟨⟨(), rfl⟩, rfl⟩⟩

theorem optN_bump (part : responder.resolve.Part) (rp : responder.write.Reply) (i : Usize) :
    optN (bump part rp i) = optN rp := by cases part <;> rfl

theorem staged_bump (part : responder.resolve.Part) (rp : responder.write.Reply) (i : Usize) :
    (bump part rp i).staged = rp.staged := by cases part <;> rfl

/-- The rows of a reply after the record `rec`, standing for `x`, is put in
row `posOf part`. -/
structure BuiltSet (P : List Std.U8) (rows : Slice fictionet_proto_dns.dns_message.Record)
    (rp' : responder.write.Reply) (L' : Secs) (rows' : List fictionet_proto_dns.dns_message.Record) : Prop where
  answers_len : L'.an.length = rp'.answers.val
  authorities_len : L'.ns.length = rp'.authorities.val
  glue_len : L'.gl.length = rp'.glue.val
  extra_len : L'.ex.length = rp'.extra.val
  sections_fit : rp'.answers.val + rp'.authorities.val + optN rp' + rp'.glue.val + rp'.extra.val ≤ rows.length
  answers_flat : List.Forall₂ (RowFlat P) (rows'.slice 0 rp'.answers.val) L'.an
  authorities_flat : List.Forall₂ (RowFlat P)
    (rows'.slice rp'.answers.val (rp'.answers.val + rp'.authorities.val)) L'.ns
  glue_flat : List.Forall₂ (RowFlat P)
    (rows'.slice (rp'.answers.val + rp'.authorities.val + optN rp')
      (rp'.answers.val + rp'.authorities.val + optN rp' + rp'.glue.val)) L'.gl
  extra_flat : List.Forall₂ (RowFlat P)
    (rows'.slice (rp'.answers.val + rp'.authorities.val + optN rp' + rp'.glue.val)
      (rp'.answers.val + rp'.authorities.val + optN rp' + rp'.glue.val + rp'.extra.val)) L'.ex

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
    BuiltSet P rows (bump part rp i) (L.add part x) (rows.val.set n.val rec) := by
  have hrl : rows.length = rows.val.length := rfl
  let rp' := bump part rp i
  let L' := L.add part x
  let rows' := rows.val.set n.val rec
  change BuiltSet P rows rp' L' rows'
  have ho : optN rp' = optN rp := optN_bump part rp i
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
    rw [hn0] at hN; rw [hg0] at hG; rw [he0] at hE
    simp only [List.length_nil] at hN hG hE
    refine {
      answers_len := by rw [e5, e1]; simp; omega
      authorities_len := by rw [e6, e2, hn0]; simp; omega
      glue_len := by rw [e7, e3, hg0]; simp; omega
      extra_len := by rw [e8, e4, he0]; simp; omega
      sections_fit := by rw [ho, e1, e2, e3, e4]; omega
      answers_flat := by
        rw [e5, e1]; simp only [rows']
        rw [hi, hn, slice_set_end _ 0 _ _ (by omega) (by omega)]
        exact forall₂_snoc fA hx
      authorities_flat := by rw [e6, e1, e2, hn0]; simp [List.slice, ← hN]
      glue_flat := by rw [e7, ho, e1, e2, e3, hg0]; simp [List.slice, ← hG]
      extra_flat := by rw [e8, ho, e1, e2, e3, e4, he0]; simp [List.slice, ← hE] }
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
    rw [hg0] at hG; rw [he0] at hE
    simp only [List.length_nil] at hG hE
    refine {
      answers_len := by rw [e5, e1]; omega
      authorities_len := by rw [e6, e2]; simp; omega
      glue_len := by rw [e7, e3, hg0]; simp; omega
      extra_len := by rw [e8, e4, he0]; simp; omega
      sections_fit := by rw [ho, e1, e2, e3, e4]; omega
      answers_flat := by
        rw [e5, e1]; simp only [rows']; rw [slice_set_before _ _ _ _ (by omega)]; exact fA
      authorities_flat := by
        rw [e6, e1, e2]; simp only [rows']
        have e : rp.answers.val + i.val = n.val + 1 := by omega
        rw [e, slice_set_end _ _ _ _ (by omega : rp.answers.val ≤ n.val) (by omega)]
        rw [show n.val = rp.answers.val + rp.authorities.val by omega]
        exact forall₂_snoc fN hx
      glue_flat := by rw [e7, ho, e1, e2, e3, hg0]; simp [List.slice, ← hG]
      extra_flat := by rw [e8, ho, e1, e2, e3, e4, he0]; simp [List.slice, ← hE] }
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
    rw [he0] at hE
    simp only [List.length_nil] at hE
    refine {
      answers_len := by rw [e5, e1]; omega
      authorities_len := by rw [e6, e2]; omega
      glue_len := by rw [e7, e3]; simp; omega
      extra_len := by rw [e8, e4, he0]; simp; omega
      sections_fit := by rw [ho, e1, e2, e3, e4]; omega
      answers_flat := by
        rw [e5, e1]; simp only [rows']; rw [slice_set_before _ _ _ _ (by omega)]; exact fA
      authorities_flat := by
        rw [e6, e1, e2]; simp only [rows']; rw [slice_set_mid _ _ _ _ _ (by omega)]; exact fN
      glue_flat := by
        rw [e7, ho, e1, e2, e3]; simp only [rows']
        have e : rp.answers.val + rp.authorities.val + optN rp + i.val = n.val + 1 := by omega
        rw [e, slice_set_end _ _ _ _ (by omega : rp.answers.val + rp.authorities.val + optN rp ≤ n.val)
          (by omega)]
        rw [show n.val = rp.answers.val + rp.authorities.val + optN rp + rp.glue.val by omega]
        exact forall₂_snoc fG hx
      extra_flat := by rw [e8, ho, e1, e2, e3, e4, he0]; simp [List.slice, ← hE] }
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
    refine {
      answers_len := by rw [e5, e1]; omega
      authorities_len := by rw [e6, e2]; omega
      glue_len := by rw [e7, e3]; omega
      extra_len := by rw [e8, e4]; simp; omega
      sections_fit := by rw [ho, e1, e2, e3, e4]; omega
      answers_flat := by
        rw [e5, e1]; simp only [rows']; rw [slice_set_before _ _ _ _ (by omega)]; exact fA
      authorities_flat := by
        rw [e6, e1, e2]; simp only [rows']; rw [slice_set_mid _ _ _ _ _ (by omega)]; exact fN
      glue_flat := by
        rw [e7, ho, e1, e2, e3]; simp only [rows']; rw [slice_set_mid _ _ _ _ _ (by omega)]; exact fG
      extra_flat := by
        rw [e8, ho, e1, e2, e3, e4]; simp only [rows']
        have e : rp.answers.val + rp.authorities.val + optN rp + rp.glue.val + i.val = n.val + 1 := by omega
        rw [e, slice_set_end _ _ _ _
          (by omega : rp.answers.val + rp.authorities.val + optN rp + rp.glue.val ≤ n.val) (by omega)]
        rw [show n.val = rp.answers.val + rp.authorities.val + optN rp + rp.glue.val + rp.extra.val by omega]
        exact forall₂_snoc fE hx }

/-- `push` puts the record `rec`, which stands for `x`, at the end of the
section `part`, when the sections after it are empty; or it ends with
`Full`. -/
structure PushBuilt (MI : responder.Memory M Z R B O S X)
    (s' : responder.Server M Z R B O S X) (rp rp' : responder.write.Reply) (L : Secs)
    (part : responder.resolve.Part) (x : Dns.RR)
    (r : core.result.Result Unit responder.resolve.Full) : Prop where
  staged : rp'.staged = rp.staged
  rcode : rp'.rcode = rp.rcode
  aa : rp'.aa = rp.aa
  blocked : rp'.blocked = rp.blocked
  built_ok : r = .Ok () → Built MI s' rp' (L.add part x)

theorem push_built (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (L : Secs)
    (part : responder.resolve.Part) (rec : fictionet_proto_dns.dns_message.Record) (x : Dns.RR)
    (hb : Built MI s rp L) (hopen : L.Open part)
    (hx : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      RowFlat (st.val.take rp.staged.val) rec x)
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.push MI s rp part rec = ok (r, s', rp')) :
    PushBuilt MI s' rp rp' L part x r := by
  obtain ⟨st, rows, _hba⟩ := hb
  have hst := _hba.stage_ref; have hrows := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
  have hN := _hba.authorities_len; have hG := _hba.glue_len; have hE := _hba.extra_len; have hcnt := _hba.sections_fit
  have fA := _hba.answers_flat; have fN := _hba.authorities_flat; have fG := _hba.glue_flat; have fE := _hba.extra_flat
  obtain ⟨t2, rfl, hcase⟩ := push_spec MI hlaw s rp part rec rows hrows h
  rcases hcase with ⟨⟨e, rfl⟩, rfl⟩ | ⟨rfl, i, hi, ⟨rfl, hpos, hcnt', ⟨n, hn, hrows'⟩⟩⟩
  · exact {
      staged := rfl, rcode := rfl, aa := rfl, blocked := rfl, built_ok := fun hr => by cases hr }
  have hfl : ∀ q : responder.write.Reply, (bump part rp i).rcode = rp.rcode ∧ (bump part rp i).aa = rp.aa ∧
      (bump part rp i).blocked = rp.blocked := fun _ => by cases part <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hfl rp
  refine {
    staged := staged_bump part rp i, rcode := h1, aa := h2, blocked := h3, built_ok := fun _ => ?_ }
  have _hbs := built_set (st.val.take rp.staged.val) rows rp L part rec x n i
    hA hN hG hE fA fN fG fE hopen (hx st hst) hn hi hcnt'
  have hv' : (rows.set n rec).val = rows.val.set n.val rec := by simp [Slice.set, Slice.setAtNat]
  have hl' : (rows.set n rec).length = rows.length := by simp [Slice.set, Slice.setAtNat, Slice.length]
  refine ⟨st, rows.set n rec, {
    stage_ref := hst, sections_ref := hrows', staged_le := by rw [staged_bump]; exact hstg,
    answers_len := _hbs.answers_len, authorities_len := _hbs.authorities_len,
    glue_len := _hbs.glue_len, extra_len := _hbs.extra_len,
    sections_fit := by rw [hl']; exact _hbs.sections_fit,
    answers_flat := by simp only [hv', staged_bump]; exact _hbs.answers_flat,
    authorities_flat := by simp only [hv', staged_bump]; exact _hbs.authorities_flat,
    glue_flat := by simp only [hv', staged_bump]; exact _hbs.glue_flat,
    extra_flat := by simp only [hv', staged_bump]; exact _hbs.extra_flat }⟩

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
  exact {
    not_opt := by rw [hk]; exact hrow.kind.ne_opt
    type_eq := by show y.type.val = rec.kind.val; rw [hty, hk]; rfl
    class_eq := by show y.rclass.val = rec.class.val; rw [hcl, hc]; rfl
    ttl_eq := by show y.ttlRaw.val = rec.ttl.val; rw [htt, ht]; rfl
    name_end := by show rec.name.wire.end.val = rec.name.wire.start.val + m.flat.length; omega
    name_at := by
      show Dns.Wire.At _ rec.name.wire.start.val m.flat
      rw [hns]; exact at_prefix (List.prefix_append P D) hat
    data_end := by show rec.data.end.val = rec.data.start.val + (Dns.flatRData y.rdata).length; omega
    data_at := by
      show Dns.Wire.At _ rec.data.start.val (Dns.flatRData y.rdata)
      rw [hds]
      have := at_mid P D []
      rw [List.append_nil, hD, hrow.flat] at this
      exact this
    data_le := by show rec.data.end.val ≤ (P ++ D).length; simp only [List.length_append]; omega
    name_valid := hm
    rdata_fits := hfits.2.2.1
  }

/-- More octets staged keep every row written in full. -/
theorem built_grow (MI : responder.Memory M Z R B O S X) {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L) (t : S) (st st' : Slice U8)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (ht : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st') (hl : st'.length = st.length)
    (i : Usize) (Q : List Std.U8) (hQ : st'.val.take i.val = st.val.take rp.staged.val ++ Q)
    (hi : i.val ≤ st.length) :
    Built MI { s with arenas := { s.arenas with stage := t } } { rp with staged := i } L := by
  obtain ⟨st0, rows, _hba⟩ := hb
  have hst0 := _hba.stage_ref; have hrows := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
  have hN := _hba.authorities_len; have hG := _hba.glue_len; have hE := _hba.extra_len; have hcnt := _hba.sections_fit
  have fA := _hba.answers_flat; have fN := _hba.authorities_flat; have fG := _hba.glue_flat; have fE := _hba.extra_flat
  rw [hst, ok.injEq] at hst0; subst hst0
  have hp : st.val.take rp.staged.val <+: st'.val.take i.val := by rw [hQ]; exact List.prefix_append _ _
  exact ⟨st', rows, {
    stage_ref := ht, sections_ref := hrows, staged_le := by rw [hl]; exact hi,
    answers_len := hA, authorities_len := hN, glue_len := hG, extra_len := hE,
    sections_fit := hcnt, answers_flat := forall₂_prefix hp fA, authorities_flat := forall₂_prefix hp fN,
    glue_flat := forall₂_prefix hp fG, extra_flat := forall₂_prefix hp fE }⟩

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
  obtain ⟨st, rows, _hba⟩ := hb
  have hst := _hba.stage_ref; have hrows := _hba.sections_ref; have hstg := _hba.staged_le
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
    have _hpb := push_built MI hlaw s2 rp2 L part rec x hb2 hopen hx2 h3
    have e1 := _hpb.staged; have e2 := _hpb.rcode; have e3 := _hpb.aa; have e4 := _hpb.blocked; have hpush := _hpb.built_ok
    obtain ⟨cf, hcf, hres⟩ := bind_eq_ok hres
    split at hres
    · rw [ok.injEq] at hres; subst hres
      have hr3 := branch_cont hcf
      refine ⟨e2, e3, e4, fun d hd => ?_⟩
      simp only [core.result.Result.Ok.injEq] at hd; subst hd
      refine ⟨hil, y, hrow.rr, ⟨hxe ▸ hpush hr3, by rw [e1]; exact hdl, fun st' h' => ?_⟩⟩
      have hs3 : s3.arenas.stage = s2.arenas.stage := by
        obtain ⟨_, rows0, _hba2⟩ := hb2
        have hrows0 := _hba2.sections_ref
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
    obtain ⟨t1, st1, hs1, _hr3⟩ := stage_octets_prefix MI hlaw s rp _ _ st hst hstg oc hoc' h1
    obtain ⟨ht1, hl1, hc1⟩ := _hr3
    subst hs1
    rcases hc1 with ⟨ho1, hrp1, -⟩ | ⟨ho1, hfit1, hroom1, ⟨i1, hi1, hrp1, hP1⟩⟩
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
    obtain ⟨t2, st2, hs2, _hr2⟩ := stage_octets_prefix MI hlaw
      { s with arenas := { s.arenas with stage := t1 } } { rp with staged := i1 } _ _ st1 ht1
      (by rw [hl1, hi1]; exact hroom1) oc hoc' h2
    obtain ⟨ht2, hl2, hc2⟩ := _hr2
    subst hs2
    rcases hc2 with ⟨ho2, hrp2, -⟩ | ⟨ho2, hfit2, hroom2, ⟨i2, hi2, hrp2, hP2⟩⟩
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
      obtain ⟨-, -, -, hown_slice⟩ := hrow.owner
      rw [List.append_nil, hseg, hown_slice, hstl] at this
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
      ({ responder.write.EMPTY with
         «name».wire.start := rp.staged, «name».wire.«end» := e1,
         kind := ((recordRows MI s)[i.val]'hil).kind,
         «class» := ((recordRows MI s)[i.val]'hil).«class»,
         ttl := ((recordRows MI s)[i.val]'hil).ttl, data.start := i1, data.«end» := e2 })
      rfl rfl rfl rfl (by show e1.val = _; rw [he1v, hrow.owner.2.1]) (by show i1.val = _; rw [hlen1])
      (by show e2.val = _; rw [he2v, hlen1])
    exact finish _ _ y _ _ _ _ st2 hb2 ht2 hP hlen1.symm (by rw [hseg, ← hoD]) hx rfl
      (by show i1.val + _ = i2.val; rw [hi2]) h3 h
  | Staged a l =>
    obtain ⟨hmv, hml, hmat⟩ := hown a l rfl
    obtain ⟨e1, he1, h⟩ := bind_eq_ok h
    obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    obtain ⟨t2, st2, hs2, _hr1⟩ := stage_octets_prefix MI hlaw s rp _ _ st hst hstg oc hoc' h2
    obtain ⟨ht2, hl2, hc2⟩ := _hr1
    subst hs2
    rcases hc2 with ⟨ho2, hrp2, -⟩ | ⟨ho2, hfit2, hroom2, ⟨i2, hi2, hrp2, hP2⟩⟩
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
      ({ responder.write.EMPTY with
         «name».wire.start := a, «name».wire.«end» := e1,
         kind := ((recordRows MI s)[i.val]'hil).kind,
         «class» := ((recordRows MI s)[i.val]'hil).«class»,
         ttl := ((recordRows MI s)[i.val]'hil).ttl, data.start := rp.staged, data.«end» := e2 })
      rfl rfl rfl rfl (by show e1.val = _; rw [he1v, hml]) (by show rp.staged.val = _; rw [hstl])
      (by show e2.val = _; rw [he2v, hstl])
    exact finish _ _ _ _ _ _ _ st2 hb2 ht2 hP2 hstl.symm (by rw [hseg, ← hoD]) hx rfl
      (by show rp.staged.val + _ = i2.val; rw [hi2]) h3 h


end DnsResponderLookupBuilt
