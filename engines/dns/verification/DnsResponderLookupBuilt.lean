import DnsResponderLookup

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
  (∃ a ∈ held, a.type.val = Dns.RRType.soa ∧ x = { a with ttlRaw := x.ttlRaw }) ∨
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

/-- Every RR of the reply comes from the RRs `held`. -/
def AllFrom (held : List Dns.RR) (L : Secs) : Prop := ∀ x ∈ L.all, FromZones held x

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
    (h : AllFrom held L) (hx : FromZones held x) : AllFrom held (L.add p x) := by
  intro y hy
  rcases (all_add L p x y).mp hy with hy | rfl
  · exact h y hy
  · exact hx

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

/-- `add` keeps the invariant, the record added at the end of `part`. -/
theorem add_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (part : responder.resolve.Part) (hph : rank ph ≤ rank part) (i : Usize)
    (owner : responder.resolve.Owner) (m : Dns.Name) (hi : i.val < s.records_len.val)
    (hown : ∀ a l, owner = .Staged a l → m.Valid ∧ l.val = m.flat.length ∧
      ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        Dns.Wire.At (wireOf (st.val.take rp.staged.val)) a.val m.flat)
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
  refine ⟨⟨hg', by rw [hd', hd], _, hb', allFrom_add hf ?_, open_add _ (open_mono ho hph)⟩,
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
  intro y hy
  simp only [Secs.all, List.mem_append, List.mem_singleton] at hy
  rcases hy with ((hy | hy | rfl) | hy) | hy
  · exact h y (by simp [Secs.all, hy])
  · exact h y (by simp [Secs.all, hy])
  · exact hx
  · exact h y (by simp [Secs.all, hy])
  · exact h y (by simp [Secs.all, hy])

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
  obtain ⟨row, -, h⟩ := bind_eq_ok h
  obtain ⟨oc, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨mn, -, h⟩ := bind_eq_ok h
  obtain ⟨cl, -, h⟩ := bind_eq_ok h
  obtain ⟨ttl, -, h⟩ := bind_eq_ok h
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
    · intro x hx; exact hf x (by simpa [Secs.all] using hx)
    · rw [hd] at hyh
      exact Or.inr (Or.inl ⟨y, hyh, hty, rfl⟩)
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
      obtain ⟨row, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨st, -, h⟩ := bind_eq_ok h
        obtain ⟨b, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨b1, -, h⟩ := bind_eq_ok h
          obtain ⟨b2, -, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨hm1, e1, e2, e3, hadd⟩ := add_inv MI hlaw hI part hph i .Own [] hi (fun a l h => by cases h) h1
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
            (fun a l h => by cases h) h1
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

end DnsResponderLookupBuilt
