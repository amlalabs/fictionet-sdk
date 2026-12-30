import DnsEngine.Lemmas.Responder.FrameDef
import DnsEngine.Lemmas.Responder.Finish.Stage
import DnsEngine.Effect.Responder.Write.Row
import DnsEngine.Effect.Responder.Write.SectionSize
import DnsEngine.Effect.Responder.Write.EmitTruncated
import DnsEngine.Effect.Responder.Write.Finish
import DnsEngine.Lemmas.Responder.Error.Message
import DnsEngine.Lemmas.Responder.Names.Limit

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsResponderError

namespace DnsResponderFinish
variable {M Z R B O S X : Type}

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem usize_add_eq (a b c : Std.Usize) (h : a.val + b.val = c.val) :
    a + b = ok c := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rw [hz, this]


/-! ## A staged reply -/

/-- The stage's first `n` octets as a slice. -/
def bytesOf (st : Slice Std.U8) (n : Nat) : Slice Std.U8 :=
  Slice.from (st.val.take n) (by have := st.property; simp)

@[simp] theorem bytesOf_val (st : Slice Std.U8) (n : Nat) : (bytesOf st n).val = st.val.take n := by
  simp [bytesOf]

/-- A reply staged for the spec reply `DnsResponderTrunc.reply _ qs an ns oo ar`:
the question (the stage's first octets) and the rows of the answer, authority
and additional records stand for `qs`, `an`, `ns`, OPT and `ar`, written in
full in the stage's first `staged` octets. -/
structure StagedAt (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (qs : List Dns.Question) (an ns : List Dns.RR)
    (oo : Option Dns.Opt) (ar : List Dns.RR)
    (st : Slice U8) (rows : Slice fictionet_proto_dns.dns_message.Record) : Prop where
  stage_ref : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st
  sections_ref : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows
  staged_le : rp.staged.val ≤ st.length
  stage_max : st.length + 65600 ≤ Usize.max
  answers_len : an.length = rp.answers.val
  authorities_len : ns.length = rp.authorities.val
  additional_len : ar.length = rp.glue.val + rp.extra.val
  opt_eq : oo.isSome = rp.opt
  sections_fit : rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0) + rp.glue.val + rp.extra.val ≤
    rows.length
  question_mean : QuestionsMean (bytesOf st rp.staged.val) rp qs
  question_len : (qs.flatMap Dns.Encode.question).length = (if rp.echo then rp.qname_len.val + 4 else 0)
  answers_flat : List.Forall₂ (RowFlat (st.val.take rp.staged.val)) (rows.val.slice 0 rp.answers.val) an
  authorities_flat : List.Forall₂ (RowFlat (st.val.take rp.staged.val))
    (rows.val.slice rp.answers.val (rp.answers.val + rp.authorities.val)) ns
  opt_row : ∀ o, oo = some o → ∃ h : rp.answers.val + rp.authorities.val < rows.val.length,
    DnsEncAccept.AMean (bytesOf st rp.staged.val) (rows.val[rp.answers.val + rp.authorities.val]'h)
      (.opt o) ∧
    recSize (rows.val[rp.answers.val + rp.authorities.val]'h) =
      (Dns.Encode.additional (.opt o)).length
  additional_flat : List.Forall₂ (RowFlat (st.val.take rp.staged.val))
    (rows.val.slice (rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0))
      (rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0) + rp.glue.val + rp.extra.val))
    ar

def Staged (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (qs : List Dns.Question) (an ns : List Dns.RR)
    (oo : Option Dns.Opt) (ar : List Dns.RR) : Prop :=
  ∃ st rows, StagedAt MI s rp qs an ns oo ar st rows

theorem forall₂_length {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : l₁.length = l₂.length := h.length_eq

theorem sizeSum_split (rows : List fictionet_proto_dns.dns_message.Record) (a b c : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) :
    sizeSum rows a c = sizeSum rows a b + sizeSum rows b c := by
  unfold sizeSum List.slice
  have : (rows.drop a).take (c - a) = (rows.drop a).take (b - a) ++ (rows.drop b).take (c - b) := by
    rw [show c - a = (b - a) + (c - b) by omega, List.take_add, List.drop_drop,
      show a + (b - a) = b by omega]
  rw [this, List.map_append, List.sum_append]

theorem slice_append {α : Type} (l : List α) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    l.slice a c = l.slice a b ++ l.slice b c := by
  unfold List.slice
  rw [show c - a = (b - a) + (c - b) by omega, List.take_add, List.drop_drop,
    show a + (b - a) = b by omega]

theorem forall₂_split {α β : Type} {R : α → β → Prop} :
    ∀ (A B : List α) (xs ys : List β), A.length = xs.length →
      List.Forall₂ R (A ++ B) (xs ++ ys) → List.Forall₂ R A xs ∧ List.Forall₂ R B ys := by
  intro A
  induction A with
  | nil =>
    intro B xs ys h hf
    cases xs with
    | nil => exact ⟨List.Forall₂.nil, by simpa using hf⟩
    | cons _ _ => simp at h
  | cons a A ih =>
    intro B xs ys h hf
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [List.cons_append, List.forall₂_cons] at hf
      obtain ⟨hr, hrest⟩ := hf
      obtain ⟨h1, h2⟩ := ih B xs ys (by simpa using h) hrest
      exact ⟨List.Forall₂.cons hr h1, h2⟩

theorem sizeSum_flat (bytes : List Std.U8) (rows : List fictionet_proto_dns.dns_message.Record)
    (a b : Nat) (xs : List Dns.RR) (h : List.Forall₂ (RowFlat bytes) (rows.slice a b) xs) :
    sizeSum rows a b = (xs.flatMap Dns.Encode.rr).length := by
  unfold sizeSum
  exact sum_flat bytes _ _ h

/-- A staged question's name is far from the end of the address space. -/
private theorem qname_fits {st : Slice Std.U8} {rp : responder.write.Reply} {qs : List Dns.Question}
    (hq : QuestionsMean (bytesOf st rp.staged.val) rp qs) (hmax : st.length + 65600 ≤ Usize.max)
    (he : rp.echo = true) : rp.qname_len.val + 16 ≤ Usize.max := by
  simp only [QuestionsMean, he, ↓reduceIte] at hq
  obtain ⟨x, -, hqm⟩ := hq
  have h1 := hqm.1
  have h2 : (bytesOf st rp.staged.val).length ≤ st.length := by
    simp only [Slice.length, bytesOf_val, List.length_take]; omega
  omega

/-- The sizes `finish` computes for a staged reply: the header and question,
the full reply, and the reply without the other additional addresses, are
the encodings' lengths. -/
structure TailSizesOut (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (H : Dns.Header) (qs : List Dns.Question) (an ns : List Dns.RR)
    (oo : Option Dns.Opt) (glue extra : List Dns.RR) : Type where
  head_len : Std.Usize
  total_recs : Std.Usize
  full_sec : Std.Usize
  req_recs : Std.Usize
  part_sec : Std.Usize
  head_ok : responder.write.Server.head_size MI s rp = ok head_len
  recs_ok : responder.write.Reply.records rp = ok total_recs
  full_sec_ok : responder.write.Server.section_size MI s rp 0#usize total_recs = ok full_sec
  full_len_eq : min Usize.max (head_len.val + full_sec.val) =
    min Usize.max (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo (glue ++ extra))).length
  req_sub_ok : total_recs - rp.extra = ok req_recs
  part_sec_ok : responder.write.Server.section_size MI s rp 0#usize req_recs = ok part_sec
  part_len_eq : min Usize.max (head_len.val + part_sec.val) =
    min Usize.max (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo glue)).length
  total_val : total_recs.val = rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0) + rp.glue.val +
    rp.extra.val
  req_val : req_recs.val = rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0) + rp.glue.val

theorem tail_sizes (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (H : Dns.Header) (qs : List Dns.Question) (an ns : List Dns.RR)
    (oo : Option Dns.Opt) (glue extra : List Dns.RR)
    (hs : Staged MI s rp qs an ns oo (glue ++ extra))
    (hgl : glue.length = rp.glue.val) (hex : extra.length = rp.extra.val) :
    Nonempty (TailSizesOut MI s rp H qs an ns oo glue extra) := by
  obtain ⟨st, rows, hsa⟩ := hs
  have hst := hsa.stage_ref; have hrows := hsa.sections_ref; have hstg := hsa.staged_le
  have hmax := hsa.stage_max; have han := hsa.answers_len; have hns := hsa.authorities_len
  have har := hsa.additional_len; have hoo := hsa.opt_eq; have hcnt := hsa.sections_fit
  have hq := hsa.question_mean; have hql := hsa.question_len; have hA := hsa.answers_flat
  have hN := hsa.authorities_flat; have hO := hsa.opt_row; have hR := hsa.additional_flat
  have hlen := message_length H qs an ns oo (glue ++ extra)
  have hlenp := message_length H qs an ns oo glue
  simp only [List.flatMap_append, List.length_append] at hlen
  obtain ⟨h, hh, hhv⟩ := head_size_spec MI s rp (qname_fits hq hmax)
  obtain ⟨rc, hrc, hrcv⟩ := records_spec rp (by
    have := rows.property; simp only [Slice.length] at hcnt; omega)
  set b := rp.answers.val + rp.authorities.val with hb
  set o1 := (if rp.opt then 1 else 0) with ho1
  -- the four parts of the rows
  have hsA := sizeSum_flat _ rows.val 0 rp.answers.val an hA
  have hsN := sizeSum_flat _ rows.val rp.answers.val b ns hN
  have hRs : rows.val.slice (b + o1) (b + o1 + rp.glue.val + rp.extra.val) =
      rows.val.slice (b + o1) (b + o1 + rp.glue.val) ++
        rows.val.slice (b + o1 + rp.glue.val) (b + o1 + rp.glue.val + rp.extra.val) :=
    slice_append _ _ _ _ (by omega) (by omega)
  rw [hRs] at hR
  have hRl : (rows.val.slice (b + o1) (b + o1 + rp.glue.val)).length = glue.length := by
    rw [List.slice_length]; simp [Slice.length] at hcnt; omega
  obtain ⟨hG, hE⟩ := forall₂_split _ _ glue extra hRl hR
  have hsG := sizeSum_flat _ rows.val _ _ glue hG
  have hsE := sizeSum_flat _ rows.val _ _ extra hE
  have hsO : sizeSum rows.val b (b + o1) = ((addsOf oo).flatMap Dns.Encode.additional).length := by
    cases hopt : rp.opt with
    | false =>
      have : oo = none := by cases oo <;> simp_all
      subst this
      simp [ho1, hopt, sizeSum_nil, addsOf]
    | true =>
      obtain ⟨o, rfl⟩ : ∃ o, oo = some o := by cases oo <;> simp_all
      obtain ⟨hlt, -, hsz⟩ := hO o rfl
      simp only [ho1, hopt, ↓reduceIte]
      rw [sizeSum_step _ _ _ (by omega) (by omega), sizeSum_nil, hsz]
      simp [addsOf]
  have hrcl : rc.val ≤ rows.length := by rw [hrcv]; exact hcnt
  have htot : sizeSum rows.val 0 rc.val =
      (an.flatMap Dns.Encode.rr).length + (ns.flatMap Dns.Encode.rr).length +
        ((addsOf oo).flatMap Dns.Encode.additional).length + (glue.flatMap Dns.Encode.rr).length +
        (extra.flatMap Dns.Encode.rr).length := by
    rw [hrcv, sizeSum_split _ 0 rp.answers.val _ (by omega) (by omega),
      sizeSum_split _ rp.answers.val b _ (by omega) (by omega),
      sizeSum_split _ b (b + o1) _ (by omega) (by omega),
      sizeSum_split _ (b + o1) (b + o1 + rp.glue.val) _ (by omega) (by omega),
      hsA, hsN, hsO, hsG, hsE]
    omega
  obtain ⟨v1, hw1, hv1v⟩ := size_walk_spec MI s rows hrows rc hrcl _ 0#usize 0#usize rfl
    (by simp)
  have hv1 := (DnsEffect.Responder.Write.section_size_effect MI s rp 0#usize rc v1).mpr hw1
  obtain ⟨req, hreq, hreqv⟩ := ok_of_spec (UScalar.sub_spec (x := rc) (y := rp.extra) (by
    rw [hrcv]; omega))
  have hreqv' : req.val = b + o1 + rp.glue.val := by rw [hreqv.1, hrcv]; omega
  have hpart : sizeSum rows.val 0 req.val =
      (an.flatMap Dns.Encode.rr).length + (ns.flatMap Dns.Encode.rr).length +
        ((addsOf oo).flatMap Dns.Encode.additional).length + (glue.flatMap Dns.Encode.rr).length := by
    rw [hreqv', sizeSum_split _ 0 rp.answers.val _ (by omega) (by omega),
      sizeSum_split _ rp.answers.val b _ (by omega) (by omega),
      sizeSum_split _ b (b + o1) _ (by omega) (by omega), hsA, hsN, hsO, hsG]
    omega
  obtain ⟨v2, hw2, hv2v⟩ := size_walk_spec MI s rows hrows req (by omega) _ 0#usize 0#usize rfl
    (by simp)
  have hv2 := (DnsEffect.Responder.Write.section_size_effect MI s rp 0#usize req v2).mpr hw2
  refine ⟨{
    head_len := h, total_recs := rc, full_sec := v1, req_recs := req, part_sec := v2,
    head_ok := hh, recs_ok := hrc, full_sec_ok := hv1, full_len_eq := ?_,
    req_sub_ok := hreq, part_sec_ok := hv2, part_len_eq := ?_,
    total_val := hrcv, req_val := by rw [hreqv'] }⟩
  · simp only [show (0#usize : Std.Usize).val = 0 from rfl] at hv1v
    rw [hhv, hv1v, htot, hlen, hql]; omega
  · simp only [show (0#usize : Std.Usize).val = 0 from rfl] at hv2v
    rw [hhv, hv2v, hpart, hlenp, hql]; omega

theorem forall₂_take {α β : Type} {R : α → β → Prop} :
    ∀ (A : List α) (xs : List β) (n : Nat), List.Forall₂ R A xs →
      List.Forall₂ R (A.take n) (xs.take n) := by
  intro A xs n h
  induction h generalizing n with
  | nil => simp
  | cons hr _ ih =>
    cases n with
    | zero => simp
    | succ n => simp only [List.take_succ_cons]; exact List.Forall₂.cons hr (ih n)

/-- `emit` of a staged reply's question, answer and authority rows, OPT and
the first `ar'.length` additional rows (a prefix `ar'` of its additional
RRs), with TC clear: the encoding of that reply. -/
theorem emit_staged (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (rp : responder.write.Reply) (qs : List Dns.Question)
    (an ns : List Dns.RR) (oo : Option Dns.Opt) (ar ar' : List Dns.RR) (count size : Std.Usize)
    (hs : Staged MI s rp qs an ns oo ar) (hpre : ar' <+: ar)
    (hcount : count.val = rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0) + ar'.length)
    (hfits : Dns.Wire.MessageFits (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns oo ar') ∧
      Dns.SenderRules (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns oo ar'))
    (out : Slice Std.U8)
    (hout : (Dns.Encode.message (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns oo ar')).length ≤ out.length)
    (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ n sc' out', responder.write.Server.emit MI s Q rp false count size out =
        ok (.Reply n, { s with scratch := sc' }, out') ∧
      n.val = (Dns.Encode.message (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
        Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns oo ar')).length ∧
      (out'.val.map (fun x : Std.U8 => UInt8.ofBitVec x.bv)).take n.val =
        Dns.Encode.message (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
          Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns oo ar') ∧
      out'.length = out.length := by
  obtain ⟨st, rows, hsa⟩ := hs
  have hst := hsa.stage_ref; have hrows := hsa.sections_ref; have hstg := hsa.staged_le
  have hmax := hsa.stage_max; have han := hsa.answers_len; have hns := hsa.authorities_len
  have har := hsa.additional_len; have hoo := hsa.opt_eq; have hcnt := hsa.sections_fit
  have hq := hsa.question_mean; have hA := hsa.answers_flat
  have hN := hsa.authorities_flat; have hO := hsa.opt_row; have hR := hsa.additional_flat
  obtain ⟨tail, rfl⟩ := hpre
  have hR' : List.Forall₂ (RowFlat (st.val.take rp.staged.val))
      (rows.val.slice ((rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0))) ((rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0)) + ar'.length)) ar' := by
    have hsl : rows.val.slice ((rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0))) ((rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0)) + ar'.length) =
        (rows.val.slice ((rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0))) ((rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0)) + rp.glue.val + rp.extra.val)).take ar'.length := by
      unfold List.slice; rw [List.take_take]; congr 1; simp at har; omega
    rw [hsl]
    have := forall₂_take _ _ ar'.length hR
    simpa using this
  have hrmean : ∀ (A : List fictionet_proto_dns.dns_message.Record) (xs : List Dns.RR),
      List.Forall₂ (RowFlat (st.val.take rp.staged.val)) A xs →
      List.Forall₂ (DnsEncAccept.RMean (bytesOf st rp.staged.val)) A xs := by
    intro A xs h
    exact h.imp (fun r x hx => rMean_of_flat _ r x (by simpa using hx))
  have hamean : ∀ (A : List fictionet_proto_dns.dns_message.Record) (xs : List Dns.RR),
      List.Forall₂ (RowFlat (st.val.take rp.staged.val)) A xs →
      List.Forall₂ (DnsEncAccept.AMean (bytesOf st rp.staged.val)) A (xs.map .rr) := by
    intro A xs h
    induction h with
    | nil => exact List.Forall₂.nil
    | cons hx _ ih =>
      exact List.Forall₂.cons ⟨hx.not_opt, rMean_of_flat _ _ _ (by simpa using hx)⟩ ih
  have hD : List.Forall₂ (DnsEncAccept.AMean (bytesOf st rp.staged.val))
      (rows.val.slice (rp.answers.val + rp.authorities.val) count.val) (addsOf oo ++ ar'.map .rr) := by
    rw [hcount]
    cases hopt : rp.opt with
    | false =>
      have hoo' : oo = none := by cases oo <;> simp_all
      subst hoo'
      simp only [hopt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hR' ⊢
      simpa [addsOf] using hamean _ _ hR'
    | true =>
      obtain ⟨o, rfl⟩ : ∃ o, oo = some o := by cases oo <;> simp_all
      obtain ⟨hlt, hom, -⟩ := hO o rfl
      simp only [hopt, ↓reduceIte] at hR' ⊢
      rw [slice_cons_at _ (rp.answers.val + rp.authorities.val) (rp.answers.val + rp.authorities.val + 1 + ar'.length) (by omega) (by
        simp only [Slice.length, hopt, ↓reduceIte] at hcnt; simp at har; omega)]
      exact List.Forall₂.cons hom (hamean _ _ hR')
  have hcnt' : count.val ≤ rows.length := by rw [hcount]; simp at har; omega
  exact emit_gen MI s Q rp false count size out st rows (bytesOf st rp.staged.val) _ hst hstg hmax hrows hcnt'
    (by rw [hcount]; omega) (by simp) rfl hq (hrmean _ _ hA) (hrmean _ _ hN) hD hfits hout hout'

/-- RFC 6891 7: `emit_truncated` of a staged reply writes the header with TC
set, the question and OPT, and nothing else. -/
structure EmitTruncOut (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (rp : responder.write.Reply) (qs : List Dns.Question)
    (oo : Option Dns.Opt) (out : Slice Std.U8) : Type where
  len : Std.Usize
  sections : X
  scratch : fictionet_proto_dns.dns_message.Scratch
  out' : Slice Std.U8
  ok_eq : responder.write.Server.emit_truncated MI s Q rp out =
    ok (.Reply len, { s with arenas := { s.arenas with sections := sections }, scratch := scratch }, out')
  sections_keep : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows →
    ∃ rows', MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref sections = ok rows' ∧
      rows'.length = rows.length
  len_val : len.val = (Dns.Encode.message (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
    Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true))) qs [] [] oo [])).length
  bytes_eq : (out'.val.map (fun x : Std.U8 => UInt8.ofBitVec x.bv)).take len.val =
    Dns.Encode.message (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true))) qs [] [] oo [])
  out_len : out'.length = out.length

theorem emit_trunc (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (rp : responder.write.Reply) (qs : List Dns.Question)
    (an ns : List Dns.RR) (oo : Option Dns.Opt) (ar : List Dns.RR)
    (hlaw : DnsResponderArena.Lawful MI.coreconvertAsRefSelf_SectionsSliceRecordInst
      MI.coreconvertAsMutSelf_SectionsSliceRecordInst)
    (hs : Staged MI s rp qs an ns oo ar)
    (hrows1 : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows →
      1 ≤ rows.length)
    (hfits : Dns.Wire.MessageFits (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true))) qs [] [] oo []) ∧
      Dns.SenderRules (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true))) qs [] [] oo []))
    (out : Slice Std.U8)
    (hout : (Dns.Encode.message (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true))) qs [] [] oo [])).length ≤ out.length)
    (hout' : out.length + 65600 ≤ Usize.max) :
    Nonempty (EmitTruncOut MI s Q rp qs oo out) := by
  obtain ⟨st, rows, hsa⟩ := hs
  have hst := hsa.stage_ref; have hrows := hsa.sections_ref; have hstg := hsa.staged_le
  have hmax := hsa.stage_max; have han := hsa.answers_len; have hns := hsa.authorities_len
  have har := hsa.additional_len; have hoo := hsa.opt_eq; have hcnt := hsa.sections_fit
  have hq := hsa.question_mean; have hO := hsa.opt_row
  have h1 := hrows1 rows hrows
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.add_spec (x := rp.answers) (y := rp.authorities)
    (by scalar_tac))
  have hbv' : b.val = rp.answers.val + rp.authorities.val := by simpa using hbv
  -- the row at the OPT's place
  obtain ⟨opt, hopt⟩ : ∃ opt, responder.write.Server.row MI s b = ok opt ∧
      (rp.opt = true → ∃ h : rp.answers.val + rp.authorities.val < rows.val.length,
        opt = rows.val[rp.answers.val + rp.authorities.val]'h) := by
    by_cases hl : b.val < rows.length
    · refine ⟨_, row_spec MI s rows hrows b hl, fun _ => ⟨by simpa [hbv', Slice.length] using hl, ?_⟩⟩
      simp [hbv']
    · refine ⟨fictionet_proto_dns.dns_message.Record.EMPTY, ?_, fun ho => ?_⟩
      · exact DnsEffect.Responder.Write.row_of_ge MI hrows (by omega)
      · exfalso; simp only [ho, ↓reduceIte, Slice.length] at hcnt
        simp [Slice.length] at hl; omega
  obtain ⟨hrow, hrowv⟩ := hopt
  obtain ⟨t, hput, ht⟩ := put_gen MI s 0#usize opt rows hlaw hrows (by
    simp only [Slice.length] at h1 ⊢; simp; omega)
  set rz : responder.write.Reply :=
    { rp with answers := 0#usize, authorities := 0#usize, glue := 0#usize, extra := 0#usize } with hrz
  obtain ⟨i, hi, hiv⟩ := records_spec rz (by simp [hrz]; split <;> scalar_tac)
  have hiv' : i.val = (if rp.opt then 1 else 0) := by rw [hiv]; simp [hrz]
  have hD : List.Forall₂ (DnsEncAccept.AMean (bytesOf st rz.staged.val))
      ((rows.set 0#usize opt).val.slice (rz.answers.val + rz.authorities.val) i.val) (addsOf oo ++
        ([] : List Dns.RR).map .rr) := by
    simp only [hrz, hiv', show (0#usize : Std.Usize).val = 0 from rfl, Nat.add_zero, List.map_nil,
      List.append_nil, Slice.set_val_eq]
    cases ho : rp.opt with
    | false =>
      have : oo = none := by cases oo <;> simp_all
      subst this
      simp [addsOf, List.slice]
    | true =>
      obtain ⟨o, rfl⟩ : ∃ o, oo = some o := by cases oo <;> simp_all
      obtain ⟨hlt, hom, -⟩ := hO o rfl
      obtain ⟨hlt', hoptv⟩ := hrowv ho
      have h0 : 0 < rows.val.length := by simp only [Slice.length] at h1; omega
      simp only [↓reduceIte, addsOf]
      rw [slice_cons_at _ 0 1 (by omega) (by simp; omega)]
      simp only [List.getElem_set_self, List.slice, Nat.sub_self, List.take_zero]
      rw [hoptv]
      exact List.Forall₂.cons hom List.Forall₂.nil
  obtain ⟨head, hhead, -⟩ := head_size_spec MI { s with arenas := { s.arenas with sections := t } } rz
    (qname_fits hq hmax)
  have hi1 : i.val ≤ (rows.set 0#usize opt).length := by rw [hiv']; simp; split <;> omega
  obtain ⟨size, hwalk, -⟩ := size_walk_spec MI { s with arenas := { s.arenas with sections := t } } _
    ht i hi1 _ 0#usize 0#usize rfl (by simp)
  have hsize := (DnsEffect.Responder.Write.section_size_effect MI _ rz 0#usize i size).mpr hwalk
  have hmini := emit_gen MI { s with arenas := { s.arenas with sections := t } } Q rz true i
    (core.num.Usize.saturating_add head size) out st
    (rows.set 0#usize opt) (bytesOf st rz.staged.val)
    (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true))) qs [] [] oo [])
    hst (by simpa [hrz] using hstg) hmax ht hi1
    (by simp [hrz]) (by simp [hrz]) (by simp [hrz, DnsResponderTrunc.reply])
    (by simp only [DnsResponderTrunc.reply]; simpa [QuestionsMean, QMeanAt, hrz] using hq)
    (by simp [hrz, DnsResponderTrunc.reply, List.slice])
    (by simp [hrz, DnsResponderTrunc.reply, List.slice]) hD hfits hout hout'
  obtain ⟨n, sc', out', _hr21⟩ := hmini; obtain ⟨hem, hn, htake, hol⟩ := _hr21
  refine ⟨{
    len := n, sections := t, scratch := sc', out' := out',
    ok_eq := ?_,
    sections_keep := fun rs hr => ⟨_, ht, by rw [hrows, ok.injEq] at hr; subst hr; simp⟩,
    len_val := hn, bytes_eq := htake, out_len := hol }⟩
  simp only [hrz] at hi hhead hsize hem
  exact (DnsEffect.Responder.Write.emit_truncated_effect MI _ _ _ _ _ _ _).mpr
    (.emitted hbv' hrow hput hi hhead hsize hem)

/-! ## `finish` -/

/-- What `finish` wrote: a reply of `len` octets at the front of `out'` that
is the encoding of `m`. -/
def Wrote (len : Std.Usize) (out' : Slice Std.U8) (m : Dns.Message) : Prop :=
  len.val = (Dns.Encode.message m).length ∧
  (out'.val.map (fun x : Std.U8 => UInt8.ofBitVec x.bv)).take len.val = Dns.Encode.message m

/-- The three replies `finish` may send, for the channel size `room`: the
full reply when it fits; else the reply without the other additional
addresses when that fits; else the header with TC set, the question and OPT
(RFC 1035 4.2.1, RFC 2181 9, RFC 6891 7). -/
def SentOneOf (room : Nat) (len : Std.Usize) (out' : Slice Std.U8) (full part mini : Dns.Message) : Prop :=
  ((Dns.Encode.message full).length ≤ room ∧ Wrote len out' full) ∨
  (room < (Dns.Encode.message full).length ∧ (Dns.Encode.message part).length ≤ room ∧
    Wrote len out' part) ∨
  (room < (Dns.Encode.message full).length ∧ room < (Dns.Encode.message part).length ∧
    (Dns.Encode.message mini).length ≤ room ∧ Wrote len out' mini)

/-- What the part of `finish` after OPT does on a staged reply: the
channel size `room`, and the `Sized` tail sending one of `full`, `part`,
`mini` as `len` octets at the front of `out'`, changing only the frame. -/
structure FinishTailOut (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (rp : responder.write.Reply) (on : responder.Transport)
    (out : Slice Std.U8) (full part mini : Dns.Message) : Type where
  room : Std.Usize
  len : Std.Usize
  server : responder.Server M Z R B O S X
  out' : Slice Std.U8
  limit : responder.write.limit on Q s.config.udp_payload s.config.udp_reply_bytes = ok room
  sized : DnsEffect.Responder.Write.Sized MI s Q rp room out (.Reply len) server out'
  frame : DnsResponderBare.Frame MI s server
  out_len : out'.length = out.length
  sent : SentOneOf room.val len out' full part mini

/-- A reply that fits the channel and `out` goes out whole, however long `out` is. -/
theorem sized_whole (MI : responder.Memory M Z R B O S X) {s : responder.Server M Z R B O S X}
    {Q : responder.read.Query} {rp : responder.write.Reply}
    {qs : List Dns.Question} {an ns : List Dns.RR} {oo : Option Dns.Opt} {glue extra : List Dns.RR}
    {room : Std.Usize} {out : Slice Std.U8} {full : Dns.Message}
    (isFull : full = DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns oo (glue ++ extra))
    (staged : Staged MI s rp qs an ns oo (glue ++ extra))
    (isGlue : glue.length = rp.glue.val) (isExtra : extra.length = rp.extra.val)
    (fits : Dns.Wire.MessageFits full) (rules : Dns.SenderRules full)
    (inRoom : (Dns.Encode.message full).length ≤ room.val)
    (inOut : (Dns.Encode.message full).length ≤ out.length) (outMax : out.length + 65600 ≤ Usize.max) :
    ∃ len scratch out', DnsEffect.Responder.Write.Sized MI s Q rp room out (.Reply len) { s with scratch } out' ∧
      out'.length = out.length ∧ Wrote len out' full := by
  subst isFull
  obtain ⟨sizes⟩ := tail_sizes MI s rp (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
    Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns oo glue extra staged isGlue isExtra
  obtain ⟨len, scratch, out', emitted, isLength, octets, keeps⟩ := emit_staged MI s Q rp qs an ns oo _ _ sizes.total_recs
    (core.num.Usize.saturating_add sizes.head_len sizes.full_sec) staged (List.prefix_refl _)
    (by rw [sizes.total_val, List.length_append]; omega) ⟨fits, rules⟩ out inOut outMax
  exact ⟨len, scratch, out', .whole ⟨sizes.head_ok, sizes.recs_ok, sizes.full_sec_ok⟩
    ((UScalar.le_equiv _ _).mpr (by rw [sat_val, sizes.full_len_eq]; omega)) emitted, keeps, isLength, octets⟩

/-- The part of `finish` after OPT is in place, from a staged reply. -/
theorem finish_tail (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (rp : responder.write.Reply) (on : responder.Transport)
    (qs : List Dns.Question) (an ns : List Dns.RR) (oo : Option Dns.Opt) (glue extra : List Dns.RR)
    (hlaw : DnsResponderArena.Lawful MI.coreconvertAsRefSelf_SectionsSliceRecordInst
      MI.coreconvertAsMutSelf_SectionsSliceRecordInst)
    (hs : Staged MI s rp qs an ns oo (glue ++ extra))
    (hrows1 : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows →
      1 ≤ rows.length)
    (hgl : glue.length = rp.glue.val) (hex : extra.length = rp.extra.val)
    (hfits : Dns.Wire.MessageFits (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns oo (glue ++ extra)))
    (hsend : Dns.SenderRules (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns oo (glue ++ extra)))
    (hrules : Dns.ResponseRRSetRules (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns oo (glue ++ extra)))
    (hmini : (Dns.Encode.message (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true))) qs [] [] oo [])).length ≤ 512)
    (out : Slice Std.U8) (hout : 65535 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max) :
    Nonempty (FinishTailOut MI s Q rp on out
          (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
            Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns oo (glue ++ extra))
          (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
            Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns oo glue)
          (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
            Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true))) qs [] [] oo [])) := by
  have hid : Q.id.val < 2 ^ 16 := by scalar_tac
  set H := Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++ Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))
    with hH
  have hHt : Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++ Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true)) =
      { H with tc := true } := header_tc _ _ _ _ hid
  have hHtc : H = { H with tc := H.tc } := by cases H; rfl
  obtain ⟨hFp, hSp, -, -⟩ := DnsResponderTrunc.sub_rules (DnsResponderTrunc.reply H qs an ns oo (glue ++ extra))
    H H qs an ns an ns oo (glue ++ extra) glue hHtc (List.Sublist.refl _) (List.Sublist.refl _)
    (List.prefix_append _ _) hfits hsend hrules
  obtain ⟨hFm, hSm, -, -⟩ := DnsResponderTrunc.sub_rules (DnsResponderTrunc.reply H qs an ns oo (glue ++ extra))
    H { H with tc := true } qs an ns [] [] oo (glue ++ extra) [] rfl (List.nil_sublist _)
    (List.nil_sublist _) List.nil_prefix hfits hsend hrules
  obtain ⟨room, hroom, hroomv⟩ :=
    DnsResponderError.limit_ge on Q s.config.udp_payload s.config.udp_reply_bytes
  have hroomle : room.val ≤ 65535 := by
    obtain ⟨l, hl, hlv⟩ :=
      DnsResponderNames.limit_rfc on Q s.config.udp_payload s.config.udp_reply_bytes
    rw [hroom, ok.injEq] at hl
    subst hl
    rw [hlv]
    have hudp : Dns.udpMaxPayload = 65527 := by unfold Dns.udpMaxPayload; norm_num
    have htcp : Dns.tcpMessageLimit = 65535 := by unfold Dns.tcpMessageLimit; norm_num
    cases on <;> cases Q.opt <;> simp [hudp, htcp]
  obtain ⟨_hts⟩ := tail_sizes MI s rp H qs an ns oo glue extra hs hgl hex
  let h := _hts.head_len; let rc := _hts.total_recs; let v1 := _hts.full_sec
  let req := _hts.req_recs; let v2 := _hts.part_sec
  have hh := _hts.head_ok; have hrc := _hts.recs_ok; have hv1 := _hts.full_sec_ok; have hfull := _hts.full_len_eq
  have hreq := _hts.req_sub_ok; have hv2 := _hts.part_sec_ok; have hpart := _hts.part_len_eq
  have hrcv := _hts.total_val; have hreqv := _hts.req_val
  have hM : 65536 ≤ Usize.max := by scalar_tac
  set full := core.num.Usize.saturating_add h v1 with hfl0
  have hfl : lift full = ok full := rfl
  have hflv' : full.val =
      min Usize.max (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo (glue ++ extra))).length := by
    rw [hfl0, sat_val, hfull]
  have hlenle : (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo glue)).length ≤
      (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo (glue ++ extra))).length := by
    rw [message_length, message_length]; simp only [List.flatMap_append, List.length_append]; omega
  have measured : DnsEffect.Responder.Write.Measured MI s rp h rc v1 :=
    { head := hh, records := hrc, size := hv1 }
  have hdrop : req.val + rp.extra.val = rc.val := by
    show _hts.req_recs.val + rp.extra.val = _hts.total_recs.val
    omega
  by_cases hfit : full ≤ room
  · have hfit' : (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo (glue ++ extra))).length ≤ room.val := by
      have h1 : full.val ≤ room.val := by scalar_tac
      rw [hflv'] at h1; omega
    obtain ⟨n, sc', out', sized, hol, wrote⟩ := sized_whole MI rfl hs hgl hex hfits hsend hfit'
      (hfit'.trans (hroomle.trans hout)) hout'
    exact ⟨{
      room := room, len := n, server := _, out' := out', limit := hroom, sized := sized,
      frame := ⟨_, _, sc', { eq := by rfl, stage := fun st h => ⟨st, h, rfl⟩, sections := fun rs h => ⟨rs, h, rfl⟩ }⟩,
      out_len := hol, sent := Or.inl ⟨hfit', wrote⟩ }⟩
  · have hbig : room.val < (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo (glue ++ extra))).length := by
      have h1 : room.val < full.val := by scalar_tac
      rw [hflv'] at h1; omega
    set part := core.num.Usize.saturating_add h v2 with hp0
    have hp : lift part = ok part := rfl
    have hpv' : part.val = min Usize.max (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo glue)).length := by
      rw [hp0, sat_val, hpart]
    by_cases hpfit : part ≤ room
    · have hpfit' : (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo glue)).length ≤ room.val := by
        have h1 : part.val ≤ room.val := by scalar_tac
        rw [hpv'] at h1; omega
      obtain ⟨n, sc', out', _hr19⟩ := emit_staged MI s Q rp qs an ns oo (glue ++ extra)
        glue req part hs (List.prefix_append _ _) (by rw [hreqv]; omega) ⟨hFp, hSp⟩ out
        (by have := hpfit'; rw [hH] at this; omega) hout'
      obtain ⟨hem, hn, htake, hol⟩ := _hr19
      exact ⟨{
        room := room, len := n, server := _, out' := out', limit := hroom,
        sized := .required measured hfit hdrop hv2 hpfit hem,
        frame := ⟨_, _, sc', { eq := by rfl, stage := fun st h => ⟨st, h, rfl⟩, sections := fun rs h => ⟨rs, h, rfl⟩ }⟩,
        out_len := hol, sent := Or.inr (Or.inl ⟨hbig, hpfit', hn, htake⟩) }⟩
    · have hpbig : room.val < (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo glue)).length := by
        have h1 : room.val < part.val := by scalar_tac
        rw [hpv'] at h1; omega
      obtain ⟨_het⟩ := emit_trunc MI s Q rp qs an ns oo (glue ++ extra)
        hlaw hs hrows1 (by rw [hHt]; exact ⟨hFm, hSm⟩) out (by omega) hout'
      let n := _het.len; let t := _het.sections; let sc' := _het.scratch; let out' := _het.out'
      have hem := _het.ok_eq; have hfr := _het.sections_keep; have hn := _het.len_val
      have htake := _het.bytes_eq; have hol := _het.out_len
      exact ⟨{
        room := room, len := n, server := _, out' := out', limit := hroom,
        sized := .truncated measured hfit hdrop hv2 hpfit hem,
        frame := ⟨_, t, sc', { eq := by rfl, stage := fun st h => ⟨st, h, rfl⟩, sections := hfr }⟩,
        out_len := hol, sent := Or.inr (Or.inr ⟨hbig, hpbig, by omega, ⟨hn, htake⟩⟩) }⟩

theorem slice_set_after {α : Type} (l : List α) (a b c : Nat) (x : α) (hab : a < b) :
    (l.set a x).slice b c = l.slice b c := by
  unfold List.slice
  rw [List.drop_set]
  simp [hab]

/-- The question staged in full at the stage's front stands for the
question (`DnsEncAccept.QMean`). -/
theorem qmean_of_flat (bytes : Slice Std.U8) (rp : responder.write.Reply) (qn : Dns.Name)
    (t c : Fin (2 ^ 16)) (hat : Dns.Wire.At (wireOf bytes.val) 0 qn.flat)
    (hl : rp.qname_len.val = qn.flat.length) (hv : qn.Valid) (ht : t.val = rp.qtype.val)
    (hc : c.val = rp.qclass.val) :
    QMeanAt bytes rp ⟨qn, t, c⟩ := by
  have hfl : 0 < qn.flat.length := by
    rw [Dns.Wire.length_flat]; unfold Dns.Name.wireLength
    induction qn <;> simp_all
  have hle := at_length hat hfl
  obtain ⟨tb, hd⟩ := Dns.Wire.decodeName_flat (wireOf bytes.val) [] hv hat (limit := rp.qname_len.val)
    (by omega)
  refine ⟨by simp [wireOf] at hle; simp [Slice.length]; omega, ⟨tb, ?_⟩, ht, hc⟩
  rw [spec_eq]
  simpa [hl] using hd

/-- A reply staged before `finish`: as `Staged`, with the question written in
full at the stage's front, room in the stage for OPT, and the OPT row's
place (when there is OPT) left for `finish` to fill. -/
structure PreStagedAt (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (qs : List Dns.Question) (an ns : List Dns.RR) (ar : List Dns.RR)
    (st : Slice U8) (rows : Slice fictionet_proto_dns.dns_message.Record) : Prop where
  stage_ref : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st
  sections_ref : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows
  staged_room : rp.staged.val + 7 ≤ st.length
  stage_max : st.length + 65600 ≤ Usize.max
  sections_pos : 1 ≤ rows.length
  answers_len : an.length = rp.answers.val
  authorities_len : ns.length = rp.authorities.val
  additional_len : ar.length = rp.glue.val + rp.extra.val
  sections_fit : rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0) + rp.glue.val + rp.extra.val ≤
    rows.length
  echo_true : rp.echo = true → ∃ qn t c, qs = [⟨qn, t, c⟩] ∧
    Dns.Wire.At (wireOf (st.val.take rp.staged.val)) 0 qn.flat ∧
    rp.qname_len.val = qn.flat.length ∧ qn.Valid ∧ t.val = rp.qtype.val ∧ c.val = rp.qclass.val
  echo_false : rp.echo = false → qs = []
  answers_flat : List.Forall₂ (RowFlat (st.val.take rp.staged.val)) (rows.val.slice 0 rp.answers.val) an
  authorities_flat : List.Forall₂ (RowFlat (st.val.take rp.staged.val))
    (rows.val.slice rp.answers.val (rp.answers.val + rp.authorities.val)) ns
  additional_flat : List.Forall₂ (RowFlat (st.val.take rp.staged.val))
    (rows.val.slice (rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0))
      (rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0) + rp.glue.val + rp.extra.val))
    ar

def PreStaged (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (qs : List Dns.Question) (an ns : List Dns.RR) (ar : List Dns.RR) :
    Prop :=
  ∃ st rows, PreStagedAt MI s rp qs an ns ar st rows

theorem question_parts (bytes : Slice Std.U8) (rp : responder.write.Reply) (qs : List Dns.Question)
    (he : rp.echo = true → ∃ qn t c, qs = [⟨qn, t, c⟩] ∧
      Dns.Wire.At (wireOf bytes.val) 0 qn.flat ∧
      rp.qname_len.val = qn.flat.length ∧ qn.Valid ∧ t.val = rp.qtype.val ∧ c.val = rp.qclass.val)
    (hn : rp.echo = false → qs = []) :
    QuestionsMean bytes rp qs ∧
      (qs.flatMap Dns.Encode.question).length = (if rp.echo then rp.qname_len.val + 4 else 0) := by
  cases hecho : rp.echo with
  | false =>
    rw [hn hecho]
    simp [QuestionsMean, hecho]
  | true =>
    obtain ⟨qn, t, c, _hr15⟩ := he hecho; obtain ⟨rfl, hat, hl, _hr16⟩ := _hr15
    obtain ⟨hv, ht, hc⟩ := _hr16
    refine ⟨?_, ?_⟩
    · simp only [QuestionsMean, hecho, ↓reduceIte]
      exact ⟨_, rfl, qmean_of_flat bytes rp qn t c hat hl hv ht hc⟩
    · simp [question_length, hl]

/-- Without OPT, a reply staged before `finish` is staged. -/
theorem staged_of_pre (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (qs : List Dns.Question) (an ns ar : List Dns.RR)
    (hp : PreStaged MI s rp qs an ns ar) (hopt : rp.opt = false) :
    Staged MI s rp qs an ns none ar := by
  obtain ⟨st, rows, hpa⟩ := hp
  obtain ⟨hq, hql⟩ := question_parts (bytesOf st rp.staged.val) rp qs (by simpa using hpa.echo_true) hpa.echo_false
  exact ⟨st, rows, {
    stage_ref := hpa.stage_ref, sections_ref := hpa.sections_ref,
    staged_le := by have := hpa.staged_room; omega, stage_max := hpa.stage_max,
    answers_len := hpa.answers_len, authorities_len := hpa.authorities_len,
    additional_len := hpa.additional_len, opt_eq := by simp [hopt],
    sections_fit := hpa.sections_fit, question_mean := hq, question_len := hql,
    answers_flat := hpa.answers_flat, authorities_flat := hpa.authorities_flat,
    opt_row := (fun o h => by cases h), additional_flat := hpa.additional_flat
  }⟩

/-- The OPT record a reply carries, as `finish` writes it. -/
def optFor (payload : Std.U16) (Q : responder.read.Query) (rp : responder.write.Reply) : Option Dns.Opt :=
  if rp.opt then some (optOf payload rp.rcode.val (doOf Q) rp.blocked) else none

/-- What `finish` does first: it stages the OPT record, if the reply has one. The server `s1` holds the reply `rp1`, staged for the question `qs`,
the records and OPT, and the rest of `finish` is `Sized` on them, whatever the transport and the buffer are, when `room` keeps the reply. -/
structure OptStaged (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (Q : responder.read.Query)
    (rp : responder.write.Reply) (qs : List Dns.Question) (an ns ar : List Dns.RR) (s1 : responder.Server M Z R B O S X)
    (rp1 : responder.write.Reply) : Prop where
  frame : DnsResponderBare.Frame MI s s1
  staged : Staged MI s1 rp1 qs an ns (optFor s.config.udp_payload Q rp) ar
  rows_pos : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s1.arenas.sections = ok rows → 1 ≤ rows.length
  finish : ∀ {on truncate room out outcome s' out'}, responder.write.Server.room MI s Q rp on truncate = ok (room, rp) →
    (responder.write.Server.finish MI s Q rp on truncate out = ok (outcome, s', out') ↔
      DnsEffect.Responder.Write.Sized MI s1 Q rp1 room out outcome s' out')

theorem opt_staged (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (rp : responder.write.Reply) (qs : List Dns.Question) (an ns ar : List Dns.RR)
    (hlaw : DnsResponderArena.MemoryLawful MI) (hp : PreStaged MI self rp qs an ns ar) (hrc : rp.rcode.val ≤ 16) :
    ∃ stage sections staged, OptStaged MI self Q rp qs an ns ar { self with arenas := { self.arenas with stage, sections } }
      { rp with staged } := by
  have hls := hlaw.stage; have hlx := hlaw.sections
  rcases (Bool.eq_false_or_eq_true rp.opt).symm with hopt | hopt
  · refine ⟨self.arenas.stage, self.arenas.sections, rp.staged, {
      frame := .refl MI self, staged := ?_, rows_pos := fun rows view => ?_, finish := fun isRoom => ⟨fun run => ?_, fun sized => ?_⟩ }⟩
    · have noOpt : optFor self.config.udp_payload Q rp = none := by simp [optFor, hopt]
      rw [noOpt]
      exact staged_of_pre MI self rp qs an ns ar hp hopt
    · obtain ⟨st, rows', hpa⟩ := hp
      rw [hpa.sections_ref, ok.injEq] at view
      exact view ▸ hpa.sections_pos
    · obtain ⟨_, _, isRoom', run⟩ := (DnsEffect.Responder.Write.finish_effect MI _ _ _ _ _ _ _ _ _).mp run
      cases Result.ok_injective (isRoom.symm.trans isRoom')
      cases run with
      | plain _ sized => exact sized
      | unstaged opt | unplaced opt | placed opt => simp [hopt] at opt
    · exact (DnsEffect.Responder.Write.finish_effect MI _ _ _ _ _ _ _ _ _).mpr ⟨_, _, isRoom, .plain hopt sized⟩
  · have hoo : optFor self.config.udp_payload Q rp =
        some (optOf self.config.udp_payload rp.rcode.val (doOf Q) rp.blocked) := by simp [optFor, hopt]
    obtain ⟨st, rows, hpa⟩ := hp
    have hst := hpa.stage_ref; have hrows := hpa.sections_ref; have hstg := hpa.staged_room
    have hmax := hpa.stage_max; have h1 := hpa.sections_pos; have han := hpa.answers_len
    have hns := hpa.authorities_len; have har := hpa.additional_len; have hcnt := hpa.sections_fit
    have he := hpa.echo_true; have hn := hpa.echo_false; have hA := hpa.answers_flat
    have hN := hpa.authorities_flat; have hR := hpa.additional_flat
    simp only [hopt, ↓reduceIte] at hcnt hR
    obtain ⟨base, hbase, hbasev⟩ := ok_of_spec (UScalar.add_spec (x := rp.answers) (y := rp.authorities)
      (by scalar_tac))
    have hbasev' : base.val = rp.answers.val + rp.authorities.val := by simpa using hbasev
    obtain ⟨_hsog⟩ := stage_opt_gen MI self Q rp st hls hst hstg hmax hrc
    let t1 := _hsog.stage; let st1 := _hsog.st'; let «rec» := _hsog.opt_record; let i1 := _hsog.staged
    have hso := _hsog.ok_eq; have hi1 := _hsog.staged_val; have hn1 := _hsog.name_start; have hn2 := _hsog.name_end
    have hk := _hsog.kind_opt; have hc := _hsog.class_eq; have httl := _hsog.ttl_val
    have hd1 := _hsog.data_start; have hd2 := _hsog.data_end
    have hst1 := _hsog.stage_ref; have hl1 := _hsog.len_eq; have hv1 := _hsog.val_eq
    obtain ⟨t2, hput, ht2⟩ := put_gen MI { self with arenas := { self.arenas with stage := t1 } } base rec
      rows hlx hrows (by rw [hbasev']; omega)
    have hEl : (0#u8 :: (if rp.blocked then edeOctets else [])).length = 1 + (if rp.blocked then 6 else 0) := by
      cases rp.blocked <;> simp [edeOctets]
    have htake1 : st1.val.take i1.val =
        st.val.take rp.staged.val ++ (0#u8 :: (if rp.blocked then edeOctets else [])) := by
      rw [hv1, hi1]
      apply List.take_left'
      simp only [List.length_append, List.length_take, hEl]
      simp only [Slice.length] at hstg; omega
    have hpre : st.val.take rp.staged.val <+: st1.val.take i1.val := by
      rw [htake1]; exact List.prefix_append _ _
    have hbl : base.val < rows.val.length := by rw [hbasev']; simp only [Slice.length] at hcnt; omega
    have hlen1 : (rows.set base rec).length = rows.length := by simp
    have hs : Staged MI { self with arenas := { self.arenas with stage := t1, sections := t2 } }
        { rp with staged := i1 } qs an ns
        (some (optOf self.config.udp_payload rp.rcode.val (doOf Q) rp.blocked)) ar := by
      obtain ⟨hq, hql⟩ := question_parts (bytesOf st1 i1.val) { rp with staged := i1 } qs
        (by
          intro hecho
          obtain ⟨qn, t, c, _hr6⟩ := he hecho; obtain ⟨hqs, hat, hl, _hr7⟩ := _hr6
          obtain ⟨hv, ht, hc⟩ := _hr7
          exact ⟨qn, t, c, ⟨hqs, by simpa using at_prefix hpre hat, hl, ⟨hv, ht, hc⟩⟩⟩)
        hn
      refine ⟨st1, rows.set base rec, {
        stage_ref := hst1, sections_ref := ht2, staged_le := ?_, stage_max := by rw [hl1]; exact hmax,
        answers_len := han, authorities_len := hns, additional_len := har, opt_eq := by simp [hopt],
        sections_fit := by simp only [hlen1, hopt, ↓reduceIte]; exact hcnt,
        question_mean := hq, question_len := hql, answers_flat := ?_, authorities_flat := ?_,
        opt_row := ?_, additional_flat := ?_ }⟩
      · simp only; rw [hi1, hl1]; simp only [Slice.length] at hstg ⊢; split <;> omega
      · simp only [Slice.set_val_eq]
        rw [slice_set_before _ _ _ _ (by rw [hbasev']; omega)]
        exact hA.imp (fun r x h => rowFlat_prefix hpre h)
      · simp only [Slice.set_val_eq]
        rw [slice_set_mid _ _ _ _ _ (by rw [hbasev'])]
        exact hN.imp (fun r x h => rowFlat_prefix hpre h)
      · intro o ho
        cases ho
        simp only [Slice.set_val_eq]
        have hb' : rp.answers.val + rp.authorities.val = base.val := hbasev'.symm
        refine ⟨by simp; omega, ?_, ?_⟩
        · simp only [hb', List.getElem_set_self]
          refine opt_row_amean (bytesOf st1 i1.val) rec self.config.udp_payload rp.rcode hrc (doOf Q)
            rp.blocked rp.staged.val hn1 hn2 hk hc httl hd1 hd2 ?_ ?_
          · rw [bytesOf_val, htake1]
            refine ⟨[], ?_⟩
            have hl : (wireOf (st.val.take rp.staged.val)).length = rp.staged.val := by
              simp only [Slice.length] at hstg; simp [wireOf]; omega
            simp only [wireOf, List.map_append, List.append_nil] at hl ⊢
            rw [List.drop_left' hl]
            cases rp.blocked <;> simp [edeOctets]
          · simp [Slice.length, htake1, hEl]; simp only [Slice.length] at hstg; omega
        · simp only [hb', List.getElem_set_self]
          exact opt_row_size rec self.config.udp_payload rp.rcode (doOf Q) rp.blocked rp.staged.val hn1 hn2
            hd1 hd2
      · simp only [Slice.set_val_eq, hopt, ↓reduceIte]
        rw [slice_set_after _ _ _ _ _ (by rw [hbasev']; omega)]
        exact hR.imp (fun r x h => rowFlat_prefix hpre h)
    have hrows1 : ∀ rs, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref t2 = ok rs → 1 ≤ rs.length := by
      intro rs h; rw [ht2, ok.injEq] at h; subst h; rw [hlen1]; exact h1
    refine ⟨t1, t2, i1, {
      frame := ⟨t1, t2, self.scratch, { eq := rfl, stage := fun x hx => by rw [hst, ok.injEq] at hx; subst hx; exact ⟨st1, hst1, hl1⟩, sections := fun x hx => by rw [hrows, ok.injEq] at hx; subst hx; exact ⟨_, ht2, hlen1⟩ }⟩
      staged := hoo ▸ hs, rows_pos := hrows1, finish := fun isRoom => ⟨fun run => ?_, fun sized => ?_⟩ }⟩
    · obtain ⟨_, _, isRoom', run⟩ := (DnsEffect.Responder.Write.finish_effect MI _ _ _ _ _ _ _ _ _).mp run
      cases Result.ok_injective (isRoom.symm.trans isRoom')
      cases run with
      | plain opt => simp [hopt] at opt
      | unstaged _ _ stage => simp [stage] at hso
      | unplaced _ at_ stage put | placed _ at_ stage put sized =>
        rw [hso, ok.injEq, Prod.mk.injEq, Prod.mk.injEq, Option.some.injEq] at stage
        obtain ⟨rfl, rfl, rfl⟩ := stage
        rw [UScalar.eq_of_val_eq (at_.trans hbasev'.symm), hput, ok.injEq, Prod.mk.injEq] at put
        obtain ⟨placed, rfl⟩ := put
        first | exact sized | cases placed
    · exact (DnsEffect.Responder.Write.finish_effect MI _ _ _ _ _ _ _ _ _).mpr ⟨_, _, isRoom, .placed hopt hbasev' hso hput sized⟩

/-- RFC 1035 4.2.1, RFC 2181 9, RFC 6891 7: `finish` on a reply staged for
the spec reply `full` (header from the query's ID and flag word and the
reply's RCODE and AA, the question, answer, authority, OPT and additional
RRs; `glue` the in-domain glue, `extra` the other addresses) sends one of the
three replies against the channel size `limit` gives (`SentOneOf`), changing
only the frame and keeping `out`'s length. -/
theorem finish_gen (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (rp : responder.write.Reply) (on : responder.Transport)
    (qs : List Dns.Question) (an ns glue extra : List Dns.RR)
    (hlaw : DnsResponderArena.MemoryLawful MI)
    (hp : PreStaged MI self rp qs an ns (glue ++ extra))
    (hgl : glue.length = rp.glue.val) (hex : extra.length = rp.extra.val)
    (hrc : rp.rcode.val ≤ 16)
    (hfits : Dns.Wire.MessageFits (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns
      (optFor self.config.udp_payload Q rp) (glue ++ extra)))
    (hsend : Dns.SenderRules (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns
      (optFor self.config.udp_payload Q rp) (glue ++ extra)))
    (hrules : Dns.ResponseRRSetRules (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns
      (optFor self.config.udp_payload Q rp) (glue ++ extra)))
    (out : Slice Std.U8) (hout : 65535 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ room : Std.Usize, responder.write.limit on Q self.config.udp_payload self.config.udp_reply_bytes = ok room ∧
      ∃ len self' out', responder.write.Server.finish MI self Q rp on .AsNeeded out = ok (.Reply len, self', out') ∧
        DnsResponderBare.Frame MI self self' ∧ out'.length = out.length ∧
        SentOneOf room.val len out'
          (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
            Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns
            (optFor self.config.udp_payload Q rp) (glue ++ extra))
          (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
            Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns
            (optFor self.config.udp_payload Q rp) glue)
          (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
            Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true))) qs [] []
            (optFor self.config.udp_payload Q rp) []) := by
  have hmini : ∀ (oo : Option Dns.Opt), (∀ o, oo = some o → o.options.length ≤ 1 ∧
      ∀ op ∈ o.options, op = edeBlocked) →
      (Dns.Encode.message (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
        Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true))) qs [] [] oo [])).length ≤ 512 := by
    intro oo hoo
    obtain ⟨st, rows, hpa⟩ := hp
    have he := hpa.echo_true; have hn := hpa.echo_false
    rw [message_length]
    have hq : (qs.flatMap Dns.Encode.question).length ≤ 259 := by
      cases hecho : rp.echo with
      | false => rw [hn hecho]; simp
      | true =>
        obtain ⟨qn, t, c, _hr13⟩ := he hecho; obtain ⟨rfl, _, _, _hr14⟩ := _hr13
        obtain ⟨hv, -, -⟩ := _hr14
        simp [question_length, Dns.Wire.length_flat]; have := hv.2; omega
    have ho : ((addsOf oo).flatMap Dns.Encode.additional).length ≤ 17 := by
      cases oo with
      | none => simp [addsOf]
      | some o =>
        obtain ⟨h1, h2⟩ := hoo o rfl
        simp only [addsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, Dns.Encode.additional,
          Dns.Encode.opt, List.length_append, List.length_cons, List.length_nil, Dns.Wire.length_beBytes]
        cases hopts : o.options with
        | nil => simp
        | cons op rest =>
          rw [hopts] at h1 h2
          have hr : rest = [] := by
            cases rest with
            | nil => rfl
            | cons _ _ => simp at h1
          subst hr
          rw [h2 op (by simp)]
          simp [edeBlocked, Dns.Encode.option]
    simp only [List.flatMap_nil, List.length_nil]
    omega
  have hoptok : ∀ o, optFor self.config.udp_payload Q rp = some o → o.options.length ≤ 1 ∧
      ∀ op ∈ o.options, op = edeBlocked := by
    intro o ho
    unfold optFor at ho
    split at ho
    · cases ho
      simp only [optOf]
      split <;> simp
    · cases ho
  obtain ⟨stage, sections, staged, ready⟩ := opt_staged MI self Q rp qs an ns (glue ++ extra) hlaw hp hrc
  obtain ⟨ft⟩ := finish_tail MI { self with arenas := { self.arenas with stage, sections } } Q { rp with staged } on qs an ns _ glue extra hlaw.sections ready.staged ready.rows_pos hgl hex hfits hsend hrules
    (hmini _ hoptok) out hout hout'
  exact ⟨ft.room, ft.limit, ft.len, ft.server, ft.out', (ready.finish ((DnsEffect.Responder.Write.room_effect ..).mpr (.asNeeded ft.limit))).mpr ft.sized, ready.frame.trans ft.frame, ft.out_len, ft.sent⟩

end DnsResponderFinish
