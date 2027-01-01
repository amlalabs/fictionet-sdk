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


/-- The header of the reply `rp` to the query `Q`, with TC set or clear. -/
abbrev replyHeader (Q : responder.read.Query) (rp : responder.write.Reply) (tc : Bool) : Dns.Header :=
  Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++ Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa tc))

/-- What `finish` wrote: a reply of `len` octets at the front of `out'` that
is the encoding of `m`. -/
def Wrote (len : Std.Usize) (out' : Slice Std.U8) (m : Dns.Message) : Prop :=
  len.val = (Dns.Encode.message m).length ∧
  (out'.val.map (fun x : Std.U8 => UInt8.ofBitVec x.bv)).take len.val = Dns.Encode.message m

theorem Wrote.octets {len : Usize} {out' : Slice U8} {msg : Dns.Message} (wrote : Wrote len out' msg) :
    wireOf (out'.val.take len.val) = Dns.Encode.message msg := by
  simpa [wireOf, List.map_take] using wrote.2

theorem Wrote.length_le {len : Usize} {out' : Slice U8} {msg : Dns.Message} (wrote : Wrote len out' msg) : len.val ≤ out'.length := by
  have all := congrArg List.length wrote.2
  rw [List.length_take, ← wrote.1, List.length_map] at all
  simp only [Slice.length]
  omega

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

/-- A staged reply's question, answer and authority rows, OPT and the first `ar'.length` additional rows (a prefix `ar'` of its additional RRs)
are a message for `emit`. -/
theorem staged_holds {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {Q : responder.read.Query} {rp : responder.write.Reply} {tc : Bool} {qs : List Dns.Question}
    {an ns : List Dns.RR} {oo : Option Dns.Opt} {ar ar' : List Dns.RR} {count : Std.Usize}
    (hs : Staged MI s rp qs an ns oo ar) (hpre : ar' <+: ar)
    (hcount : count.val = rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0) + ar'.length)
    (hfits : Dns.Wire.MessageFits (DnsResponderTrunc.reply (replyHeader Q rp tc) qs an ns oo ar') ∧
      Dns.SenderRules (DnsResponderTrunc.reply (replyHeader Q rp tc) qs an ns oo ar')) :
    ∃ st rows, HoldsMessage MI s Q rp tc count st rows (bytesOf st rp.staged.val)
      (DnsResponderTrunc.reply (replyHeader Q rp tc) qs an ns oo ar') := by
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
  exact ⟨st, rows, {
    stage_ref := hst, staged_le := hstg, stage_max := hmax, sections_ref := hrows
    count_le := hcnt', sections_le := by rw [hcount]; omega
    octets := by simp
    header := rfl, question := hq, answers := hrmean _ _ hA, authorities := hrmean _ _ hN, additionals := hD, allowed := hfits }⟩

/-- `emit` of a staged reply's question, answer and authority rows, OPT and
the first `ar'.length` additional rows (a prefix `ar'` of its additional
RRs): the encoding of that reply. -/
theorem emit_staged (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (rp : responder.write.Reply) (tc : Bool) (qs : List Dns.Question)
    (an ns : List Dns.RR) (oo : Option Dns.Opt) (ar ar' : List Dns.RR) (count size : Std.Usize)
    (hs : Staged MI s rp qs an ns oo ar) (hpre : ar' <+: ar)
    (hcount : count.val = rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0) + ar'.length)
    (hfits : Dns.Wire.MessageFits (DnsResponderTrunc.reply (replyHeader Q rp tc) qs an ns oo ar') ∧
      Dns.SenderRules (DnsResponderTrunc.reply (replyHeader Q rp tc) qs an ns oo ar'))
    (out : Slice Std.U8)
    (hout : (Dns.Encode.message (DnsResponderTrunc.reply (replyHeader Q rp tc) qs an ns oo ar')).length ≤ out.length)
    (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ n s' out', responder.write.Server.emit MI s Q rp tc count size out = ok (.Reply n, s', out') ∧
      Wrote n out' (DnsResponderTrunc.reply (replyHeader Q rp tc) qs an ns oo ar') := by
  obtain ⟨_, _, held⟩ := staged_holds hs hpre hcount hfits
  obtain ⟨n, _, out', emit, isLength, octets, -⟩ := emit_gen size held hout hout'
  exact ⟨n, _, out', emit, isLength, octets⟩

/-- `emit_truncated` moves the OPT row to the front and leaves out the other rows. What is left is a staged reply without records. -/
theorem minimal_staged {MI : responder.Memory M Z R B O S X} {s s1 : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {qs : List Dns.Question} {an ns ar : List Dns.RR} {oo : Option Dns.Opt} {at_ : Usize} {opt : fictionet_proto_dns.dns_message.Record}
    (sections : DnsResponderArena.Lawful MI.coreconvertAsRefSelf_SectionsSliceRecordInst MI.coreconvertAsMutSelf_SectionsSliceRecordInst)
    (staged : Staged MI s rp qs an ns oo ar) (optAt : at_.val = rp.answers.val + rp.authorities.val)
    (row : responder.write.Server.row MI s at_ = ok opt) (put : responder.write.Server.put MI s 0#usize opt = ok (true, s1)) :
    Staged MI s1 (DnsEffect.Responder.Write.bare rp) qs [] [] oo [] := by
  obtain ⟨st, rows, is⟩ := staged
  obtain ⟨_, _, lawful⟩ := sections s.arenas.sections
  have same := lawful.as_ref
  rw [is.sections_ref, ok.injEq] at same
  subst same
  cases (DnsEffect.Responder.Write.put_effect MI _ _ _ _ _).mp put with
  | stored view inside =>
  rw [lawful.as_mut, ok.injEq, Prod.mk.injEq] at view
  obtain ⟨rfl, rfl⟩ := view
  refine ⟨st, rows.set 0#usize opt, { is with
    sections_ref := lawful.write_back _ (by simp)
    answers_len := rfl, authorities_len := rfl, additional_len := rfl
    sections_fit := ?_
    answers_flat := by simp [DnsEffect.Responder.Write.bare, List.slice]
    authorities_flat := by simp [DnsEffect.Responder.Write.bare, List.slice]
    additional_flat := by simp [DnsEffect.Responder.Write.bare, List.slice]
    opt_row := fun o some_ => ?_ }⟩
  · show 0 + 0 + (if rp.opt then 1 else 0) + 0 + 0 ≤ _
    split <;> simp at inside ⊢
    omega
  · obtain ⟨inRows, mean, size⟩ := is.opt_row o some_
    rw [row_spec MI s rows is.sections_ref at_ (optAt ▸ inRows), ok.injEq] at row
    simp only [optAt] at row
    subst row
    exact ⟨by simpa [DnsEffect.Responder.Write.bare] using inside, by simpa [DnsEffect.Responder.Write.bare] using mean, by simpa [DnsEffect.Responder.Write.bare] using size⟩

/-- What `emit` says when it finds no room is the size that it was given. -/
theorem emit_noRoom {MI : responder.Memory M Z R B O S X} {s s' : responder.Server M Z R B O S X} {Q : responder.read.Query}
    {rp : responder.write.Reply} {tc : Bool} {count size length : Usize} {out out' : Slice U8}
    (run : responder.write.Server.emit MI s Q rp tc count size out = ok (.NoRoom length, s', out')) : length = size := by
  generalize isNoRoom : responder.Outcome.NoRoom length = outcome at run
  cases (DnsEffect.Responder.Write.emit_effect MI s Q rp tc count size out _ _ _).mp run with
  | unfit | refused => cases isNoRoom
  | @encoded _ _ _ _ _ _ _ _ _ _ _ done => cases done <;> simp_all

/-- RFC 6891 7: `emit_truncated` of a staged reply writes the header with TC set, the question and OPT, and nothing else, into every buffer that
has room for them. If it finds no room it says how long they are. -/
theorem emit_trunc {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {Q : responder.read.Query}
    {rp : responder.write.Reply} {qs : List Dns.Question} {an ns ar : List Dns.RR} {oo : Option Dns.Opt} {mini : Dns.Message}
    (sections : DnsResponderArena.Lawful MI.coreconvertAsRefSelf_SectionsSliceRecordInst MI.coreconvertAsMutSelf_SectionsSliceRecordInst)
    (staged : Staged MI s rp qs an ns oo ar) (isMini : mini = DnsResponderTrunc.reply (replyHeader Q rp true) qs [] [] oo [])
    (pos : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows → 1 ≤ rows.length)
    (fits : Dns.Wire.MessageFits mini) (rules : Dns.SenderRules mini) (few : (Dns.Encode.message mini).length ≤ 512) :
    (∀ {out}, (Dns.Encode.message mini).length ≤ out.length → out.length + 65600 ≤ Usize.max →
      ∃ n s' out', responder.write.Server.emit_truncated MI s Q rp out = ok (.Reply n, s', out') ∧ Wrote n out' mini) ∧
    ∀ {out length s' out'}, responder.write.Server.emit_truncated MI s Q rp out = ok (.NoRoom length, s', out') →
      length.val = (Dns.Encode.message mini).length := by
  subst isMini
  have sizes {opt : fictionet_proto_dns.dns_message.Record} {at_ : Usize} {s1 : responder.Server M Z R B O S X}
      (optAt : at_.val = rp.answers.val + rp.authorities.val) (row : responder.write.Server.row MI s at_ = ok opt)
      (put : responder.write.Server.put MI s 0#usize opt = ok (true, s1)) :=
    tail_sizes MI s1 (DnsEffect.Responder.Write.bare rp) (replyHeader Q rp true) qs [] [] oo [] []
      (minimal_staged sections staged optAt row put) rfl rfl
  have whole {h v : Usize} (sum : min Usize.max (h.val + v.val) = min Usize.max
      (Dns.Encode.message (DnsResponderTrunc.reply (replyHeader Q rp true) qs [] [] oo [])).length) :
      (core.num.Usize.saturating_add h v).val = (Dns.Encode.message (DnsResponderTrunc.reply (replyHeader Q rp true) qs [] [] oo [])).length := by
    rw [sat_val, sum]
    exact min_eq_right (few.trans (by scalar_tac))
  refine ⟨fun {out} inOut short => ?_, fun {out length s' out'} run => ?_⟩
  · obtain ⟨_, rows, is⟩ := staged
    obtain ⟨at_, _, optAt⟩ := ok_of_spec (UScalar.add_spec (x := rp.answers) (y := rp.authorities)
      (by have := is.sections_fit; have := rows.property; scalar_tac))
    obtain ⟨opt, row⟩ : ∃ opt, responder.write.Server.row MI s at_ = ok opt := by
      by_cases inRows : at_.val < rows.length
      · exact ⟨_, row_spec MI s rows is.sections_ref at_ inRows⟩
      · exact ⟨_, DnsEffect.Responder.Write.row_of_ge MI is.sections_ref (not_lt.mp inRows)⟩
    obtain ⟨_, put, -⟩ := put_gen MI s 0#usize opt rows sections is.sections_ref (pos rows is.sections_ref)
    obtain ⟨size⟩ := sizes optAt row put
    obtain ⟨_, _, _, emit, wrote⟩ := emit_staged MI _ Q (DnsEffect.Responder.Write.bare rp) true qs [] [] oo [] [] size.total_recs
      (core.num.Usize.saturating_add size.head_len size.full_sec) (minimal_staged sections ⟨_, rows, is⟩ optAt row put) (List.prefix_refl _)
      (by rw [size.total_val]; rfl) ⟨fits, rules⟩ out inOut short
    exact ⟨_, _, _, (DnsEffect.Responder.Write.emit_truncated_effect ..).mpr
      (.emitted optAt row put size.recs_ok size.head_ok size.full_sec_ok emit), wrote⟩
  · cases (DnsEffect.Responder.Write.emit_truncated_effect MI s Q rp out _ _ _).mp run with
    | emitted optAt row put records head sectionSize emit =>
    obtain ⟨size⟩ := sizes optAt row put
    rw [size.recs_ok, ok.injEq] at records
    rw [size.head_ok, ok.injEq] at head
    subst records head
    rw [size.full_sec_ok, ok.injEq] at sectionSize
    subst sectionSize
    rw [emit_noRoom emit]
    exact whole size.full_len_eq

end DnsResponderFinish
