import DnsEngine.Lemmas.Responder.Finish.Tail
import DnsEngine.Lemmas.Responder.Names.Limit

/-! # `finish` on a reply that a call has staged

`finish` stages the OPT record first, if the reply has one (`opt_staged`). Then it chooses and writes, as `finish_tail` says. `Sendable` is a
reply that it can send, and `Sendable.finish` what comes of it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsResponderError

namespace DnsResponderFinish
variable {M Z R B O S X : Type}

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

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
  staged_le : rp.staged.val ≤ st.length
  staged_room : rp.opt = true → rp.staged.val + 7 ≤ st.length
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
    staged_le := hpa.staged_le, stage_max := hpa.stage_max,
    answers_len := hpa.answers_len, authorities_len := hpa.authorities_len,
    additional_len := hpa.additional_len, opt_eq := by simp [hopt],
    sections_fit := hpa.sections_fit, question_mean := hq, question_len := hql,
    answers_flat := hpa.answers_flat, authorities_flat := hpa.authorities_flat,
    opt_row := (fun o h => by cases h), additional_flat := hpa.additional_flat
  }⟩

/-- The OPT record a reply carries, as `finish` writes it. -/
def optFor (payload : Std.U16) (Q : responder.read.Query) (rp : responder.write.Reply) : Option Dns.Opt :=
  if rp.opt then some (optOf payload rp.rcode.val (doOf Q) rp.blocked) else none

/-- The steps of `finish` up to the reply `rp1` on the server `s1`: none without OPT, and else the OPT record staged and put in its row. -/
inductive OptPlaced (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (Q : responder.read.Query)
    (rp : responder.write.Reply) : responder.Server M Z R B O S X → responder.write.Reply → Prop
  | none (noOpt : rp.opt = false) : OptPlaced MI s Q rp s rp
  | placed {base : Std.Usize} {row : fictionet_proto_dns.dns_message.Record} {s1 s2 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
      (withOpt : rp.opt = true) (optAt : base.val = rp.answers.val + rp.authorities.val)
      (stage : responder.write.Server.stage_opt MI s Q rp = ok (some row, s1, rp1))
      (put : responder.write.Server.put MI s1 base row = ok (true, s2)) : OptPlaced MI s Q rp s2 rp1

/-- What `finish` does first: it stages the OPT record, if the reply has one. The server `s1` holds the reply `rp1`, staged for the question `qs`,
the records and OPT, and the rest of `finish` is `Sized` on them, whatever room there is for the message and in the buffer. -/
structure OptStaged (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (Q : responder.read.Query)
    (rp : responder.write.Reply) (qs : List Dns.Question) (an ns ar : List Dns.RR) (s1 : responder.Server M Z R B O S X)
    (rp1 : responder.write.Reply) : Prop where
  staged : Staged MI s1 rp1 qs an ns (optFor s.config.udp_payload Q rp) ar
  rows_pos : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s1.arenas.sections = ok rows → 1 ≤ rows.length
  placed : OptPlaced MI s Q rp s1 rp1

theorem OptStaged.finish {MI : responder.Memory M Z R B O S X} {s s1 s' : responder.Server M Z R B O S X} {Q : responder.read.Query}
    {rp rp1 : responder.write.Reply} {qs : List Dns.Question} {an ns ar : List Dns.RR} (ready : OptStaged MI s Q rp qs an ns ar s1 rp1)
    {room : Std.Usize} {out out' : Slice U8} {outcome : responder.Outcome}
    (sized : DnsEffect.Responder.Write.Sized MI s1 Q rp1 room out outcome s' out') :
    DnsEffect.Responder.Write.FinishRun MI s Q rp room out outcome s' out' := by
  cases ready.placed with
  | none noOpt => exact .plain noOpt sized
  | placed withOpt optAt stage put => exact .placed withOpt optAt stage put sized

/-- A reply without OPT is staged as it is. -/
theorem opt_staged_none {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {Q : responder.read.Query}
    {rp : responder.write.Reply} {qs : List Dns.Question} {an ns ar : List Dns.RR} (noOpt : rp.opt = false)
    (staged : Staged MI s rp qs an ns none ar)
    (pos : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows → 1 ≤ rows.length) :
    OptStaged MI s Q rp qs an ns ar s rp where
  staged := by simpa [optFor, noOpt] using staged
  rows_pos := pos
  placed := .none noOpt

theorem opt_staged (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (rp : responder.write.Reply) (qs : List Dns.Question) (an ns ar : List Dns.RR)
    (hlaw : DnsResponderArena.MemoryLawful MI) (hp : PreStaged MI self rp qs an ns ar) (hrc : rp.rcode.val ≤ 16) :
    ∃ s1 staged, OptStaged MI self Q rp qs an ns ar s1 { rp with staged } := by
  have hls := hlaw.stage; have hlx := hlaw.sections
  rcases (Bool.eq_false_or_eq_true rp.opt).symm with hopt | hopt
  · exact ⟨self, rp.staged, opt_staged_none hopt (staged_of_pre MI self rp qs an ns ar hp hopt) (by
      obtain ⟨st, rows, at_⟩ := hp
      intro rows' view
      rw [at_.sections_ref, ok.injEq] at view
      exact view ▸ at_.sections_pos)⟩
  · have hoo : optFor self.config.udp_payload Q rp =
        some (optOf self.config.udp_payload rp.rcode.val (doOf Q) rp.blocked) := by simp [optFor, hopt]
    obtain ⟨st, rows, hpa⟩ := hp
    have hst := hpa.stage_ref; have hrows := hpa.sections_ref; have hstg := hpa.staged_room hopt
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
    exact ⟨_, i1, {
      staged := hoo ▸ hs, rows_pos := hrows1, placed := .placed hopt hbasev' hso hput }⟩

/-- The message that the reply `rp` to `Q` stands for, with the questions `qs` and the records. -/
def messageOf (payload : Std.U16) (Q : responder.read.Query) (rp : responder.write.Reply) (qs : List Dns.Question) (an ns ar : List Dns.RR) :
    Dns.Message :=
  DnsResponderTrunc.reply (replyHeader Q rp false) qs an ns (optFor payload Q rp) ar

/-- That message, truncated. -/
def truncatedOf (payload : Std.U16) (Q : responder.read.Query) (rp : responder.write.Reply) (qs : List Dns.Question) : Dns.Message :=
  DnsResponderTrunc.reply (replyHeader Q rp true) qs [] [] (optFor payload Q rp) []

/-- The RCODE of `rp` is one that the server sends. BADVERS needs an OPT record for its upper bits (RFC 6891 6.1.3). -/
abbrev RcodeAllowed (rp : responder.write.Reply) : Prop :=
  rp.rcode.val ≤ Dns.Rcode.yxDomain ∨ (rp.rcode.val = Dns.Rcode.badVers ∧ rp.opt = true)

/-- The server `s` holds the reply `rp` to `Q` in a form that `finish` can send: the questions `qs` and the records are staged, and the message
they stand for is one that a server may send. The addresses of name servers are beside the NS records that name them. An extended error in the OPT record may still be left out (`blocked`). -/
structure Sendable (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (Q : responder.read.Query)
    (rp : responder.write.Reply) (qs : List Dns.Question) (an ns glue extra : List Dns.RR) : Prop where
  staged : ∀ blocked, ∃ s1 staged, OptStaged MI s Q { rp with blocked } qs an ns (glue ++ extra) s1 { rp with blocked, staged }
  glue_len : glue.length = rp.glue.val
  extra_len : extra.length = rp.extra.val
  one : qs.length ≤ 1
  valid : ∀ q ∈ qs, q.qname.Valid
  referral : ns = [] → glue = []
  rcode : RcodeAllowed rp
  fits : Dns.Wire.MessageFits (messageOf s.config.udp_payload Q rp qs an ns (glue ++ extra))
  rules : Dns.SenderRules (messageOf s.config.udp_payload Q rp qs an ns (glue ++ extra))
  sets : Dns.ResponseRRSetRules (messageOf s.config.udp_payload Q rp qs an ns (glue ++ extra))

variable {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {Q : responder.read.Query}
  {rp : responder.write.Reply} {qs : List Dns.Question} {an ns glue extra : List Dns.RR} {on : responder.Transport} {out : Slice U8}

/-- One question and an OPT record take few octets, and an extended error in it has six more. -/
theorem truncated_few (payload : Std.U16) (one : qs.length ≤ 1) (valid : ∀ q ∈ qs, q.qname.Valid) :
    (Dns.Encode.message (truncatedOf payload Q rp qs)).length ≤ if rp.blocked then 288 else 282 := by
  have asked : (qs.flatMap Dns.Encode.question).length ≤ 259 := by
    match qs, one, valid with
    | [], _, _ => simp
    | [q], _, valid =>
      have := (valid q (by simp)).2
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, show q = ⟨q.qname, q.qtype, q.qclass⟩ from rfl, question_length,
        Dns.Wire.length_flat]
      omega
  have opt : ((addsOf (optFor payload Q rp)).flatMap Dns.Encode.additional).length ≤ if rp.blocked then 17 else 11 := by
    unfold optFor
    split <;> cases rp.blocked <;> simp [addsOf, optOf, Dns.Encode.additional, Dns.Encode.opt, edeBlocked, Dns.Encode.option]
  rw [truncatedOf, message_length]
  simp only [List.flatMap_nil, List.length_nil]
  split at opt <;> simp_all <;> omega

theorem truncated_short (payload : Std.U16) (one : qs.length ≤ 1) (valid : ∀ q ∈ qs, q.qname.Valid) :
    (Dns.Encode.message (truncatedOf payload Q rp qs)).length ≤ 512 :=
  (truncated_few payload one valid).trans (by split <;> decide)

/-- `finish` with the octets `room` for the message, which are chosen without a look at the buffer. The extended error is left out of the OPT
record when `room` says so. -/
theorem Sendable.finish (hlaw : DnsResponderArena.MemoryLawful MI) (is : Sendable MI s Q rp qs an ns glue extra) {truncate : responder.Truncate}
    {room : Usize} {blocked : Bool} (isRoom : responder.write.Server.room MI s Q rp on truncate = ok (room, { rp with blocked }))
    (small : room.val ≤ 65535) (rules : ∀ sent, Chosen room.val (messageOf s.config.udp_payload Q { rp with blocked } qs an ns (glue ++ extra))
        (messageOf s.config.udp_payload Q { rp with blocked } qs an ns glue) (truncatedOf s.config.udp_payload Q { rp with blocked } qs) sent →
      Dns.Wire.MessageFits sent ∧ Dns.SenderRules sent) :
    ∃ sent, Chosen room.val (messageOf s.config.udp_payload Q { rp with blocked } qs an ns (glue ++ extra))
        (messageOf s.config.udp_payload Q { rp with blocked } qs an ns glue) (truncatedOf s.config.udp_payload Q { rp with blocked } qs) sent ∧
      ∀ {out}, out.length + 65600 ≤ Usize.max →
        ∃ outcome s' out', responder.write.Server.finish MI s Q rp on truncate out = ok (outcome, s', out') ∧ WholeOrNoRoom sent out out' outcome := by
  obtain ⟨_, _, ready⟩ := is.staged blocked
  obtain ⟨sent, chosen, sends⟩ :=
    finish_tail hlaw ready.staged is.glue_len is.extra_len ready.rows_pos rfl rfl rfl (truncated_short _ is.one is.valid) small rules
  refine ⟨sent, chosen, fun short => ?_⟩
  obtain ⟨_, _, _, sized, said⟩ := sends short
  exact ⟨_, _, _, (DnsEffect.Responder.Write.finish_effect ..).mpr ⟨_, _, isRoom, ready.finish sized⟩, said⟩

/-- Each of the replies that `finish` chooses from is one that a server may send. -/
theorem Sendable.chosen (is : Sendable MI s Q rp qs an ns glue extra) {room : Nat} {sent : Dns.Message}
    (chosen : Chosen room (messageOf s.config.udp_payload Q rp qs an ns (glue ++ extra)) (messageOf s.config.udp_payload Q rp qs an ns glue)
      (truncatedOf s.config.udp_payload Q rp qs) sent) : Dns.Wire.MessageFits sent ∧ Dns.SenderRules sent := by
  have sub {tc} {an' ns' ar'} (header : replyHeader Q rp tc = { replyHeader Q rp false with tc := (replyHeader Q rp tc).tc })
      (less : an'.Sublist an) (less' : ns'.Sublist ns) (front : ar' <+: glue ++ extra) :=
    DnsResponderTrunc.sub_rules (messageOf s.config.udp_payload Q rp qs an ns (glue ++ extra)) _ _ qs an ns an' ns' _ _ ar' header less less' front
      is.fits is.rules is.sets
  cases chosen with
  | whole => exact ⟨is.fits, is.rules⟩
  | required => obtain ⟨fits, rules, -⟩ := sub rfl (.refl _) (.refl _) (List.prefix_append _ _); exact ⟨fits, rules⟩
  | truncated =>
    obtain ⟨fits, rules, -⟩ := sub (by rw [replyHeader_tc _ _ true]) (List.nil_sublist _) (List.nil_sublist _) List.nil_prefix
    exact ⟨fits, rules⟩

/-- `finish` on a reply that is truncated only as needed. The room for the message is that of the transport. -/
theorem Sendable.as_needed (hlaw : DnsResponderArena.MemoryLawful MI) (is : Sendable MI s Q rp qs an ns glue extra) (on : responder.Transport) :
    ∃ room sent, responder.write.limit on Q s.config.udp_reply_bytes = ok room ∧ 512 ≤ room.val ∧
      Chosen room.val (messageOf s.config.udp_payload Q rp qs an ns (glue ++ extra)) (messageOf s.config.udp_payload Q rp qs an ns glue)
        (truncatedOf s.config.udp_payload Q rp qs) sent ∧ Dns.Wire.MessageFits sent ∧
      ∀ {out}, out.length + 65600 ≤ Usize.max →
        ∃ outcome s' out', responder.write.Server.finish MI s Q rp on .AsNeeded out = ok (outcome, s', out') ∧
          WholeOrNoRoom sent out out' outcome ∧ (65535 ≤ out.length → ∃ length, outcome = .Reply length) := by
  obtain ⟨room, limit, enough, small⟩ := limit_range on Q s.config.udp_reply_bytes
  obtain ⟨sent, chosen, sends⟩ := is.finish hlaw ((DnsEffect.Responder.Write.room_effect ..).mpr (.asNeeded limit)) small fun _ => is.chosen
  refine ⟨room, sent, limit, enough, chosen, (is.chosen chosen).1, fun short => ?_⟩
  obtain ⟨_, _, _, run, said⟩ := sends short
  refine ⟨_, _, _, run, said, fun long => ?_⟩
  cases said with
  | whole => exact ⟨_, rfl⟩
  | noRoom isLength over =>
    have := chosen.length_le ((truncated_short _ is.one is.valid).trans enough)
    omega

/-- A reply staged with its question is `Sendable`. -/
theorem sendable_of_pre (hlaw : DnsResponderArena.MemoryLawful MI) (staged : PreStaged MI s rp qs an ns (glue ++ extra))
    (isGlue : glue.length = rp.glue.val) (isExtra : extra.length = rp.extra.val) (referral : ns = [] → glue = []) (rcode : RcodeAllowed rp)
    (fits : Dns.Wire.MessageFits (messageOf s.config.udp_payload Q rp qs an ns (glue ++ extra)))
    (rules : Dns.SenderRules (messageOf s.config.udp_payload Q rp qs an ns (glue ++ extra)))
    (sets : Dns.ResponseRRSetRules (messageOf s.config.udp_payload Q rp qs an ns (glue ++ extra))) :
    Sendable MI s Q rp qs an ns glue extra where
  staged blocked :=
    have ⟨st, rows, at_⟩ := staged
    opt_staged MI s Q { rp with blocked } qs an ns _ hlaw ⟨st, rows, { at_ with }⟩
      (by have low : rp.rcode.val ≤ 6 ∨ (rp.rcode.val = 16 ∧ _) := rcode; show rp.rcode.val ≤ 16; omega)
  glue_len := isGlue
  extra_len := isExtra
  one := by
    obtain ⟨_, _, at_⟩ := staged
    cases echo : rp.echo with
    | false => simp [at_.echo_false echo]
    | true => obtain ⟨_, _, _, rfl, -⟩ := at_.echo_true echo; exact le_rfl
  valid := fits.1
  referral := referral
  rcode := rcode
  fits := fits
  rules := rules
  sets := sets

end DnsResponderFinish
