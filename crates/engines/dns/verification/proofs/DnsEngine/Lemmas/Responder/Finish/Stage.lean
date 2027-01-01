import DnsEncoder
import DnsEngine.Lemmas.Responder.Error.Header
import DnsEngine.Lemmas.Responder.Error.Message
import DnsEngine.Lemmas.Responder.Error.Stage
import DnsEngine.Record.Clause.Encoder.Mean
import DnsEngine.Record.Clause.Encoder.Emitted
import DnsEngine.Lemmas.Responder.Trunc
import DnsEngine.Lemmas.Responder.Echo
import DnsEngine.Effect.Responder.Write.Emit
import DnsEngine.Effect.Responder.Write.Flags
import DnsEngine.Effect.Responder.Write.Stage
import DnsEngine.Effect.Responder.Write.Put
import DnsEngine.Effect.Responder.Write.Row
import DnsEngine.Effect.Responder.Write.EdeBlocked
import DnsEngine.Effect.Responder.Read.DnssecOk
import DnsEngine.Effect.Responder.Write.RecordSize
import DnsEngine.Effect.Codec.Span
import DnsEngine.Effect.Responder.Write.HeadSize
import DnsEngine.Effect.Responder.Write.Records
import DnsEngine.Effect.Responder.Write.SectionSize
import DnsEngine.Effect.Responder.Write.StageOpt

/-! # `Server::finish` on a staged reply, against `rfc/dns`

`responder::write::Server::finish` stages OPT, sizes the reply against the
channel and has `emit` write the header, the question and the first `count`
records of the sections arena through the codec's encoder.

* `flagsAT`, `flags_gen`: the flag word `flags` builds (QR, the query's
  OPCODE, RD and CD, AA and TC as given, RA, Z and AD clear, the RCODE's low
  four bits), and the header the spec reads from it (`header_gen`).
* `emit_gen`: `emit` of a reply whose question and records stand for a spec
  message (`DnsEncAccept.QMean`, `RMean`, `AMean`) within the field limits and
  the sender rules writes that message's uncompressed encoding, which
  `Dns.Encodes` allows, and keeps `out`'s length. -/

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

/-! ## The flag word -/

/-- The flag word `flags` builds: QR, the query's OPCODE, RD and CD, AA and
TC as given, and the RCODE's low four bits. -/
def flagsAT (q r : Nat) (aa tc : Bool) : Nat :=
  ((((32768 ||| (q &&& 30720)) ||| (q &&& 256)) ||| (q &&& 16)) |||
    (if aa then 1024 else 0) ||| (if tc then 512 else 0)) ||| (r &&& 15)

private theorem low16 (x : Nat) : x % 16 &&& 15 = x % 16 := by
  have := Nat.and_two_pow_sub_one_eq_mod (x % 16) 4
  simpa using this

private theorem low2 (x : Nat) : x % 2 &&& 1 = x % 2 := by
  simp

private theorem low8 (x : Nat) : x % 8 &&& 1 = x % 2 := by
  simp

theorem fa_qr (q r : Nat) (aa tc : Bool) : flagsAT q r aa tc / 2 ^ 15 % 2 ^ 1 = 1 := by
  unfold flagsAT
  cases aa <;> cases tc <;>
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow,
    Bool.false_eq_true, ↓reduceIte] <;> norm_num

theorem fa_opcode (q r : Nat) (aa tc : Bool) :
    flagsAT q r aa tc / 2 ^ 11 % 2 ^ 4 = q / 2 ^ 11 % 2 ^ 4 := by
  unfold flagsAT
  cases aa <;> cases tc <;>
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow,
    Bool.false_eq_true, ↓reduceIte] <;> norm_num [low16]

theorem fa_aa (q r : Nat) (aa tc : Bool) :
    flagsAT q r aa tc / 2 ^ 10 % 2 ^ 1 = if aa then 1 else 0 := by
  unfold flagsAT
  cases aa <;> cases tc <;>
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow,
    Bool.false_eq_true, ↓reduceIte] <;> norm_num

theorem fa_tc (q r : Nat) (aa tc : Bool) :
    flagsAT q r aa tc / 2 ^ 9 % 2 ^ 1 = if tc then 1 else 0 := by
  unfold flagsAT
  cases aa <;> cases tc <;>
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow,
    Bool.false_eq_true, ↓reduceIte] <;> norm_num

theorem fa_rd (q r : Nat) (aa tc : Bool) :
    flagsAT q r aa tc / 2 ^ 8 % 2 ^ 1 = q / 2 ^ 8 % 2 ^ 1 := by
  unfold flagsAT
  cases aa <;> cases tc <;>
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow,
    Bool.false_eq_true, ↓reduceIte] <;> norm_num [low2]

theorem fa_ra (q r : Nat) (aa tc : Bool) : flagsAT q r aa tc / 2 ^ 7 % 2 ^ 1 = 0 := by
  unfold flagsAT
  cases aa <;> cases tc <;>
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow,
    Bool.false_eq_true, ↓reduceIte] <;> norm_num

theorem fa_z (q r : Nat) (aa tc : Bool) :
    flagsAT q r aa tc / 2 ^ 4 % 2 ^ 3 = q / 2 ^ 4 % 2 ^ 1 := by
  unfold flagsAT
  cases aa <;> cases tc <;>
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow,
    Bool.false_eq_true, ↓reduceIte] <;> norm_num [low2, low8]

theorem fa_rcode (q r : Nat) (aa tc : Bool) : flagsAT q r aa tc % 2 ^ 4 = r % 2 ^ 4 := by
  unfold flagsAT
  cases aa <;> cases tc <;>
  simp only [Nat.or_mod_two_pow, Nat.and_mod_two_pow, Bool.false_eq_true, ↓reduceIte] <;>
  norm_num [low16]

theorem flagsAT_lt (q r : Nat) (aa tc : Bool) : flagsAT q r aa tc < 2 ^ 16 := by
  unfold flagsAT
  have hb : ∀ (b : Bool) (k : Nat), k < 2 ^ 16 → (if b then k else 0) < 2 ^ 16 := by
    intro b k hk; cases b
    · simp
    · simp only [↓reduceIte]; exact hk
  refine Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow (by norm_num) (Nat.and_lt_two_pow _ (by norm_num)))
      (Nat.and_lt_two_pow _ (by norm_num))) (Nat.and_lt_two_pow _ (by norm_num)))
    (hb aa 1024 (by norm_num))) (hb tc 512 (by norm_num))) (Nat.and_lt_two_pow _ (by norm_num))

/-- `flags` is `flagsAT`. -/
theorem flags_gen (MI : responder.Memory M Z R B O S X)
    (Q : responder.read.Query) (reply : responder.write.Reply) (tc : Bool) :
    ∃ F, responder.write.Server.flags MI Q reply tc = ok F ∧
      F.val = flagsAT Q.flags.val reply.rcode.val reply.aa tc := by
  obtain ⟨F, hF, hv⟩ := ok_of_spec (DnsEffect.Responder.Write.flags_spec MI Q reply tc)
  exact ⟨F, hF, by rw [hv]; rfl⟩

/-! ## `emit` of a staged reply -/

/-- The question `emit` echoes for `reply` (`Asked`) stands for the spec
question `x` (`DnsEncAccept.QMean` of its fields): the stage's first
`qname_len` octets hold `x`'s name, QTYPE and QCLASS are `x`'s. -/
def QMeanAt (bytes : Slice Std.U8) (reply : responder.write.Reply) (x : Dns.Question) : Prop :=
  reply.qname_len.val ≤ bytes.length ∧
  (∃ t, Dns.decodeName (DnsEncWalk.spec bytes) [] reply.qname_len.val (0#usize : Std.Usize).val =
    .ok (x.qname, reply.qname_len.val, t)) ∧
  x.qtype.val = reply.qtype.val ∧ x.qclass.val = reply.qclass.val

theorem QMeanAt.qmean {bytes : Slice Std.U8} {reply : responder.write.Reply} {x : Dns.Question}
    {a : fictionet_proto_dns.dns_message.Question} (ha : DnsEffect.Responder.Write.Asked reply a)
    (h : QMeanAt bytes reply x) : DnsEncAccept.QMean bytes a x := by
  unfold DnsEncAccept.QMean
  rw [ha.nameStart, ha.nameEnd, ha.kind, ha.klass]
  exact h

/-- The questions `emit` hands the encoder stand for `mq`: when the reply
echoes the question, the question it builds (`QMeanAt`), else none. -/
def QuestionsMean (bytes : Slice Std.U8) (reply : responder.write.Reply) (mq : List Dns.Question) :
    Prop :=
  if reply.echo then ∃ x, mq = [x] ∧ QMeanAt bytes reply x else mq = []


/-- The server holds the message `m` for `emit`: the first `count` rows and the question stand for it, over the octets `bytes` of the stage, and a
server may send it. -/
structure HoldsMessage (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (reply : responder.write.Reply) (tc : Bool) (count : Std.Usize)
    (st : Slice Std.U8) (rows : Slice fictionet_proto_dns.dns_message.Record) (bytes : Slice Std.U8) (m : Dns.Message) : Prop where
  stage_ref : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st
  staged_le : reply.staged.val ≤ st.length
  stage_max : st.length + 65600 ≤ Usize.max
  sections_ref : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows
  count_le : count.val ≤ rows.length
  sections_le : reply.answers.val + reply.authorities.val ≤ count.val
  octets : bytes.val = st.val.take reply.staged.val
  header : m.header = Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
    Dns.beBytes 2 (flagsAT Q.flags.val reply.rcode.val reply.aa tc))
  question : QuestionsMean bytes reply m.question
  answers : List.Forall₂ (DnsEncAccept.RMean bytes) (rows.val.slice 0 reply.answers.val) m.answer
  authorities : List.Forall₂ (DnsEncAccept.RMean bytes)
    (rows.val.slice reply.answers.val (reply.answers.val + reply.authorities.val)) m.authority
  additionals : List.Forall₂ (DnsEncAccept.AMean bytes)
    (rows.val.slice (reply.answers.val + reply.authorities.val) count.val) m.additional
  allowed : Dns.Wire.MessageFits m ∧ Dns.SenderRules m

section Held
variable {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {Q : responder.read.Query}
  {reply : responder.write.Reply} {tc : Bool} {count : Std.Usize} {st bytes : Slice Std.U8}
  {rows : Slice fictionet_proto_dns.dns_message.Record} {m : Dns.Message}

theorem HoldsMessage.short (is : HoldsMessage MI s Q reply tc count st rows bytes m) : bytes.length + 65600 ≤ Usize.max := by
  have := is.stage_max
  have : bytes.length ≤ st.length := by
    simp only [Slice.length, is.octets, List.length_take]; omega
  omega

/-- Every message that `emit` can hand the encoder stands for `m`. -/
theorem HoldsMessage.mean (is : HoldsMessage MI s Q reply tc count st rows bytes m) {F : Std.U16}
    (flags : responder.write.Server.flags MI Q reply tc = ok F) {qs : Slice fictionet_proto_dns.dns_message.Question}
    {msg : fictionet_proto_dns.dns_message.Message} {staged : Slice Std.U8} (questions : DnsEffect.Responder.Write.Questions reply qs)
    (sections : DnsEffect.Responder.Write.Sections Q F qs rows reply count msg) (stagedOctets : staged.val = st.val.slice 0 reply.staged.val) :
    staged = bytes ∧ DnsEncAccept.Mean msg bytes m := by
  obtain ⟨_, flags', value⟩ := flags_gen MI Q reply tc
  rw [flags, ok.injEq] at flags'
  subst flags'
  refine ⟨Slice.ext _ _ (by rw [stagedOctets, is.octets]; simp [List.slice]),
    DnsEncoderFields.mean_iff.mpr
      { header := by rw [sections.id, sections.flags, is.header, value], questions := ?_,
        answers := by rw [sections.answers]; exact is.answers,
        authorities := by rw [sections.authorities]; exact is.authorities,
        additionals := by rw [sections.additionals]; exact is.additionals }⟩
  have asks := is.question
  rw [sections.questions]
  cases questions with
  | echoed echo single asked =>
    simp only [QuestionsMean, echo, ↓reduceIte] at asks
    obtain ⟨x, hx, hqx⟩ := asks
    rw [single, hx]
    exact .cons (hqx.qmean asked) .nil
  | silent echo empty =>
    simp only [QuestionsMean, echo, Bool.false_eq_true, ↓reduceIte] at asks
    rw [empty, asks]
    exact .nil

end Held

/-- `emit` of a reply whose question and first `count` rows stand for the spec
message `m` (with the stage's first `staged` octets as the names' and RDATA's
octets), within the field limits and the sender rules, writes `m`'s
uncompressed encoding into any `out` that holds it, keeps `out`'s length,
and changes only the encoder's scratch. -/
theorem emit_gen {MI : responder.Memory M Z R B O S X} {self : responder.Server M Z R B O S X}
    {Q : responder.read.Query} {reply : responder.write.Reply} {tc : Bool} {count : Std.Usize} (size : Std.Usize)
    {out st : Slice Std.U8} {rows : Slice fictionet_proto_dns.dns_message.Record}
    {bytes : Slice Std.U8} {m : Dns.Message} (is : HoldsMessage MI self Q reply tc count st rows bytes m)
    (hout : (Dns.Encode.message m).length ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ n sc' out', responder.write.Server.emit MI self Q reply tc count size out =
        ok (.Reply n, { self with scratch := sc' }, out') ∧
      n.val = (Dns.Encode.message m).length ∧
      (out'.val.map (fun x : Std.U8 => UInt8.ofBitVec x.bv)).take n.val = Dns.Encode.message m ∧
      out'.length = out.length := by
  obtain ⟨F, hF, -⟩ := flags_gen MI Q reply tc
  have hst := is.stage_ref; have hrows := is.sections_ref; have hstg := is.staged_le
  have hcnt := is.count_le; have hans := is.sections_le; have hfits := is.allowed
  -- the encoder takes each such message and writes it into `out`
  have hwrites : ∀ msg, DnsEncAccept.Mean msg bytes m → ∃ w sc',
      fictionet_proto_dns.dns_message.Message.emitter msg bytes self.scratch = ok (.Ok w, sc') ∧
      ∃ n w' out', DnsEncoderFields.EmitWrites m w out n w' out' := by
    intro msg hm
    have hmf := DnsEncoderFields.mean_iff.mp hm
    obtain ⟨res, sc', hem, hres⟩ := DnsEncoder.emitter_rfc msg bytes self.scratch m is.short
      hmf.header hmf.questions hmf.answers hmf.authorities
      (hmf.additionals.imp (fun r a h => by cases a <;> exact h))
    cases DnsEncoderFields.emitted_of hres with
    | wrote fits rules writes => exact ⟨_, sc', hem, writes out hout hout'⟩
    | refused no => exact absurd hfits no
  obtain ⟨⟨res, s', out'⟩, hy⟩ := DnsEffect.Responder.Write.emit_ends MI hst hrows hcnt hstg hans hF
    (fun qs msg staged questions sections stagedOctets => by
      obtain ⟨rfl, hm⟩ := is.mean hF questions sections stagedOctets
      obtain ⟨w, sc', hem, n, w', o', hw⟩ := hwrites msg hm
      exact ⟨_, sc', hem, fun w2 h2 => by cases h2; exact ⟨_, hw.run⟩⟩)
  cases (DnsEffect.Responder.Write.emit_effect MI _ _ _ _ _ _ _ _ _ _).mp hy with
  | unfit stageView rowsView sum over =>
    rw [hst, ok.injEq] at stageView
    rw [hrows, ok.injEq] at rowsView
    subst stageView rowsView
    omega
  | refused stageView rowsView sum rowsFit stageFit sectionsFit flags questions message
      stagedOctets encode =>
    rw [hst, ok.injEq] at stageView
    rw [hrows, ok.injEq] at rowsView
    rw [hF, ok.injEq] at flags
    subst stageView rowsView flags
    obtain ⟨rfl, hm⟩ := is.mean hF questions message stagedOctets
    obtain ⟨w, sc', hem, -⟩ := hwrites _ hm
    rw [hem] at encode
    simp at encode
  | encoded stageView rowsView sum rowsFit stageFit sectionsFit flags questions message
      stagedOctets encode write =>
    rw [hst, ok.injEq] at stageView
    rw [hrows, ok.injEq] at rowsView
    rw [hF, ok.injEq] at flags
    subst stageView rowsView flags
    obtain ⟨rfl, hm⟩ := is.mean hF questions message stagedOctets
    obtain ⟨w, sc', hem, n, w', o', hw⟩ := hwrites _ hm
    rw [hem, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at encode
    obtain ⟨rfl, rfl⟩ := encode
    rw [hw.run, ok.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at write
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := write
    exact ⟨n, _, o', by rw [hy]; rfl, hw.len, hw.take, hw.same_len⟩

/-! ## Staging octets and the OPT record -/

/-- `stage` of `len` octets of `x` from `fr` at the end of the stage, when they
fit: the octets are copied there and `staged` moves past them. -/
structure StageGenAt (MI : responder.Memory M Z R B O S X) (s0 : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (x : Slice Std.U8) (fr len : Std.Usize) (st : Slice Std.U8)
    (t : S) (st' : Slice Std.U8) (i : Std.Usize) : Prop where
  ok_eq : responder.write.Server.stage MI s0 reply x fr len =
    ok (some reply.staged, { s0 with arenas := { s0.arenas with stage := t } },
      { reply with staged := i })
  staged_val : i.val = reply.staged.val + len.val
  stage_ref : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st'
  len_eq : st'.length = st.length
  val_eq : st'.val = DnsEffect.Responder.Names.copied x.val st.val fr.val reply.staged.val len.val

theorem stage_gen (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (x : Slice Std.U8) (fr len : Std.Usize) (st : Slice Std.U8)
    (hlaw : DnsResponderArena.Lawful MI.coreconvertAsRefSelf_StageSliceU8Inst
      MI.coreconvertAsMutSelf_StageSliceU8Inst)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st)
    (hx : fr.val + len.val ≤ x.length) (hroom : reply.staged.val + len.val ≤ st.length)
    (hmax : st.length + 65600 ≤ Usize.max) (hxm : x.length + 65600 ≤ Usize.max) :
    ∃ t st' i, StageGenAt MI self reply x fr len st t st' i := by
  obtain ⟨s0, back, hLw7⟩ := hlaw self.arenas.stage; have hm := hLw7.as_mut; have hr := hLw7.as_ref; have hb := hLw7.write_back
  rw [hst, ok.injEq] at hr
  subst hr
  obtain ⟨b, out1, hcp, _hr5⟩ := DnsResponderEcho.copy_spec x st fr len reply.staged
    (by omega) (by omega)
  obtain ⟨hbb, hbt, -⟩ := _hr5
  have hbtrue : b = true := hbb.mpr ⟨hx, hroom⟩
  subst hbtrue
  have hv := hbt rfl
  have hl : out1.length = st.length := by
    have := DnsEffect.Responder.Names.copied_length x.val st.val fr.val reply.staged.val len.val
      (by simpa [Slice.length] using hx) (by simpa [Slice.length] using hroom)
    simp [Slice.length, hv, this]
  obtain ⟨i, hi, hiv⟩ : ∃ i : Std.Usize, reply.staged + len = ok i ∧ i.val = reply.staged.val + len.val := by
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := reply.staged) (y := len) (by scalar_tac))
    exact ⟨z, hz, by simpa using hzv⟩
  exact ⟨back out1, out1, i, {
    ok_eq := (DnsEffect.Responder.Write.stage_effect MI _ _ _ _ _ _ _ _).mpr (.copied hm hcp hiv),
    staged_val := hiv, stage_ref := hb out1 hl, len_eq := hl, val_eq := hv }⟩

/-- The extended RCODE, VERSION 0 and DO bit in an OPT record's TTL. -/
theorem ttl_gen (rcode : Std.U16) (hrc : rcode.val ≤ 16) (d : Bool) :
    ∃ i1 t : Std.U32, UScalar.cast .U32 rcode >>> 4#i32 = ok i1 ∧ i1 <<< 24#i32 = ok t ∧
      (if d then ok (t ||| 32768#u32) else ok t : Result Std.U32) =
        ok (if d then t ||| 32768#u32 else t) ∧
      (if d then t ||| 32768#u32 else t).val = rcode.val / 16 * 2 ^ 24 + (if d then 2 ^ 15 else 0) := by
  obtain ⟨i1, t, htb⟩ := DnsResponderError.ttl_spec rcode hrc
  have hi1 := htb.shift; have ht := htb.shl; have htv := htb.val; have horv := htb.or_val
  refine ⟨i1, t, hi1, ⟨ht, by cases d <;> rfl, ?_⟩⟩
  cases d <;> simp [htv, horv]

/-- The DO bit `stage_opt` copies from the query's OPT (RFC 3225 3). -/
def doOf (Q : responder.read.Query) : Bool :=
  match Q.opt with
  | none => false
  | some o => (o.ttl.val / 2 ^ 15 % 2 == 1)

theorem dnssec_ok_val (o : responder.read.Opt) :
    responder.read.Opt.dnssec_ok o = ok (o.ttl.val / 2 ^ 15 % 2 == 1) :=
  DnsEffect.Responder.Read.dnssec_ok_eq o

/-- `doOf` is the DO bit `stage_opt` reads. -/
theorem dnssec_doOf (Q : responder.read.Query) : DnsEffect.Responder.Write.DnssecOk Q (doOf Q) := by
  cases hq : Q.opt with
  | none => rw [show doOf Q = false by simp [doOf, hq]]; exact .absent hq
  | some o =>
    rw [show doOf Q = (o.ttl.val / 2 ^ 15 % 2 == 1) by simp [doOf, hq]]
    exact .present hq (dnssec_ok_val o)

/-- The OPT TTL `ttl_gen` builds is `optTtl`. -/
theorem opt_ttl (rcode : Std.U16) (hrc : rcode.val ≤ 16) (d : Bool) :
    rcode.val / 16 * 2 ^ 24 + (if d then 2 ^ 15 else 0) = DnsEffect.Responder.Write.optTtl rcode d := by
  rw [DnsEffect.Responder.Write.optTtl, Nat.mod_eq_of_lt (by omega)]
  cases d <;> simp

/-- The EDE option `stage_opt` stages for a blocked name: INFO-CODE 15,
Blocked, no EXTRA-TEXT (RFC 8914 2, 4.16). -/
def edeOctets : List Std.U8 := [0#u8, 15#u8, 0#u8, 2#u8, 0#u8, 15#u8]

/-- `stage_opt` on a reply with room for OPT's root octet and the Blocked
option: the OPT record owned by the root octet staged at `staged`, with the
offered payload size, the RCODE's upper bits, VERSION 0, the query's DO bit,
and the Blocked option staged right after the root when the reply carries it. -/
structure StageOptGenOut (MI : responder.Memory M Z R B O S X) (s0 : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (reply : responder.write.Reply) (st : Slice Std.U8) : Type where
  stage : S
  st' : Slice Std.U8
  opt_record : fictionet_proto_dns.dns_message.Record
  staged : Std.Usize
  ok_eq : responder.write.Server.stage_opt MI s0 Q reply =
    ok (some opt_record, { s0 with arenas := { s0.arenas with stage := stage } },
      { reply with staged := staged })
  staged_val : staged.val = reply.staged.val + 1 + (if reply.blocked then 6 else 0)
  name_start : opt_record.name.wire.start.val = reply.staged.val
  name_end : opt_record.name.wire.end.val = reply.staged.val + 1
  kind_opt : opt_record.kind = 41#u16
  class_eq : opt_record.class = s0.config.udp_payload
  ttl_val : opt_record.ttl.val = reply.rcode.val / 16 * 2 ^ 24 + (if doOf Q then 2 ^ 15 else 0)
  data_start : opt_record.data.start.val = reply.staged.val + 1
  data_end : opt_record.data.end.val = reply.staged.val + 1 + (if reply.blocked then 6 else 0)
  stage_ref : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref stage = ok st'
  len_eq : st'.length = st.length
  val_eq : st'.val = st.val.take reply.staged.val ++ (0#u8 :: (if reply.blocked then edeOctets else [])) ++
    st.val.drop (reply.staged.val + 1 + (if reply.blocked then 6 else 0))

theorem stage_opt_gen (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (reply : responder.write.Reply) (st : Slice Std.U8)
    (hlaw : DnsResponderArena.Lawful MI.coreconvertAsRefSelf_StageSliceU8Inst
      MI.coreconvertAsMutSelf_StageSliceU8Inst)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st)
    (hroom : reply.staged.val + 7 ≤ st.length) (hmax : st.length + 65600 ≤ Usize.max)
    (hrc : reply.rcode.val ≤ 16) :
    Nonempty (StageOptGenOut MI self Q reply st) := by
  have hroot : (Array.to_slice (Array.make 1#usize [0#u8])).length = 1 := by simp [Array.to_slice]
  obtain ⟨t1, st1, i1, _hsg1⟩ := stage_gen MI self reply
    (Array.to_slice (Array.make 1#usize [0#u8])) 0#usize 1#usize st hlaw hst
    (by simp [Array.to_slice]) (by simp only [Slice.length] at hroom ⊢; simp; omega) hmax
    (by simp only [Slice.length] at hroom hmax ⊢; simp [Array.to_slice]; omega)
  have hs1 := _hsg1.ok_eq; have hi1 := _hsg1.staged_val; have hst1 := _hsg1.stage_ref
  have hl1 := _hsg1.len_eq; have hv1 := _hsg1.val_eq
  obtain ⟨j1, t0, hj1, _hr3⟩ := ttl_gen reply.rcode hrc false; obtain ⟨ht0, -, -⟩ := _hr3
  obtain ⟨u1, ut, hu1, _hr2⟩ := ttl_gen reply.rcode hrc (doOf Q); obtain ⟨hut, hif, hval⟩ := _hr2
  have hcopy1 : st1.val = st.val.take reply.staged.val ++ [0#u8] ++
      st.val.drop (reply.staged.val + 1) := by
    rw [hv1]; simp [DnsEffect.Responder.Names.copied, Array.to_slice]
  cases hbk : reply.blocked with
  | false =>
    obtain ⟨r1, hr1, hr1v⟩ : ∃ r1 : Std.Usize, reply.staged + 1#usize = ok r1 ∧
        r1.val = reply.staged.val + 1 := by
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := reply.staged) (y := 1#usize) (by scalar_tac))
      exact ⟨z, hz, by simpa using hzv⟩
    obtain ⟨r2, hr2, hr2v⟩ : ∃ r2 : Std.Usize, i1 + 0#usize = ok r2 ∧ r2.val = i1.val := by
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := i1) (y := 0#usize) (by scalar_tac))
      exact ⟨z, hz, by simpa using hzv⟩
    refine ⟨{
      stage := t1, st' := st1,
      opt_record := { fictionet_proto_dns.dns_message.Record.EMPTY with
                      «name».wire.start := reply.staged, «name».wire.«end» := r1, kind := 41#u16,
                      «class» := self.config.udp_payload,
                      ttl := (if doOf Q then ut ||| 32768#u32 else ut), data.start := i1,
                      data.«end» := r2 },
      staged := i1, ok_eq := ?_, staged_val := by simp [hbk, hi1],
      name_start := rfl, name_end := by simp [hr1v], kind_opt := rfl, class_eq := rfl,
      ttl_val := ?_, data_start := by simp [hi1], data_end := by simp [hbk, hr2v, hi1],
      stage_ref := hst1, len_eq := hl1, val_eq := by simpa [hbk] using hcopy1 }⟩
    · exact (DnsEffect.Responder.Write.stage_opt_effect MI _ _ _ _ _ _).mpr
        (.plain hs1 hbk (dnssec_doOf Q)
          { ownerStart := rfl, ownerEnd := hr1v, kind := rfl, payload := rfl,
            ttl := by simp only; rw [hval]; exact opt_ttl reply.rcode hrc (doOf Q),
            dataStart := rfl, dataEnd := by simp only [hr2v]; simp })
    · simp only
      rw [hval]
  | true =>
    have hede : (Array.to_slice responder.write.EDE_BLOCKED).val = edeOctets := by
      simp [Array.to_slice, DnsEffect.Responder.Write.EDE_BLOCKED_val, edeOctets]
    have hedel : (Array.to_slice responder.write.EDE_BLOCKED).length = 6 := by
      simp [Slice.length, hede, edeOctets]
    have hlen6 : Slice.len (Array.to_slice responder.write.EDE_BLOCKED) = 6#usize := by
      apply UScalar.eq_of_val_eq; simp []
    obtain ⟨t2, st2, i2, _hsg2⟩ := stage_gen MI
      { self with arenas := { self.arenas with stage := t1 } } { reply with staged := i1 }
      (Array.to_slice responder.write.EDE_BLOCKED) 0#usize 6#usize st1 hlaw hst1
      (by simp []) (by simp only [Slice.length] at hroom hl1 ⊢; simp [hi1]; omega)
      (by rw [hl1]; exact hmax) (by rw [hedel]; simp only [Slice.length] at hroom hmax; omega)
    have hs2 := _hsg2.ok_eq; have hi2 := _hsg2.staged_val; have hst2 := _hsg2.stage_ref
    have hl2 := _hsg2.len_eq; have hv2 := _hsg2.val_eq
    obtain ⟨r1, hr1, hr1v⟩ : ∃ r1 : Std.Usize, reply.staged + 1#usize = ok r1 ∧
        r1.val = reply.staged.val + 1 := by
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := reply.staged) (y := 1#usize) (by scalar_tac))
      exact ⟨z, hz, by simpa using hzv⟩
    obtain ⟨r2, hr2, hr2v⟩ : ∃ r2 : Std.Usize, i1 + 6#usize = ok r2 ∧ r2.val = i1.val + 6 := by
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := i1) (y := 6#usize) (by scalar_tac))
      exact ⟨z, hz, by simpa using hzv⟩
    refine ⟨{
      stage := t2, st' := st2,
      opt_record := { fictionet_proto_dns.dns_message.Record.EMPTY with
                      «name».wire.start := reply.staged, «name».wire.«end» := r1, kind := 41#u16,
                      «class» := self.config.udp_payload,
                      ttl := (if doOf Q then ut ||| 32768#u32 else ut), data.start := i1,
                      data.«end» := r2 },
      staged := i2, ok_eq := ?_, staged_val := by simp [hbk, hi2, hi1],
      name_start := rfl, name_end := by simp [hr1v], kind_opt := rfl, class_eq := rfl,
      ttl_val := ?_, data_start := by simp [hi1], data_end := by simp [hbk, hr2v, hi1],
      stage_ref := hst2, len_eq := by rw [hl2, hl1], val_eq := ?_ }⟩
    · have hs2' : responder.write.Server.stage MI { self with arenas := { self.arenas with stage := t1 } }
          { reply with staged := i1 } DnsEffect.Responder.Write.edeBlocked 0#usize
          (Slice.len DnsEffect.Responder.Write.edeBlocked) =
            ok (some i1, { self with arenas := { self.arenas with stage := t2 } },
              { reply with staged := i2 }) := by
        rw [show DnsEffect.Responder.Write.edeBlocked = Array.to_slice responder.write.EDE_BLOCKED from rfl,
          hlen6]
        exact hs2
      exact (DnsEffect.Responder.Write.stage_opt_effect MI _ _ _ _ _ _).mpr
        (.coded hs1 hbk hs2' (dnssec_doOf Q)
          { ownerStart := rfl, ownerEnd := hr1v, kind := rfl, payload := rfl,
            ttl := by simp only; rw [hval]; exact opt_ttl reply.rcode hrc (doOf Q),
            dataStart := rfl, dataEnd := by simp only [hr2v, hbk]; simp })
    · simp only
      rw [hval]
    · have hA : (st.val.take reply.staged.val ++ [0#u8]).length = reply.staged.val + 1 := by
        simp only [Slice.length] at hroom; simp; omega
      have h1 : st1.val.take (reply.staged.val + 1) = st.val.take reply.staged.val ++ [0#u8] := by
        rw [hcopy1]; exact List.take_left' hA
      have h2 : st1.val.drop (reply.staged.val + 1 + 6) = st.val.drop (reply.staged.val + 1 + 6) := by
        rw [hcopy1, ← List.drop_drop, List.drop_left' hA, List.drop_drop]
      rw [hv2, hede, hi1]
      simp only [DnsEffect.Responder.Names.copied, List.drop_zero,
        show (1#usize : Std.Usize).val = 1 from rfl, show (6#usize : Std.Usize).val = 6 from rfl,
        show (0#usize : Std.Usize).val = 0 from rfl]
      rw [h1, h2]
      simp [hbk, edeOctets]

/-! ## Sizes -/

/-- The octets of a row with every name in line: owner, ten octets of TYPE,
CLASS, TTL and RDLENGTH, and RDATA (RFC 1035 4.1.3). -/
def recSize (r : fictionet_proto_dns.dns_message.Record) : Nat :=
  (r.name.wire.end.val - r.name.wire.start.val) + 10 + (r.data.end.val - r.data.start.val)

/-- The octets of rows `from` to `to`. -/
def sizeSum (rows : List fictionet_proto_dns.dns_message.Record) (fr upto : Nat) : Nat :=
  ((rows.slice fr upto).map recSize).sum

theorem sat_val (x y : Std.Usize) :
    (core.num.Usize.saturating_add x y).val = min Usize.max (x.val + y.val) := by
  rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]

/-- `record_size` is a row's size, saturating at the largest usize. -/
theorem record_size_spec (r : fictionet_proto_dns.dns_message.Record) :
    ∃ v : Std.Usize, responder.write.record_size r = ok v ∧ v.val = min Usize.max (recSize r) := by
  have ha := DnsEffect.Codec.span_len_eq r.name.wire
  have hb := DnsEffect.Codec.span_len_eq r.data
  refine ⟨_, (DnsEffect.Responder.Write.record_size_effect r _).mpr (.sized ha hb), ?_⟩
  rw [sat_val, sat_val, DnsEffect.Codec.spanLen_val, DnsEffect.Codec.spanLen_val]
  have h10 : (10#usize : Std.Usize).val = 10 := rfl
  rw [h10]; unfold recSize; omega

theorem slice_cons_at {α : Type} (l : List α) (n upto : Nat) (h1 : n < upto) (h2 : upto ≤ l.length) :
    l.slice n upto = l[n]'(by omega) :: l.slice (n + 1) upto := by
  unfold List.slice
  rw [List.drop_eq_getElem_cons (by omega)]
  rw [show upto - n = (upto - (n + 1)) + 1 by omega, List.take_succ_cons]

theorem sizeSum_step (rows : List fictionet_proto_dns.dns_message.Record) (n upto : Nat)
    (h1 : n < upto) (h2 : upto ≤ rows.length) :
    sizeSum rows n upto = recSize (rows[n]'(by omega)) + sizeSum rows (n + 1) upto := by
  unfold sizeSum
  rw [slice_cons_at rows n upto h1 h2]
  simp

theorem sizeSum_nil (rows : List fictionet_proto_dns.dns_message.Record) (n : Nat) :
    sizeSum rows n n = 0 := by
  simp [sizeSum, List.slice]

theorem row_spec (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (rows : Slice fictionet_proto_dns.dns_message.Record)
    (hrows : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows)
    (n : Std.Usize) (hn : n.val < rows.length) :
    responder.write.Server.row MI self n = ok (rows.val[n.val]'(by simpa [Slice.length] using hn)) := by
  exact DnsEffect.Responder.Write.row_of_lt MI hrows hn

/-- `section_size`'s loop adds up the rows' sizes, saturating at the
largest usize. -/
theorem size_walk_spec (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (rows : Slice fictionet_proto_dns.dns_message.Record)
    (hrows : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows)
    (upto : Std.Usize) (hup : upto.val ≤ rows.length) :
    ∀ (k : Nat) (size n : Std.Usize), upto.val - n.val = k → n.val ≤ upto.val →
      ∃ v : Std.Usize, DnsEffect.Responder.Write.SizeWalk MI self upto size n v ∧
        v.val = min Usize.max (size.val + sizeSum rows.val n.val upto.val) := by
  intro k
  induction k with
  | zero =>
    intro size n hk hn
    have he : n.val = upto.val := by omega
    refine ⟨size, .done (by omega), by rw [he, sizeSum_nil]; simp; scalar_tac⟩
  | succ k ih =>
    intro size n hk hn
    have hnl : n.val < rows.length := by omega
    have hrl : upto.val ≤ rows.val.length := by simpa [Slice.length] using hup
    have hstep := sizeSum_step rows.val n.val upto.val (by omega) hrl
    obtain ⟨i, hi, hiv⟩ := record_size_spec (rows.val[n.val]'(by simpa [Slice.length] using hnl))
    obtain ⟨n1, -, hn1v⟩ := ok_of_spec (UScalar.add_spec (x := n) (y := 1#usize) (by scalar_tac))
    have hn1v' : n1.val = n.val + 1 := by simpa using hn1v
    obtain ⟨v, hv, hvv⟩ := ih (core.num.Usize.saturating_add size i) n1 (by omega) (by omega)
    refine ⟨v, .step (by omega) (row_spec MI self rows hrows n hnl) hi hn1v' hv, ?_⟩
    rw [hvv, sat_val, hiv, hn1v', hstep]; omega

/-! ## Rows written in full -/

/-- A row of the sections arena whose owner and RDATA are the RR `x`'s
written in full in `bytes` (no compression pointer, RFC 1035 4.1.4 permits
that), with its TYPE, CLASS and TTL, and `x` within the field limits. -/
structure RowFlat (bytes : List Std.U8) (r : fictionet_proto_dns.dns_message.Record) (x : Dns.RR) : Prop where
  not_opt : r.kind.val ≠ 41
  type_eq : x.type.val = r.kind.val
  class_eq : x.rclass.val = r.class.val
  ttl_eq : x.ttlRaw.val = r.ttl.val
  name_end : r.name.wire.end.val = r.name.wire.start.val + x.name.flat.length
  name_at : Dns.Wire.At (wireOf bytes) r.name.wire.start.val x.name.flat
  data_end : r.data.end.val = r.data.start.val + (Dns.flatRData x.rdata).length
  data_at : Dns.Wire.At (wireOf bytes) r.data.start.val (Dns.flatRData x.rdata)
  data_le : r.data.end.val ≤ bytes.length
  name_valid : x.name.Valid
  rdata_fits : Dns.Wire.RData.Fits (Dns.rdataFormat x.type.val x.rclass.val) x.rdata

theorem at_length {msg : Dns.Bytes} {p : Nat} {x : Dns.Bytes} (h : Dns.Wire.At msg p x)
    (hx : 0 < x.length) : p + x.length ≤ msg.length := by
  obtain ⟨post, h⟩ := h
  by_cases hp : p ≤ msg.length
  · have := congrArg List.length h
    simp at this
    omega
  · rw [List.drop_eq_nil_of_le (by omega)] at h
    cases x with
    | nil => simp at hx
    | cons _ _ => simp at h

theorem at_prefix {a b : List Std.U8} (hab : a <+: b) {p : Nat} {x : Dns.Bytes}
    (h : Dns.Wire.At (wireOf a) p x) : Dns.Wire.At (wireOf b) p x := by
  cases x with
  | nil => exact ⟨(wireOf b).drop p, rfl⟩
  | cons c x =>
  have hp : p + (c :: x).length ≤ (wireOf a).length := at_length h (by simp)
  obtain ⟨post, h⟩ := h
  obtain ⟨t, rfl⟩ := hab
  refine ⟨post ++ wireOf t, ?_⟩
  simp only [wireOf, List.map_append] at h hp ⊢
  rw [List.drop_append_of_le_length (by simp at hp ⊢; omega), h, List.append_assoc]

theorem rowFlat_prefix {a b : List Std.U8} (hab : a <+: b) {r : fictionet_proto_dns.dns_message.Record}
    {x : Dns.RR} (h : RowFlat a r x) : RowFlat b r x :=
  { h with
    name_at := at_prefix hab h.name_at
    data_at := at_prefix hab h.data_at
    data_le := le_trans h.data_le hab.length_le }

/-- A row written in full stands for its RR (`DnsEncAccept.RMean`). -/
theorem rMean_of_flat (bytes : Slice Std.U8) (r : fictionet_proto_dns.dns_message.Record) (x : Dns.RR)
    (h : RowFlat bytes.val r x) : DnsEncAccept.RMean bytes r x := by
  have h2 := h.type_eq; have h3 := h.class_eq; have h4 := h.ttl_eq
  have h5 := h.name_end; have h6 := h.name_at; have h7 := h.data_end
  have h8 := h.data_at; have he := h.data_le; have h9 := h.name_valid; have h10 := h.rdata_fits
  have hfl : 0 < x.name.flat.length := by
    rw [Dns.Wire.length_flat]; unfold Dns.Name.wireLength
    induction x.name <;> simp_all
  have hl6 := at_length h6 hfl
  have hw : (wireOf bytes.val).length = bytes.length := by simp [wireOf, Slice.length]
  obtain ⟨t1, hd1⟩ := Dns.Wire.decodeName_flat (wireOf bytes.val) [] h9 h6 (limit := r.name.wire.end.val)
    (by omega)
  have hfmt : Dns.rdataFormat r.kind.val r.class.val = Dns.rdataFormat x.type.val x.rclass.val := by
    rw [h2, h3]
  obtain ⟨t2, hd2⟩ := Dns.Wire.decodeRData_enc (wireOf bytes.val) false [] _ x.rdata h10 h8
  refine ⟨by omega, ⟨t1, ?_⟩, h2, ⟨h3, h4, by omega, ⟨he, ⟨t2, ?_⟩, ?_⟩⟩⟩
  · have := hd1; rw [← h5] at this; exact this
  · rw [hfmt, h7]; exact hd2
  · have := Dns.Wire.at_slice h8
    rw [h7, show r.data.start.val + (Dns.flatRData x.rdata).length - r.data.start.val =
      (Dns.flatRData x.rdata).length by omega]
    exact this

theorem length_beBytes' (k v : Nat) : (Dns.beBytes k v).length = k := Dns.Wire.length_beBytes k v

/-- The size of a row written in full is its RR's encoding. -/
theorem recSize_flat (bytes : List Std.U8) (r : fictionet_proto_dns.dns_message.Record) (x : Dns.RR)
    (h : RowFlat bytes r x) : recSize r = (Dns.Encode.rr x).length := by
  have h5 := h.name_end; have h7 := h.data_end
  unfold recSize Dns.Encode.rr
  simp only [List.length_append, Dns.Wire.length_beBytes]
  omega

/-! ## The OPT row -/

/-- The Blocked option (RFC 8914 2, 4.16): INFO-CODE 15, no EXTRA-TEXT. -/
def edeBlocked : Dns.EdnsOption := ⟨15, [0, 15]⟩

/-- The OPT record `stage_opt` stages for a reply: the offered payload size,
the RCODE's upper eight bits, VERSION 0, the query's DO bit, Z clear, and the
Blocked option for a blocked name. -/
def optOf (payload : Std.U16) (rcode : Nat) (d blocked : Bool) : Dns.Opt :=
  { udpPayloadSize := ⟨payload.val, by scalar_tac⟩
    extendedRcode := ⟨rcode / 16 % 256, Nat.mod_lt _ (by norm_num)⟩
    version := 0, dnssecOk := d, z := 0
    options := if blocked then [edeBlocked] else [] }

theorem wire_ede : wireOf edeOctets = [0, 15, 0, 2, 0, 15] := by
  simp [wireOf, edeOctets]

theorem spec_eq (bytes : Slice Std.U8) : DnsEncWalk.spec bytes = wireOf bytes.val := rfl

theorem decodeOptions_ede (msg : Dns.Bytes) (p : Nat) (h : Dns.Wire.At msg p [0, 15, 0, 2, 0, 15]) :
    Dns.decodeOptions msg (p + 6) p = .ok [edeBlocked] := by
  have hb2 : Dns.be16 msg (p + 2) = 2 := by
    rw [Dns.Wire.at_be16_in h (i := 2) (by simp)]; decide
  have hb0 : Dns.be16 msg p = 15 := by
    have := Dns.Wire.at_be16_in h (i := 0) (by simp)
    rw [Nat.add_zero] at this; rw [this]; decide
  have hsl : Dns.slice msg (p + 4) 2 = [0, 15] := by
    rw [Dns.Wire.at_slice_in h (i := 4) (by simp)]; decide
  rw [Dns.decodeOptions]
  simp only [show p < p + 6 by omega, ↓reduceDIte, hb2, show p + 4 + 2 ≤ p + 6 by omega, ↓reduceIte]
  rw [Dns.decodeOptions]
  simp only [show ¬ (p + 4 + 2 < p + 6) by omega, ↓reduceDIte, hb0, hsl]
  rfl

theorem decodeOptions_empty (msg : Dns.Bytes) (p : Nat) : Dns.decodeOptions msg p p = .ok [] := by
  rw [Dns.decodeOptions]; simp

/-- The OPT row `stage_opt` made stands for `optOf` (`DnsEncAccept.AMean`)
in any octets that hold the staged root and option where they were staged. -/
theorem opt_row_amean (bytes : Slice Std.U8) (rec : fictionet_proto_dns.dns_message.Record)
    (payload : Std.U16) (rcode : Std.U16) (hrc : rcode.val ≤ 16) (d blocked : Bool) (s : Nat)
    (hn1 : rec.name.wire.start.val = s) (hn2 : rec.name.wire.end.val = s + 1)
    (hk : rec.kind = 41#u16) (hc : rec.class = payload)
    (httl : rec.ttl.val = rcode.val / 16 * 2 ^ 24 + (if d then 2 ^ 15 else 0))
    (hd1 : rec.data.start.val = s + 1) (hd2 : rec.data.end.val = s + 1 + (if blocked then 6 else 0))
    (hat : Dns.Wire.At (wireOf bytes.val) s (0 :: (if blocked then [0, 15, 0, 2, 0, 15] else [])))
    (hlen : s + 1 + (if blocked then 6 else 0) ≤ bytes.length) :
    DnsEncAccept.AMean bytes rec (.opt (optOf payload rcode.val d blocked)) := by
  have hroot : Dns.Wire.At (wireOf bytes.val) s (Dns.Name.flat []) := by
    have := (Dns.Wire.at_cons.mp hat).1
    simpa [Dns.Name.flat] using this
  obtain ⟨t, hdn⟩ := Dns.Wire.decodeName_flat (wireOf bytes.val) [] (n := [])
    ⟨by simp, by simp [Dns.Name.wireLength]⟩ hroot (limit := s + 1) (by simp [Dns.Name.flat])
  have hd : rec.ttl.val / 2 ^ 24 = rcode.val / 16 := by
    rw [httl]; cases d
    · simp
    · simp only [↓reduceIte]; omega
  refine ⟨by rw [hk]; rfl, by rw [hn2]; omega, ⟨t, ?_⟩, ⟨by rw [hc]; rfl, ?_, ?_, ⟨?_, ?_, ?_, ⟨by rw [hd2]; omega, ?_⟩⟩⟩⟩
  · rw [hn1, hn2, spec_eq]; simpa [Dns.Name.flat] using hdn
  · simp only [optOf]; rw [hd]; omega
  · simp only [optOf]; rw [httl]; cases d <;> simp <;> omega
  · simp only [optOf]; rw [httl]; cases d <;> simp <;> omega
  · simp only [optOf]; rw [httl]; cases d <;> simp <;> omega
  · rw [hd1, hd2]; omega
  · rw [hd1, hd2, spec_eq]
    cases blocked with
    | false => simp [optOf, decodeOptions_empty]
    | true =>
      have hede := (Dns.Wire.at_cons.mp hat).2
      simp only [↓reduceIte] at hede ⊢
      simpa [optOf, Nat.add_assoc] using decodeOptions_ede _ (s + 1) hede

/-- The OPT row's size is its encoding's. -/
theorem opt_row_size (rec : fictionet_proto_dns.dns_message.Record) (payload rcode : Std.U16) (d blocked : Bool)
    (s : Nat) (hn1 : rec.name.wire.start.val = s) (hn2 : rec.name.wire.end.val = s + 1)
    (hd1 : rec.data.start.val = s + 1) (hd2 : rec.data.end.val = s + 1 + (if blocked then 6 else 0)) :
    recSize rec = (Dns.Encode.additional (.opt (optOf payload rcode.val d blocked))).length := by
  unfold recSize
  rw [hn1, hn2, hd1, hd2]
  cases blocked <;>
    simp [Dns.Encode.additional, Dns.Encode.opt, optOf, edeBlocked, Dns.Encode.option]

/-! ## The other steps of `finish` -/

/-- `put` of a record at a row the arena has. -/
theorem put_gen (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (n : Std.Usize) (rec : fictionet_proto_dns.dns_message.Record)
    (rows : Slice fictionet_proto_dns.dns_message.Record)
    (hlaw : DnsResponderArena.Lawful MI.coreconvertAsRefSelf_SectionsSliceRecordInst
      MI.coreconvertAsMutSelf_SectionsSliceRecordInst)
    (hr : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows)
    (hn : n.val < rows.length) :
    ∃ t, responder.write.Server.put MI self n rec =
        ok (true, { self with arenas := { self.arenas with sections := t } }) ∧
      MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref t = ok (rows.set n rec) := by
  obtain ⟨s0, back, hLw8⟩ := hlaw self.arenas.sections; have hm := hLw8.as_mut; have hr' := hLw8.as_ref; have hb := hLw8.write_back
  rw [hr, ok.injEq] at hr'
  subst hr'
  exact ⟨back (rows.set n rec),
    (DnsEffect.Responder.Write.put_effect MI _ _ _ _ _).mpr (.stored hm hn), hb _ (by simp)⟩

theorem head_size_spec (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (h : reply.echo = true → reply.qname_len.val + 16 ≤ Usize.max) :
    ∃ v : Std.Usize, responder.write.Server.head_size MI self reply = ok v ∧
      v.val = 12 + (if reply.echo then reply.qname_len.val + 4 else 0) := by
  cases he : reply.echo with
  | false =>
    exact ⟨12#usize, (DnsEffect.Responder.Write.head_size_effect MI self reply _).mpr
      (by simp [DnsEffect.Responder.Write.headSize, he]), by simp⟩
  | true =>
    have h := h he
    obtain ⟨a, ha, hav⟩ := ok_of_spec (UScalar.add_spec (x := 12#usize) (y := reply.qname_len)
      (by scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 4#usize) (by
      rw [hav]; simp; scalar_tac))
    refine ⟨b, (DnsEffect.Responder.Write.head_size_effect MI self reply b).mpr
      (by rw [hbv, hav]; simp [DnsEffect.Responder.Write.headSize, he]), ?_⟩
    rw [hbv, hav]; simp; omega

theorem records_spec (reply : responder.write.Reply)
    (h : reply.answers.val + reply.authorities.val + (if reply.opt then 1 else 0) + reply.glue.val +
      reply.extra.val ≤ Usize.max) :
    ∃ v : Std.Usize, responder.write.Reply.records reply = ok v ∧
      v.val = reply.answers.val + reply.authorities.val + (if reply.opt then 1 else 0) +
        reply.glue.val + reply.extra.val := by
  obtain ⟨a, ha, hav⟩ := ok_of_spec (UScalar.add_spec (x := reply.answers) (y := reply.authorities)
    (by scalar_tac))
  cases ho : reply.opt with
  | false =>
    simp only [ho, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.add_spec (x := 0#usize) (y := reply.glue) (by scalar_tac))
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (UScalar.add_spec (x := b) (y := reply.extra) (by
      rw [hbv]; simp; scalar_tac))
    obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := c) (by
      rw [hav, hcv, hbv]; simp; scalar_tac))
    refine ⟨d, (DnsEffect.Responder.Write.records_effect reply d).mpr ⟨c,
      (DnsEffect.Responder.Write.additional_effect reply c).mpr
        (by rw [hcv, hbv]; simp [DnsEffect.Responder.Write.additionalCount, ho]),
      by rw [hdv, hav]⟩, ?_⟩
    rw [hdv, hav, hcv, hbv]; simp; omega
  | true =>
    simp only [ho, ↓reduceIte] at h
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.add_spec (x := 1#usize) (y := reply.glue) (by scalar_tac))
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (UScalar.add_spec (x := b) (y := reply.extra) (by
      rw [hbv]; simp; scalar_tac))
    obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := c) (by
      rw [hav, hcv, hbv]; simp; scalar_tac))
    refine ⟨d, (DnsEffect.Responder.Write.records_effect reply d).mpr ⟨c,
      (DnsEffect.Responder.Write.additional_effect reply c).mpr
        (by rw [hcv, hbv]; simp [DnsEffect.Responder.Write.additionalCount, ho]),
      by rw [hdv, hav]⟩, ?_⟩
    rw [hdv, hav, hcv, hbv]; simp; omega

/-- The rows written in full add up to their RRs' encodings. -/
theorem sum_flat (bytes : List Std.U8) :
    ∀ (rs : List fictionet_proto_dns.dns_message.Record) (xs : List Dns.RR),
      List.Forall₂ (RowFlat bytes) rs xs → (rs.map recSize).sum = (xs.flatMap Dns.Encode.rr).length := by
  intro rs xs h
  induction h with
  | nil => rfl
  | cons hxy _ ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ih]
    rw [recSize_flat _ _ _ hxy]

/-! ## Headers and lengths of the three replies -/

/-- The header with TC set differs from the one with TC clear in TC alone. -/
theorem header_tc (id q r : Nat) (aa : Bool) (hid : id < 2 ^ 16) :
    Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagsAT q r aa true)) =
      { Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagsAT q r aa false)) with tc := true } := by
  have _hhdr := header_of id (flagsAT q r aa true) hid (flagsAT_lt _ _ _ _)
  have a1 := _hhdr.id_val; have a2 := _hhdr.qr; have a3 := _hhdr.opcode_val; have a4 := _hhdr.aa
  have a5 := _hhdr.tc; have a6 := _hhdr.rd; have a7 := _hhdr.ra; have a8 := _hhdr.z_val
  have a9 := _hhdr.rcode_val
  have _hhdr := header_of id (flagsAT q r aa false) hid (flagsAT_lt _ _ _ _)
  have b1 := _hhdr.id_val; have b2 := _hhdr.qr; have b3 := _hhdr.opcode_val; have b4 := _hhdr.aa
  have b5 := _hhdr.tc; have b6 := _hhdr.rd; have b7 := _hhdr.ra; have b8 := _hhdr.z_val
  have b9 := _hhdr.rcode_val
  have e2 := fa_qr q r aa true; have f2 := fa_qr q r aa false
  have e3 := fa_opcode q r aa true; have f3 := fa_opcode q r aa false
  have e4 := fa_aa q r aa true; have f4 := fa_aa q r aa false
  have e5 := fa_tc q r aa true
  have e6 := fa_rd q r aa true; have f6 := fa_rd q r aa false
  have e7 := fa_ra q r aa true; have f7 := fa_ra q r aa false
  have e8 := fa_z q r aa true; have f8 := fa_z q r aa false
  have e9 := fa_rcode q r aa true; have f9 := fa_rcode q r aa false
  cases hh : Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagsAT q r aa true)) with
  | mk i1 qr1 op1 aa1 tc1 rd1 ra1 z1 rc1 =>
  cases hh' : Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 (flagsAT q r aa false)) with
  | mk i2 qr2 op2 aa2 tc2 rd2 ra2 z2 rc2 =>
  rw [hh] at a1 a2 a3 a4 a5 a6 a7 a8 a9
  rw [hh'] at b1 b2 b3 b4 b5 b6 b7 b8 b9
  simp only at a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9 ⊢
  rw [e2] at a2; rw [f2] at b2; rw [e3] at a3; rw [f3] at b3; rw [e4] at a4; rw [f4] at b4
  rw [e5] at a5; rw [e6] at a6; rw [f6] at b6; rw [e7] at a7; rw [f7] at b7
  rw [e8] at a8; rw [f8] at b8; rw [e9] at a9; rw [f9] at b9
  simp only [Dns.Header.mk.injEq]
  refine ⟨Fin.ext (by rw [a1, b1]), by rw [a2, b2], Fin.ext (by rw [a3, b3]), ⟨by rw [a4, b4], by rw [a5]; rfl, by rw [a6, b6], ⟨by rw [a7, b7], Fin.ext (by rw [a8, b8]), Fin.ext (by rw [a9, b9])⟩⟩⟩

theorem message_length (H : Dns.Header) (qs : List Dns.Question) (an ns : List Dns.RR)
    (oo : Option Dns.Opt) (ar : List Dns.RR) :
    (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo ar)).length =
      12 + (qs.flatMap Dns.Encode.question).length + (an.flatMap Dns.Encode.rr).length +
        (ns.flatMap Dns.Encode.rr).length + ((addsOf oo).flatMap Dns.Encode.additional).length +
        (ar.flatMap Dns.Encode.rr).length := by
  simp only [Dns.Encode.message, DnsResponderTrunc.reply, List.length_append,
    DnsResponderTrunc.header_length, List.flatMap_append]
  rw [Dns.Wire.flatMap_rr ar]
  omega

theorem question_length (qn : Dns.Name) (t c : Fin (2 ^ 16)) :
    (Dns.Encode.question ⟨qn, t, c⟩).length = qn.flat.length + 4 := by
  simp [Dns.Encode.question]

theorem slice_set_split {α : Type} (l : List α) (b c : Nat) (x : α) (hb : b < c) (hc : c ≤ l.length) :
    (l.set b x).slice b c = x :: l.slice (b + 1) c := by
  rw [slice_cons_at _ b c hb (by simp; omega)]
  simp only [List.getElem_set_self]
  congr 1
  unfold List.slice
  rw [List.drop_set]
  simp

theorem slice_set_before {α : Type} (l : List α) (a b : Nat) (x : α) (hab : b ≤ a) :
    (l.set a x).slice 0 b = l.slice 0 b := by
  unfold List.slice
  simp only [List.drop_zero, Nat.sub_zero]
  rw [List.take_set_of_le hab]

theorem slice_set_mid {α : Type} (l : List α) (a b c : Nat) (x : α) (hbc : c ≤ a) :
    (l.set a x).slice b c = l.slice b c := by
  unfold List.slice
  rw [List.drop_set]
  by_cases h : a < b
  · simp [h]
  · simp only [h, ↓reduceIte]
    rw [List.take_set_of_le (by omega)]


end DnsResponderFinish
