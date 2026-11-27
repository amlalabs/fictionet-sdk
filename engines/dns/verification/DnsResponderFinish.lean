import DnsResponderTrunc
import DnsResponderEcho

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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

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
theorem flags_gen {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)
    (Q : responder.read.Query) (reply : responder.write.Reply) (tc : Bool) :
    ∃ F, responder.write.Server.flags MI Q reply tc = ok F ∧
      F.val = flagsAT Q.flags.val reply.rcode.val reply.aa tc := by
  cases ha : reply.aa <;> cases tc <;>
    simp [responder.write.Server.flags, ha, lift, flagsAT]

/-! ## `emit` of a staged reply -/

/-- The question `emit` hands the encoder: the stage's first `qname_len`
octets, QTYPE and QCLASS, when the reply echoes the question. -/
def questionOf (reply : responder.write.Reply) : List fictionet_proto_dns.dns_message.Question :=
  if reply.echo then
    [(⟨⟨⟨0#usize, reply.qname_len⟩⟩, reply.qtype, reply.qclass⟩ : fictionet_proto_dns.dns_message.Question)]
  else []

variable {M Z R B O S X : Type}

/-- `emit` of a reply whose question and first `count` rows stand for the spec
message `m` (with the stage's first `staged` octets as the names' and RDATA's
octets), within the field limits and the sender rules, writes `m`'s
uncompressed encoding into any `out` that holds it, keeps `out`'s length,
and changes only the encoder's scratch. -/
theorem emit_gen (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (reply : responder.write.Reply) (tc : Bool) (count : Std.Usize)
    (out st : Slice Std.U8) (rows : Slice fictionet_proto_dns.dns_message.Record)
    (bytes : Slice Std.U8) (m : Dns.Message)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st)
    (hstg : reply.staged.val ≤ st.length) (hmax : st.length + 65600 ≤ Usize.max)
    (hrows : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows)
    (hcnt : count.val ≤ rows.length) (hans : reply.answers.val + reply.authorities.val ≤ count.val)
    (hbytes : bytes.val = st.val.take reply.staged.val)
    (hH : m.header = Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val reply.rcode.val reply.aa tc)))
    (hq : List.Forall₂ (DnsEncAccept.QMean bytes) (questionOf reply) m.question)
    (hA : List.Forall₂ (DnsEncAccept.RMean bytes) (rows.val.slice 0 reply.answers.val) m.answer)
    (hN : List.Forall₂ (DnsEncAccept.RMean bytes)
      (rows.val.slice reply.answers.val (reply.answers.val + reply.authorities.val)) m.authority)
    (hD : List.Forall₂ (DnsEncAccept.AMean bytes)
      (rows.val.slice (reply.answers.val + reply.authorities.val) count.val) m.additional)
    (hfits : Dns.Wire.MessageFits m ∧ Dns.SenderRules m)
    (hout : (Dns.Encode.message m).length ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ n sc' out', responder.write.Server.emit MI self Q reply tc count out =
        ok (.Reply n, { self with scratch := sc' }, out') ∧
      n.val = (Dns.Encode.message m).length ∧
      (out'.val.map (fun x : Std.U8 => UInt8.ofBitVec x.bv)).take n.val = Dns.Encode.message m ∧
      out'.length = out.length := by
  obtain ⟨F, hF, hFv⟩ := flags_gen MI Q reply tc
  obtain ⟨i2, hi2, hi2v⟩ : ∃ i2 : Std.Usize, reply.answers + reply.authorities = ok i2 ∧
      i2.val = reply.answers.val + reply.authorities.val := by
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := reply.answers) (y := reply.authorities)
      (by scalar_tac))
    exact ⟨z, hz, by simpa using hzv⟩
  -- the questions slice
  obtain ⟨qs, hqs, hqsv⟩ : ∃ qs, (if reply.echo then
      ok (Array.to_slice (Array.make 1#usize [
        ({ «name» := { wire := { start := 0#usize, «end» := reply.qname_len } }, kind := reply.qtype,
           «class» := reply.qclass } : fictionet_proto_dns.dns_message.Question)]))
      else core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice fictionet_proto_dns.dns_message.Question))
        (Array.make 1#usize [
          { «name» := { wire := { start := 0#usize, «end» := reply.qname_len } },
            kind := reply.qtype, «class» := reply.qclass }]) { «end» := 0#usize }) = ok qs ∧
      qs.val = questionOf reply := by
    cases he : reply.echo with
    | true =>
      refine ⟨Array.to_slice (Array.make 1#usize [
        ({ «name» := { wire := { start := 0#usize, «end» := reply.qname_len } }, kind := reply.qtype,
           «class» := reply.qclass } : fictionet_proto_dns.dns_message.Question)]), by simp, ?_⟩
      simp [questionOf, he, Array.to_slice]
    | false =>
      obtain ⟨qs, hqs, hqsv, -⟩ := ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := 0#usize }
        (Array.to_slice (Array.make 1#usize [
          ({ «name» := { wire := { start := 0#usize, «end» := reply.qname_len } }, kind := reply.qtype,
             «class» := reply.qclass } : fictionet_proto_dns.dns_message.Question)]))
        (by simp [Array.to_slice]))
      refine ⟨qs, by simpa [Array.index_SliceIndexRangeToUsizeSlice] using hqs, ?_⟩
      rw [hqsv]; simp [questionOf, he]
  obtain ⟨s0, hs0, hs0v, -⟩ := ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := reply.answers } rows (by
      have hcnt' : count.val ≤ rows.val.length := hcnt
      simp; omega))
  obtain ⟨s1, hs1, hs1v, -⟩ := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := reply.answers, «end» := i2 } rows (by simp only [UScalar.le_equiv]; omega)
    (by simp only [Slice.length] at hcnt ⊢; omega))
  obtain ⟨s2, hs2, hs2v, -⟩ := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := i2, «end» := count } rows (by simp only [UScalar.le_equiv]; omega) (by simpa using hcnt))
  obtain ⟨s3, hs3, hs3v, hs3l⟩ := ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := reply.staged } st hstg)
  have hs3b : s3 = bytes := by
    rw [Slice.eq_iff, hs3v, hbytes]
    simp
  subst hs3b
  have hm : DnsEncAccept.Mean
      { id := Q.id, flags := F, questions := qs, answers := s0, authorities := s1, additionals := s2 }
      s3 m := by
    refine ⟨by rw [hH, hFv], ?_, ?_, ?_, ?_⟩
    · rw [hqsv]; exact hq
    · rw [hs0v]; exact hA
    · rw [hs1v, hi2v]; exact hN
    · rw [hs2v, hi2v]; exact hD
  obtain ⟨hh, hqm, hra, hrn, hrr⟩ := hm
  obtain ⟨res, sc', hem, hres⟩ := DnsEncoder.emitter_rfc
    { id := Q.id, flags := F, questions := qs, answers := s0, authorities := s1, additionals := s2 }
    s3 self.scratch m (by rw [hs3l]; simp; omega) hh hqm hra hrn (hrr.imp (fun r a h => by cases a <;> exact h))
  cases res with
  | Err e => exact absurd hfits hres
  | Ok w =>
    obtain ⟨n, w', out', hw, hn, htake, -, hol⟩ := hres.2.2 out hout hout'
    refine ⟨n, sc', out', ?_, hn, htake, hol⟩
    have hc1 : ¬ count > Slice.len rows := by scalar_tac
    have hc2 : ¬ reply.staged > Slice.len st := by scalar_tac
    have hc3 : ¬ i2 > count := by scalar_tac
    unfold responder.write.Server.emit
    rw [hqs]
    simp only [bind_ok, hst, hrows, hi2, hc1, hc2, hc3, Bool.or_false, decide_false, hF,
      Slice.index_SliceIndexRangeToUsizeSliceInst, Slice.index_SliceIndexRangeUsizeSliceInst, hs0, hs1,
      hs2, hs3, hem, hw, ↓reduceIte]
    simp [hw]

/-! ## Staging octets and the OPT record -/

/-- `stage` of `len` octets of `x` from `fr` at the end of the stage, when they
fit: the octets are copied there and `staged` moves past them. -/
theorem stage_gen (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (x : Slice Std.U8) (fr len : Std.Usize) (st : Slice Std.U8)
    (hlaw : DnsResponderArena.Lawful MI.coreconvertAsRefSelf_StageSliceU8Inst
      MI.coreconvertAsMutSelf_StageSliceU8Inst)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st)
    (hx : fr.val + len.val ≤ x.length) (hroom : reply.staged.val + len.val ≤ st.length)
    (hmax : st.length + 65600 ≤ Usize.max) (hxm : x.length + 65600 ≤ Usize.max) :
    ∃ t st' i, responder.write.Server.stage MI self reply x fr len =
        ok (some reply.staged, { self with arenas := { self.arenas with stage := t } },
          { reply with staged := i }) ∧
      i.val = reply.staged.val + len.val ∧
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st' ∧ st'.length = st.length ∧
      st'.val = DnsResponderEcho.copied x.val st.val fr.val reply.staged.val len.val := by
  obtain ⟨s0, back, hm, hr, hb⟩ := hlaw self.arenas.stage
  rw [hst, ok.injEq] at hr
  subst hr
  obtain ⟨b, out1, hcp, hbb, hbt, -⟩ := DnsResponderEcho.copy_spec x st fr len reply.staged
    (by omega) (by omega)
  have hbtrue : b = true := hbb.mpr ⟨hx, hroom⟩
  subst hbtrue
  have hv := hbt rfl
  have hl : out1.length = st.length := by
    have := DnsResponderEcho.copied_length x.val st.val fr.val reply.staged.val len.val
      (by simpa [Slice.length] using hx) (by simpa [Slice.length] using hroom)
    simp [Slice.length, hv, this]
  obtain ⟨i, hi, hiv⟩ : ∃ i : Std.Usize, reply.staged + len = ok i ∧ i.val = reply.staged.val + len.val := by
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := reply.staged) (y := len) (by scalar_tac))
    exact ⟨z, hz, by simpa using hzv⟩
  refine ⟨back out1, out1, i, ?_, hiv, hb out1 hl, hl, hv⟩
  unfold responder.write.Server.stage
  simp [hm, hcp, hi]

/-- The extended RCODE, VERSION 0 and DO bit in an OPT record's TTL. -/
theorem ttl_gen (rcode : Std.U16) (hrc : rcode.val ≤ 16) (d : Bool) :
    ∃ i1 t : Std.U32, UScalar.cast .U32 rcode >>> 4#i32 = ok i1 ∧ i1 <<< 24#i32 = ok t ∧
      (if d then ok (t ||| 32768#u32) else ok t : Result Std.U32) =
        ok (if d then t ||| 32768#u32 else t) ∧
      (if d then t ||| 32768#u32 else t).val = rcode.val / 16 * 2 ^ 24 + (if d then 2 ^ 15 else 0) := by
  obtain ⟨i1, t, hi1, ht, htv, horv⟩ := DnsResponderError.ttl_spec rcode hrc
  refine ⟨i1, t, hi1, ht, by cases d <;> rfl, ?_⟩
  cases d <;> simp [htv, horv]

end DnsResponderFinish
