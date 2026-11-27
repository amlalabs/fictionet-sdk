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

/-- The DO bit `stage_opt` copies from the query's OPT (RFC 3225 3). -/
def doOf (Q : responder.read.Query) : Bool :=
  match Q.opt with
  | none => false
  | some o => (o.ttl.val / 2 ^ 15 % 2 == 1)

theorem dnssec_ok_val (o : responder.read.Opt) :
    responder.read.Opt.dnssec_ok o = ok (o.ttl.val / 2 ^ 15 % 2 == 1) := by
  unfold responder.read.Opt.dnssec_ok
  obtain ⟨i, hi, hiv, -⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := o.ttl) (y := 15#i32) (by decide) (by decide))
  have hiv' : i.val = o.ttl.val / 2 ^ 15 := by
    rw [hiv, Nat.shiftRight_eq_div_pow]; rfl
  have hand : (i &&& 1#u32).val = o.ttl.val / 2 ^ 15 % 2 := by
    rw [UScalar.val_and, show (1#u32).val = 1 from rfl, hiv',
      show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [hi, bind_ok, lift]
  congr 1
  by_cases hb : i &&& 1#u32 = 1#u32
  · have : o.ttl.val / 2 ^ 15 % 2 = 1 := by rw [← hand, hb]; rfl
    simp only [hb, this]; rfl
  · have : (i &&& 1#u32).val ≠ 1 := fun h => hb (UScalar.eq_of_val_eq (by rw [h]; rfl))
    rw [hand] at this
    have h0 : o.ttl.val / 2 ^ 15 % 2 = 0 := by omega
    simp only [hb, h0]; rfl

/-- The EDE option `stage_opt` stages for a blocked name: INFO-CODE 15,
Blocked, no EXTRA-TEXT (RFC 8914 2, 4.16). -/
def edeOctets : List Std.U8 := [0#u8, 15#u8, 0#u8, 2#u8, 0#u8, 15#u8]

/-- `stage_opt` on a reply with room for OPT's root octet and the Blocked
option: the OPT record owned by the root octet staged at `staged`, with the
offered payload size, the RCODE's upper bits, VERSION 0, the query's DO bit,
and the Blocked option staged right after the root when the reply carries it. -/
theorem stage_opt_gen (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (reply : responder.write.Reply) (st : Slice Std.U8)
    (hlaw : DnsResponderArena.Lawful MI.coreconvertAsRefSelf_StageSliceU8Inst
      MI.coreconvertAsMutSelf_StageSliceU8Inst)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st)
    (hroom : reply.staged.val + 7 ≤ st.length) (hmax : st.length + 65600 ≤ Usize.max)
    (hrc : reply.rcode.val ≤ 16) :
    ∃ (t : S) (st' : Slice Std.U8) (rec : fictionet_proto_dns.dns_message.Record) (i : Std.Usize),
      responder.write.Server.stage_opt MI self Q reply =
        ok (some rec, { self with arenas := { self.arenas with stage := t } },
          { reply with staged := i }) ∧
      i.val = reply.staged.val + 1 + (if reply.blocked then 6 else 0) ∧
      rec.name.wire.start.val = reply.staged.val ∧ rec.name.wire.end.val = reply.staged.val + 1 ∧
      rec.kind = 41#u16 ∧ rec.class = self.config.udp_payload ∧
      rec.ttl.val = reply.rcode.val / 16 * 2 ^ 24 + (if doOf Q then 2 ^ 15 else 0) ∧
      rec.data.start.val = reply.staged.val + 1 ∧
      rec.data.end.val = reply.staged.val + 1 + (if reply.blocked then 6 else 0) ∧
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st' ∧ st'.length = st.length ∧
      st'.val = st.val.take reply.staged.val ++ (0#u8 :: (if reply.blocked then edeOctets else [])) ++
        st.val.drop (reply.staged.val + 1 + (if reply.blocked then 6 else 0)) := by
  have hroot : (Array.to_slice (Array.make 1#usize [0#u8])).length = 1 := by simp [Array.to_slice]
  obtain ⟨t1, st1, i1, hs1, hi1, hst1, hl1, hv1⟩ := stage_gen MI self reply
    (Array.to_slice (Array.make 1#usize [0#u8])) 0#usize 1#usize st hlaw hst
    (by simp [Array.to_slice]) (by simp only [Slice.length] at hroom ⊢; simp; omega) hmax
    (by simp only [Slice.length] at hroom hmax ⊢; simp [Array.to_slice]; omega)
  obtain ⟨j1, t0, hj1, ht0, -, -⟩ := ttl_gen reply.rcode hrc false
  obtain ⟨u1, ut, hu1, hut, hif, hval⟩ := ttl_gen reply.rcode hrc (doOf Q)
  have hcopy1 : st1.val = st.val.take reply.staged.val ++ [0#u8] ++
      st.val.drop (reply.staged.val + 1) := by
    rw [hv1]; simp [DnsResponderEcho.copied, Array.to_slice]
  cases hbk : reply.blocked with
  | false =>
    obtain ⟨r1, hr1, hr1v⟩ : ∃ r1 : Std.Usize, reply.staged + 1#usize = ok r1 ∧
        r1.val = reply.staged.val + 1 := by
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := reply.staged) (y := 1#usize) (by scalar_tac))
      exact ⟨z, hz, by simpa using hzv⟩
    obtain ⟨r2, hr2, hr2v⟩ : ∃ r2 : Std.Usize, i1 + 0#usize = ok r2 ∧ r2.val = i1.val := by
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := i1) (y := 0#usize) (by scalar_tac))
      exact ⟨z, hz, by simpa using hzv⟩
    refine ⟨t1, st1, ⟨⟨⟨reply.staged, r1⟩⟩, 41#u16, self.config.udp_payload,
      (if doOf Q then ut ||| 32768#u32 else ut), ⟨i1, r2⟩⟩, i1, ?_, by simp [hi1], rfl,
      by simp [hr1v], rfl, rfl, ?_, by simp [hi1], by simp [hr2v, hi1], hst1, hl1, by simpa using hcopy1⟩
    · unfold responder.write.Server.stage_opt
      cases hq : Q.opt with
      | none => simp [lift, hs1, hbk, hq, hu1, hut, hr1, hr2, doOf]
      | some o =>
        by_cases hd : o.ttl.val / 32768 % 2 = 1 <;>
          simp [lift, hs1, hbk, hq, dnssec_ok_val, hu1, hut, hr1, hr2, doOf, hd]
    · simp only
      rw [hval]
  | true =>
    have hede : (Array.to_slice responder.write.EDE_BLOCKED).val = edeOctets := by
      simp [Array.to_slice, responder.write.EDE_BLOCKED, edeOctets]
    have hedel : (Array.to_slice responder.write.EDE_BLOCKED).length = 6 := by
      simp [Slice.length, hede, edeOctets]
    have hlen6 : Slice.len (Array.to_slice responder.write.EDE_BLOCKED) = 6#usize := by
      apply UScalar.eq_of_val_eq; simp [hedel]
    obtain ⟨t2, st2, i2, hs2, hi2, hst2, hl2, hv2⟩ := stage_gen MI
      { self with arenas := { self.arenas with stage := t1 } } { reply with staged := i1 }
      (Array.to_slice responder.write.EDE_BLOCKED) 0#usize 6#usize st1 hlaw hst1
      (by simp [hedel]) (by simp only [Slice.length] at hroom hl1 ⊢; simp [hi1]; omega)
      (by rw [hl1]; exact hmax) (by rw [hedel]; simp only [Slice.length] at hroom hmax; omega)
    obtain ⟨r1, hr1, hr1v⟩ : ∃ r1 : Std.Usize, reply.staged + 1#usize = ok r1 ∧
        r1.val = reply.staged.val + 1 := by
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := reply.staged) (y := 1#usize) (by scalar_tac))
      exact ⟨z, hz, by simpa using hzv⟩
    obtain ⟨r2, hr2, hr2v⟩ : ∃ r2 : Std.Usize, i1 + 6#usize = ok r2 ∧ r2.val = i1.val + 6 := by
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := i1) (y := 6#usize) (by scalar_tac))
      exact ⟨z, hz, by simpa using hzv⟩
    refine ⟨t2, st2, ⟨⟨⟨reply.staged, r1⟩⟩, 41#u16, self.config.udp_payload,
      (if doOf Q then ut ||| 32768#u32 else ut), ⟨i1, r2⟩⟩, i2, ?_, by simp [hi2, hi1], rfl,
      by simp [hr1v], rfl, rfl, ?_, by simp [hi1], by simp [hr2v, hi1], hst2, by rw [hl2, hl1], ?_⟩
    · unfold responder.write.Server.stage_opt
      have hs2' := hs2
      simp only [hbk] at hs2'
      cases hq : Q.opt with
      | none => simp [lift, hs1, hbk, hlen6, hs2', hq, hu1, hut, hr1, hr2, doOf]
      | some o =>
        by_cases hd : o.ttl.val / 32768 % 2 = 1 <;>
          simp [lift, hs1, hbk, hlen6, hs2', hq, dnssec_ok_val, hu1, hut, hr1, hr2, doOf, hd]
    · simp only
      rw [hval]
    · have hA : (st.val.take reply.staged.val ++ [0#u8]).length = reply.staged.val + 1 := by
        simp only [Slice.length] at hroom; simp; omega
      have h1 : st1.val.take (reply.staged.val + 1) = st.val.take reply.staged.val ++ [0#u8] := by
        rw [hcopy1]; exact List.take_left' hA
      have h2 : st1.val.drop (reply.staged.val + 1 + 6) = st.val.drop (reply.staged.val + 1 + 6) := by
        rw [hcopy1, ← List.drop_drop, List.drop_left' hA, List.drop_drop]
      rw [hv2, hede, hi1]
      simp only [DnsResponderEcho.copied, ↓reduceIte, List.drop_zero,
        show (1#usize : Std.Usize).val = 1 from rfl, show (6#usize : Std.Usize).val = 6 from rfl,
        show (0#usize : Std.Usize).val = 0 from rfl]
      rw [h1, h2]
      simp [edeOctets]

/-! ## Sizes -/

/-- The octets of a row with every name in line: owner, ten octets of TYPE,
CLASS, TTL and RDLENGTH, and RDATA (RFC 1035 4.1.3). -/
def recSize (r : fictionet_proto_dns.dns_message.Record) : Nat :=
  (r.name.wire.end.val - r.name.wire.start.val) + 10 + (r.data.end.val - r.data.start.val)

/-- The octets of rows `from` to `to`. -/
def sizeSum (rows : List fictionet_proto_dns.dns_message.Record) (fr upto : Nat) : Nat :=
  ((rows.slice fr upto).map recSize).sum

theorem record_size_spec (r : fictionet_proto_dns.dns_message.Record) (h : recSize r ≤ Usize.max) :
    ∃ v : Std.Usize, responder.write.record_size r = ok v ∧ v.val = recSize r := by
  unfold responder.write.record_size fictionet_codec.parse.Span.len
  have hs1 := DnsEncWalk.usize_sat_val r.name.wire.end r.name.wire.start
  have hs2 := DnsEncWalk.usize_sat_val r.data.end r.data.start
  unfold recSize at h
  obtain ⟨a, ha, hav⟩ := ok_of_spec (UScalar.add_spec
    (x := core.num.Usize.saturating_sub r.name.wire.end r.name.wire.start) (y := 10#usize)
    (by rw [hs1, UScalar.max_USize_eq]; simp; omega))
  have h10 : (10#usize : Std.Usize).val = 10 := rfl
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.add_spec
    (x := a) (y := core.num.Usize.saturating_sub r.data.end r.data.start)
    (by rw [hav, hs1, hs2, h10, UScalar.max_USize_eq]; omega))
  refine ⟨b, by simp only [lift, bind_ok, ha, hb], ?_⟩
  rw [hbv, hav, hs1, hs2, h10]
  rfl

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
  have hlt : n < Slice.len rows := by scalar_tac
  obtain ⟨v, hv, hveq⟩ := ok_of_spec (Slice.index_usize_spec rows n (by scalar_tac))
  unfold responder.write.Server.row
  simp only [hrows, bind_ok, hlt, ↓reduceIte, hv, hveq]

/-- `section_size`'s loop adds up the rows' sizes. -/
theorem section_size_loop_spec (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (rows : Slice fictionet_proto_dns.dns_message.Record)
    (hrows : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows)
    (upto : Std.Usize) (hup : upto.val ≤ rows.length) :
    ∀ (k : Nat) (size n : Std.Usize), upto.val - n.val = k → n.val ≤ upto.val →
      size.val + sizeSum rows.val n.val upto.val ≤ Usize.max →
      ∃ v : Std.Usize, responder.write.Server.section_size_loop MI self upto size n = ok v ∧
        v.val = size.val + sizeSum rows.val n.val upto.val := by
  intro k
  induction k with
  | zero =>
    intro size n hk hn hb
    have he : n.val = upto.val := by omega
    have hlt : ¬ n < upto := by scalar_tac
    refine ⟨size, ?_, by rw [he, sizeSum_nil]; simp⟩
    rw [responder.write.Server.section_size_loop]
    simp [hlt]
  | succ k ih =>
    intro size n hk hn hb
    have hlt : n < upto := by scalar_tac
    have hnl : n.val < rows.length := by omega
    have hrl : upto.val ≤ rows.val.length := by simpa [Slice.length] using hup
    have hstep := sizeSum_step rows.val n.val upto.val (by omega) hrl
    have hrec : recSize (rows.val[n.val]'(by simpa [Slice.length] using hnl)) ≤ Usize.max := by omega
    obtain ⟨i, hi, hiv⟩ := record_size_spec _ hrec
    obtain ⟨size1, hs1, hs1v⟩ := ok_of_spec (UScalar.add_spec (x := size) (y := i) (by
      rw [hiv, UScalar.max_USize_eq]; omega))
    obtain ⟨n1, hn1, hn1v⟩ := ok_of_spec (UScalar.add_spec (x := n) (y := 1#usize) (by scalar_tac))
    have hn1v' : n1.val = n.val + 1 := by simpa using hn1v
    obtain ⟨v, hv, hvv⟩ := ih size1 n1 (by omega) (by omega) (by rw [hs1v, hn1v', hiv]; omega)
    refine ⟨v, ?_, by rw [hvv, hs1v, hiv, hn1v', hstep]; omega⟩
    rw [responder.write.Server.section_size_loop]
    simp only [hlt, ↓reduceIte, row_spec MI self rows hrows n hnl, bind_ok, hi, hs1, hn1]
    exact hv

/-! ## Rows written in full -/

/-- A row of the sections arena whose owner and RDATA are the RR `x`'s
written in full in `bytes` (no compression pointer, RFC 1035 4.1.4 permits
that), with its TYPE, CLASS and TTL, and `x` within the field limits. -/
def RowFlat (bytes : List Std.U8) (r : fictionet_proto_dns.dns_message.Record) (x : Dns.RR) : Prop :=
  r.kind.val ≠ 41 ∧ x.type.val = r.kind.val ∧ x.rclass.val = r.class.val ∧ x.ttlRaw.val = r.ttl.val ∧
  r.name.wire.end.val = r.name.wire.start.val + x.name.flat.length ∧
  Dns.Wire.At (wireOf bytes) r.name.wire.start.val x.name.flat ∧
  r.data.end.val = r.data.start.val + (Dns.flatRData x.rdata).length ∧
  Dns.Wire.At (wireOf bytes) r.data.start.val (Dns.flatRData x.rdata) ∧
  r.data.end.val ≤ bytes.length ∧
  x.name.Valid ∧ Dns.Wire.RData.Fits (Dns.rdataFormat x.type.val x.rclass.val) x.rdata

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
    {x : Dns.RR} (h : RowFlat a r x) : RowFlat b r x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, he, h9, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, at_prefix hab h6, h7, at_prefix hab h8,
    le_trans he hab.length_le, h9, h10⟩

/-- A row written in full stands for its RR (`DnsEncAccept.RMean`). -/
theorem rMean_of_flat (bytes : Slice Std.U8) (r : fictionet_proto_dns.dns_message.Record) (x : Dns.RR)
    (h : RowFlat bytes.val r x) : DnsEncAccept.RMean bytes r x := by
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, he, h9, h10⟩ := h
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
  refine ⟨by omega, ⟨t1, ?_⟩, h2, h3, h4, by omega, he, ⟨t2, ?_⟩, ?_⟩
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
  obtain ⟨-, -, -, -, h5, -, h7, -⟩ := h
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
  refine ⟨by rw [hk]; rfl, by rw [hn2]; omega, ⟨t, ?_⟩, by rw [hc]; rfl, ?_, ?_, ?_, ?_, ?_, by rw [hd2]; omega, ?_⟩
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
    simp [Dns.Encode.additional, Dns.Encode.opt, optOf, edeBlocked, Dns.Encode.option, Dns.Wire.length_beBytes]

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
  obtain ⟨s0, back, hm, hr', hb⟩ := hlaw self.arenas.sections
  rw [hr, ok.injEq] at hr'
  subst hr'
  refine ⟨back (rows.set n rec), ?_, hb _ (by simp)⟩
  have hupd : Slice.update rows n rec = ok (rows.set n rec) := by
    obtain ⟨v, hv, hveq⟩ := ok_of_spec (Slice.update_spec rows n rec (by simpa [Slice.length] using hn))
    rw [hv, hveq]
  have hge : ¬ n ≥ Slice.len rows := by scalar_tac
  have hn' : n.val < rows.val.length := by simpa [Slice.length] using hn
  unfold responder.write.Server.put
  simp [hm, hupd, hge, hn']

theorem head_size_spec (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (h : reply.echo = true → reply.qname_len.val + 16 ≤ Usize.max) :
    ∃ v : Std.Usize, responder.write.Server.head_size MI self reply = ok v ∧
      v.val = 12 + (if reply.echo then reply.qname_len.val + 4 else 0) := by
  unfold responder.write.Server.head_size
  cases he : reply.echo with
  | false => exact ⟨12#usize, by simp, by simp⟩
  | true =>
    have h := h he
    obtain ⟨a, ha, hav⟩ := ok_of_spec (UScalar.add_spec (x := 12#usize) (y := reply.qname_len)
      (by scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 4#usize) (by
      rw [hav]; simp; scalar_tac))
    refine ⟨b, by simp [ha, hb], ?_⟩
    rw [hbv, hav]; simp; omega

theorem records_spec (reply : responder.write.Reply)
    (h : reply.answers.val + reply.authorities.val + (if reply.opt then 1 else 0) + reply.glue.val +
      reply.extra.val ≤ Usize.max) :
    ∃ v : Std.Usize, responder.write.Reply.records reply = ok v ∧
      v.val = reply.answers.val + reply.authorities.val + (if reply.opt then 1 else 0) +
        reply.glue.val + reply.extra.val := by
  unfold responder.write.Reply.records responder.write.Reply.additional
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
    refine ⟨d, by simp [ha, hb, hc, hd], ?_⟩
    rw [hdv, hav, hcv, hbv]; simp; omega
  | true =>
    simp only [ho, ↓reduceIte] at h
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.add_spec (x := 1#usize) (y := reply.glue) (by scalar_tac))
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (UScalar.add_spec (x := b) (y := reply.extra) (by
      rw [hbv]; simp; scalar_tac))
    obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := c) (by
      rw [hav, hcv, hbv]; simp; scalar_tac))
    refine ⟨d, by simp [ha, hb, hc, hd], ?_⟩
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
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := header_of id (flagsAT q r aa true) hid (flagsAT_lt _ _ _ _)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := header_of id (flagsAT q r aa false) hid (flagsAT_lt _ _ _ _)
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
  refine ⟨Fin.ext (by rw [a1, b1]), by rw [a2, b2], Fin.ext (by rw [a3, b3]), by rw [a4, b4],
    by rw [a5]; rfl, by rw [a6, b6], by rw [a7, b7], Fin.ext (by rw [a8, b8]), Fin.ext (by rw [a9, b9])⟩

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
  simp [Dns.Encode.question, Dns.Wire.length_beBytes]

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
def Staged (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (qs : List Dns.Question) (an ns : List Dns.RR)
    (oo : Option Dns.Opt) (ar : List Dns.RR) : Prop :=
  ∃ st rows, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st ∧
    MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows ∧
    rp.staged.val ≤ st.length ∧ st.length + 65600 ≤ Usize.max ∧
    an.length = rp.answers.val ∧ ns.length = rp.authorities.val ∧
    ar.length = rp.glue.val + rp.extra.val ∧ oo.isSome = rp.opt ∧
    rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0) + rp.glue.val + rp.extra.val ≤
      rows.length ∧
    List.Forall₂ (DnsEncAccept.QMean (bytesOf st rp.staged.val)) (questionOf rp) qs ∧
    (qs.flatMap Dns.Encode.question).length = (if rp.echo then rp.qname_len.val + 4 else 0) ∧
    List.Forall₂ (RowFlat (st.val.take rp.staged.val)) (rows.val.slice 0 rp.answers.val) an ∧
    List.Forall₂ (RowFlat (st.val.take rp.staged.val))
      (rows.val.slice rp.answers.val (rp.answers.val + rp.authorities.val)) ns ∧
    (∀ o, oo = some o → ∃ h : rp.answers.val + rp.authorities.val < rows.val.length,
      DnsEncAccept.AMean (bytesOf st rp.staged.val) (rows.val[rp.answers.val + rp.authorities.val]'h)
        (.opt o) ∧
      recSize (rows.val[rp.answers.val + rp.authorities.val]'h) =
        (Dns.Encode.additional (.opt o)).length) ∧
    List.Forall₂ (RowFlat (st.val.take rp.staged.val))
      (rows.val.slice (rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0))
        (rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0) + rp.glue.val + rp.extra.val))
      ar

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

/-- The sizes `finish` computes for a staged reply: the header and question,
the full reply, and the reply without the other additional addresses, are
the encodings' lengths. -/
theorem tail_sizes (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (H : Dns.Header) (qs : List Dns.Question) (an ns : List Dns.RR)
    (oo : Option Dns.Opt) (glue extra : List Dns.RR)
    (hs : Staged MI s rp qs an ns oo (glue ++ extra))
    (hgl : glue.length = rp.glue.val) (hex : extra.length = rp.extra.val)
    (hbound : (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo (glue ++ extra))).length + 16 ≤
      Usize.max) :
    ∃ h rc v1 req v2 : Std.Usize,
      responder.write.Server.head_size MI s rp = ok h ∧ responder.write.Reply.records rp = ok rc ∧
      responder.write.Server.section_size MI s rp 0#usize rc = ok v1 ∧
      h.val + v1.val = (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo (glue ++ extra))).length ∧
      rc - rp.extra = ok req ∧
      responder.write.Server.section_size MI s rp 0#usize req = ok v2 ∧
      h.val + v2.val = (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo glue)).length ∧
      rc.val = rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0) + rp.glue.val +
        rp.extra.val ∧
      req.val = rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0) + rp.glue.val := by
  obtain ⟨st, rows, hst, hrows, hstg, hmax, han, hns, har, hoo, hcnt, hq, hql, hA, hN, hO, hR⟩ := hs
  have hlen := message_length H qs an ns oo (glue ++ extra)
  have hlenp := message_length H qs an ns oo glue
  simp only [List.flatMap_append, List.length_append] at hlen
  obtain ⟨h, hh, hhv⟩ := head_size_spec MI s rp (fun he => by rw [he] at hql; simp only [↓reduceIte] at hql; omega)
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
  obtain ⟨v1, hv1, hv1v⟩ := section_size_loop_spec MI s rows hrows rc hrcl _ 0#usize 0#usize rfl
    (by simp) (by simp; rw [htot]; omega)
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
  obtain ⟨v2, hv2, hv2v⟩ := section_size_loop_spec MI s rows hrows req (by omega) _ 0#usize 0#usize rfl
    (by simp) (by simp; rw [hpart]; omega)
  refine ⟨h, rc, v1, req, v2, hh, hrc, hv1, ?_, hreq, hv2, ?_, hrcv, by rw [hreqv']⟩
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
    (an ns : List Dns.RR) (oo : Option Dns.Opt) (ar ar' : List Dns.RR) (count : Std.Usize)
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
    ∃ n sc' out', responder.write.Server.emit MI s Q rp false count out =
        ok (.Reply n, { s with scratch := sc' }, out') ∧
      n.val = (Dns.Encode.message (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
        Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns oo ar')).length ∧
      (out'.val.map (fun x : Std.U8 => UInt8.ofBitVec x.bv)).take n.val =
        Dns.Encode.message (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
          Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns oo ar') ∧
      out'.length = out.length := by
  obtain ⟨st, rows, hst, hrows, hstg, hmax, han, hns, har, hoo, hcnt, hq, -, hA, hN, hO, hR⟩ := hs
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
      exact List.Forall₂.cons ⟨hx.1, rMean_of_flat _ _ _ (by simpa using hx)⟩ ih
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
  exact emit_gen MI s Q rp false count out st rows (bytesOf st rp.staged.val) _ hst hstg hmax hrows hcnt'
    (by rw [hcount]; omega) (by simp) rfl hq (hrmean _ _ hA) (hrmean _ _ hN) hD hfits hout hout'

/-- RFC 6891 7: `emit_truncated` of a staged reply writes the header with TC
set, the question and OPT, and nothing else. -/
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
    ∃ n t sc' out', responder.write.Server.emit_truncated MI s Q rp out =
        ok (.Reply n, { s with arenas := { s.arenas with sections := t }, scratch := sc' }, out') ∧
      (∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows →
        ∃ rows', MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref t = ok rows' ∧
          rows'.length = rows.length) ∧
      n.val = (Dns.Encode.message (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
        Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true))) qs [] [] oo [])).length ∧
      (out'.val.map (fun x : Std.U8 => UInt8.ofBitVec x.bv)).take n.val =
        Dns.Encode.message (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
          Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true))) qs [] [] oo []) ∧
      out'.length = out.length := by
  obtain ⟨st, rows, hst, hrows, hstg, hmax, han, hns, har, hoo, hcnt, hq, -, -, -, hO, -⟩ := hs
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
    · refine ⟨responder.write.EMPTY, ?_, fun ho => ?_⟩
      · have hlt : ¬ b < Slice.len rows := by scalar_tac
        unfold responder.write.Server.row
        simp only [hrows, bind_ok, hlt, ↓reduceIte]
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
      simp only [List.getElem_set_self, List.slice, List.drop_one, Nat.sub_self, List.take_zero]
      rw [hoptv]
      exact List.Forall₂.cons hom List.Forall₂.nil
  have hmini := emit_gen MI { s with arenas := { s.arenas with sections := t } } Q rz true i out st
    (rows.set 0#usize opt) (bytesOf st rz.staged.val)
    (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true))) qs [] [] oo [])
    hst (by simpa [hrz] using hstg) hmax ht (by rw [hiv']; simp; split <;> omega)
    (by simp [hrz]) (by simp [hrz]) (by simp [hrz, DnsResponderTrunc.reply])
    (by simp only [DnsResponderTrunc.reply]; simpa [questionOf, hrz] using hq)
    (by simp [hrz, DnsResponderTrunc.reply, List.slice])
    (by simp [hrz, DnsResponderTrunc.reply, List.slice]) hD hfits hout hout'
  obtain ⟨n, sc', out', hem, hn, htake, hol⟩ := hmini
  refine ⟨n, t, sc', out', ?_, fun rs hr => ⟨_, ht, by rw [hrows, ok.injEq] at hr; subst hr; simp⟩, hn, htake, hol⟩
  unfold responder.write.Server.emit_truncated
  simp only [hrz] at hi hem
  simp [hb, hrow, hput, hi, hem]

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
    (hbound : (Dns.Encode.message (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns oo (glue ++ extra))).length + 16 ≤
      Usize.max)
    (hmini : (Dns.Encode.message (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true))) qs [] [] oo [])).length ≤ 512)
    (out : Slice Std.U8) (hout : 65535 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ room : Std.Usize, responder.write.limit on Q s.config.udp_payload = ok room ∧
      ∃ h rc v1, responder.write.Server.head_size MI s rp = ok h ∧
        responder.write.Reply.records rp = ok rc ∧
        responder.write.Server.section_size MI s rp 0#usize rc = ok v1 ∧
        ∃ full : Std.Usize, h + v1 = ok full ∧
        ∃ len s' out', (if full ≤ room then responder.write.Server.emit MI s Q rp false rc out
          else do
            let required ← rc - rp.extra
            let i2 ← responder.write.Server.section_size MI s rp 0#usize required
            let part ← h + i2
            if part ≤ room then responder.write.Server.emit MI s Q rp false required out
            else responder.write.Server.emit_truncated MI s Q rp out) = ok (.Reply len, s', out') ∧
        DnsResponderBare.Frame MI s s' ∧ out'.length = out.length ∧
        SentOneOf room.val len out'
          (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
            Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns oo (glue ++ extra))
          (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
            Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns oo glue)
          (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
            Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true))) qs [] [] oo []) := by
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
  obtain ⟨room, hroom, hroomv⟩ := DnsResponderError.limit_ge on Q s.config.udp_payload
  have hroomle : room.val ≤ 65535 := by
    obtain ⟨l, hl, hlv⟩ := DnsResponderNames.limit_rfc on Q s.config.udp_payload
    rw [hroom, ok.injEq] at hl
    subst hl
    rw [hlv]
    have hudp : Dns.udpMaxPayload = 65527 := by unfold Dns.udpMaxPayload; norm_num
    have htcp : Dns.tcpMessageLimit = 65535 := by unfold Dns.tcpMessageLimit; norm_num
    cases on <;> cases Q.opt <;> simp [hudp, htcp]
  obtain ⟨h, rc, v1, req, v2, hh, hrc, hv1, hfull, hreq, hv2, hpart, hrcv, hreqv⟩ :=
    tail_sizes MI s rp H qs an ns oo glue extra hs hgl hex hbound
  obtain ⟨full, hfl, hflv⟩ := ok_of_spec (UScalar.add_spec (x := h) (y := v1) (by
    rw [UScalar.max_USize_eq]; omega))
  have hflv' : full.val = (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo (glue ++ extra))).length := by
    rw [hflv]; simpa using hfull
  have hlenle : (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo glue)).length ≤
      (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo (glue ++ extra))).length := by
    rw [message_length, message_length]; simp only [List.flatMap_append, List.length_append]; omega
  refine ⟨room, hroom, h, rc, v1, hh, hrc, hv1, full, hfl, ?_⟩
  by_cases hfit : full ≤ room
  · have hfit' : (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo (glue ++ extra))).length ≤ room.val := by
      rw [← hflv']; scalar_tac
    obtain ⟨n, sc', out', hem, hn, htake, hol⟩ := emit_staged MI s Q rp qs an ns oo (glue ++ extra)
      (glue ++ extra) rc hs (List.prefix_refl _) (by rw [hrcv]; simp only [List.length_append]; omega)
      ⟨hfits, hsend⟩ out
      (by have := hfit'; rw [hH] at this; omega) hout'
    refine ⟨n, _, out', by simp only [hfit, ↓reduceIte]; exact hem, ⟨_, _, sc', by rfl,
      fun st h => ⟨st, h, rfl⟩, fun rs h => ⟨rs, h, rfl⟩⟩, hol, Or.inl ⟨hfit', hn, htake⟩⟩
  · have hbig : room.val < (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo (glue ++ extra))).length := by
      rw [← hflv']; scalar_tac
    obtain ⟨part, hp, hpv⟩ := ok_of_spec (UScalar.add_spec (x := h) (y := v2) (by
      rw [UScalar.max_USize_eq]; omega))
    have hpv' : part.val = (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo glue)).length := by
      rw [hpv]; simpa using hpart
    by_cases hpfit : part ≤ room
    · have hpfit' : (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo glue)).length ≤ room.val := by
        rw [← hpv']; scalar_tac
      obtain ⟨n, sc', out', hem, hn, htake, hol⟩ := emit_staged MI s Q rp qs an ns oo (glue ++ extra)
        glue req hs (List.prefix_append _ _) (by rw [hreqv]; omega) ⟨hFp, hSp⟩ out
        (by have := hpfit'; rw [hH] at this; omega) hout'
      refine ⟨n, _, out', ?_, ⟨_, _, sc', by rfl, fun st h => ⟨st, h, rfl⟩, fun rs h => ⟨rs, h, rfl⟩⟩,
        hol, Or.inr (Or.inl ⟨hbig, hpfit', hn, htake⟩)⟩
      simp only [hfit, ↓reduceIte, hreq, bind_ok, hv2, hp, hpfit]
      exact hem
    · have hpbig : room.val < (Dns.Encode.message (DnsResponderTrunc.reply H qs an ns oo glue)).length := by
        rw [← hpv']; scalar_tac
      obtain ⟨n, t, sc', out', hem, hfr, hn, htake, hol⟩ := emit_trunc MI s Q rp qs an ns oo (glue ++ extra)
        hlaw hs hrows1 (by rw [hHt]; exact ⟨hFm, hSm⟩) out (by omega) hout'
      refine ⟨n, _, out', ?_, ⟨_, t, sc', by rfl, fun st h => ⟨st, h, rfl⟩, hfr⟩, hol,
        Or.inr (Or.inr ⟨hbig, hpbig, by omega, hn, htake⟩)⟩
      simp only [hfit, ↓reduceIte, hreq, bind_ok, hv2, hp, hpfit]
      exact hem

theorem Frame.trans {MI : responder.Memory M Z R B O S X} {s s1 s2 : responder.Server M Z R B O S X}
    (h1 : DnsResponderBare.Frame MI s s1) (h2 : DnsResponderBare.Frame MI s1 s2) :
    DnsResponderBare.Frame MI s s2 := by
  obtain ⟨t, t2, sc, rfl, hst, hsec⟩ := h1
  obtain ⟨u, u2, sc', rfl, hst', hsec'⟩ := h2
  refine ⟨u, u2, sc', rfl, fun st h => ?_, fun rs h => ?_⟩
  · obtain ⟨st', h', hl⟩ := hst st h
    obtain ⟨st'', h'', hl'⟩ := hst' st' h'
    exact ⟨st'', h'', hl'.trans hl⟩
  · obtain ⟨rs', h', hl⟩ := hsec rs h
    obtain ⟨rs'', h'', hl'⟩ := hsec' rs' h'
    exact ⟨rs'', h'', hl'.trans hl⟩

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
    DnsEncAccept.QMean bytes ⟨⟨⟨0#usize, rp.qname_len⟩⟩, rp.qtype, rp.qclass⟩ ⟨qn, t, c⟩ := by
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
def PreStaged (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (qs : List Dns.Question) (an ns : List Dns.RR) (ar : List Dns.RR) :
    Prop :=
  ∃ st rows, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st ∧
    MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows ∧
    rp.staged.val + 7 ≤ st.length ∧ st.length + 65600 ≤ Usize.max ∧ 1 ≤ rows.length ∧
    an.length = rp.answers.val ∧ ns.length = rp.authorities.val ∧
    ar.length = rp.glue.val + rp.extra.val ∧
    rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0) + rp.glue.val + rp.extra.val ≤
      rows.length ∧
    (rp.echo = true → ∃ qn t c, qs = [⟨qn, t, c⟩] ∧
      Dns.Wire.At (wireOf (st.val.take rp.staged.val)) 0 qn.flat ∧
      rp.qname_len.val = qn.flat.length ∧ qn.Valid ∧ t.val = rp.qtype.val ∧ c.val = rp.qclass.val) ∧
    (rp.echo = false → qs = []) ∧
    List.Forall₂ (RowFlat (st.val.take rp.staged.val)) (rows.val.slice 0 rp.answers.val) an ∧
    List.Forall₂ (RowFlat (st.val.take rp.staged.val))
      (rows.val.slice rp.answers.val (rp.answers.val + rp.authorities.val)) ns ∧
    List.Forall₂ (RowFlat (st.val.take rp.staged.val))
      (rows.val.slice (rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0))
        (rp.answers.val + rp.authorities.val + (if rp.opt then 1 else 0) + rp.glue.val + rp.extra.val))
      ar

theorem question_parts (bytes : Slice Std.U8) (rp : responder.write.Reply) (qs : List Dns.Question)
    (he : rp.echo = true → ∃ qn t c, qs = [⟨qn, t, c⟩] ∧
      Dns.Wire.At (wireOf bytes.val) 0 qn.flat ∧
      rp.qname_len.val = qn.flat.length ∧ qn.Valid ∧ t.val = rp.qtype.val ∧ c.val = rp.qclass.val)
    (hn : rp.echo = false → qs = []) :
    List.Forall₂ (DnsEncAccept.QMean bytes) (questionOf rp) qs ∧
      (qs.flatMap Dns.Encode.question).length = (if rp.echo then rp.qname_len.val + 4 else 0) := by
  cases hecho : rp.echo with
  | false =>
    rw [hn hecho]
    simp [questionOf, hecho]
  | true =>
    obtain ⟨qn, t, c, rfl, hat, hl, hv, ht, hc⟩ := he hecho
    refine ⟨?_, ?_⟩
    · simp only [questionOf, hecho, ↓reduceIte]
      exact List.Forall₂.cons (qmean_of_flat bytes rp qn t c hat hl hv ht hc) List.Forall₂.nil
    · simp [question_length, hl]

/-- Without OPT, a reply staged before `finish` is staged. -/
theorem staged_of_pre (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (qs : List Dns.Question) (an ns ar : List Dns.RR)
    (hp : PreStaged MI s rp qs an ns ar) (hopt : rp.opt = false) :
    Staged MI s rp qs an ns none ar := by
  obtain ⟨st, rows, hst, hrows, hstg, hmax, -, han, hns, har, hcnt, he, hn, hA, hN, hR⟩ := hp
  obtain ⟨hq, hql⟩ := question_parts (bytesOf st rp.staged.val) rp qs (by simpa using he) hn
  exact ⟨st, rows, hst, hrows, by omega, hmax, han, hns, har, by simp [hopt], hcnt, hq, hql, hA, hN,
    (fun o h => by cases h), hR⟩

/-- The OPT record a reply carries, as `finish` writes it. -/
def optFor (payload : Std.U16) (Q : responder.read.Query) (rp : responder.write.Reply) : Option Dns.Opt :=
  if rp.opt then some (optOf payload rp.rcode.val (doOf Q) rp.blocked) else none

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
    (hbound : (Dns.Encode.message (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
      Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa false))) qs an ns
      (optFor self.config.udp_payload Q rp) (glue ++ extra))).length + 16 ≤ Usize.max)
    (out : Slice Std.U8) (hout : 65535 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ room : Std.Usize, responder.write.limit on Q self.config.udp_payload = ok room ∧
      ∃ len self' out', responder.write.Server.finish MI self Q rp on out = ok (.Reply len, self', out') ∧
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
  obtain ⟨hlz, hlr, hlb, hlo, hls, hlx⟩ := hlaw
  have hmini : ∀ (oo : Option Dns.Opt), (∀ o, oo = some o → o.options.length ≤ 1 ∧
      ∀ op ∈ o.options, op = edeBlocked) →
      (Dns.Encode.message (DnsResponderTrunc.reply (Dns.decodeHeader (Dns.beBytes 2 Q.id.val ++
        Dns.beBytes 2 (flagsAT Q.flags.val rp.rcode.val rp.aa true))) qs [] [] oo [])).length ≤ 512 := by
    intro oo hoo
    obtain ⟨st, rows, -, -, -, -, -, -, -, -, -, he, hn, -⟩ := hp
    rw [message_length]
    have hq : (qs.flatMap Dns.Encode.question).length ≤ 259 := by
      cases hecho : rp.echo with
      | false => rw [hn hecho]; simp
      | true =>
        obtain ⟨qn, t, c, rfl, -, -, hv, -, -⟩ := he hecho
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
          simp [edeBlocked, Dns.Encode.option, Dns.Wire.length_beBytes]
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
  cases hopt : rp.opt with
  | false =>
    have hoo : optFor self.config.udp_payload Q rp = none := by simp [optFor, hopt]
    have hs := staged_of_pre MI self rp qs an ns (glue ++ extra) hp hopt
    rw [hoo] at hfits hsend hrules hbound ⊢
    have hrows1 : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections =
        ok rows → 1 ≤ rows.length := by
      intro rows h
      obtain ⟨st, rows', -, h', -, -, h1, -⟩ := hp
      rw [h', ok.injEq] at h; subst h; exact h1
    obtain ⟨room, hroom, h, rc, v1, hh, hrc', hv1, full, hfl, len, s', out', heq, hfr, hol, hsent⟩ :=
      finish_tail MI self Q rp on qs an ns none glue extra hlx hs hrows1 hgl hex hfits hsend hrules hbound
        (hmini none (fun o h => by cases h)) out hout hout'
    refine ⟨room, hroom, len, s', out', ?_, hfr, hol, hsent⟩
    unfold responder.write.Server.finish
    simp only [hopt, Bool.false_eq_true, ↓reduceIte, hroom, bind_ok, hh, hrc', hv1, hfl]
    exact heq
  | true =>
    have hoo : optFor self.config.udp_payload Q rp =
        some (optOf self.config.udp_payload rp.rcode.val (doOf Q) rp.blocked) := by simp [optFor, hopt]
    rw [hoo] at hfits hsend hrules hbound ⊢
    obtain ⟨st, rows, hst, hrows, hstg, hmax, h1, han, hns, har, hcnt, he, hn, hA, hN, hR⟩ := hp
    simp only [hopt, ↓reduceIte] at hcnt hR
    obtain ⟨base, hbase, hbasev⟩ := ok_of_spec (UScalar.add_spec (x := rp.answers) (y := rp.authorities)
      (by scalar_tac))
    have hbasev' : base.val = rp.answers.val + rp.authorities.val := by simpa using hbasev
    obtain ⟨t1, st1, rec, i1, hso, hi1, hn1, hn2, hk, hc, httl, hd1, hd2, hst1, hl1, hv1⟩ :=
      stage_opt_gen MI self Q rp st hls hst hstg hmax hrc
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
        (some (optOf self.config.udp_payload rp.rcode.val (doOf Q) rp.blocked)) (glue ++ extra) := by
      obtain ⟨hq, hql⟩ := question_parts (bytesOf st1 i1.val) { rp with staged := i1 } qs
        (by
          intro hecho
          obtain ⟨qn, t, c, hqs, hat, hl, hv, ht, hc⟩ := he hecho
          exact ⟨qn, t, c, hqs, by simpa using at_prefix hpre hat, hl, hv, ht, hc⟩)
        hn
      refine ⟨st1, rows.set base rec, hst1, ht2, ?_, by rw [hl1]; exact hmax, han, hns, har,
        by simp [hopt], by simp only [hlen1, hopt, ↓reduceIte]; exact hcnt, hq, hql, ?_, ?_, ?_, ?_⟩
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
    obtain ⟨room, hroom, h, rc, v1, hh, hrc', hv1, full, hfl, len, s', out', heq, hfr, hol, hsent⟩ :=
      finish_tail MI { self with arenas := { self.arenas with stage := t1, sections := t2 } }
        Q { rp with staged := i1 } on qs an ns
        (some (optOf self.config.udp_payload rp.rcode.val (doOf Q) rp.blocked)) glue extra hlx hs hrows1
        hgl hex hfits hsend hrules hbound (hmini _ (fun o ho => hoptok o (by rw [hoo]; exact ho)))
        out hout hout'
    refine ⟨room, hroom, len, s', out', ?_, Frame.trans ⟨t1, t2, self.scratch, rfl,
      fun x hx => by rw [hst, ok.injEq] at hx; subst hx; exact ⟨st1, hst1, hl1⟩,
      fun x hx => by rw [hrows, ok.injEq] at hx; subst hx; exact ⟨_, ht2, hlen1⟩⟩ hfr, hol, hsent⟩
    unfold responder.write.Server.finish
    simp only [hopt, ↓reduceIte, hbase, bind_ok, hso]
    simp only [hopt] at hh hrc' hv1 heq
    simp [hput, hroom, hh, hrc', hv1, hfl]
    simp at heq
    exact heq

end DnsResponderFinish
