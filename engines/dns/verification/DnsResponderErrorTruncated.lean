import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEncoder
import DnsResponderArena
import DnsResponderError

/-! # The responder's error replies, truncated

Inside `Server::answer_truncated` the server truncates every reply
(`Truncate::Always`): `finish` then has room for nothing, and
`emit_truncated` writes the header and OPT with TC set (RFC 6891 section 7:
"The minimal response MUST be the DNS header, question section, and an OPT
record").

* `flagWordT`: the flag word `responder::write::Server::flags` builds with TC
  set and AA clear.
* `emit_tc_spec`: `emit` with TC of a reply with no question, answer or
  authority records writes `Dns.Encode.message` of the message the borrowed
  fields stand for.
* `finish_header_only_truncated_rfc`: `finish` on `Reply::empty` with an RCODE
  the sender rules allow, on a server that truncates every reply, replies, and
  what it writes decodes to a response with that RCODE, TC set, the query's ID
  and OPCODE, no question, answer or authority records, OPT exactly when the
  reply carries one, and `Dns.SenderRules`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderError

namespace DnsResponderErrorTruncated

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ## The flag word with TC -/

/-- The flag word `flags` builds with AA clear and TC set: QR, the query's
OPCODE, RD and CD, TC, and the RCODE's low four bits. -/
def flagWordT (q r : Nat) : Nat :=
  ((((32768 ||| (q &&& 30720)) ||| (q &&& 256)) ||| (q &&& 16)) ||| 512) ||| (r &&& 15)

private theorem low16 (x : Nat) : x % 16 &&& 15 = x % 16 := by
  have := Nat.and_two_pow_sub_one_eq_mod (x % 16) 4
  simpa using this

private theorem low2 (x : Nat) : x % 2 &&& 1 = x % 2 := by
  simp

private theorem low8 (x : Nat) : x % 8 &&& 1 = x % 2 := by
  simp

theorem flagT_qr (q r : Nat) : flagWordT q r / 2 ^ 15 % 2 ^ 1 = 1 := by
  unfold flagWordT
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num

theorem flagT_opcode (q r : Nat) : flagWordT q r / 2 ^ 11 % 2 ^ 4 = q / 2 ^ 11 % 2 ^ 4 := by
  unfold flagWordT
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num [low16]

theorem flagT_aa (q r : Nat) : flagWordT q r / 2 ^ 10 % 2 ^ 1 = 0 := by
  unfold flagWordT
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num

theorem flagT_tc (q r : Nat) : flagWordT q r / 2 ^ 9 % 2 ^ 1 = 1 := by
  unfold flagWordT
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num

theorem flagT_rd (q r : Nat) : flagWordT q r / 2 ^ 8 % 2 ^ 1 = q / 2 ^ 8 % 2 ^ 1 := by
  unfold flagWordT
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num [low2]

theorem flagT_ra (q r : Nat) : flagWordT q r / 2 ^ 7 % 2 ^ 1 = 0 := by
  unfold flagWordT
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num

theorem flagT_z (q r : Nat) : flagWordT q r / 2 ^ 4 % 2 ^ 3 = q / 2 ^ 4 % 2 ^ 1 := by
  unfold flagWordT
  simp only [Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num [low2, low8]

theorem flagT_rcode (q r : Nat) : flagWordT q r % 2 ^ 4 = r % 2 ^ 4 := by
  unfold flagWordT
  simp only [Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  norm_num [low16]

theorem flagWordT_lt (q r : Nat) : flagWordT q r < 2 ^ 16 := by
  unfold flagWordT
  refine Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (by norm_num) (Nat.and_lt_two_pow _ (by norm_num)))
    (Nat.and_lt_two_pow _ (by norm_num))) (Nat.and_lt_two_pow _ (by norm_num))) (by norm_num))
    (Nat.and_lt_two_pow _ (by norm_num))

/-- `flags` with AA clear and TC set is `flagWordT`. -/
theorem flags_tc_spec {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)
    (Q : responder.read.Query) (reply : responder.write.Reply) (haa : reply.aa = false) :
    ∃ F, responder.write.Server.flags MI Q reply true = ok F ∧
      F.val = flagWordT Q.flags.val reply.rcode.val := by
  simp [responder.write.Server.flags, haa, lift, flagWordT]

/-! ## Small steps -/

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem usize_add_eq (a b c : Std.Usize) (h : a.val + b.val = c.val) :
    a + b = ok c := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rw [hz, this]

private theorem usize_sub_eq (a b c : Std.Usize) (hb : b.val ≤ a.val) (h : a.val - b.val = c.val) :
    a - b = ok c := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rw [hz, this]

variable {M Z R B O S X : Type}

/-- `row` 0 of a sections arena that holds at least one row. -/
theorem row_zero (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (rows : Slice fictionet_proto_dns.dns_message.Record)
    (hr : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows)
    (h0 : 0 < rows.val.length) :
    responder.write.Server.row MI self 0#usize = ok (rows.val[0]'h0) := by
  have hlt : (0#usize : Std.Usize) < Slice.len rows := by scalar_tac
  obtain ⟨v, hv, hveq⟩ := ok_of_spec (Slice.index_usize_spec rows 0#usize (by scalar_tac))
  unfold responder.write.Server.row
  simp only [hr, bind_ok, hlt, ↓reduceIte, hv, hveq]
  simp

/-! ## Encoding with TC -/

/-- `emit` with TC of a reply with no question, answer or authority records
writes the uncompressed encoding of the message its fields stand for, when that
message is within the field limits and meets the sender rules and `out` holds
it. -/
theorem emit_tc_spec (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (reply : responder.write.Reply) (count : Std.Usize)
    (out : Slice Std.U8) (st : Slice Std.U8) (rows : Slice fictionet_proto_dns.dns_message.Record)
    (bytes : Slice Std.U8) (adds : List Dns.AdditionalRecord)
    (hecho : reply.echo = false) (han : reply.answers = 0#usize) (hns : reply.authorities = 0#usize)
    (haa : reply.aa = false)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st)
    (hstg : reply.staged.val ≤ st.length) (hmax : st.length + 65600 ≤ Usize.max)
    (hrows : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rows)
    (hcnt : count.val ≤ rows.length)
    (hbytes : bytes.val = st.val.take reply.staged.val)
    (hadd : List.Forall₂ (DnsEncAccept.AMean bytes) (rows.val.take count.val) adds)
    (hfits : Dns.Wire.MessageFits (headerOnly Q.id.val (flagWordT Q.flags.val reply.rcode.val) adds) ∧
      Dns.SenderRules (headerOnly Q.id.val (flagWordT Q.flags.val reply.rcode.val) adds))
    (hout : (Dns.Encode.message (headerOnly Q.id.val (flagWordT Q.flags.val reply.rcode.val) adds)).length
      ≤ out.length)
    (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ n sc' out', responder.write.Server.emit MI self Q reply true count out =
        ok (.Reply n, { self with scratch := sc' }, out') ∧
      n.val = (Dns.Encode.message (headerOnly Q.id.val (flagWordT Q.flags.val reply.rcode.val) adds)).length ∧
      (out'.val.map (fun x : Std.U8 => UInt8.ofBitVec x.bv)).take n.val =
        Dns.Encode.message (headerOnly Q.id.val (flagWordT Q.flags.val reply.rcode.val) adds) ∧
      out'.length = out.length := by
  obtain ⟨F, hF, hFv⟩ := flags_tc_spec MI Q reply haa
  -- The empty question slice.
  obtain ⟨qs, hqs, hqsv, -⟩ := ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := 0#usize }
    (Array.to_slice (Array.make 1#usize [
      ({ «name» := { wire := { start := 0#usize, «end» := reply.qname_len } }, kind := reply.qtype,
         «class» := reply.qclass } : fictionet_proto_dns.dns_message.Question)]))
    (by simp [Array.to_slice]))
  -- The three sections and the stage.
  obtain ⟨s0, hs0, hs0v, -⟩ := ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := 0#usize } rows (by simp))
  obtain ⟨s1, hs1, hs1v, -⟩ := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := 0#usize, «end» := 0#usize } rows (by simp) (by simp))
  obtain ⟨s2, hs2, hs2v, hs2l⟩ := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := 0#usize, «end» := count } rows (by simp) (by simpa using hcnt))
  obtain ⟨s3, hs3, hs3v, hs3l⟩ := ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := reply.staged } st hstg)
  have hs3b : s3 = bytes := by
    rw [Slice.eq_iff, hs3v, hbytes]
    simp
  subst hs3b
  have h00 : (0#usize : Std.Usize) + 0#usize = ok 0#usize := usize_add_eq _ _ _ (by simp)
  have hm : DnsEncAccept.Mean
      { id := Q.id, flags := F, questions := qs, answers := s0, authorities := s1, additionals := s2 }
      s3 (headerOnly Q.id.val (flagWordT Q.flags.val reply.rcode.val) adds) := by
    refine ⟨by simp [headerOnly, hFv], ?_, ?_, ?_, ?_⟩
    · simp only [hqsv]; simp [headerOnly, Array.to_slice]
    · simp only [hs0v]; simp [headerOnly]
    · simp only [hs1v]; simp [headerOnly]
    · simp only [hs2v]; simpa [headerOnly] using hadd
  obtain ⟨hh, hq, hra, hrn, hrr⟩ := hm
  obtain ⟨res, sc', hem, hres⟩ := DnsEncoder.emitter_rfc
    { id := Q.id, flags := F, questions := qs, answers := s0, authorities := s1, additionals := s2 }
    s3 self.scratch (headerOnly Q.id.val (flagWordT Q.flags.val reply.rcode.val) adds)
    (by rw [hs3l]; simp; omega) hh hq hra hrn (hrr.imp (fun r a h => by cases a <;> exact h))
  cases res with
  | Err e => exact absurd hfits hres
  | Ok w =>
    obtain ⟨n, w', out', hw, hn, htake, -, hol⟩ := hres.2.2 out hout hout'
    refine ⟨n, sc', out', ?_, hn, htake, hol⟩
    have hc1 : ¬ count > Slice.len rows := by scalar_tac
    have hc2 : ¬ reply.staged > Slice.len st := by scalar_tac
    have hc3 : ¬ (0#usize : Std.Usize) > count := by scalar_tac
    unfold responder.write.Server.emit
    simp only [hecho, Bool.false_eq_true, ↓reduceIte, Array.index_SliceIndexRangeToUsizeSlice, hqs,
      bind_ok, hst, hrows, han, hns, h00, hc1, hc2, hc3, Bool.or_false, decide_false, hF,
      Slice.index_SliceIndexRangeToUsizeSliceInst, Slice.index_SliceIndexRangeUsizeSliceInst, hs0, hs1, hs2, hs3, hem, hw, ↓reduceIte]
    simp [hw]

/-! ## The message with TC -/

/-- The message a header-only reply with TC stands for meets the field limits
and the sender rules, and its header and RCODE are the ones the reply sets. -/
theorem header_only_tc_message (Q : responder.read.Query) (rcode : Std.U16) (oo : Option Dns.Opt)
    (hext : ∀ o, oo = some o → o.extendedRcode.val = rcode.val / 16 ∧ o.z.val = 0 ∧ o.options = [])
    (hrc : rcode.val ≤ Dns.Rcode.yxDomain ∨ rcode.val = 9 ∨
      (rcode.val = Dns.Rcode.badVers ∧ oo.isSome = true)) :
    Dns.Wire.MessageFits (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)) ∧
    Dns.SenderRules (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)) ∧
    (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)).rcode = rcode.val ∧
    (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)).header.qr = true ∧
    (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)).header.id.val = Q.id.val ∧
    (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)).header.opcode.val =
      Q.flags.val / 2048 % 16 ∧
    (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)).header.aa = false ∧
    (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)).header.tc = true ∧
    (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)).header.ra = false ∧
    (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)).header.rd =
      (Q.flags.val / 256 % 2 == 1) ∧
    (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)).opt?.isSome = oo.isSome := by
  have hid : Q.id.val < 2 ^ 16 := by scalar_tac
  obtain ⟨h_id, h_qr, h_op, h_aa, h_tc, h_rd, h_ra, h_z, h_rc⟩ :=
    header_of Q.id.val (flagWordT Q.flags.val rcode.val) hid (flagWordT_lt _ _)
  have fqr := flagT_qr Q.flags.val rcode.val
  have fop := flagT_opcode Q.flags.val rcode.val
  have faa := flagT_aa Q.flags.val rcode.val
  have ftc := flagT_tc Q.flags.val rcode.val
  have frd := flagT_rd Q.flags.val rcode.val
  have fra := flagT_ra Q.flags.val rcode.val
  have fz := flagT_z Q.flags.val rcode.val
  have frc := flagT_rcode Q.flags.val rcode.val
  have hyx : Dns.Rcode.yxDomain = 6 := rfl
  have hbv : Dns.Rcode.badVers = 16 := rfl
  have hqr : (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)).header.qr = true := by
    simp only [headerOnly, h_qr, fqr]; rfl
  have hopt : (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)).opt? = oo := by
    cases oo <;> simp [headerOnly, addsOf, Dns.Message.opt?]
  have hrcv : (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)).rcode = rcode.val := by
    unfold Dns.Message.rcode
    rw [hopt]
    cases oo with
    | none =>
      simp only [headerOnly, h_rc, frc]
      simp at hrc
      omega
    | some o =>
      obtain ⟨he, -, -⟩ := hext o rfl
      simp only [headerOnly, h_rc, frc, he]
      omega
  have hz : (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)).header.z.val < 4 := by
    simp only [headerOnly, h_z, fz]
    omega
  have hsr : (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)).rcode ≤
        Dns.Rcode.baseLimit (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)).header.qr ∨
      ((headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)).header.qr = true ∧
        (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)).rcode = 9) ∨
      ((headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)).header.qr = true ∧
        (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)).rcode = Dns.Rcode.badVers ∧
        (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf oo)).opt?.isSome) := by
    rw [hqr, hrcv, hopt]
    simp only [Dns.Rcode.baseLimit, ↓reduceIte, true_and]
    exact hrc
  obtain ⟨hfits, hsend⟩ := fits_header_only Q.id.val (flagWordT Q.flags.val rcode.val) oo
    (fun o ho => ⟨(hext o ho).2.1, (hext o ho).2.2⟩) hz hsr
  refine ⟨hfits, hsend, hrcv, hqr, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hopt]⟩
  · simp only [headerOnly, h_id]
  · simp only [headerOnly, h_op, fop]; omega
  · simp only [headerOnly, h_aa, faa]; rfl
  · simp only [headerOnly, h_tc, ftc]; rfl
  · simp only [headerOnly, h_ra, fra]; rfl
  · simp only [headerOnly, h_rd, frd]; norm_num

/-! ## `finish` when every reply is truncated -/

/-- RFC 1035 4.1.1, RFC 6891 6.1.3 and 7: on a server that truncates every
reply (`Truncate::Always`, as inside `Server::answer_truncated`), `finish` on
`Reply::empty` (OPT exactly when `b`) with an RCODE the sender rules allow on a
response (at most YXDOMAIN, NOTAUTH, or BADVERS with OPT) replies, whatever the
channel, into any `out` of at least 512 octets, and what it writes decodes to a
response with that RCODE, the query's ID, OPCODE and RD, TC set, AA and RA
clear, no question, answer or authority record, OPT exactly when `b`, meeting
`Dns.SenderRules`. The arenas are lawful, the stage holds at least the root
octet and the sections arena at least the OPT record (as `Server::new` makes
them). -/
theorem finish_header_only_truncated_rfc (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (Q : responder.read.Query) (b : Bool)
    (r0 : responder.write.Reply) (rcode : Std.U16) (on : responder.Transport) (out : Slice Std.U8)
    (hr0 : responder.write.Reply.empty b = ok r0)
    (hlaw : DnsResponderArena.MemoryLawful MI)
    (hstage : ∃ s, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok s ∧
      1 ≤ s.length ∧ s.length + 65600 ≤ Usize.max)
    (hsect : ∃ s, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok s ∧
      1 ≤ s.length)
    (hrc : rcode.val ≤ Dns.Rcode.yxDomain ∨ rcode.val = 9 ∨
      (rcode.val = Dns.Rcode.badVers ∧ b = true))
    (hout : 512 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max)
    (htr : self.truncate = responder.Truncate.Always) :
    ∃ length self' out', responder.write.Server.finish MI self Q { r0 with rcode := rcode } on out =
        ok (.Reply length, self', out') ∧
      ∃ r, Dns.decode ((out'.val.map (fun x : Std.U8 => UInt8.ofBitVec x.bv)).take length.val) = .ok r ∧
        r.rcode = rcode.val ∧ r.header.qr = true ∧ r.header.id.val = Q.id.val ∧
        r.header.opcode.val = Q.flags.val / 2048 % 16 ∧ r.header.aa = false ∧ r.header.tc = true ∧
        r.header.ra = false ∧ r.header.rd = (Q.flags.val / 256 % 2 == 1) ∧
        r.question = [] ∧ r.answer = [] ∧ r.authority = [] ∧ r.opt?.isSome = b ∧ Dns.SenderRules r ∧
        out'.length = out.length := by
  obtain ⟨-, -, -, -, hls, hlx⟩ := hlaw
  obtain ⟨st, hst, hst1, hstm⟩ := hstage
  obtain ⟨rows, hrows, hrows1⟩ := hsect
  simp only [responder.write.Reply.empty, ok.injEq] at hr0
  have hyx : Dns.Rcode.yxDomain = 6 := rfl
  have hbv : Dns.Rcode.badVers = 16 := rfl
  have hrc16 : rcode.val ≤ 16 := by omega
  have h0 : 0 < rows.val.length := by simp [Slice.length] at hrows1; omega
  have h00 : (0#usize : Std.Usize) + 0#usize = ok 0#usize := usize_add_eq _ _ _ (by simp)
  have h01 : (0#usize : Std.Usize) + 1#usize = ok 1#usize := usize_add_eq _ _ _ (by simp)
  have h10 : (1#usize : Std.Usize) + 0#usize = ok 1#usize := usize_add_eq _ _ _ (by simp)
  have hs00 : (0#usize : Std.Usize) - 0#usize = ok 0#usize := usize_sub_eq _ _ _ (by simp) (by simp)
  have hs10 : (1#usize : Std.Usize) - 0#usize = ok 1#usize := usize_sub_eq _ _ _ (by simp) (by simp)
  have h120 : core.num.Usize.saturating_add 12#usize 0#usize = 12#usize := sat_eq _ _ _ (by simp)
  have h1211 : core.num.Usize.saturating_add 12#usize 11#usize = 23#usize := sat_eq _ _ _ (by simp)
  have hn12 : ¬ (12#usize : Std.Usize) ≤ 0#usize := by scalar_tac
  have hn23 : ¬ (23#usize : Std.Usize) ≤ 0#usize := by scalar_tac
  cases b with
  | false =>
    -- No OPT: row 0 is put back as it was, then the header alone with TC.
    have hrow := row_zero MI self rows hrows h0
    obtain ⟨t2, hput, hrows2⟩ := put_spec MI self (rows.val[0]'h0) rows hlx hrows hrows1
    have hm := header_only_tc_message Q rcode none (fun o h => by cases h) (by simpa using hrc)
    obtain ⟨hfits, hsend, hrcv, hqr, hid, hop, haa, htc, hra, hrd, hopt⟩ := hm
    have hlen : (Dns.Encode.message (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val)
        (addsOf none))).length = 12 := by
      simp [Dns.Encode.message, Dns.Encode.header, headerOnly, addsOf, Dns.Wire.length_beBytes]
    obtain ⟨n, sc', out', he, hn, htake, hol⟩ := emit_tc_spec MI
      { self with arenas := { self.arenas with sections := t2 } } Q
      ({ r0 with rcode := rcode, answers := 0#usize, authorities := 0#usize, glue := 0#usize, extra := 0#usize })
      0#usize out st (rows.set 0#usize (rows.val[0]'h0)) (Slice.new Std.U8) (addsOf none)
      (by subst hr0; rfl) rfl rfl (by subst hr0; rfl) hst (by subst hr0; simp) hstm hrows2
      (by simp) (by subst hr0; simp) (by simp [addsOf]) ⟨hfits, hsend⟩ (by rw [hlen]; omega) hout'
    refine ⟨n, { { self with arenas := { self.arenas with sections := t2 } } with scratch := sc' }, out',
      ?_, headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf none),
      ?_, hrcv, hqr, hid, hop, haa, htc, hra, hrd, rfl, rfl, rfl, by simpa using hopt, hsend, hol⟩
    · subst hr0
      unfold responder.write.Server.finish
      cases self
      dsimp only at htr
      subst htr
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, responder.write.Server.head_size,
        responder.write.Reply.records, responder.write.Reply.additional, h00, hs00,
        section_size_zero, h120, lift, hn12]
      unfold responder.write.Server.emit_truncated
      simp [h00, hrow, hput, responder.write.Reply.records, responder.write.Reply.additional]
      simpa using he
    · rw [htake]
      exact Dns.Wire.decode_message false hfits
  | true =>
    -- OPT: staged, put at row 0, put again at row 0, then the header and OPT with TC.
    obtain ⟨t, st1, d, ttl, hso, httl, hdo, hst1', hl1, hv1⟩ := stage_opt_spec MI self Q
      { r0 with rcode := rcode } st hls hst hst1 (by subst hr0; rfl) (by subst hr0; rfl) hrc16
    obtain ⟨t2, hput, hrows2⟩ := put_spec MI { self with arenas := { self.arenas with stage := t } }
      (optRecord self.config.udp_payload ttl) rows hlx hrows hrows1
    have h0' : 0 < (rows.set 0#usize (optRecord self.config.udp_payload ttl)).val.length := by
      simpa [Slice.set_val_eq] using h0
    have hrow := row_zero MI
      { self with arenas := { self.arenas with stage := t, sections := t2 } }
      (rows.set 0#usize (optRecord self.config.udp_payload ttl)) hrows2 h0'
    have hrow0 : (rows.set 0#usize (optRecord self.config.udp_payload ttl)).val[0]'h0' =
        optRecord self.config.udp_payload ttl := by
      simp [Slice.set_val_eq]
    rw [hrow0] at hrow
    obtain ⟨t3, hput3, hrows3⟩ := put_spec MI
      { self with arenas := { self.arenas with stage := t, sections := t2 } }
      (optRecord self.config.udp_payload ttl) (rows.set 0#usize (optRecord self.config.udp_payload ttl))
      hlx hrows2 (by simpa [Slice.length, Slice.set_val_eq] using hrows1)
    let o : Dns.Opt :=
      { udpPayloadSize := ⟨self.config.udp_payload.val, by scalar_tac⟩
        extendedRcode := ⟨rcode.val / 16, by omega⟩
        version := 0, dnssecOk := d, z := 0, options := [] }
    have hm := header_only_tc_message Q rcode (some o) (fun o' h => by cases h; exact ⟨rfl, rfl, rfl⟩)
      (by simpa using hrc)
    obtain ⟨hfits, hsend, hrcv, hqr, hid, hop, haa, htc, hra, hrd, hopt⟩ := hm
    have hlen : (Dns.Encode.message (headerOnly Q.id.val (flagWordT Q.flags.val rcode.val)
        (addsOf (some o)))).length = 23 := by
      simp [Dns.Encode.message, Dns.Encode.header, Dns.Encode.additional, Dns.Encode.opt, headerOnly,
        addsOf, Dns.Wire.length_beBytes, o]
    have hrow1 : ((rows.set 0#usize (optRecord self.config.udp_payload ttl)).set 0#usize
        (optRecord self.config.udp_payload ttl)).val.take 1 = [optRecord self.config.udp_payload ttl] := by
      simp [Slice.set_val_eq]
      cases hr : rows.val with
      | nil => simp [hr] at h0
      | cons x xs => simp
    have hbytes0 : st1.val.take 1 = [0#u8] := by
      have h0s : 0 < st.val.length := by simp [Slice.length] at hst1; omega
      rw [hv1]
      cases hs : st.val with
      | nil => simp [hs] at h0s
      | cons x xs => simp
    let bytes : Slice Std.U8 := Slice.from [0#u8] (by simp only [List.length_singleton]; scalar_tac)
    have hamean : DnsEncAccept.AMean bytes (optRecord self.config.udp_payload ttl) (.opt o) := by
      refine ⟨rfl, by simp [optRecord, bytes], ⟨Dns.suffixEntries [] [] ++ [(0, [])], ?_⟩, rfl, ?_, ?_, ?_, ?_, by simp [optRecord],
        by simp [optRecord, bytes], ?_⟩
      · simp [optRecord, bytes, DnsEncWalk.spec, Dns.decodeName, Dns.readLabels, Dns.octet,
          Dns.Name.wireLength]
        rfl
      · simp only [optRecord, o]; rw [httl]; cases d <;> first | (simp; done) | (simp; omega)
      · simp only [optRecord, o]; rw [httl]; cases d <;> simp <;> omega
      · simp only [optRecord, o]; rw [httl]; cases d <;> simp <;> omega
      · simp only [optRecord, o]; rw [httl]; cases d <;> simp <;> omega
      · simp [optRecord, o, Dns.decodeOptions]
    have hsec := section_size_opt MI
      { self with arenas := { self.arenas with stage := t, sections := t2 } }
      { r0 with rcode := rcode, staged := 1#usize }
      (rows.set 0#usize (optRecord self.config.udp_payload ttl)) (optRecord self.config.udp_payload ttl)
      hrows2 h0' (by simp) rfl rfl
    obtain ⟨n, sc', out', he, hn, htake, hol⟩ := emit_tc_spec MI
      { self with arenas := { self.arenas with stage := t, sections := t3 } } Q
      ({ r0 with rcode := rcode, staged := 1#usize, answers := 0#usize, authorities := 0#usize, glue := 0#usize, extra := 0#usize })
      1#usize out st1 ((rows.set 0#usize (optRecord self.config.udp_payload ttl)).set 0#usize
        (optRecord self.config.udp_payload ttl)) bytes (addsOf (some o))
      (by subst hr0; rfl) rfl rfl (by subst hr0; rfl) hst1' (by rw [hl1]; simpa using hst1)
      (by rw [hl1]; exact hstm) hrows3
      (by simp [Slice.length, Slice.set_val_eq] at hrows1 ⊢; omega)
      (by simp [bytes, hbytes0])
      (by simp only [show (1#usize : Std.Usize).val = 1 from rfl]; rw [hrow1]
          exact List.Forall₂.cons hamean List.Forall₂.nil)
      ⟨hfits, hsend⟩ (by rw [hlen]; omega) hout'
    refine ⟨n, { { self with arenas := { self.arenas with stage := t, sections := t3 } } with scratch := sc' },
      out', ?_, headerOnly Q.id.val (flagWordT Q.flags.val rcode.val) (addsOf (some o)),
      ?_, hrcv, hqr, hid, hop, haa, htc, hra, hrd, rfl, rfl, rfl, by simpa using hopt, hsend, hol⟩
    · subst hr0
      unfold responder.write.Server.finish
      cases self
      dsimp only at htr
      subst htr
      simp only [↓reduceIte, h00, bind_ok, hso]
      simp [h00, hput, responder.write.Server.head_size, responder.write.Reply.records,
        responder.write.Reply.additional, h01, h10, hs10, hsec, h1211, hn23, lift]
      unfold responder.write.Server.emit_truncated
      simp [h00, h01, h10, hrow, hput3, responder.write.Reply.records, responder.write.Reply.additional]
      simpa using he
    · rw [htake]
      exact Dns.Wire.decode_message false hfits

end DnsResponderErrorTruncated
