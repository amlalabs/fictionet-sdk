import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEncAccept
import DnsEngine.Record.Responder.Arena
import DnsEngine.Record.Responder.Frame
import DnsEngine.Effect.Responder.Write.Empty
import DnsEngine.Effect.Responder.Write.Finish
import DnsEngine.Effect.Responder.Write.EmitTruncated
import DnsEngine.Effect.Responder.Write.HeadSize
import DnsEngine.Effect.Responder.Write.Records
import DnsEngine.Effect.Responder.Write.Additional
import DnsEngine.Lemmas.Responder.Names.Limit
import DnsEngine.Lemmas.Responder.Error.Stage
import DnsEngine.Lemmas.Responder.Error.Emit

/-! # The responder's error replies

`finish_header_only_rfc` (RFC 1035 4.1.1, RFC 6891 6.1.3):
`responder::write::Server::finish` on `Reply::empty` with an RCODE the sender
rules allow replies, and what it writes decodes (`Dns.decode`) to a response
with that RCODE, the query's ID and OPCODE, no question, answer or authority
records, OPT exactly when the reply carries one, and `Dns.SenderRules`
(`HeaderOnlyReply`). It reads `finish` through `finish_effect`, with OPT
staged and put first (`Error/Stage.lean`) and the reply written by
`emit_header_only`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderError

variable {M Z R B O S X : Type}

/-- The OPT record `o` of a header-only reply to `Q`: the server's UDP payload,
the RCODE's upper bits, VERSION 0, Z 0, no options, and DO as the query's. -/
structure HeaderOnlyOpt (srv : responder.Server M Z R B O S X) (Q : responder.read.Query) (rcode : Std.U16)
    (o : Dns.Opt) : Prop where
  payload : o.udpPayloadSize.val = srv.config.udp_payload.val
  ext_rcode : o.extendedRcode.val = rcode.val / 16
  version : o.version.val = 0
  z : o.z.val = 0
  options : o.options = []
  dnssec_ok : o.dnssecOk = (match Q.opt with
    | none => false
    | some op => (op.ttl.val / 2 ^ 15 % 2 == 1))

/-- The message `r` a header-only reply of `length` octets in `out'` stands
for, with the OPT `oo`: its encoding is those octets, it fits, and its OPT is
`HeaderOnlyOpt`. -/
structure HeaderOnlyForm (srv : responder.Server M Z R B O S X) (Q : responder.read.Query) (rcode : Std.U16)
    (length : Std.Usize) (out' : Slice Std.U8) (r : Dns.Message) (oo : Option Dns.Opt) : Prop where
  msg : r = headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)
  size : length.val = (Dns.Encode.message r).length
  bytes : (out'.val.map (fun x : Std.U8 => UInt8.ofBitVec x.bv)).take length.val = Dns.Encode.message r
  fits : Dns.Wire.MessageFits r
  opt : ∀ o, oo = some o → HeaderOnlyOpt srv Q rcode o

/-- What the first `length` octets of `out'` decode to: a response `r` with
the RCODE, the query's ID, OPCODE and RD, AA, TC and RA clear, no question,
answer or authority record, OPT exactly when `b`, meeting the sender rules. -/
structure HeaderOnlyReply (srv : responder.Server M Z R B O S X) (Q : responder.read.Query) (rcode : Std.U16)
    (b : Bool) (length : Std.Usize) (out' : Slice Std.U8) (r : Dns.Message) : Prop where
  decode : Dns.decode ((out'.val.map (fun x : Std.U8 => UInt8.ofBitVec x.bv)).take length.val) = .ok r
  rcode_val : r.rcode = rcode.val
  qr : r.header.qr = true
  id_val : r.header.id.val = Q.id.val
  opcode_val : r.header.opcode.val = Q.flags.val / 2048 % 16
  aa : r.header.aa = false
  tc : r.header.tc = false
  ra : r.header.ra = false
  rd : r.header.rd = (Q.flags.val / 256 % 2 == 1)
  question : r.question = []
  answer : r.answer = []
  authority : r.authority = []
  opt : r.opt?.isSome = b
  sender : Dns.SenderRules r
  form : ∃ oo, HeaderOnlyForm srv Q rcode length out' r oo

/-- What `finish` on `Reply::empty b` with `rcode` does: replies with `length`
octets in `out'`, which stand for `HeaderOnlyReply`, `out'` as long as `out`,
the server changed in its frame only. -/
structure HeaderOnlyOut (MI : responder.Memory M Z R B O S X) (srv : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (b : Bool) (r0 : responder.write.Reply) (rcode : Std.U16)
    (on : responder.Transport) (out : Slice Std.U8) (length : Std.Usize)
    (srv' : responder.Server M Z R B O S X) (out' : Slice Std.U8) : Prop where
  finish : responder.write.Server.finish MI srv Q { r0 with rcode := rcode } on out =
    ok (.Reply length, srv', out')
  reply : ∃ r, HeaderOnlyReply srv Q rcode b length out' r
  out_len : out'.length = out.length
  frame : DnsResponderBare.Frame MI srv srv'

/-- RFC 1035 4.1.1, RFC 6891 6.1.3: `finish` on `Reply::empty` (OPT exactly
when `b`) with an RCODE the sender rules allow on a response (at most
YXDOMAIN, NOTAUTH, or BADVERS with OPT) replies, whatever the channel, into
any `out` of at least 512 octets, and what it writes decodes to a response with
that RCODE, the query's ID, OPCODE and RD, AA, TC and RA clear, no question,
answer or authority record, OPT exactly when `b`, meeting `Dns.SenderRules`.
The arenas are lawful, the stage holds at least the root octet and the
sections arena at least the OPT record (as `Server::new` makes them). -/
theorem finish_header_only_rfc (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (Q : responder.read.Query) (b : Bool)
    (r0 : responder.write.Reply) (rcode : Std.U16) (on : responder.Transport) (out : Slice Std.U8)
    (hr0 : responder.write.Reply.empty b = ok r0)
    (hlaw : DnsResponderArena.MemoryLawful MI)
    (htr : self.truncate = .AsNeeded)
    (hstage : ∃ s, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok s ∧
      1 ≤ s.length ∧ s.length + 65600 ≤ Usize.max)
    (hsect : ∃ s, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok s ∧
      1 ≤ s.length)
    (hrc : rcode.val ≤ Dns.Rcode.yxDomain ∨ rcode.val = 9 ∨
      (rcode.val = Dns.Rcode.badVers ∧ b = true))
    (hout : 512 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ length self' out', HeaderOnlyOut MI self Q b r0 rcode on out length self' out' := by
  have hls := hlaw.stage; have hlx := hlaw.sections
  obtain ⟨st, hst, hst1, hstm⟩ := hstage
  obtain ⟨rows, hrows, hrows1⟩ := hsect
  have hE := (DnsEffect.Responder.Write.empty_effect b r0).mp hr0
  have hr0_aa : r0.aa = false := hE.aa
  have hr0_echo : r0.echo = false := hE.echo
  have hr0_ans : r0.answers = 0#usize := hE.answers
  have hr0_auth : r0.authorities = 0#usize := hE.authorities
  have hr0_opt : r0.opt = b := hE.opt
  have hr0_glue : r0.glue = 0#usize := hE.glue
  have hr0_extra : r0.extra = 0#usize := hE.extra
  have hr0_blocked : r0.blocked = false := hE.blocked
  have hr0_staged : r0.staged = 0#usize := hE.staged
  obtain ⟨room, hroom, hroom512⟩ :=
    limit_ge on Q self.config.udp_payload self.config.nocookie_udp_bytes_max
  have hyx : Dns.Rcode.yxDomain = 6 := rfl
  have hbv : Dns.Rcode.badVers = 16 := rfl
  have hrc16 : rcode.val ≤ 16 := by omega
  have h120 : core.num.Usize.saturating_add 12#usize 0#usize = 12#usize := sat_eq _ _ _ (by simp)
  have h1211 : core.num.Usize.saturating_add 12#usize 11#usize = 23#usize := sat_eq _ _ _ (by simp)
  cases b with
  | false =>
    -- No OPT: the header alone.
    have hm := header_only_message Q rcode none (fun o h => by cases h) (by simpa using hrc)
    have hfits := hm.fits; have hsend := hm.sender_rules; have hrcv := hm.rcode_val; have hqr := hm.qr
    have hid := hm.id_val; have hop := hm.opcode_val; have haa := hm.aa; have htc := hm.tc
    have hra := hm.ra; have hrd := hm.rd; have hopt := hm.opt_present
    have hlen : (Dns.Encode.message (headerOnly Q.id.val (flagWord Q.flags.val rcode.val)
        (addsOf none))).length = 12 := by
      simp [Dns.Encode.message, Dns.Encode.header, headerOnly, addsOf]
    obtain ⟨n, sc', out', hEo⟩ := emit_header_only MI self Q { r0 with rcode := rcode }
      0#usize (core.num.Usize.saturating_add 12#usize 0#usize) out st rows (Slice.new Std.U8) (addsOf none) hr0_echo hr0_ans hr0_auth hr0_aa hst
      (by simp [hr0_staged]) hstm hrows (by simp) (by simp [hr0_staged]) (by simp [addsOf])
      ⟨hfits, hsend⟩ (by rw [hlen]; omega) hout'
    have he := hEo.run; have hn := hEo.len; have htake := hEo.take; have hol := hEo.out_len
    have hform0 : HeaderOnlyForm self Q rcode n out'
        (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf none)) none :=
      { msg := rfl
        size := hn
        bytes := htake
        fits := hfits
        opt := fun o h => by cases h }
    refine ⟨n, { self with
      arenas := { self.arenas with stage := self.arenas.stage, sections := self.arenas.sections },
      scratch := sc' }, out',
      { finish := ?finEq0, out_len := hol,
        reply := ⟨headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf none),
          { decode := ?decOk0, rcode_val := hrcv, qr := hqr, id_val := hid, opcode_val := hop, aa := haa, tc := htc,
            ra := hra, rd := hrd, question := rfl, answer := rfl, authority := rfl,
            opt := by simpa using hopt, sender := hsend,
            form := ⟨none, hform0⟩ }⟩,
        frame := ⟨self.arenas.stage, self.arenas.sections, sc',
          { eq := rfl, stage := fun st h => ⟨st, h, rfl⟩, sections := fun rs h => ⟨rs, h, rfl⟩ }⟩ }⟩
    case finEq0 =>
      have hle : (12#usize : Std.Usize) ≤ room := by scalar_tac
      have measured : DnsEffect.Responder.Write.Measured MI self Q { r0 with rcode := rcode } on
          room 12#usize 0#usize 0#usize :=
        { room_of := .asNeeded htr hroom
          head := (DnsEffect.Responder.Write.head_size_effect MI _ _ _).mpr
            (by simp [DnsEffect.Responder.Write.headSize, hr0_echo])
          records := (DnsEffect.Responder.Write.records_effect _ _).mpr
            ⟨0#usize, (DnsEffect.Responder.Write.additional_effect _ _).mpr
              (by simp [DnsEffect.Responder.Write.additionalCount, hr0_opt, hr0_glue, hr0_extra]),
              by simp [hr0_ans, hr0_auth]⟩
          size := section_size_zero MI self _ }
      exact (DnsEffect.Responder.Write.finish_effect MI self Q _ on out _ _ _).mpr
        (.plain (by simp [hr0_opt]) (.whole measured (by rw [h120]; exact hle) he))
    case decOk0 =>
      rw [htake]
      exact Dns.Wire.decode_message false hfits
  | true =>
    -- OPT: staged, put at row 0, then the header and OPT.
    obtain ⟨_hso⟩ := stage_opt_root MI self Q { r0 with rcode := rcode }
      st hls hst hst1 hr0_staged hr0_blocked hrc16
    let t := _hso.stage; let st1 := _hso.st1; let d := _hso.dnssec_ok; let ttl := _hso.ttl
    have hso := _hso.ok_eq; have httl := _hso.ttl_val; have hdo := _hso.do_eq
    have hst1' := _hso.stage_ref; have hl1 := _hso.len_eq; have hv1 := _hso.val_eq
    obtain ⟨t2, hput, hrows2⟩ := put_first_row MI { self with arenas := { self.arenas with stage := t } }
      (optRecord self.config.udp_payload ttl) rows hlx hrows hrows1
    let o : Dns.Opt :=
      { udpPayloadSize := ⟨self.config.udp_payload.val, by scalar_tac⟩
        extendedRcode := ⟨rcode.val / 16, by omega⟩
        version := 0, dnssecOk := d, z := 0, options := [] }
    have hm := header_only_message Q rcode (some o) (fun o' h => by cases h; exact ⟨rfl, rfl, rfl⟩)
      (by simpa using hrc)
    have hfits := hm.fits; have hsend := hm.sender_rules; have hrcv := hm.rcode_val; have hqr := hm.qr
    have hid := hm.id_val; have hop := hm.opcode_val; have haa := hm.aa; have htc := hm.tc
    have hra := hm.ra; have hrd := hm.rd; have hopt := hm.opt_present
    have hlen : (Dns.Encode.message (headerOnly Q.id.val (flagWord Q.flags.val rcode.val)
        (addsOf (some o)))).length = 23 := by
      simp [Dns.Encode.message, Dns.Encode.header, Dns.Encode.additional, Dns.Encode.opt, headerOnly,
        addsOf, o]
    have hrow0 : (rows.set 0#usize (optRecord self.config.udp_payload ttl)).val.take 1 =
        [optRecord self.config.udp_payload ttl] := by
      have h0 : 0 < rows.val.length := by simp [Slice.length] at hrows1; omega
      simp [Slice.set_val_eq]
      cases hr : rows.val with
      | nil => simp [hr] at h0
      | cons x xs => simp
    have hbytes0 : st1.val.take 1 = [0#u8] := by
      have h0 : 0 < st.val.length := by simp [Slice.length] at hst1; omega
      rw [hv1]
      cases hs : st.val with
      | nil => simp [hs] at h0
      | cons x xs => simp
    let bytes : Slice Std.U8 := Slice.from [0#u8] (by simp only [List.length_singleton]; scalar_tac)
    have hamean : DnsEncAccept.AMean bytes (optRecord self.config.udp_payload ttl) (.opt o) := by
      refine ⟨rfl, by simp [optRecord, bytes], ⟨Dns.suffixEntries [] [] ++ [(0, [])], ?_⟩, ?_⟩
      · simp [optRecord, bytes, DnsEncWalk.spec, Dns.decodeName, Dns.readLabels, Dns.octet,
          Dns.Name.wireLength]
        rfl
      refine ⟨rfl, ?_, ?_, ?_⟩
      · simp only [optRecord, o]; rw [httl]; cases _hso.dnssec_ok <;> first | (simp; done) | (simp; omega)
      · simp only [optRecord, o]; rw [httl]; cases _hso.dnssec_ok <;> simp <;> omega
      refine ⟨?_, ?_, by simp [optRecord], ?_⟩
      · simp only [optRecord, o]; rw [httl]; cases hd : _hso.dnssec_ok <;> simp [d, hd] <;> omega
      · simp only [optRecord, o]; rw [httl]; cases _hso.dnssec_ok <;> simp <;> omega
      refine ⟨by simp [optRecord, bytes], ?_⟩
      simp [optRecord, o, Dns.decodeOptions]
    have hsec := section_size_opt MI
      { self with arenas := { self.arenas with stage := t, sections := t2 } }
      { r0 with rcode := rcode, staged := 1#usize }
      (rows.set 0#usize (optRecord self.config.udp_payload ttl)) (optRecord self.config.udp_payload ttl)
      hrows2 (by simp [Slice.length] at hrows1 ⊢; omega)
      (by simp) rfl rfl
    obtain ⟨n, sc', out', hEo⟩ := emit_header_only MI
      { self with arenas := { self.arenas with stage := t, sections := t2 } } Q
      { r0 with rcode := rcode, staged := 1#usize }
      1#usize (core.num.Usize.saturating_add 12#usize 11#usize) out st1 (rows.set 0#usize (optRecord self.config.udp_payload ttl)) bytes (addsOf (some o))
      hr0_echo hr0_ans hr0_auth hr0_aa hst1' (by rw [hl1]; simpa using hst1) (by rw [hl1]; exact hstm) hrows2 (by simp [Slice.length] at hrows1 ⊢; omega)
      (by simp [bytes, hbytes0])
      (by simp only [show (1#usize : Std.Usize).val = 1 from rfl]; rw [hrow0]
          exact List.Forall₂.cons hamean List.Forall₂.nil)
      ⟨hfits, hsend⟩ (by rw [hlen]; omega) hout'
    have he := hEo.run; have hn := hEo.len; have htake := hEo.take; have hol := hEo.out_len
    have hoptO : ∀ o', some o = some o' → HeaderOnlyOpt self Q rcode o' := by
      intro o' h
      cases h
      exact { payload := rfl, ext_rcode := rfl, version := rfl, z := rfl, options := rfl, dnssec_ok := hdo }
    have hstF : ∀ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st' →
        ∃ st'', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st'' ∧ st''.length = st'.length := by
      intro st' h; rw [hst, ok.injEq] at h; subst h; exact ⟨st1, hst1', hl1⟩
    have hsecF : ∀ rs, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rs →
        ∃ rs', MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref t2 = ok rs' ∧ rs'.length = rs.length := by
      intro rs h; rw [hrows, ok.injEq] at h; subst h; exact ⟨_, hrows2, by simp⟩
    have hform1 : HeaderOnlyForm self Q rcode n out'
        (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf (some o))) (some o) :=
      { msg := rfl
        size := hn
        bytes := htake
        fits := hfits
        opt := hoptO }
    refine ⟨n, { self with arenas := { self.arenas with stage := t, sections := t2 }, scratch := sc' },
      out',
      { finish := ?finEq1, out_len := hol,
        reply := ⟨headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf (some o)),
          { decode := ?decOk1, rcode_val := hrcv, qr := hqr, id_val := hid, opcode_val := hop, aa := haa, tc := htc,
            ra := hra, rd := hrd, question := rfl, answer := rfl, authority := rfl,
            opt := by simpa using hopt, sender := hsend,
            form := ⟨(some o), hform1⟩ }⟩,
        frame := ⟨t, t2, sc', { eq := rfl, stage := hstF, sections := hsecF }⟩ }⟩
    case finEq1 =>
      have hle : (23#usize : Std.Usize) ≤ room := by scalar_tac
      have measured : DnsEffect.Responder.Write.Measured MI
          { self with arenas := { self.arenas with stage := t, sections := t2 } } Q
          { r0 with rcode := rcode, staged := 1#usize } on room 12#usize 1#usize 11#usize :=
        { room_of := .asNeeded htr hroom
          head := (DnsEffect.Responder.Write.head_size_effect MI _ _ _).mpr
            (by simp [DnsEffect.Responder.Write.headSize, hr0_echo])
          records := (DnsEffect.Responder.Write.records_effect _ _).mpr
            ⟨1#usize, (DnsEffect.Responder.Write.additional_effect _ _).mpr
              (by simp [DnsEffect.Responder.Write.additionalCount, hr0_opt, hr0_glue, hr0_extra]),
              by simp [hr0_ans, hr0_auth]⟩
          size := hsec }
      exact (DnsEffect.Responder.Write.finish_effect MI self Q _ on out _ _ _).mpr
        (.placed (base := 0#usize) (by simp [hr0_opt]) (by simp [hr0_ans, hr0_auth]) hso hput
          (.whole measured (by rw [h1211]; exact hle) he))
    case decOk1 =>
      rw [htake]
      exact Dns.Wire.decode_message false hfits

/-- What the first `length` octets of `out'` decode to for a forced-truncated
header-only reply: same as `HeaderOnlyReply`, with TC set. -/
structure HeaderOnlyReplyTc (srv : responder.Server M Z R B O S X) (Q : responder.read.Query)
    (rcode : Std.U16) (b : Bool) (length : Std.Usize) (out' : Slice Std.U8) (r : Dns.Message) :
    Prop where
  decode : Dns.decode ((out'.val.map (fun x : Std.U8 => UInt8.ofBitVec x.bv)).take length.val) = .ok r
  rcode_val : r.rcode = rcode.val
  qr : r.header.qr = true
  id_val : r.header.id.val = Q.id.val
  opcode_val : r.header.opcode.val = Q.flags.val / 2048 % 16
  aa : r.header.aa = false
  tc : r.header.tc = true
  ra : r.header.ra = false
  rd : r.header.rd = (Q.flags.val / 256 % 2 == 1)
  question : r.question = []
  answer : r.answer = []
  authority : r.authority = []
  opt : r.opt?.isSome = b
  sender : Dns.SenderRules r

/-- What `finish` on `Reply::empty b` with `rcode` does when `truncate` is
`Always`: replies with a truncated header-only reply. -/
structure HeaderOnlyOutTc (MI : responder.Memory M Z R B O S X) (srv : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (b : Bool) (r0 : responder.write.Reply) (rcode : Std.U16)
    (on : responder.Transport) (out : Slice Std.U8) (length : Std.Usize)
    (srv' : responder.Server M Z R B O S X) (out' : Slice Std.U8) : Prop where
  finish : responder.write.Server.finish MI srv Q { r0 with rcode := rcode } on out =
    ok (.Reply length, srv', out')
  reply : ∃ r, HeaderOnlyReplyTc srv Q rcode b length out' r
  out_len : out'.length = out.length
  frame : DnsResponderBare.Frame MI srv srv'

/-- When `self.truncate = .Always`, `finish` on `Reply::empty` with an RCODE
the sender rules allow replies with TC set and the same header fields, OPT
presence and `Dns.SenderRules`. -/
theorem finish_header_only_always (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (Q : responder.read.Query) (b : Bool)
    (r0 : responder.write.Reply) (rcode : Std.U16) (on : responder.Transport) (out : Slice Std.U8)
    (hr0 : responder.write.Reply.empty b = ok r0)
    (hlaw : DnsResponderArena.MemoryLawful MI)
    (htr : self.truncate = .Always)
    (hstage : ∃ s, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok s ∧
      1 ≤ s.length ∧ s.length + 65600 ≤ Usize.max)
    (hsect : ∃ s, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok s ∧
      1 ≤ s.length)
    (hrc : rcode.val ≤ Dns.Rcode.yxDomain ∨ rcode.val = 9 ∨
      (rcode.val = Dns.Rcode.badVers ∧ b = true))
    (hout : 512 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ length self' out', HeaderOnlyOutTc MI self Q b r0 rcode on out length self' out' := by
  have hls := hlaw.stage; have hlx := hlaw.sections
  obtain ⟨st, hst, hst1, hstm⟩ := hstage
  obtain ⟨rows, hrows, hrows1⟩ := hsect
  have hE := (DnsEffect.Responder.Write.empty_effect b r0).mp hr0
  have hr0_aa : r0.aa = false := hE.aa
  have hr0_echo : r0.echo = false := hE.echo
  have hr0_ans : r0.answers = 0#usize := hE.answers
  have hr0_auth : r0.authorities = 0#usize := hE.authorities
  have hr0_opt : r0.opt = b := hE.opt
  have hr0_glue : r0.glue = 0#usize := hE.glue
  have hr0_extra : r0.extra = 0#usize := hE.extra
  have hr0_blocked : r0.blocked = false := hE.blocked
  have hr0_staged : r0.staged = 0#usize := hE.staged
  have hyx : Dns.Rcode.yxDomain = 6 := rfl
  have hbv : Dns.Rcode.badVers = 16 := rfl
  have hrc16 : rcode.val ≤ 16 := by omega
  have h120 : core.num.Usize.saturating_add 12#usize 0#usize = 12#usize := sat_eq _ _ _ (by simp)
  have h1211 : core.num.Usize.saturating_add 12#usize 11#usize = 23#usize := sat_eq _ _ _ (by simp)
  cases b with
  | false =>
    have hm := header_only_message_tc Q rcode none (fun o h => by cases h) (by simpa using hrc)
    have hfits := hm.fits; have hsend := hm.sender_rules; have hrcv := hm.rcode_val; have hqr := hm.qr
    have hid := hm.id_val; have hop := hm.opcode_val; have haa := hm.aa; have htc := hm.tc
    have hra := hm.ra; have hrd := hm.rd; have hopt := hm.opt_present
    have hlen : (Dns.Encode.message (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val)
        (addsOf none))).length = 12 := by
      simp [Dns.Encode.message, Dns.Encode.header, headerOnly, addsOf]
    have hrow0 : responder.write.Server.row MI self 0#usize =
        ok (rows.val[0]'(by simp [Slice.length] at hrows1; omega)) :=
      DnsEffect.Responder.Write.row_of_lt MI hrows (by simp [Slice.length] at hrows1; scalar_tac)
    obtain ⟨t2, hput, hrows2⟩ := put_first_row MI self
      (rows.val[0]'(by simp [Slice.length] at hrows1; omega)) rows hlx hrows hrows1
    let rp : responder.write.Reply := { r0 with rcode := rcode }
    have hbare : DnsEffect.Responder.Write.bare rp = rp := by
      cases r0; simp only [rp, DnsEffect.Responder.Write.bare]
      simp only at hr0_ans hr0_auth hr0_glue hr0_extra
      simp [hr0_ans, hr0_auth, hr0_glue, hr0_extra]
    have hrecs0 : responder.write.Reply.records rp = ok 0#usize :=
      (DnsEffect.Responder.Write.records_effect _ _).mpr
        ⟨0#usize, (DnsEffect.Responder.Write.additional_effect _ _).mpr
          (by simp [DnsEffect.Responder.Write.additionalCount, rp, hr0_opt, hr0_glue, hr0_extra]),
          by simp [rp, hr0_ans, hr0_auth]⟩
    have hhead : ∀ srv, responder.write.Server.head_size MI srv rp = ok 12#usize := fun srv =>
      (DnsEffect.Responder.Write.head_size_effect MI srv _ _).mpr
        (by simp [DnsEffect.Responder.Write.headSize, rp, hr0_echo])
    obtain ⟨n, sc', out', hEo⟩ := emit_header_only_tc MI
      { self with arenas := { self.arenas with sections := t2 } } Q rp
      0#usize (core.num.Usize.saturating_add 12#usize 0#usize) out st (rows.set 0#usize (rows.val[0]'(by simp [Slice.length] at hrows1; omega)))
      (Slice.new Std.U8) (addsOf none) hr0_echo hr0_ans hr0_auth hr0_aa hst
      (by simp [rp, hr0_staged]) hstm hrows2 (by simp) (by simp [rp, hr0_staged]) (by simp [addsOf])
      ⟨hfits, hsend⟩ (by rw [hlen]; omega) hout'
    have he := hEo.run; have htake := hEo.take; have hol := hEo.out_len
    have hemTrunc : responder.write.Server.emit_truncated MI self Q rp out =
        ok (.Reply n, { self with arenas := { self.arenas with sections := t2 }, scratch := sc' }, out') := by
      rw [DnsEffect.Responder.Write.emit_truncated_effect]
      exact .emitted (at_ := 0#usize) (by simp [rp, hr0_ans, hr0_auth]) hrow0 hput
        (by rw [hbare]; exact hrecs0) (by rw [hbare]; exact hhead _) (section_size_zero MI _ _)
        (by rw [hbare]; exact he)
    have hsecF : ∀ rs, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rs →
        ∃ rs', MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref t2 = ok rs' ∧ rs'.length = rs.length := by
      intro rs h; rw [hrows, ok.injEq] at h; subst h; exact ⟨_, hrows2, by simp⟩
    refine ⟨n, { self with arenas := { self.arenas with sections := t2 }, scratch := sc' }, out',
      { finish := ?finEq0, out_len := hol,
        reply := ⟨headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf none),
          { decode := by rw [htake]; exact Dns.Wire.decode_message false hfits
            rcode_val := hrcv, qr := hqr, id_val := hid, opcode_val := hop, aa := haa, tc := htc,
            ra := hra, rd := hrd, question := rfl, answer := rfl, authority := rfl,
            opt := by simpa using hopt, sender := hsend }⟩,
        frame := ⟨self.arenas.stage, t2, sc',
          { eq := rfl, stage := fun st h => ⟨st, h, rfl⟩, sections := hsecF }⟩ }⟩
    case finEq0 =>
      have measured : DnsEffect.Responder.Write.Measured MI self Q rp on 0#usize 12#usize 0#usize 0#usize :=
        { room_of := .always htr
          head := hhead _
          records := hrecs0
          size := section_size_zero MI self _ }
      have hgt : ¬ (12#usize : Std.Usize) ≤ 0#usize := by decide
      exact (DnsEffect.Responder.Write.finish_effect MI self Q rp on out _ _ _).mpr
        (.plain (by simp [rp, hr0_opt]) (.truncated measured (by rw [h120]; exact hgt)
          (by simp [rp, hr0_extra]) (section_size_zero MI self _) (by rw [h120]; exact hgt) hemTrunc))
  | true =>
    obtain ⟨_hso⟩ := stage_opt_root MI self Q { r0 with rcode := rcode }
      st hls hst hst1 hr0_staged hr0_blocked hrc16
    let t := _hso.stage; let st1 := _hso.st1; let d := _hso.dnssec_ok; let ttl := _hso.ttl
    have hso := _hso.ok_eq; have httl := _hso.ttl_val
    have hst1' := _hso.stage_ref; have hl1 := _hso.len_eq; have hv1 := _hso.val_eq
    obtain ⟨t2, hput, hrows2⟩ := put_first_row MI { self with arenas := { self.arenas with stage := t } }
      (optRecord self.config.udp_payload ttl) rows hlx hrows hrows1
    let o : Dns.Opt :=
      { udpPayloadSize := ⟨self.config.udp_payload.val, by scalar_tac⟩
        extendedRcode := ⟨rcode.val / 16, by omega⟩
        version := 0, dnssecOk := d, z := 0, options := [] }
    have hm := header_only_message_tc Q rcode (some o) (fun o' h => by cases h; exact ⟨rfl, rfl, rfl⟩)
      (by simpa using hrc)
    have hfits := hm.fits; have hsend := hm.sender_rules; have hrcv := hm.rcode_val; have hqr := hm.qr
    have hid := hm.id_val; have hop := hm.opcode_val; have haa := hm.aa; have htc := hm.tc
    have hra := hm.ra; have hrd := hm.rd; have hopt := hm.opt_present
    have hlen : (Dns.Encode.message (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val)
        (addsOf (some o)))).length = 23 := by
      simp [Dns.Encode.message, Dns.Encode.header, Dns.Encode.additional, Dns.Encode.opt, headerOnly,
        addsOf, o]
    let rows1 := rows.set 0#usize (optRecord self.config.udp_payload ttl)
    have hrows1_len : 1 ≤ rows1.length := by simp [rows1]; exact hrows1
    have hrow0_eq : rows1.val[0]'(by simp [Slice.length] at hrows1_len; omega) =
        optRecord self.config.udp_payload ttl := by
      simp [rows1, Slice.set_val_eq]
    have hrow0 : responder.write.Server.row MI
        { self with arenas := { self.arenas with stage := t, sections := t2 } } 0#usize =
        ok (optRecord self.config.udp_payload ttl) := by
      rw [← hrow0_eq]
      exact DnsEffect.Responder.Write.row_of_lt MI hrows2 (by simp [Slice.length] at hrows1_len; scalar_tac)
    obtain ⟨t3, hput2, hrows3⟩ := put_first_row MI
      { self with arenas := { self.arenas with stage := t, sections := t2 } }
      (optRecord self.config.udp_payload ttl) rows1 hlx hrows2 hrows1_len
    let rows2 := rows1.set 0#usize (optRecord self.config.udp_payload ttl)
    have hrow0_take : rows2.val.take 1 = [optRecord self.config.udp_payload ttl] := by
      have h0 : 0 < rows1.val.length := by simp [Slice.length] at hrows1_len; omega
      simp [rows2, Slice.set_val_eq]
      cases hr : rows1.val with
      | nil => simp [hr] at h0
      | cons x xs => simp
    have hbytes0 : st1.val.take 1 = [0#u8] := by
      have h0 : 0 < st.val.length := by simp [Slice.length] at hst1; omega
      rw [hv1]
      cases hs : st.val with
      | nil => simp [hs] at h0
      | cons x xs => simp
    let bytes : Slice Std.U8 := Slice.from [0#u8] (by simp only [List.length_singleton]; scalar_tac)
    have hamean : DnsEncAccept.AMean bytes (optRecord self.config.udp_payload ttl) (.opt o) := by
      refine ⟨rfl, by simp [optRecord, bytes], ⟨Dns.suffixEntries [] [] ++ [(0, [])], ?_⟩, ?_⟩
      · simp [optRecord, bytes, DnsEncWalk.spec, Dns.decodeName, Dns.readLabels, Dns.octet,
          Dns.Name.wireLength]
        rfl
      refine ⟨rfl, ?_, ?_, ?_⟩
      · simp only [optRecord, o]; rw [httl]; cases _hso.dnssec_ok <;> first | (simp; done) | (simp; omega)
      · simp only [optRecord, o]; rw [httl]; cases _hso.dnssec_ok <;> simp <;> omega
      refine ⟨?_, ?_, by simp [optRecord], ?_⟩
      · simp only [optRecord, o]; rw [httl]; cases hd : _hso.dnssec_ok <;> simp [d, hd] <;> omega
      · simp only [optRecord, o]; rw [httl]; cases _hso.dnssec_ok <;> simp <;> omega
      refine ⟨by simp [optRecord, bytes], ?_⟩
      simp [optRecord, o, Dns.decodeOptions]
    let rp1 : responder.write.Reply := { r0 with rcode := rcode, staged := 1#usize }
    have hbare : DnsEffect.Responder.Write.bare rp1 = rp1 := by
      cases r0; simp only [rp1, DnsEffect.Responder.Write.bare]
      simp only at hr0_ans hr0_auth hr0_glue hr0_extra
      simp [hr0_ans, hr0_auth, hr0_glue, hr0_extra]
    have hrecs1 : responder.write.Reply.records rp1 = ok 1#usize :=
      (DnsEffect.Responder.Write.records_effect _ _).mpr
        ⟨1#usize, (DnsEffect.Responder.Write.additional_effect _ _).mpr
          (by simp [DnsEffect.Responder.Write.additionalCount, rp1, hr0_opt, hr0_glue, hr0_extra]),
          by simp [rp1, hr0_ans, hr0_auth]⟩
    have hsec := section_size_opt MI
      { self with arenas := { self.arenas with stage := t, sections := t2 } } rp1
      rows1 (optRecord self.config.udp_payload ttl)
      hrows2 (by simp [Slice.length] at hrows1_len ⊢; omega)
      (by simp [rows1]) rfl rfl
    have hhead : ∀ srv, responder.write.Server.head_size MI srv rp1 = ok 12#usize := fun srv =>
      (DnsEffect.Responder.Write.head_size_effect MI srv _ _).mpr
        (by simp [DnsEffect.Responder.Write.headSize, rp1, hr0_echo])
    have hsec2 := section_size_opt MI
      { self with arenas := { self.arenas with stage := t, sections := t3 } } rp1
      rows2 (optRecord self.config.udp_payload ttl)
      hrows3 (by simp [rows2, Slice.length] at hrows1_len ⊢; omega)
      (by simp [rows2]) rfl rfl
    obtain ⟨n, sc', out', hEo⟩ := emit_header_only_tc MI
      { self with arenas := { self.arenas with stage := t, sections := t3 } } Q rp1
      1#usize (core.num.Usize.saturating_add 12#usize 11#usize) out st1 rows2 bytes (addsOf (some o))
      hr0_echo hr0_ans hr0_auth hr0_aa hst1' (by rw [hl1]; simp [rp1]; exact hst1) (by rw [hl1]; exact hstm)
      hrows3 (by simp [rows2, Slice.length] at hrows1_len ⊢; omega)
      (by simp [bytes, rp1, hbytes0])
      (by simp only [show (1#usize : Std.Usize).val = 1 from rfl]; rw [hrow0_take]
          exact List.Forall₂.cons hamean List.Forall₂.nil)
      ⟨hfits, hsend⟩ (by rw [hlen]; omega) hout'
    have he := hEo.run; have htake := hEo.take; have hol := hEo.out_len
    have hemTrunc : responder.write.Server.emit_truncated MI
        { self with arenas := { self.arenas with stage := t, sections := t2 } } Q rp1 out =
        ok (.Reply n, { self with arenas := { self.arenas with stage := t, sections := t3 }, scratch := sc' }, out') := by
      rw [DnsEffect.Responder.Write.emit_truncated_effect]
      exact .emitted (at_ := 0#usize) (by simp [rp1, hr0_ans, hr0_auth]) hrow0 hput2
        (by rw [hbare]; exact hrecs1) (by rw [hbare]; exact hhead _) (by rw [hbare]; exact hsec2)
        (by rw [hbare]; exact he)
    have hstF : ∀ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok st' →
        ∃ st'', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st'' ∧ st''.length = st'.length := by
      intro st' h; rw [hst, ok.injEq] at h; subst h; exact ⟨st1, hst1', hl1⟩
    have hsecF : ∀ rs, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok rs →
        ∃ rs', MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref t3 = ok rs' ∧ rs'.length = rs.length := by
      intro rs h; rw [hrows, ok.injEq] at h; subst h; exact ⟨_, hrows3, by simp [rows1]⟩
    refine ⟨n, { self with arenas := { self.arenas with stage := t, sections := t3 }, scratch := sc' },
      out',
      { finish := ?finEq1, out_len := hol,
        reply := ⟨headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf (some o)),
          { decode := by rw [htake]; exact Dns.Wire.decode_message false hfits
            rcode_val := hrcv, qr := hqr, id_val := hid, opcode_val := hop, aa := haa, tc := htc,
            ra := hra, rd := hrd, question := rfl, answer := rfl, authority := rfl,
            opt := by simpa using hopt, sender := hsend }⟩,
        frame := ⟨t, t3, sc', { eq := rfl, stage := hstF, sections := hsecF }⟩ }⟩
    case finEq1 =>
      have measured : DnsEffect.Responder.Write.Measured MI
          { self with arenas := { self.arenas with stage := t, sections := t2 } } Q
          rp1 on 0#usize 12#usize 1#usize 11#usize :=
        { room_of := .always htr
          head := hhead _
          records := hrecs1
          size := hsec }
      have hgt : ¬ (23#usize : Std.Usize) ≤ 0#usize := by decide
      exact (DnsEffect.Responder.Write.finish_effect MI self Q _ on out _ _ _).mpr
        (.placed (base := 0#usize) (by simp [hr0_opt]) (by simp [hr0_ans, hr0_auth]) hso hput
          (.truncated measured (by rw [h1211]; exact hgt) (by simp [hr0_extra]) hsec
            (by rw [h1211]; exact hgt) hemTrunc))

end DnsResponderError
