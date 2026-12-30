import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEncAccept
import DnsEngine.Record.Responder.Arena
import DnsEngine.Record.Responder.Frame
import DnsEngine.Effect.Responder.Write.Empty
import DnsEngine.Effect.Responder.Write.Finish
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
    (on : responder.Transport) (truncate : responder.Truncate) (out : Slice Std.U8) (length : Std.Usize)
    (srv' : responder.Server M Z R B O S X) (out' : Slice Std.U8) : Prop where
  finish : responder.write.Server.finish MI srv Q { r0 with rcode := rcode } on truncate out =
    ok (.Reply length, srv', out')
  reply : ∃ r, HeaderOnlyReply srv Q rcode b length out' r
  out_len : out'.length = out.length
  frame : DnsResponderBare.Frame MI srv srv'

/-- `room` keeps a reply that echoes no question and has no Blocked error, and gives it its header and OPT record at least. -/
theorem header_only_room (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (Q : responder.read.Query)
    {rp : responder.write.Reply} (on : responder.Transport) (truncate : responder.Truncate) (echo : rp.echo = false) (blocked : rp.blocked = false) :
    ∃ room, responder.write.Server.room MI s Q rp on truncate = ok (room, rp) ∧ (if rp.opt then 23 else 12) ≤ room.val := by
  have size : DnsEffect.Responder.Write.headSize rp = 12 := by simp [DnsEffect.Responder.Write.headSize, echo]
  simp only [DnsEffect.Responder.Write.room_effect]
  cases truncate with
  | AsNeeded =>
    obtain ⟨room, limit, enough, -⟩ := limit_range on Q s.config.udp_payload s.config.udp_reply_bytes
    exact ⟨room, .asNeeded limit, by split <;> omega⟩
  | Always =>
    cases opt : rp.opt with
    | false => exact ⟨12#usize, .noOpt opt size.symm, le_rfl⟩
    | true => exact ⟨23#usize, .noError opt blocked (by simp [size]), le_rfl⟩

/-- RFC 1035 4.1.1, RFC 6891 6.1.3: `finish` on `Reply::empty` (OPT exactly
when `b`) with an RCODE the sender rules allow on a response (at most
YXDOMAIN, NOTAUTH, or BADVERS with OPT) replies, whatever the channel and
truncated or not, into
any `out` of at least 512 octets, and what it writes decodes to a response with
that RCODE, the query's ID, OPCODE and RD, AA, TC and RA clear, no question,
answer or authority record, OPT exactly when `b`, meeting `Dns.SenderRules`.
The arenas are lawful, the stage holds at least the root octet and the
sections arena at least the OPT record (as `build_in` makes them). -/
theorem finish_header_only_rfc (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (Q : responder.read.Query) (b : Bool)
    (r0 : responder.write.Reply) (rcode : Std.U16) (on : responder.Transport) (truncate : responder.Truncate) (out : Slice Std.U8)
    (hr0 : responder.write.Reply.empty b = ok r0)
    (hlaw : DnsResponderArena.MemoryLawful MI)
    (hstage : ∃ s, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok s ∧
      1 ≤ s.length ∧ s.length + 65600 ≤ Usize.max)
    (hsect : ∃ s, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref self.arenas.sections = ok s ∧
      1 ≤ s.length)
    (hrc : rcode.val ≤ Dns.Rcode.yxDomain ∨ rcode.val = 9 ∨
      (rcode.val = Dns.Rcode.badVers ∧ b = true))
    (hout : 512 ≤ out.length) (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ length self' out', HeaderOnlyOut MI self Q b r0 rcode on truncate out length self' out' := by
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
  obtain ⟨room, hroom, hroomv⟩ := header_only_room MI self Q (rp := { r0 with rcode := rcode }) on truncate hr0_echo hr0_blocked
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
      have hle : (12#usize : Std.Usize) ≤ room := by simp [hr0_opt] at hroomv; scalar_tac
      have measured : DnsEffect.Responder.Write.Measured MI self { r0 with rcode := rcode } 12#usize 0#usize 0#usize :=
        { head := (DnsEffect.Responder.Write.head_size_effect MI _ _ _).mpr
            (by simp [DnsEffect.Responder.Write.headSize, hr0_echo])
          records := (DnsEffect.Responder.Write.records_effect _ _).mpr
            ⟨0#usize, (DnsEffect.Responder.Write.additional_effect _ _).mpr
              (by simp [DnsEffect.Responder.Write.additionalCount, hr0_opt, hr0_glue, hr0_extra]),
              by simp [hr0_ans, hr0_auth]⟩
          size := section_size_zero MI self _ }
      exact (DnsEffect.Responder.Write.finish_effect MI self Q _ on truncate out _ _ _).mpr
        ⟨_, _, hroom, .plain (by simp [hr0_opt]) (.whole measured (by rw [h120]; exact hle) he)⟩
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
      have hle : (23#usize : Std.Usize) ≤ room := by simp [hr0_opt] at hroomv; scalar_tac
      have measured : DnsEffect.Responder.Write.Measured MI
          { self with arenas := { self.arenas with stage := t, sections := t2 } }
          { r0 with rcode := rcode, staged := 1#usize } 12#usize 1#usize 11#usize :=
        { head := (DnsEffect.Responder.Write.head_size_effect MI _ _ _).mpr
            (by simp [DnsEffect.Responder.Write.headSize, hr0_echo])
          records := (DnsEffect.Responder.Write.records_effect _ _).mpr
            ⟨1#usize, (DnsEffect.Responder.Write.additional_effect _ _).mpr
              (by simp [DnsEffect.Responder.Write.additionalCount, hr0_opt, hr0_glue, hr0_extra]),
              by simp [hr0_ans, hr0_auth]⟩
          size := hsec }
      exact (DnsEffect.Responder.Write.finish_effect MI self Q _ on truncate out _ _ _).mpr
        ⟨_, _, hroom, .placed (base := 0#usize) (by simp [hr0_opt]) (by simp [hr0_ans, hr0_auth]) hso hput
          (.whole measured (by rw [h1211]; exact hle) he)⟩
    case decOk1 =>
      rw [htake]
      exact Dns.Wire.decode_message false hfits

end DnsResponderError
