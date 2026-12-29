import FictionetEngineDns
import DnsEncoder
import DnsEngine.Record.Clause.Encoder.Mean
import DnsEngine.Record.Clause.Encoder.Emitted
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Responder.Write.Flags
import DnsEngine.Effect.Responder.Write.Emit
import DnsEngine.Lemmas.Responder.Error.Flags
import DnsEngine.Lemmas.Responder.Error.Message

/-! # `emit` of a header-only reply

`emit_header_only`: `responder::write::Server::emit` of a reply with no
question, answer or authority records writes the uncompressed encoding of
the message its fields stand for (`headerOnly`), when that message is within
the field limits and meets the sender rules and `out` holds it. It reads
`emit` through `emit_effect` and the encoder through
`DnsEncoder.emitter_rfc`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderError

variable {M Z R B O S X : Type}

/-- What `emit` of a header-only reply leaves for TC flag `tc`: the reply `n`
octets long, the scratch arena `sc'`, and `out'` beginning with the reply's
encoding. -/
structure EmitOutFlag (MI : responder.Memory M Z R B O S X) (srv : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (reply : responder.write.Reply) (tc : Bool) (count size : Std.Usize)
    (out : Slice Std.U8) (adds : List Dns.AdditionalRecord) (n : Std.Usize)
    (sc' : fictionet_proto_dns.dns_message.Scratch) (out' : Slice Std.U8) : Prop where
  run : responder.write.Server.emit MI srv Q reply tc count size out =
    ok (.Reply n, { srv with scratch := sc' }, out')
  len : n.val = (Dns.Encode.message (headerOnly Q.id.val
    (if tc then flagWordTc Q.flags.val reply.rcode.val else flagWord Q.flags.val reply.rcode.val)
    adds)).length
  take : (out'.val.map (fun x : Std.U8 => UInt8.ofBitVec x.bv)).take n.val =
    Dns.Encode.message (headerOnly Q.id.val
      (if tc then flagWordTc Q.flags.val reply.rcode.val else flagWord Q.flags.val reply.rcode.val)
      adds)
  out_len : out'.length = out.length

private theorem emit_header_only_flag (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (Q : responder.read.Query)
    (reply : responder.write.Reply) (tc : Bool) (count size : Std.Usize)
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
    (hfits : Dns.Wire.MessageFits (headerOnly Q.id.val
        (if tc then flagWordTc Q.flags.val reply.rcode.val else flagWord Q.flags.val reply.rcode.val)
        adds) ∧
      Dns.SenderRules (headerOnly Q.id.val
        (if tc then flagWordTc Q.flags.val reply.rcode.val else flagWord Q.flags.val reply.rcode.val)
        adds))
    (hout : (Dns.Encode.message (headerOnly Q.id.val
        (if tc then flagWordTc Q.flags.val reply.rcode.val else flagWord Q.flags.val reply.rcode.val)
        adds)).length ≤ out.length)
    (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ n sc' out', EmitOutFlag MI self Q reply tc count size out adds n sc' out' := by
  let fw : Nat :=
    if tc then flagWordTc Q.flags.val reply.rcode.val else flagWord Q.flags.val reply.rcode.val
  obtain ⟨F, hF, hFv⟩ := DnsEffect.Lib.ok_of_spec (DnsEffect.Responder.Write.flags_spec MI Q reply tc)
  have hFfw : F.val = fw := by
    rw [hFv, haa]
    cases tc
    · exact flagsVal_plain Q.flags.val reply.rcode.val
    · exact flagsVal_tc Q.flags.val reply.rcode.val
  have hbl : bytes.length ≤ st.length := by
    change bytes.val.length ≤ st.val.length
    rw [hbytes, List.length_take]; omega
  -- Every message `emit` can hand the encoder stands for `headerOnly`, over `bytes`.
  have hmean : ∀ (qs : Slice fictionet_proto_dns.dns_message.Question)
      (msg : fictionet_proto_dns.dns_message.Message) (staged : Slice Std.U8),
      DnsEffect.Responder.Write.Questions reply qs →
      DnsEffect.Responder.Write.Sections Q F qs rows reply count msg →
      staged.val = st.val.slice 0 reply.staged.val →
      staged = bytes ∧
        DnsEncAccept.Mean msg bytes (headerOnly Q.id.val fw adds) := by
    intro qs msg staged hQ hM hs
    have hqs : qs.val = [] := by
      cases hQ with
      | echoed echo => rw [hecho] at echo; cases echo
      | silent _ empty => exact empty
    refine ⟨Slice.ext _ _ (by rw [hs, hbytes]; simp [List.slice]), DnsEncoderFields.mean_iff.mpr
      { header := by simp [headerOnly, hM.id, hM.flags, hFfw], questions := ?_, answers := ?_
        authorities := ?_, additionals := ?_ }⟩
    · rw [hM.questions, hqs]; simp [headerOnly]
    · rw [hM.answers, han]; simp [headerOnly, List.slice]
    · rw [hM.authorities, han, hns]; simp [headerOnly, List.slice]
    · rw [hM.additionals, han, hns]; simpa [headerOnly, List.slice] using hadd
  -- The encoder on such a message.
  have hencode : ∀ (qs : Slice fictionet_proto_dns.dns_message.Question)
      (msg : fictionet_proto_dns.dns_message.Message) (staged : Slice Std.U8),
      DnsEffect.Responder.Write.Questions reply qs →
      DnsEffect.Responder.Write.Sections Q F qs rows reply count msg →
      staged.val = st.val.slice 0 reply.staged.val →
      ∃ w sc', fictionet_proto_dns.dns_message.Message.emitter msg staged self.scratch =
          ok (.Ok w, sc') ∧
        ∃ (n : Std.Usize) (w' : fictionet_proto_dns.dns_message.WriteMessage) (out' : Slice Std.U8),
          DnsEncoderFields.EmitWrites (headerOnly Q.id.val fw adds)
            w out n w' out' := by
    intro qs msg staged hQ hM hs
    obtain ⟨e, hm⟩ := hmean qs msg staged hQ hM hs
    subst e
    have hmf := DnsEncoderFields.mean_iff.mp hm
    obtain ⟨res, sc', hem, hres⟩ : ∃ res sc', fictionet_proto_dns.dns_message.Message.emitter msg
        staged self.scratch = ok (res, sc') ∧
        DnsEncoderFields.Emitted (headerOnly Q.id.val fw adds) res :=
      (DnsEncoder.emitter_rfc msg
      staged self.scratch (headerOnly Q.id.val fw adds)
      (by omega) hmf.header hmf.questions hmf.answers hmf.authorities
      (hmf.additionals.imp (fun r a h => by cases a <;> exact h))).imp fun res =>
        Exists.imp fun sc' he => ⟨he.1, DnsEncoderFields.emitted_of he.2⟩
    cases hres with
    | refused no => exact absurd hfits no
    | @wrote w _ _ writes =>
      refine ⟨w, sc', hem, writes out hout hout'⟩
  obtain ⟨⟨res, s', out'⟩, he⟩ := DnsEffect.Responder.Write.emit_ends MI hst hrows hcnt hstg
    (by rw [han, hns]; simp) hF (fun qs msg staged hQ hM hs => by
      obtain ⟨w, sc', hem, _hr1⟩ := hencode qs msg staged hQ hM hs
      obtain ⟨n, w', o', wr⟩ := _hr1
      exact ⟨_, sc', hem, fun w1 hw1 => by cases hw1; exact ⟨_, wr.run⟩⟩)
  cases (DnsEffect.Responder.Write.emit_effect MI self Q reply tc count size out res s' out').mp he with
  | unfit stageView rowsView sum over =>
    have e1 := DnsEffect.Lib.ok_inj (stageView.symm.trans hst)
    have e2 := DnsEffect.Lib.ok_inj (rowsView.symm.trans hrows)
    subst e1 e2
    rw [han, hns] at sum
    exfalso; simp at sum; omega
  | refused stageView rowsView sum rowsFit stageFit sectionsFit flags questions message
      stagedOctets encode =>
    have e1 := DnsEffect.Lib.ok_inj (stageView.symm.trans hst)
    have e2 := DnsEffect.Lib.ok_inj (rowsView.symm.trans hrows)
    have e3 := DnsEffect.Lib.ok_inj (flags.symm.trans hF)
    subst e1 e2 e3
    obtain ⟨w, sc', hem, -⟩ := hencode _ _ _ questions message stagedOctets
    rw [encode] at hem
    simp at hem
  | @encoded stage staged rows' n f qs msg writer writer' scratch length done o2 stageView
      rowsView sum rowsFit stageFit sectionsFit flags questions message stagedOctets encode
      write =>
    have e1 := DnsEffect.Lib.ok_inj (stageView.symm.trans hst)
    have e2 := DnsEffect.Lib.ok_inj (rowsView.symm.trans hrows)
    have e3 := DnsEffect.Lib.ok_inj (flags.symm.trans hF)
    subst e1 e2 e3
    obtain ⟨w, sc', hem, _hr1⟩ := hencode _ _ _ questions message stagedOctets
    rw [encode, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at hem
    obtain ⟨rfl, rfl⟩ := hem
    obtain ⟨k, w', o', wr⟩ := _hr1
    have h2 := write.symm.trans wr.run
    simp only [ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨⟨hlk, hd⟩, -, ho⟩ := h2
    rw [← hlk, ← ho] at wr
    exact ⟨length, scratch, _,
      { run := (by rw [he, hd]; simp), len := wr.len, take := wr.take, out_len := wr.same_len }⟩

/-- What `emit` of a header-only reply leaves: the reply `n` octets long,
the scratch arena `sc'`, and `out'` beginning with the reply's encoding. -/
structure EmitOut (MI : responder.Memory M Z R B O S X) (srv : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (reply : responder.write.Reply) (count size : Std.Usize) (out : Slice Std.U8)
    (adds : List Dns.AdditionalRecord) (n : Std.Usize) (sc' : fictionet_proto_dns.dns_message.Scratch)
    (out' : Slice Std.U8) : Prop where
  run : responder.write.Server.emit MI srv Q reply false count size out =
    ok (.Reply n, { srv with scratch := sc' }, out')
  len : n.val = (Dns.Encode.message (headerOnly Q.id.val (flagWord Q.flags.val reply.rcode.val) adds)).length
  take : (out'.val.map (fun x : Std.U8 => UInt8.ofBitVec x.bv)).take n.val =
    Dns.Encode.message (headerOnly Q.id.val (flagWord Q.flags.val reply.rcode.val) adds)
  out_len : out'.length = out.length

/-- `emit` of a reply with no question, answer or authority records writes the
uncompressed encoding of the message its fields stand for, when that message
is within the field limits and meets the sender rules and `out` holds it. -/
theorem emit_header_only (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (reply : responder.write.Reply) (count size : Std.Usize)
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
    (hfits : Dns.Wire.MessageFits (headerOnly Q.id.val (flagWord Q.flags.val reply.rcode.val) adds) ∧
      Dns.SenderRules (headerOnly Q.id.val (flagWord Q.flags.val reply.rcode.val) adds))
    (hout : (Dns.Encode.message (headerOnly Q.id.val (flagWord Q.flags.val reply.rcode.val) adds)).length
      ≤ out.length)
    (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ n sc' out', EmitOut MI self Q reply count size out adds n sc' out' := by
  obtain ⟨n, sc', out', h⟩ := emit_header_only_flag MI self Q reply false count size out st rows bytes
    adds hecho han hns haa hst hstg hmax hrows hcnt hbytes hadd hfits hout hout'
  exact ⟨n, sc', out', { run := h.run, len := h.len, take := h.take, out_len := h.out_len }⟩

/-- What `emit` of a truncated header-only reply leaves. -/
structure EmitOutTc (MI : responder.Memory M Z R B O S X) (srv : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (reply : responder.write.Reply) (count size : Std.Usize) (out : Slice Std.U8)
    (adds : List Dns.AdditionalRecord) (n : Std.Usize) (sc' : fictionet_proto_dns.dns_message.Scratch)
    (out' : Slice Std.U8) : Prop where
  run : responder.write.Server.emit MI srv Q reply true count size out =
    ok (.Reply n, { srv with scratch := sc' }, out')
  len : n.val = (Dns.Encode.message (headerOnly Q.id.val (flagWordTc Q.flags.val reply.rcode.val) adds)).length
  take : (out'.val.map (fun x : Std.U8 => UInt8.ofBitVec x.bv)).take n.val =
    Dns.Encode.message (headerOnly Q.id.val (flagWordTc Q.flags.val reply.rcode.val) adds)
  out_len : out'.length = out.length

/-- `emit` of a truncated reply with no question, answer or authority records
writes the uncompressed encoding of `headerOnly` with TC set. -/
theorem emit_header_only_tc (MI : responder.Memory M Z R B O S X) (self : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (reply : responder.write.Reply) (count size : Std.Usize)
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
    (hfits : Dns.Wire.MessageFits (headerOnly Q.id.val (flagWordTc Q.flags.val reply.rcode.val) adds) ∧
      Dns.SenderRules (headerOnly Q.id.val (flagWordTc Q.flags.val reply.rcode.val) adds))
    (hout : (Dns.Encode.message (headerOnly Q.id.val (flagWordTc Q.flags.val reply.rcode.val) adds)).length
      ≤ out.length)
    (hout' : out.length + 65600 ≤ Usize.max) :
    ∃ n sc' out', EmitOutTc MI self Q reply count size out adds n sc' out' := by
  obtain ⟨n, sc', out', h⟩ := emit_header_only_flag MI self Q reply true count size out st rows bytes
    adds hecho han hns haa hst hstg hmax hrows hcnt hbytes hadd hfits hout hout'
  exact ⟨n, sc', out', { run := h.run, len := h.len, take := h.take, out_len := h.out_len }⟩

end DnsResponderError
