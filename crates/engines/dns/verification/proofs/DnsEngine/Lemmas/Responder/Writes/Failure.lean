import DnsEngine.Effect.Responder.Write.Empty
import DnsEngine.Lemmas.Responder.AnswerAll
import DnsEngine.Lemmas.Responder.Read.ExpandName
import DnsEngine.Lemmas.Responder.Writes.Answer
import DnsEngine.Lemmas.Responder.Writes.Short

/-! # An error reply in any buffer

An error reply has a header, the question if it was read, and an OPT record if the query has one. That is 282 octets at most, and no more is
asked of the buffer (`error_short`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderFinish DnsResponderEchoed DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsResponderWrites

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s s' : responder.Server M Z R B O S X}
  {out out' : Slice U8} {outcome : responder.Outcome} {q : responder.read.Query} {reply : responder.write.Reply} {on : responder.Transport}

/-- `outcome` is that of the short message `full` with the header of an error reply to `q`: it is in `out'`, or `out` is too short for it. -/
structure ShortReply (q : responder.read.Query) (rcode : U16) (out out' : Slice U8) (outcome : responder.Outcome) (full : Dns.Message) :
    Prop where
  sent : WholeOrNoRoom full out out' outcome
  fits : Dns.Wire.MessageFits full
  header : full.header = hdrOf q rcode
  few : (Dns.Encode.message full).length ≤ 282

/-- A reply without records and with one question or none. -/
theorem finish_error (hlaw : DnsResponderArena.MemoryLawful MI) (asNeeded : s.truncate = .AsNeeded) {qs : List Dns.Question}
    (staged : PreStaged MI s reply qs [] [] []) (rcode : reply.rcode.val ≤ Dns.Rcode.yxDomain) (aa : reply.aa = false)
    (unblocked : reply.blocked = false) (short : out.length + 65600 ≤ Usize.max)
    (run : responder.write.Server.finish MI s q reply on out = ok (outcome, s', out')) :
    ∃ full, ShortReply q reply.rcode out out' outcome full := by
  have small : reply.rcode.val ≤ 6 := rcode
  have questions : qs.length ≤ 1 ∧ (∀ x ∈ qs, x.qname.Valid) ∧ (qs.flatMap Dns.Encode.question).length ≤ 259 := by
    obtain ⟨_, _, at_⟩ := staged
    cases echo : reply.echo with
    | false => simp [at_.echo_false echo]
    | true =>
      obtain ⟨n, t, c, rfl, -, -, valid, -⟩ := at_.echo_true echo
      have := valid.2
      simp only [List.length_singleton, List.mem_singleton, forall_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil, question_length,
        Dns.Wire.length_flat]
      exact ⟨le_rfl, valid, by omega⟩
  obtain ⟨one, valid, asked⟩ := questions
  have header := DnsResponderError.header_of q.id.val (flagsAT q.flags.val reply.rcode.val false false) (by scalar_tac) (flagsAT_lt _ _ _ _)
  set opt := optFor s.config.udp_payload q reply with isOpt
  have optOk : ∀ o, opt = some o → o.options = [] ∧ o.z.val = 0 ∧ o.extendedRcode.val = 0 := by
    intro o some_
    simp only [isOpt, optFor, optOf, unblocked] at some_
    split at some_
    · cases some_
      exact ⟨rfl, rfl, by simp only; omega⟩
    · cases some_
  have isRcode : (DnsResponderTrunc.reply (hdrOf q reply.rcode) qs [] [] opt []).rcode ≤ Dns.Rcode.yxDomain := by
    have low : (hdrOf q reply.rcode).rcode.val = reply.rcode.val % 16 := by rw [hdrOf, header.rcode_val, fa_rcode]; rfl
    rw [Dns.Message.rcode, DnsResponderTrunc.reply_opt]
    show _ ≤ 6
    cases some_ : opt with
    | none => simp only [DnsResponderTrunc.reply, low]; omega
    | some o => simp only [DnsResponderTrunc.reply, low, (optOk o some_).2.2]; omega
  obtain ⟨fits, rules, -⟩ := echo_rules (hdrOf q reply.rcode) qs one valid opt (fun o some_ => ⟨(optOk o some_).1, (optOk o some_).2.1⟩)
    (by rw [hdrOf, header.z_val, fa_z]; omega) (by rw [hdrOf, header.qr, fa_qr]; rfl) (.inl isRcode)
  have few : (Dns.Encode.message (DnsResponderTrunc.reply (hdrOf q reply.rcode) qs [] [] opt [])).length ≤ 282 := by
    rw [message_length]
    cases some_ : opt with
    | none => simp only [DnsResponderError.addsOf, List.flatMap_nil, List.length_nil]; omega
    | some o =>
      simp only [DnsResponderError.addsOf, List.flatMap_cons, List.flatMap_nil, List.length_nil, List.append_nil, Dns.Encode.additional, Dns.Encode.opt,
        (optOk o some_).1, List.length_append, Dns.Wire.length_beBytes, List.length_singleton]
      omega
  exact ⟨_, finish_short hlaw asNeeded staged (by omega) (by rw [hdrOf, aa]) fits rules (few.trans (by omega)) short run, fits, rfl, few⟩

/-- `error` writes such a reply, or says how long it is. -/
theorem error_short (hlaw : DnsResponderArena.MemoryLawful MI) (ready : DnsResponderAnswerAll.Ready MI s) {query : Slice U8} {rcode : U16}
    (small : rcode.val ≤ Dns.Rcode.yxDomain) (short : out.length + 65600 ≤ Usize.max)
    (run : responder.resolve.Server.error MI s q query rcode on out = ok (outcome, s', out')) :
    ∃ full, ShortReply q rcode out out' outcome full := by
  obtain ⟨stage, stageView, long, stageShort⟩ := ready.stage
  obtain ⟨rows, rowsView⟩ := ready.sections
  have pos := ready.rows_pos rows rowsView
  -- The reply has no record. It is staged, with its question or without, and written.
  have sent {s1 : responder.Server M Z R B O S X} {q1 : responder.read.Query} {reply r : responder.write.Reply} {qs : List Dns.Question}
      {st : Slice U8} (finish : responder.write.Server.finish MI s1 q1 reply on out = ok (outcome, s', out'))
      (empty : responder.write.Reply.empty q.opt_present = ok r) (asNeeded : s1.truncate = .AsNeeded)
      (same : s1.arenas.sections = s.arenas.sections) (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s1.arenas.stage = ok st)
      (length : st.length = stage.length) (isReply : reply = { r with
        rcode, echo := reply.echo, qname_len := reply.qname_len, qtype := reply.qtype, qclass := reply.qclass, staged := reply.staged })
      (room : reply.staged.val ≤ 255) (echoed : reply.echo = true → ∃ n : Dns.Name, qs = [⟨n, fin16 reply.qtype, fin16 reply.qclass⟩] ∧
        wireOf (st.val.take reply.staged.val) = n.flat ∧ reply.qname_len.val = n.flat.length ∧ n.Valid) (silent : reply.echo = false → qs = []) :
      ∃ full, ShortReply q1 rcode out out' outcome full := by
    have fields := (DnsEffect.Responder.Write.empty_effect _ r).mp empty
    have isRcode : reply.rcode = rcode := by rw [isReply]
    have answers : reply.answers = 0#usize := by rw [isReply]; exact fields.answers
    have authorities : reply.authorities = 0#usize := by rw [isReply]; exact fields.authorities
    have glue : reply.glue = 0#usize := by rw [isReply]; exact fields.glue
    have extra : reply.extra = 0#usize := by rw [isReply]; exact fields.extra
    rw [← isRcode] at small ⊢
    refine finish_error hlaw asNeeded (qs := qs) ⟨st, rows, {
      stage_ref := view, sections_ref := same ▸ rowsView, staged_room := by omega, stage_max := length ▸ stageShort, sections_pos := pos
      answers_len := by simp [answers], authorities_len := by simp [authorities], additional_len := by simp [glue, extra]
      sections_fit := by simp only [answers, authorities, glue, extra]; split <;> simp; omega
      echo_true := fun echo => by
        obtain ⟨n, rfl, octets, isLength, valid⟩ := echoed echo
        exact ⟨n, _, _, rfl, octets ▸ ⟨[], by simp⟩, isLength, valid, rfl, rfl⟩
      echo_false := silent
      answers_flat := by simp [answers, List.slice], authorities_flat := by simp [answers, authorities, List.slice]
      additional_flat := by simp [answers, authorities, glue, extra, List.slice] }⟩ small ?_ ?_ short finish
    · rw [isReply]; exact fields.aa
    · rw [isReply]; exact fields.blocked
  have bare {r : responder.write.Reply} (empty : responder.write.Reply.empty q.opt_present = ok r) : r.echo = false ∧ r.staged = 0#usize :=
    have fields := (DnsEffect.Responder.Write.empty_effect _ r).mp empty
    ⟨fields.echo, fields.staged⟩
  -- `expand` writes the name of the question into the stage.
  have viewed {st st1 : Slice U8} {back : Slice U8 → S} {start : Usize} {len : Option Usize}
      (view : MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut s.arenas.stage = ok (st, back))
      (expand : responder.read.expand query start st 0#usize = ok (len, st1)) :
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref (back st1) = ok st1 ∧ st1.length = stage.length := by
    obtain ⟨_, _, lawful⟩ := hlaw.stage s.arenas.stage
    rw [lawful.as_mut, ok.injEq, Prod.mk.injEq] at view
    obtain ⟨rfl, rfl⟩ := view
    have same := (expand_keeps ((DnsEffect.Responder.Read.expand_effect _ _ _ _ _).mp expand).2).1
    have isStage := lawful.as_ref
    rw [stageView, ok.injEq] at isStage
    exact ⟨lawful.write_back st1 same, isStage ▸ same⟩
  cases (error_effect MI s q query rcode on out _).mp run with
  | plain empty _ _ finish =>
    exact sent (qs := []) finish empty ready.truncate_as_needed rfl stageView rfl rfl (by simp [bare empty]) (by simp [bare empty]) fun _ => rfl
  | noQuestion empty _ _ _ finish =>
    obtain ⟨full, is⟩ :=
      sent (qs := []) finish empty ready.truncate_as_needed rfl stageView rfl rfl (by simp [bare empty]) (by simp [bare empty]) fun _ => rfl
    exact ⟨full, is.sent, is.fits, is.header, is.few⟩
  | unread empty _ _ _ view expand finish =>
    obtain ⟨view, length⟩ := viewed view expand
    exact sent (qs := []) finish empty ready.truncate_as_needed rfl view length rfl (by simp [bare empty]) (by simp [bare empty]) fun _ => rfl
  | echoed empty _ _ _ view expand finish =>
    obtain ⟨view, length⟩ := viewed view expand
    obtain ⟨n, valid, isLength, octets⟩ := DnsResponderEcho.expand_name expand
    have most := valid.2
    rw [← Dns.Wire.length_flat, ← isLength] at most
    exact sent finish empty ready.truncate_as_needed rfl view length rfl most (fun _ => ⟨n, rfl, octets, isLength, valid⟩) nofun

end DnsResponderWrites
