import DnsEngine.Effect.Responder.Resolve.ErrorReply
import DnsEngine.Effect.Responder.Resolve.Unsupported
import DnsEngine.Lemmas.Responder.Undecoded
import DnsEngine.Lemmas.Responder.Read.ExpandName
import DnsEngine.Lemmas.Responder.Read.ExpandReturns
import DnsEngine.Lemmas.Responder.Writes.Answer
import DnsEngine.Lemmas.Responder.Writes.ErrorSize

/-! # The calls that answer end in one `finish`

`error` and `unsupported` stage a reply and give it to `finish`. Which reply that is does not depend on the buffer, nor on whether the reply is to
be truncated (`Sends`). So `finish` alone says what the two settings of `truncate` have in common. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderFinish DnsResponderEchoed DnsEffect.Responder.Resolve
open DnsEffect.Responder.Write (headSize)

set_option autoImplicit false

namespace DnsResponderWrites

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s : responder.Server M Z R B O S X}
  {q : responder.read.Query} {on : responder.Transport} {rcode : U16} {opt : Bool}

/-- `call` sends the reply `rp` to `Q` that the server `s` holds, whatever the buffer is and whether the reply is to be truncated or not. -/
structure Sends (MI : responder.Memory M Z R B O S X) (on : responder.Transport)
    (call : responder.Truncate → Slice U8 → Result (responder.Outcome × responder.Server M Z R B O S X × Slice U8)) (s : responder.Server M Z R B O S X)
    (Q : responder.read.Query) (rp : responder.write.Reply) (qs : List Dns.Question) (an ns glue extra : List Dns.RR) : Prop where
  sendable : Sendable MI s Q rp qs an ns glue extra
  run : ∀ {truncate out res}, responder.write.Server.finish MI s Q rp on truncate out = ok res → call truncate out = ok res

/-- The empty reply with an RCODE, which has an OPT record when `opt`. -/
theorem sendable_silent (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) {r : responder.write.Reply}
    (empty : responder.write.Reply.empty opt = ok r) (allowed : RcodeAllowed { r with rcode }) : Sendable MI s q { r with rcode } [] [] [] [] [] := by
  have ready := DnsResponderUndecoded.store_ready MI config s good
  obtain ⟨st, view, long, short⟩ := ready.stage
  obtain ⟨rows, rowsView⟩ := ready.sections
  have pos := ready.rows_pos rows rowsView
  rw [responder.write.Reply.empty, ok.injEq] at empty
  subst empty
  exact sendable_question hlaw ⟨st, rows, {
    stage_ref := view, sections_ref := rowsView, stage_max := short, sections_pos := pos
    staged_le := Nat.zero_le _
    staged_room := fun _ => by simp only [show (0#usize).val = 0 from rfl]; omega
    answers_len := rfl, authorities_len := rfl, additional_len := rfl
    sections_fit := by cases opt <;> simp; omega
    echo_true := nofun
    echo_false := fun _ => rfl
    answers_flat := by simp [List.slice], authorities_flat := by simp [List.slice], additional_flat := by simp [List.slice] }⟩ allowed rfl

/-- The reply that echoes the question `asks`, whose name is at the front of the stage. -/
theorem sendable_echoed (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) {st : Slice U8}
    (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) {len : Usize} {asked : responder.read.Asked}
    {any : responder.write.AnyAnswer} {asks : Dns.Question} (valid : asks.qname.Valid) (isLength : len.val = asks.qname.flat.length)
    (atFront : Dns.Wire.At (wireOf (st.val.take len.val)) 0 asks.qname.flat) (kind : asks.qtype.val = asked.kind.val)
    (class_ : asks.qclass.val = asked.class.val) (allowed : RcodeAllowed (echoReply opt rcode len asked any)) :
    Sendable MI s q (echoReply opt rcode len asked any) [asks] [] [] [] [] := by
  have ready := DnsResponderUndecoded.store_ready MI config s good
  obtain ⟨st', view', long, short⟩ := ready.stage
  obtain ⟨rows, rowsView⟩ := ready.sections
  rw [view, ok.injEq] at view'
  subst view'
  exact sendable_question hlaw (echo_staged view long short rowsView (ready.rows_pos rows rowsView) atFront isLength valid kind class_) allowed rfl

/-- What `expand` leaves: the name of the question, which goes to the front of the stage. -/
theorem expanded_name (hlaw : DnsResponderArena.MemoryLawful MI) {st st1 : Slice U8} {back : Slice U8 → S} {query : Slice U8} {start len : Usize}
    (view : MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut s.arenas.stage = ok (st, back))
    (expand : responder.read.expand query start st 0#usize = ok (some len, st1)) :
    MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref (back st1) = ok st1 ∧
      ∃ n : Dns.Name, n.Valid ∧ len.val = n.flat.length ∧ Dns.Wire.At (wireOf (st1.val.take len.val)) 0 n.flat := by
  obtain ⟨_, _, lawful⟩ := hlaw.stage s.arenas.stage
  rw [lawful.as_mut, ok.injEq, Prod.mk.injEq] at view
  obtain ⟨rfl, rfl⟩ := view
  obtain ⟨n, valid, isLength, octets⟩ := DnsResponderEcho.expand_name expand
  exact ⟨lawful.write_back st1 (expand_keeps ((DnsEffect.Responder.Read.expand_effect ..).mp expand).2).1, n, valid, isLength, octets ▸ ⟨[], by simp⟩⟩

/-- What `expand` leaves is a question that the reply can echo. -/
theorem question_sendable (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) {asked : responder.read.Asked}
    {any : responder.write.AnyAnswer} {st st1 : Slice U8} {back : Slice U8 → S} {query : Slice U8} {len : Usize}
    (view : MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut s.arenas.stage = ok (st, back))
    (expand : responder.read.expand query asked.name.start st 0#usize = ok (some len, st1))
    (allowed : RcodeAllowed (echoReply opt rcode len asked any)) :
    ∃ asks : Dns.Question,
      Sendable MI { s with arenas := { s.arenas with stage := back st1 } } q (echoReply opt rcode len asked any) [asks] [] [] [] [] := by
  obtain ⟨staged, n, valid, isLength, atFront⟩ := expanded_name hlaw view expand
  exact ⟨⟨n, fin16 asked.kind, fin16 asked.class⟩,
    sendable_echoed hlaw ((expanded_frame hlaw view expand).1.good good) staged valid isLength atFront rfl rfl allowed⟩

/-- `error` sends a reply without records, with its question if that was read. -/
theorem error_sends (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) {query : Slice U8} (isQuery : query.length < Usize.max)
    (small : rcode.val ≤ Dns.Rcode.yxDomain) :
    ∃ s1 q1 rp qs, Sends MI on (fun truncate out => responder.resolve.Server.error MI s q query rcode on truncate out) s1 q1 rp qs [] [] [] [] ∧
      rp.rcode = rcode ∧ rp.blocked = false ∧ replyHeader q1 rp false = hdrOf q rcode ∧
      ErrorSize MI s query q (headSize rp + if rp.opt then 11 else 0) := by
  have run {truncate out res} := (error_effect MI s q query rcode on truncate out res).mpr
  obtain ⟨r, empty⟩ := DnsEffect.Responder.Write.empty_ok q.opt_present
  obtain ⟨op, opcode, -⟩ := DnsEffect.Responder.Read.opcode_answers q
  have fields := (DnsEffect.Responder.Write.empty_effect _ r).mp empty
  have header q1 (id : q1.id = q.id) (flags : q1.flags = q.flags) : replyHeader q1 { r with rcode } false = hdrOf q rcode := by
    rw [replyHeader, hdrOf, id, flags, fields.aa]
  obtain ⟨st, back, lawful⟩ := hlaw.stage s.arenas.stage
  have silent (echoed : Echoed query q st.length none) : ErrorSize MI s query q (headSize { r with rcode } + if r.opt then 11 else 0) :=
    ⟨st, none, lawful.as_ref, echoed, by simp [headSize, fields.echo, fields.opt]⟩
  cases echo : echoB q op with
  | false => exact ⟨s, q, _, _, ⟨sendable_silent hlaw good empty (.inl small), fun finish => run (.plain empty opcode echo finish)⟩,
      rfl, fields.blocked, header q rfl rfl, silent (.not opcode echo)⟩
  | true =>
  cases first : q.first with
  | none => exact ⟨s, { q with first := none }, _, _, ⟨sendable_silent hlaw good empty (.inl small),
      fun finish => run (.noQuestion empty opcode echo first finish)⟩, rfl, fields.blocked, header _ rfl rfl, silent (.noQuestion first)⟩
  | some asked =>
  obtain ⟨len, st1, expand⟩ := DnsResponderEcho.expand_returns isQuery asked.name.start st
  cases len with
  | none => exact ⟨_, q, _, _, ⟨sendable_silent hlaw ((expanded_frame hlaw lawful.as_mut expand).1.good good) empty (.inl small),
      fun finish => run (.unread empty opcode echo first lawful.as_mut expand finish)⟩, rfl, fields.blocked, header q rfl rfl,
      silent (.expanded opcode echo first rfl expand)⟩
  | some len =>
    obtain ⟨_, sendable⟩ := question_sendable (any := r.any) hlaw good lawful.as_mut expand (.inl small)
    exact ⟨_, q, _, _, ⟨sendable, fun finish => run (.echoed empty opcode echo first lawful.as_mut expand (echoReply_of_empty empty ▸ finish))⟩,
      rfl, rfl, rfl, ⟨st, _, lawful.as_ref, .expanded opcode echo first rfl expand, by
        simp [headSize, echoReply, DnsBuild.reply, Nat.add_assoc]; rfl⟩⟩

end DnsResponderWrites
