import DnsWork.Answer.Errors
import DnsWork.Answer.Standard
import DnsWork.Reader.Read
import FictionetEngineDnsCounted.responder_resolve_Server_answer

/-! # The work to answer a query -/

open Aeneas Aeneas.Std Result Counted fictionet_engine_dns
open DnsResponderStore DnsResponderEchoed DnsResponderLookupDone DnsEffect.Responder.Resolve DnsResponderWrites
open DnsResponderFull (Seats)

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {most : Nat}
  {s : responder.Server M Z R B O S X} {query out : Slice U8}

theorem respond_gives (law : DnsResponderArena.MemoryLawful MI) (content : DoneContent MI) (good : StoreGood MI config s) (seats : Seats MI s most)
    (small : query.val.length + 65600 ≤ Usize.max) (short : out.length + 65600 ≤ Usize.max) (on : responder.Transport)
    (truncate : responder.Truncate) (ask : responder.Ask) :
    Gives (Counted.responder.resolve.Server.respond MI s on truncate query out ask) fun answer c =>
      c + 20 * (most + 1) ≤ lookupWork MI s most + 118 * DnsLoaded.replyOctets answer.1.1 + 807 * query.len.val + 1_998 := by
  have enough := lookupWork_ge (MI := MI) s most
  have formErr : responder.write.FORMERR.val ≤ Dns.Rcode.yxDomain := by rw [DnsEffect.Responder.Write.FORMERR_val]; decide
  unfold Counted.responder.resolve.Server.respond
  refine .after .tick fun _ _ _ => ?_
  refine .bind (.both (Counted.responder.names.octet.bounded ..) (.plain (Counted.responder.names.octet.erase _ _))) ?_
  rintro flags _ ⟨_, octet⟩
  refine .ite (fun _ => .pure ?_) fun kept => ?_
  · grind [Counted.responder.names.octet.cost]
  refine .bind (.both (Counted.responder.read.read_short query) (.plain (Counted.responder.read.read.erase query))) ?_
  rintro Q _ ⟨_, read⟩
  have head : ReplyTo.Head query flags Q := ⟨octet, Bool.not_eq_true _ ▸ kept, read⟩
  refine .bind (.both (Counted.responder.read.Query.opcode.bounded Q) (.plain (Counted.responder.read.Query.opcode.erase Q))) ?_
  rintro op _ ⟨_, opcode⟩
  have costs : Counted.responder.names.octet.cost + Counted.responder.read.Query.opcode.cost + Counted.responder.read.Opt.version.cost +
    Counted.responder.write.Reply.empty.cost + Counted.responder.write.AnyAnswer.on.cost ≤ 100 := by decide
  refine .ite (fun _ => (unsupported_gives law good small head seats on truncate short).bind fun ⟨_, _, _⟩ _ _ => .pure (by grind)) fun isQuery => ?_
  refine .ite (fun whole => ?_) fun _ => (error_gives law good seats query Q formErr on truncate short).bind fun ⟨_, _, _⟩ _ _ => .pure (by grind)
  refine .bind (version_gives Q) ?_
  rintro ⟨opt, known⟩ _ ⟨_, version⟩
  have whole : ReplyTo.Whole query flags Q op opt known := ⟨head, opcode, UScalar.eq_of_val_eq (by simpa using isQuery), whole, version⟩
  refine .ite (fun _ => ?_) fun one => ?_
  · refine .bind (good := fun rcode c => c = 0 ∧ rcode = countRcode Q.qdcount known) ?_ ?_
    · unfold countRcode
      split <;> [split; skip] <;> exact .pure ⟨rfl, rfl⟩
    rintro _ _ ⟨rfl, rfl⟩
    refine .bind (empty_gives _) ?_
    rintro r _ ⟨_, empty⟩
    exact (finish_gives law (count_sendable law good version empty) seats on truncate short).bind fun ⟨_, _, _⟩ _ _ => .pure (by grind)
  have one : Q.qdcount = 1#u16 := UScalar.eq_of_val_eq (by simpa using one)
  split
  · refine .pure ?_
    grind
  next asked first =>
  refine .bind (empty_gives _) ?_
  rintro r _ ⟨_, empty⟩
  refine .bind (.both (Counted.responder.write.AnyAnswer.on.bounded on) (.plain (Counted.responder.write.AnyAnswer.on.erase on))) ?_
  rintro any _ ⟨_, isAny⟩
  refine .storage ?_
  rintro ⟨st, back⟩ view
  refine .bind (.both (Counted.responder.read.expand.short ..) (.plain (Counted.responder.read.expand.erase _ _ _ _))) ?_
  rintro ⟨len, st1⟩ _ ⟨_, expand⟩
  cases len with
  | none =>
    refine .pure ?_
    grind
  | some len =>
  have expanded : ReplyTo.Expanded MI s on query Q asked r any st back st1 (some len) := ⟨one, first, empty, isAny, view, expand⟩
  have seats := seats.frame (expanded_frame law view expand).1
  simp only [DnsResponderAnswer.with_opt_of_version version]
  refine .ite (fun isKnown => .ite (fun _ => ?_) fun notTransfer => ?_) fun unknown => ?_
  · obtain ⟨_, sendable⟩ := question_sendable law good view expand refused_allowed
    rw [echoReply_of_empty empty]
    exact (finish_gives law sendable seats on truncate short).bind fun ⟨_, _, _⟩ _ _ => .pure (by grind)
  · obtain ⟨_, _, taken⟩ := question_taken law good small whole isKnown expanded
    rw [DnsEffect.Responder.Write.anyAnswer_on_eq, ok.injEq] at isAny
    subst isAny
    rw [echoReply_noerror_of_empty empty]
    exact (standard_gives (most := most) law content taken (not_transfer taken (Bool.not_eq_true _ ▸ notTransfer)) ‹_› on truncate short ask).bind
      fun ⟨_, _, _⟩ _ _ => .pure (by grind)
  · obtain ⟨_, sendable⟩ := question_sendable law good view expand (badVers_allowed rfl (version_bad version (Bool.not_eq_true _ ▸ unknown)))
    rw [echoReply_of_empty empty]
    exact (finish_gives law sendable seats on truncate short).bind fun ⟨_, _, _⟩ _ _ => .pure (by grind)

theorem reply_to_gives (law : DnsResponderArena.MemoryLawful MI) (content : DoneContent MI) (good : StoreGood MI config s) (seats : Seats MI s most)
    (small : query.val.length + 65600 ≤ Usize.max) (short : out.length + 65600 ≤ Usize.max) (on : responder.Transport)
    (truncate : responder.Truncate) (ask : responder.Ask) :
    Gives (Counted.responder.resolve.Server.reply_to MI s on truncate query out ask) fun answer c =>
      c + 20 * (most + 1) ≤ lookupWork MI s most + 118 * DnsLoaded.replyOctets answer.1 + 807 * query.len.val + 1_999 := by
  unfold Counted.responder.resolve.Server.reply_to
  exact .after .tick fun _ _ _ =>
    (respond_gives law content good seats small short on truncate ask).bind fun ⟨⟨_, _⟩, _, _⟩ _ _ => .pure (by grind)

/-- The bound leaves room for the rows of one more reply. -/
theorem answer_gives (law : DnsResponderArena.MemoryLawful MI) (content : DoneContent MI) (good : StoreGood MI config s) (seats : Seats MI s most)
    (small : query.val.length + 65600 ≤ Usize.max) (short : out.length + 65600 ≤ Usize.max) (on : responder.Transport) (ask : responder.Ask) :
    Gives (Counted.responder.resolve.Server.answer MI s on query out ask) fun answer c =>
      c + 20 * (most + 1) ≤ lookupWork MI s most + 118 * DnsLoaded.replyOctets answer.1 + 807 * query.len.val + 2_000 := by
  unfold Counted.responder.resolve.Server.answer
  exact .after .tick fun _ _ _ => (reply_to_gives law content good seats small short on .AsNeeded ask).mono fun _ _ _ => by omega

end DnsWork
