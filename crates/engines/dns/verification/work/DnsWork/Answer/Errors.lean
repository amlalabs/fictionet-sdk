import DnsEngine.Lemmas.Responder.Writes.Replies
import DnsWork.Reader.Expand
import DnsWork.Write.Finish
import FictionetEngineDnsCounted.responder_read_Opt_version
import FictionetEngineDnsCounted.responder_resolve_Server_error
import FictionetEngineDnsCounted.responder_write_NOTIMP

/-! # The work to answer a query that is not served

The server answers that it does not know the OPCODE, or that the query is malformed. -/

open Aeneas Aeneas.Std Result Counted fictionet_engine_dns
open DnsResponderStore DnsResponderFinish DnsResponderEchoed DnsEffect.Responder.Resolve
open DnsResponderFull (Seats)

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {most : Nat}
  {s : responder.Server M Z R B O S X} {query out : Slice U8} {Q : responder.read.Query}

theorem empty_gives (opt : Bool) :
    Gives (Counted.responder.write.Reply.empty opt) fun r c =>
      c ≤ Counted.responder.write.Reply.empty.cost ∧ responder.write.Reply.empty opt = ok r :=
  .both (Counted.responder.write.Reply.empty.bounded opt) (.plain (Counted.responder.write.Reply.empty.erase opt))

/-- The EDNS version of a query. -/
theorem version_gives (Q : responder.read.Query) :
    Gives (match Q.opt with
      | none => C.pure (none, true)
      | some opt => C.bind (Counted.responder.read.Opt.version opt) fun version => C.pure (Q.opt, decide (version = 0#u32)))
      fun read c => c ≤ Counted.responder.read.Opt.version.cost ∧ Version Q read.1 read.2 := by
  cases isOpt : Q.opt with
  | none => exact .pure ⟨Nat.zero_le _, .none isOpt⟩
  | some opt =>
    refine .bind (.both (Counted.responder.read.Opt.version.bounded opt) (.plain (Counted.responder.read.Opt.version.erase opt))) ?_
    rintro version c ⟨few, run⟩
    exact .pure ⟨few, isOpt ▸ .some isOpt run⟩

theorem unsupported_gives (law : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) (small : query.val.length + 65600 ≤ Usize.max)
    {flags : U8} (head : ReplyTo.Head query flags Q) (seats : Seats MI s most) (on : responder.Transport) (truncate : responder.Truncate)
    (short : out.length + 65600 ≤ Usize.max) :
    Gives (Counted.responder.resolve.Server.unsupported MI s Q on truncate out) fun answer c =>
      c ≤ 20 * (most + 1) + 118 * DnsLoaded.replyOctets answer.1 + 500 := by
  unfold Counted.responder.resolve.Server.unsupported
  refine .after .tick fun _ _ _ => .bind (version_gives Q) ?_
  rintro ⟨opt, known⟩ _ ⟨_, version⟩
  refine .bind (good := fun rcode c => c = 0 ∧ rcode = unsupportedRcode Q.whole known) ?_ ?_
  · unfold unsupportedRcode
    split <;> exact .pure ⟨rfl, rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  refine .bind (empty_gives _) ?_
  rintro r _ ⟨_, empty⟩
  refine (finish_gives law (DnsResponderWrites.unsupported_sendable law good small head version empty) seats on truncate short).mono ?_
  grind [Counted.responder.read.Opt.version.cost, Counted.responder.write.Reply.empty.cost]

theorem error_gives (law : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) (seats : Seats MI s most) (query : Slice U8)
    (Q : responder.read.Query) {rcode : U16} (allowed : rcode.val ≤ Dns.Rcode.yxDomain) (on : responder.Transport)
    (truncate : responder.Truncate) (short : out.length + 65600 ≤ Usize.max) :
    Gives (Counted.responder.resolve.Server.error MI s Q query rcode on truncate out) fun answer c =>
      c ≤ 20 * (most + 1) + 118 * DnsLoaded.replyOctets answer.1 + 4 * query.len.val + 800 := by
  unfold Counted.responder.resolve.Server.error
  refine .after .tick fun _ _ _ => .bind (empty_gives _) ?_
  rintro r _ ⟨_, empty⟩
  refine .lift fun _ _ => .after (Counted.responder.read.Query.opcode.bounded Q) fun _ _ _ => ?_
  -- The server and the reply with the question, if it was read.
  refine .bind (good := fun staged c => c ≤ 4 * query.len.val + 300 ∧ Seats MI staged.1 most ∧ ∃ qs,
    Sendable MI staged.1 { Q with first := staged.2.1 }
    { r with rcode, echo := staged.2.2.1, qname_len := staged.2.2.2.1, qtype := staged.2.2.2.2.1, qclass := staged.2.2.2.2.2.1,
             staged := staged.2.2.2.2.2.2 } qs [] [] [] []) ?_ ?_
  · have silent {s Q} (good : StoreGood MI config s) := DnsResponderWrites.sendable_silent (q := Q) law good empty (.inl allowed)
    refine .ite (fun _ => ?_) fun _ => .pure ⟨Nat.zero_le _, seats, _, silent good⟩
    split
    · exact .pure ⟨Nat.zero_le _, seats, _, silent good⟩
    refine .storage ?_
    rintro ⟨st, back⟩ view
    refine .bind (.both (Counted.responder.read.expand.short ..) (.plain (Counted.responder.read.expand.erase _ _ _ _))) ?_
    rintro ⟨len, st1⟩ _ ⟨_, expand⟩
    have frame := (DnsResponderWrites.expanded_frame law view expand).1
    have seats := seats.frame frame
    cases len with gives_walk
    | none => exact ⟨by omega, seats, _, silent (frame.good good)⟩
    | some len =>
      obtain ⟨_, sendable⟩ := DnsResponderWrites.question_sendable (q := Q) (any := r.any) law good view expand (.inl allowed)
      exact ⟨by omega, seats, _, echoReply_of_empty empty ▸ sendable⟩
  rintro ⟨s1, first, echo, len, kind, class_, staged⟩ _ ⟨_, seats, _, sendable⟩
  refine (finish_gives law sendable seats on truncate short).mono ?_
  grind [Counted.responder.read.Query.opcode.cost, Counted.responder.write.Reply.empty.cost]

end DnsWork
