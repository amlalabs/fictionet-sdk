import DnsEngine.Lemmas.Responder.Writes.Failure
import DnsWork.Answer.Truncated
import FictionetEngineDnsCounted.responder_resolve_Server_answer_or_fail

/-! # The work to answer a message of a TCP stream

If the buffer has no room for the reply, the message is read again and a server failure takes the place of the reply. -/

open Aeneas Aeneas.Std Result Counted fictionet_engine_dns
open DnsResponderStore DnsResponderLookupDone DnsResponderWrites DnsEffect.Responder.Resolve
open DnsResponderFull (Seats)

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {most : Nat}
  {s : responder.Server M Z R B O S X} {query out : Slice U8}

/-- The steps for a message with a whole header, apart from those that its own octets take. -/
noncomputable def wholeWork (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (most : Nat) : Nat :=
  lookupWork MI s most + 121 * DnsLoaded.longestMessage

/-- The steps for a message of `message` octets, when one with a whole header takes `whole`. -/
def messageWork (whole message : Nat) : Nat := (if message < 12 then 0 else whole) + 1_614 * message + 50

/-- A message without a whole header is dropped at once. -/
theorem no_header_gives (none_ : query.length < 12) (ask : responder.Ask) :
    Gives (Counted.responder.resolve.Server.answer_or_fail MI s query out ask) fun answer c => c + DnsLoaded.replyOctets answer.1 ≤ 50 := by
  have octet : Counted.responder.names.octet.cost ≤ 40 := by decide
  have respond : Gives (Counted.responder.resolve.Server.respond MI s .Tcp .AsNeeded query out ask) fun answer c =>
      c ≤ 41 ∧ answer.1.1 = .Dropped := by
    unfold Counted.responder.resolve.Server.respond
    refine .after .tick fun _ _ _ => .after (Counted.responder.names.octet.bounded ..) fun _ _ _ =>
      .ite (fun _ => .pure ⟨by omega, rfl⟩) fun whole => absurd none_ ?_
    simpa using (by simpa using whole : _ ∧ _).1
  unfold Counted.responder.resolve.Server.answer_or_fail Counted.responder.resolve.Server.answer Counted.responder.resolve.Server.reply_to
  refine .after .tick fun _ _ _ => .bind (good := fun answer c => c ≤ 43 ∧ answer.1 = .Dropped) (.after .tick fun _ _ _ => .after .tick fun _ _ _ =>
    .bind respond ?_) ?_
  · rintro ⟨⟨_, _⟩, _, _⟩ _ ⟨few, rfl⟩
    exact .pure ⟨by omega, rfl⟩
  · rintro ⟨_, _, _⟩ _ ⟨few, rfl⟩
    exact .pure (show _ + 0 ≤ 50 by omega)

/-- The bound also pays for a copy of the reply. -/
theorem answer_or_fail_gives (law : DnsResponderArena.MemoryLawful MI) (content : DoneContent MI) (good : StoreGood MI config s)
    (seats : Seats MI s most) (small : query.length + 65600 ≤ Usize.max) (short : out.length + 65600 ≤ Usize.max) (ask : responder.Ask) :
    Gives (Counted.responder.resolve.Server.answer_or_fail MI s query out ask) fun answer c =>
      c + DnsLoaded.replyOctets answer.1 ≤ messageWork (wholeWork MI s most) query.length := by
  unfold messageWork wholeWork
  split
  · exact (no_header_gives ‹_› ask).mono fun _ _ _ => by omega
  unfold Counted.responder.resolve.Server.answer_or_fail
  obtain ⟨outcome, s1, out1, run, least⟩ := reply_short law content good small short .Tcp .AsNeeded ask
  refine .after .tick fun _ _ _ => .bind ((answer_gives law content good seats small short .Tcp ask).known
    (fun _ => Counted.responder.resolve.Server.answer.erase ..) run) ?_
  rintro _ _ ⟨rfl, few⟩
  rw [Slice.len_val] at few
  rw [longest, DnsLoaded.longestMessage] at least
  dsimp only at few
  cases outcome with
  | NoRoom length =>
    have writes := answer_writes law (DnsResponderLookup.storeGood_rowsShort MI law good) run
    have good := writes.frame.good good
    have short := writes.length ▸ short
    have small' : responder.write.SERVFAIL.val ≤ Dns.Rcode.yxDomain := by rw [DnsEffect.Responder.Write.SERVFAIL_val]; decide
    refine .after (Counted.responder.read.read_short query) fun q _ _ => ?_
    obtain ⟨_, _, _, _, error, failure⟩ := error_short law good q .Tcp (query := query) (by omega) small' short
    refine ((error_gives law good (seats.frame writes.frame) query q small' .Tcp .AsNeeded short).known
      (fun _ => Counted.responder.resolve.Server.error.erase ..) error).mono ?_
    rintro _ _ ⟨rfl, more⟩
    have := octets_sent failure.sent ▸ failure.few
    unfold DnsLoaded.longestMessage
    rw [Slice.len_val] at *
    dsimp only at *
    omega
  | _ => exact .pure (by unfold DnsLoaded.longestMessage; dsimp only; omega)

end DnsWork
