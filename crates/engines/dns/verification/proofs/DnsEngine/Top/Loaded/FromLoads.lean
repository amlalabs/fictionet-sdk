import DnsEngine.Lemmas.Lib.InRust
import DnsEngine.Top.Loaded.Tables
import DnsEngine.Top.Responder.LookupMeets

/-! # The server that runs answers from what the program loaded

The tables hold what was loaded (`tables`), and each reply is one that the RFCs allow a server with these tables (`Replies`). The proofs of that
have a buffer for every message. A shorter one gives the same reply if it has room (`answer_elsewhere`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- Whatever a program loaded, each reply comes from it, says nothing else, and is whole if it fits. -/
theorem engine_answers_from_loaded (hlaw : DnsResponderArena.MemoryLawful MI) : AnswersFromWhatWasLoaded (engine MI) := by
  intro _ _ loads s given on query out out' ask length s' q isQuery isOut run read
  have held := tables hlaw given
  obtain ⟨config, good, rfl⟩ := held.good
  obtain ⟨long, longer, enough, isLong⟩ := DnsResponderFinish.longer_buffer (Library.room_after_isize isOut)
  obtain ⟨_, _, long', again, same⟩ := DnsResponderWrites.answer_elsewhere (other := long) (by simp) run
  obtain ⟨rfl, rfl, sent⟩ := same longer
  obtain ⟨-, -, -, serves⟩ := ((DnsResponderLookupMeets.contracts MI hlaw).answer hlaw config s on query long ask good enough isLong
    (Library.room_after_isize isQuery)).of_run again
  obtain ⟨-, replies⟩ := serves (Slice.new _) 0
  obtain ⟨full, reply, allowed, -⟩ := replies.decoded q read
  rw [wireOf_take, sent length rfl, ← wireOf_take] at allowed
  cases on <;> exact ⟨_, full, reply, held.serves, allowed.rules, { allowed.tells with }, allowed.cut, allowed.uncut⟩

end DnsLoaded
