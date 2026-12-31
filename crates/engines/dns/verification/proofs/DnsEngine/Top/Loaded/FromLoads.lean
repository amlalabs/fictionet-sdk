import DnsEngine.Top.Loaded.Short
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

theorem allowed_of_replies {config : responder.Config} {data : Dns.Run.ServedData} {on : responder.Transport} {query reply : Dns.Bytes}
    {q : Dns.Message} (replies : Replies ((respOf config (Slice.new _)).withData data) (tOf on 0) query reply)
    (read : Dns.decodeLenient query = .ok q) :
    ∃ full said, Allowed (authority data config.udp_reply_bytes.val) (transportOf on) q full said reply := by
  obtain ⟨full, said, allowed, -⟩ := replies.decoded q read
  cases on <;> exact ⟨full, said, allowed.rules, { allowed.tells with }, allowed.cut, allowed.uncut⟩

/-- A reply is one that the RFCs allow a server with these tables, whether the query decodes or not. -/
theorem replies_of_good (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s s' : responder.Server M Z R B O S X}
    (good : DnsResponderStore.StoreGood MI config s) {on : responder.Transport} {query out out' : Slice U8} {ask : responder.Ask}
    {length : Usize} (isQuery : query.length + 65600 ≤ Usize.max) (isOut : out.length + 65600 ≤ Usize.max)
    (run : responder.resolve.Server.answer MI s on query out ask = ok (.Reply length, s', out')) :
    Replies ((respOf config (Slice.new _)).withData (dataOf MI s)) (tOf on 0) (wireOf query.val) (wireOf (out'.val.take length.val)) := by
  obtain ⟨long, longer, enough, isLong⟩ := DnsResponderFinish.longer_buffer isOut
  obtain ⟨_, _, long', again, same⟩ := DnsResponderWrites.answer_elsewhere (other := long) (by simp) run
  obtain ⟨rfl, rfl, sent⟩ := same longer
  have meets := (DnsResponderLookupMeets.contracts MI hlaw).answer hlaw config s on query long ask good enough isLong isQuery
  obtain ⟨-, -, -, serves⟩ := meets.of_run again
  obtain ⟨-, replies⟩ := serves (Slice.new _) 0
  rwa [wireOf_take, sent length rfl, ← wireOf_take] at replies

theorem allowed_of_good (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s s' : responder.Server M Z R B O S X}
    (good : DnsResponderStore.StoreGood MI config s) {on : responder.Transport} {query out out' : Slice U8} {ask : responder.Ask}
    {length : Usize} {q : Dns.Message}
    (isQuery : query.length + 65600 ≤ Usize.max) (isOut : out.length + 65600 ≤ Usize.max)
    (run : responder.resolve.Server.answer MI s on query out ask = ok (.Reply length, s', out'))
    (read : Dns.decodeLenient (wireOf query.val) = .ok q) :
    ∃ full reply, Allowed (authority (dataOf MI s) config.udp_reply_bytes.val) (transportOf on) q full reply
      (wireOf (out'.val.take length.val)) :=
  allowed_of_replies (replies_of_good hlaw good isQuery isOut run) read

theorem Tables.allowed (hlaw : DnsResponderArena.MemoryLawful MI) {udp : Nat} {loads : Loads} {s s' : responder.Server M Z R B O S X}
    (held : Tables MI udp loads s) {on : responder.Transport} {query out out' : Slice U8} {ask : responder.Ask} {length : Usize} {q : Dns.Message}
    (isQuery : RustSlice query) (isOut : RustSlice out) (run : responder.resolve.Server.answer MI s on query out ask = ok (.Reply length, s', out'))
    (read : Dns.decodeLenient (wireOf query.val) = .ok q) :
    ∃ full reply, Allowed (authority (dataOf MI s) udp) (transportOf on) q full reply (wireOf (out'.val.take length.val)) := by
  obtain ⟨_, good, rfl⟩ := held.good
  exact allowed_of_good hlaw good isQuery.short isOut.short run read

/-- Whatever a program loaded, each reply comes from it, says nothing else, and is whole if it fits. -/
theorem engine_answers_from_loaded (hlaw : DnsResponderArena.MemoryLawful MI) : AnswersFromWhatWasLoaded (engine MI) := by
  intro _ _ _ _ given _ _ _ _ _ _ _ _ isQuery isOut run read
  have held := tables hlaw given
  obtain ⟨full, reply, allowed⟩ := held.allowed hlaw isQuery isOut run read
  exact ⟨_, full, reply, held.serves, allowed⟩

end DnsLoaded
