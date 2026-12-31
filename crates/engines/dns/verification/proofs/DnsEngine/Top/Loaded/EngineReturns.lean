import DnsEngine.Effect.Responder.Resolve.AnswerAndQuestion
import DnsEngine.Top.Loaded.Returns
import DnsEngine.Top.Loaded.ServeReturns
import DnsEngine.Top.Loaded.Short

/-! # The server that runs returns from every query

Whatever calls a program made, the tables of the server are in order (`reached_good`). From such a server `answer` and `serve` return
(`engine_returns`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

theorem reached_good (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X} (reached : Reached (engine MI) s) :
    ∃ config, StoreGood MI config s := by
  have short {config} {s : responder.Server M Z R B O S X} := DnsResponderLookup.storeGood_rowsShort MI hlaw (config := config) (s := s)
  induction reached with
  | made made => obtain ⟨_, _, _, run, -⟩ := made; exact ⟨_, built_good MI _ _ _ run⟩
  | zone _ origin call before => exact before.imp fun _ good => (add_zone_out MI hlaw good origin.choose_spec call).good
  | record _ owner call before => exact before.imp fun _ good => add_record_good MI hlaw good _ _ owner _ call
  | blocked _ isName call before => exact before.imp fun _ good => block_good MI hlaw good _ isName _ call
  | answered _ call before => exact before.imp fun _ good => (DnsResponderWrites.answer_writes hlaw (short good) call).frame.good good
  | truncated _ call before => exact before.imp fun _ good => (DnsResponderWrites.truncated_writes hlaw (short good) call).frame.good good
  | served _ call before => exact before.imp fun _ good => (DnsResponderWrites.serve_frame hlaw (short good) call).good good

/-- The server that runs returns from every query, whatever its octets are and whatever a program did with the server before. -/
theorem engine_returns (hlaw : DnsResponderArena.MemoryLawful MI) : ReturnsFromEveryQuery (engine MI) where
  answer reached on _ _ ask isQuery isOut :=
    let ⟨_, good⟩ := reached_good hlaw reached
    let ⟨_, _, _, run⟩ := answer_returns hlaw good on ask isQuery.short isOut.short
    ⟨_, run⟩
  serve reached _ _ _ ask isStream _ isBuffer :=
    let ⟨_, good⟩ := reached_good hlaw reached
    let ⟨_, _, _, _, run⟩ := serve_returns hlaw good ask isStream.short isBuffer.short
    ⟨_, run⟩

/-- On every reachable server, logging the question returns the same outcome,
reply buffer and next server as `answer`. Thus a run may include any number
of these calls, including refusals and replies without room. -/
theorem answer_and_question_returns (hlaw : DnsResponderArena.MemoryLawful MI)
    {s : responder.Server M Z R B O S X} (reached : Reached (engine MI) s)
    (on : responder.Transport) {query out : Slice U8} (ask : responder.Ask)
    (isQuery : RustSlice query) (isOut : RustSlice out) :
    ∃ outcome question s' out',
      responder.resolve.Server.answer_and_question MI s on query out ask = ok ((outcome, question), s', out') ∧
      (engine MI).answer s on query out ask = ok (outcome, s', out') ∧ Reached (engine MI) s' := by
  obtain ⟨⟨outcome, s', out'⟩, run⟩ := (engine_returns hlaw).answer reached on ask isQuery isOut
  obtain ⟨question, logged⟩ := DnsEffect.Responder.Resolve.answer_and_question_agrees hlaw run
  exact ⟨outcome, question, s', out', logged, run, .answered reached run⟩

end DnsLoaded
