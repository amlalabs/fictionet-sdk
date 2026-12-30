import DnsEngine.Top.Loaded.Turn

/-! # `answer` returns for every query

With a buffer for every message `answer` returns and never lacks room (`contracts`). So it returns with every buffer (`answer_returns`), and so
does `answer_or_fail`, which sends a server failure when there is no room (`answer_or_fail_returns`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderWrites DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s : responder.Server M Z R B O S X}
  {query out : Slice U8}

theorem answer_returns (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) (on : responder.Transport) (ask : responder.Ask)
    (isQuery : query.length + 65600 ≤ Usize.max) (isOut : out.length + 65600 ≤ Usize.max) :
    ∃ outcome s' out', responder.resolve.Server.answer MI s on query out ask = ok (outcome, s', out') := by
  obtain ⟨long, -, enough, isLong⟩ := longer_buffer isOut
  obtain ⟨outcome, _, _, run, -, -, -, serves⟩ :=
    (DnsResponderLookupMeets.contracts MI hlaw).answer hlaw config s on query long ask good enough isLong isQuery
  obtain ⟨_, _, _, run, -⟩ := answer_elsewhere (other := out) (fun _ noRoom => by subst noRoom; exact serves (Slice.new _) 0) run
  exact ⟨_, _, _, run⟩

theorem answer_or_fail_returns (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) (ask : responder.Ask)
    (isQuery : query.length + 65600 ≤ Usize.max) (isOut : out.length + 65600 ≤ Usize.max) :
    ∃ outcome s' out', responder.resolve.Server.answer_or_fail MI s query out ask = ok (outcome, s', out') := by
  obtain ⟨outcome, s1, out1, answer⟩ := answer_returns hlaw good .Tcp ask isQuery isOut
  by_cases noRoom : ∃ length, outcome = .NoRoom length
  · obtain ⟨_, rfl⟩ := noRoom
    have writes := answer_writes hlaw (DnsResponderLookup.storeGood_rowsShort MI hlaw good) answer
    obtain ⟨q, _, reads⟩ := DnsResponderRead.read_events query isQuery (by simpa [wireOf] using (answered_query answer nofun).1)
    obtain ⟨_, _, _, _, error, -⟩ := error_short hlaw (DnsResponderUndecoded.store_ready MI _ _ (writes.frame.good good)) q .Tcp
      (query := query) (by omega) (rcode := responder.write.SERVFAIL) (by rw [DnsEffect.Responder.Write.SERVFAIL_val]; decide) (writes.length ▸ isOut)
    exact ⟨_, _, _, (answer_or_fail_effect ..).mpr (.failed answer reads.ok_eq error)⟩
  · exact ⟨_, _, _, (answer_or_fail_effect ..).mpr (.answered answer fun length is => noRoom ⟨length, is⟩)⟩

end DnsLoaded
