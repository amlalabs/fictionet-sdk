import DnsEngine.Lemmas.Responder.Writes.Rcode
import DnsEngine.Top.Loaded.EngineReplies
import DnsEngine.Top.Loaded.Tables

/-! # What the RCODE of a reply says of the query

The RCODE that the client reads is the one of the reply that the call finishes. So it has its cause (`Cause`), and tells the kind of reply
(`Kind`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderFinish DnsResponderWrites

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s s' : responder.Server M Z R B O S X}

theorem reply_kind (hlaw : DnsResponderArena.MemoryLawful MI) (good : DnsResponderStore.StoreGood MI config s) {on : responder.Transport}
    {query out out' : Slice U8} {ask : responder.Ask} {length : Usize} (isQuery : RustSlice query) (isOut : RustSlice out)
    (run : (engine MI).answer s on query out ask = ok (.Reply length, s', out')) {p : Dns.Run.Responder} {q full reply : Dns.Message}
    (allowed : Allowed p (transportOf on) q full reply (wireOf (out'.val.take length.val))) :
    ∃ rp an ns glue extra, reply.rcode = rp.rcode.val ∧ Cause MI s on query rp.rcode.val ∧ Kind MI s query rp an ns glue extra := by
  cases reply_ends hlaw (DnsResponderLookupMeets.doneContent MI hlaw) good isQuery.short (query_of_reply run) run with
  | missing missing => cases DnsEffect.Lib.ok_inj (missing.symm.trans run)
  | replies sends cause kind =>
    obtain ⟨_, sent, -, -, chosen, fits, answers⟩ := sends.sendable.as_needed hlaw on
    obtain ⟨_, _, _, finish, said, -⟩ := answers isOut.short
    cases DnsEffect.Lib.ok_inj ((sends.run finish).symm.trans run)
    cases said with | whole wrote =>
    obtain ⟨_, -, -, -, -, encodes, -⟩ := allowed.cut
    rw [wrote.octets] at encodes
    exact ⟨_, _, _, _, _, (rcode_sent fits encodes).trans (rcode_chosen sends.sendable.rcode chosen), cause, kind⟩

end DnsLoaded
