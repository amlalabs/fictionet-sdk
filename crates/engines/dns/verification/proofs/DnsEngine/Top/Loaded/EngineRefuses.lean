import DnsEngine.Top.Loaded.FromLoads
import DnsEngine.Top.Loaded.HasRoom
import DnsEngine.Top.Loaded.Refuses
import DnsEngine.Top.Loaded.ReplyKind

/-! # The server that runs refuses what it does not give

The reply to a standard query with one question says so (`Kind.asked`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderWrites

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

theorem isBlocked_iff {loads : Loads} {qn : Dns.Question} : IsBlocked loads qn ↔ Blocks (loads.blocked.map nameOf) qn :=
  ⟨fun ⟨transfer, rclass, blocked⟩ => ⟨mt Or.symm transfer, rclass, by simpa using blocked⟩,
    fun ⟨transfer, rclass, below⟩ => ⟨mt Or.symm transfer, rclass, by simpa using below⟩⟩

/-- Whatever a program loaded, a query for what the server does not give is refused, or gets NXDOMAIN if its name is blocked. -/
theorem engine_refuses_what_it_does_not_give (hlaw : DnsResponderArena.MemoryLawful MI) : RefusesWhatItDoesNotGive (engine MI) := by
  intro limits udp loads s given on query out out' ask length s' q qn isQuery isOut run read standard version one notGiven
  have held := tables hlaw given
  obtain ⟨full, reply, allowed⟩ := held.allowed hlaw isQuery isOut run read
  obtain ⟨_, good, -⟩ := held.good
  obtain ⟨_, _, _, _, _, isCode, -, kind⟩ := reply_kind hlaw good isQuery isOut run allowed
  refine ⟨_, full, reply, held.serves, allowed, ?_⟩
  rw [isCode, isBlocked_iff, ← held.blocked]
  cases kind with
  | form _ bad =>
    obtain ⟨_, -, -, -, ⟨qr, -⟩, -⟩ := allowed.cut
    exact (bad ⟨read, qr, one, standard, version⟩).elim
  | asked asks refusal =>
    cases read.symm.trans asks.read
    cases one.symm.trans asks.one
    have refusal := refusal (held.refuses notGiven)
    exact ⟨refusal.missing, refusal.refused⟩

end DnsLoaded
