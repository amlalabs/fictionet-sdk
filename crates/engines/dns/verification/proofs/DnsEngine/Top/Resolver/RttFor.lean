import FictionetEngineDns
import DnsEngine.Effect.Rtt.IsFor
import DnsEngine.Lemmas.Resolver.Endpoint

/-! # Which pair an RTT cache row is for, against `rfc/dns` -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses
open DnsEngineNotation

namespace DnsEngineRetry

/-- RFC 1035 7.2: an RTT cache row is for a source and a server exactly when the row's local
address is the source's and its remote endpoint is the server. The source's port plays no part,
since each query leaves from a port of its own (RFC 5452 9.2). -/
theorem rtt_is_for_rfc (row : Rtt) (source remote : Endpoint) :
    ∃ r, Rtt.is_for row source remote = ok r ∧
      (r = true ↔ epOf(row.local).addr = epOf(source).addr ∧ epOf(row.remote) = epOf(remote)) := by
  refine ⟨_, DnsEffect.Lib.rtt_is_for_eq row source remote, ?_⟩
  rw [DnsEngineConfig.address_inj, DnsEngineConfig.endpoint_inj]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

end DnsEngineRetry
