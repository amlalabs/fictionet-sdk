import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::server_fault`, the one place proofs read it

`server_fault` handles a reply with a server fault from server `server`:
the server is taken out of the lookup (`remove_server`); when the lookup
goes on (the lookup count is unchanged), the answered transmission is
consumed (`consume_attempt`). `server_fault_effect` states a run as
`ServerFaultRun`; it is the only proof that unfolds
`retry.Dns.server_fault`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Retry

variable {L S A C Q P X : Usize}

/-- What a run of `server_fault` did. -/
inductive ServerFaultRun (s : Dns L S A C Q P X) (at_ slot server : Usize) (route : Route)
    (id : U16) : Dns L S A C Q P X → Prop
  | ended {s1 : Dns L S A C Q P X}
      (remove : retry.Dns.remove_server s at_ slot server = ok s1)
      (gone : s1.lookups.count ≠ s.lookups.count) :
      ServerFaultRun s at_ slot server route id s1
  | kept {s1 s' : Dns L S A C Q P X}
      (remove : retry.Dns.remove_server s at_ slot server = ok s1)
      (stays : s1.lookups.count = s.lookups.count)
      (consume : retry.Dns.consume_attempt s1 slot route id = ok s') :
      ServerFaultRun s at_ slot server route id s'

private theorem server_fault_of_run {s s' : Dns L S A C Q P X} {at_ slot server : Usize}
    {route : Route} {id : U16} (run : ServerFaultRun s at_ slot server route id s') :
    retry.Dns.server_fault s at_ slot server route id = ok s' := by
  cases run with
  | ended remove gone =>
    unfold retry.Dns.server_fault
    simp only [remove, bind_ok, bind_tc_ok, gone, ↓reduceIte]
  | kept remove stays consume =>
    unfold retry.Dns.server_fault
    simp only [remove, bind_ok, bind_tc_ok, stays, ↓reduceIte, consume]

private theorem run_of_server_fault {s s' : Dns L S A C Q P X} {at_ slot server : Usize}
    {route : Route} {id : U16} (h : retry.Dns.server_fault s at_ slot server route id = ok s') :
    ServerFaultRun s at_ slot server route id s' := by
  unfold retry.Dns.server_fault at h
  obtain ⟨s1, remove, h⟩ := bind_ok_inv h
  by_cases stays : s1.lookups.count = s.lookups.count
  · simp only [stays, ↓reduceIte] at h
    exact .kept remove stays h
  · simp only [stays, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .ended remove stays

/-- The effect lemma of `Dns::server_fault`. -/
theorem server_fault_effect (s s' : Dns L S A C Q P X) (at_ slot server : Usize) (route : Route)
    (id : U16) :
    retry.Dns.server_fault s at_ slot server route id = ok s' ↔
      ServerFaultRun s at_ slot server route id s' :=
  ⟨run_of_server_fault, server_fault_of_run⟩

end DnsEffect.Retry
