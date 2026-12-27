module
public import Http1Engine.Effect.Http1.AbandonResponse
public import Http1Engine.Effect.Http1.Close
import all FictionetEngineHttp1.Groups.rules_Http1_transport_failed_loop
@[expose] public section

/-! # Effect lemma for `rules.Http1.transport_failed` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (queue_len_eq)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact run relation of `rules.Http1.transport_failed`. -/
structure TransportFailedRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) where
  s2 : Http1 B H K C HEAD LINES PENDING USER WIRE
  hab : rules.Http1.abandon_response aR aM cB hH kK cC s = ok s2
  q : fictionet_core.queue.Queue (Wire B) WIRE
  hloop : rules.Http1.transport_failed_loop s2.wire s2.wire.len = ok q
  hcl : rules.Http1.close aR aM cB hH kK cC
    { s2 with read := .Ended, wire := q, front := none, wire_octets := 0#usize,
              reading := { s2.reading with settled := true } } = ok s'

/-- Two-way effect lemma for `rules.Http1.transport_failed`. -/
theorem transport_failed_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.transport_failed aR aM cB hH kK cC s = ok s' ↔
      Nonempty (TransportFailedRun aR aM cB hH kK cC s s') := by
  unfold rules.Http1.transport_failed
  constructor
  · intro h
    ok_simp h
    obtain ⟨s2, hab, h⟩ := h
    obtain ⟨n, hn, h⟩ := h
    rw [queue_len_eq, Result.ok.injEq] at hn; subst hn
    obtain ⟨q, hloop, hcl⟩ := h
    exact ⟨{ s2 := s2, hab := hab, q := q, hloop := hloop, hcl := hcl }⟩
  · intro ⟨h⟩
    rw [h.hab, bind_ok, queue_len_eq, bind_ok, h.hloop, bind_ok, h.hcl]

theorem http1_transport_failed_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (htf : rules.Http1.transport_failed aR aM cB hH kK cC s = ok s') :
    ∃ s2 q, rules.Http1.abandon_response aR aM cB hH kK cC s = ok s2 ∧
      rules.Http1.close aR aM cB hH kK cC
        { s2 with read := .Ended, wire := q, front := none, wire_octets := 0#usize,
                  reading := { s2.reading with settled := true } } = ok s' := by
  obtain ⟨r⟩ := (transport_failed_iff aR aM cB hH kK cC s s').mp htf
  exact ⟨r.s2, r.q, r.hab, r.hcl⟩

end Http1EngineRuns
