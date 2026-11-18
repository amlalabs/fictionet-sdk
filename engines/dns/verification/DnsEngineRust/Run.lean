import DnsEngineRust.Refines

/-! # A concrete run meets the refinement's hypotheses

The engine `Dns<3, 1, 1, 3, 3>` with one unit of work per lookup and three
credits is built by the translated `Dns::new` (`demo_start`), so `Rel` holds
from the spec's start state, which is reachable by definition. A caller then
asks a lookup with no server, and drains. Every input here is one the
layers below can supply (`InputBelow` is `True` for both). `step_refines`
then forces the translated engine's answer: the drain returns the failure
`badRequest` for handle 7 (`demo_run`). Nothing here evaluates the
translated code by hand; the result follows from the refinement. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

namespace DnsEngineRust

def demoConfig : Config 1#usize 1#usize :=
  { work_limit := 1#u32, max_retained := 3#u64, udp_receive := 512#u16, udp_minimum := 2000#u32,
    no_history := 5000#u32, retry_limit := 1#u32, tcp_wait := 10000#u64, server_idle := 5000#u64,
    sources := Array.repeat 1#usize Endpoint.ZERO, source_count := 0#usize,
    excluded := Array.repeat 1#usize 0#u16, excluded_count := 0#usize }

def demoCfg : DnsEngine.Config :=
  { workLimit := 1, maxRetained := 3, udpReceive := 512, retryLimit := 1, listeners := [], sources := [],
    unicastAddresses := [] }

theorem demo_agrees : Agrees demoConfig demoCfg :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [demoConfig], by simp [demoConfig, demoCfg],
    by simp [demoConfig], by simp [demoConfig, demoCfg]⟩

abbrev DemoEngine := Dns 3#usize 1#usize 1#usize 3#usize 3#usize 1#usize 1#usize

theorem demo_accepts : Accepts 3#usize 1#usize 1#usize 3#usize 3#usize demoConfig := by
  unfold Accepts demoConfig
  simp [clockLimit]

theorem demo_start : ∃ st : DemoEngine,
    Dns.new 3#usize 1#usize 1#usize 3#usize 3#usize demoConfig = ok (some st) ∧
      Rel demoCfg st {} := by
  obtain ⟨r, hr, hm⟩ := new_starts (L := 3#usize) (S := 1#usize) (A := 1#usize) (C := 3#usize)
    (Q := 3#usize) (P := 1#usize) (X := 1#usize) demoConfig
  cases r with
  | none => exact absurd demo_accepts hm
  | some st => exact ⟨st, hr, hm.2 _ demo_agrees⟩

/-- A lookup for the root name with no server. -/
def noServers : Lookup 1#usize :=
  { handle := 7#u64,
    question := ⟨⟨1#u8, Array.repeat 255#usize 0#u8⟩, 1#u16, 1#u16⟩,
    servers := Array.repeat 1#usize Endpoint.ZERO, server_count := 0#usize,
    deadline := 1000#u64, tcp_first := false, edns := .Off }

theorem noServers_view : (lookupView noServers).servers = [] ∧ (lookupView noServers).handle = 7 := by
  refine ⟨?_, rfl⟩
  simp [lookupView, noServers]

theorem demo_run : ∃ (st0 st1 st2 : DemoEngine) (o : Output),
    Dns.new 3#usize 1#usize 1#usize 3#usize 3#usize demoConfig = ok (some st0) ∧
    Dns.step st0 (.Lookup noServers) = ok (none, st1) ∧
    Dns.step st1 .Drain = ok (some o, st2) ∧
    outView st2.lookups.rows o = .result 7 (.failed .badRequest) := by
  obtain ⟨st0, hnew, h0⟩ := demo_start
  obtain ⟨o1, st1, s1, run1, t1, h1, r1⟩ :=
    step_refines h0 DnsEngine.Interface.Reachable.start (.Lookup noServers) trivial
  have hv := noServers_view
  -- The only transition the spec allows from the start on this lookup is
  -- `badLookup`: it has no server, no handle is in use, and there is room.
  have key : ∀ s i o t, DnsEngine.Transition demoCfg s i o t → s = {} →
      i = .lookup (lookupView noServers) →
      o = none ∧ t = DnsEngine.enqueue {} (.result 7 (.failed .badRequest)) := by
    intro s i o t ht hs hi
    cases ht <;> simp only [DnsEngine.Input.lookup.injEq, reduceCtorEq] at hi
    · rename_i l hvalid _ _
      subst hi; exact absurd hvalid.2.1 (by rw [hv.1]; simp)
    · rename_i l hvalid _ _
      subst hi; exact absurd hvalid.2.1 (by rw [hv.1]; simp)
    · rename_i l _ _ _
      subst hi hs; exact ⟨rfl, by rw [hv.2]⟩
    · rename_i l hdup
      subst hs; simp at hdup
    · rename_i l _ hroom
      subst hs
      exact absurd (by unfold DnsEngine.LookupRoom DnsEngine.retainedCredits; decide) hroom
  have hs1 := key _ _ _ _ t1 rfl rfl
  have ho1 : o1 = none := by
    cases o1 with
    | none => rfl
    | some x => simp at hs1
  subst ho1
  obtain ⟨o2, st2, s2, run2, t2, _, _⟩ := step_refines h1 r1 .Drain trivial
  have key2 : ∀ s i o t, DnsEngine.Transition demoCfg s i o t → s = s1 → i = .drain →
      o = some (.result 7 (.failed .badRequest)) := by
    intro s i o t ht hs hi
    cases ht <;> simp only [reduceCtorEq] at hi
    · rename_i o' rest hout
      subst hs
      rw [hs1.2] at hout
      simp [DnsEngine.enqueue] at hout
      rw [hout.1]
    · rename_i hout
      subst hs
      rw [hs1.2] at hout
      simp [DnsEngine.enqueue] at hout
  have ho2 := key2 _ _ _ _ t2 rfl rfl
  cases o2 with
  | none => simp at ho2
  | some x =>
    refine ⟨st0, st1, st2, x, hnew, run1, run2, ?_⟩
    simpa using ho2

end DnsEngineRust

#print axioms DnsEngineRust.step_refines
#print axioms DnsEngineRust.new_starts
#print axioms DnsEngineRust.demo_run
#print axioms DnsEngineRust.lookup_room_spec
#print axioms DnsEngineRust.credit_room_spec
#print axioms DnsEngineRust.holds_spec
