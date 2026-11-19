import DnsEngineRust.Step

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
  { work_limit := 1#u32, max_retained := 3#u64, max_lookups := 3#u32, udp_receive := 512#u16,
    udp_minimum := 2000#u32,
    no_history := 5000#u32, retry_limit := 1#u32, tcp_wait := 10000#u64, server_idle := 5000#u64,
    sources := Array.repeat 1#usize Endpoint.ZERO, source_count := 0#usize,
    excluded := Array.repeat 1#usize 0#u16, excluded_count := 0#usize,
    listeners := Array.repeat 1#usize Endpoint.ZERO, listener_count := 0#usize,
    unicast := Array.repeat 1#usize Address.ZERO, unicast_count := 0#usize,
    server_hold_ms := 5000#u64, held_max := 1024#u32 }

def demoCfg : DnsEngine.Config :=
  { workLimit := 1, maxRetained := 3, maxLookups := 3, udpReceive := 512, retryLimit := 1,
    listeners := [], sources := [],
    unicastAddresses := [] }

theorem demo_agrees : Agrees demoConfig demoCfg :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [demoConfig], by simp [demoConfig, demoCfg],
    by simp [demoConfig], by simp [demoConfig, demoCfg], by simp [demoConfig],
    by simp [demoConfig, demoCfg], by simp [demoConfig], by simp [demoConfig, demoCfg], rfl, rfl⟩

abbrev DemoEngine := Dns (Slice U8) 3#usize 1#usize 1#usize 3#usize 3#usize 1#usize 1#usize

theorem demo_accepts : Accepts 3#usize 1#usize 1#usize 3#usize 3#usize demoConfig := by
  unfold Accepts TablesValid demoConfig
  simp [clockLimit]

/-- The demo configuration is one an engine may be started with: no
listeners and no sources, so `Config.Valid` and `ReplySources` hold. -/
theorem demo_admitted : DnsEngine.Interface.Admitted demoCfg := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> simp [demoCfg, DnsEngine.Interface.ReplySources]

/-- `Dns::new` starts in the spec's `Initial` state (`new_initial`), with
`Agrees`, `Admitted` and `Accepts` all met. -/
theorem demo_start : ∃ st : DemoEngine,
    Dns.new (Slice U8) 3#usize 1#usize 1#usize 3#usize 3#usize demoConfig = ok (some st) ∧
      DnsEngine.Initial demoCfg {} ∧ Rel demoCfg st {} :=
  new_initial (B := Slice U8) demoConfig demoCfg demo_agrees demo_admitted demo_accepts

/-- A lookup for the root name with no server. -/
def noServers : Lookup 1#usize :=
  { handle := 7#u64,
    question := ⟨⟨1#u8, Array.repeat 255#usize 0#u8⟩, 1#u16, 1#u16⟩,
    servers := Array.repeat 1#usize Endpoint.ZERO, server_count := 0#usize,
    deadline := 1000#u64, tcp_first := false, edns := .Off }

theorem noServers_view : (lookupView noServers).servers = [] ∧ (lookupView noServers).handle = 7 := by
  refine ⟨?_, rfl⟩
  simp [lookupView, noServers]

theorem demo_run : ∃ (st0 st1 st2 : DemoEngine) (o : Output (Slice U8)),
    Dns.new (Slice U8) 3#usize 1#usize 1#usize 3#usize 3#usize demoConfig = ok (some st0) ∧
    Dns.step sliceOctets st0 (.Lookup noServers) = ok (none, st1) ∧
    Dns.step sliceOctets st1 .Drain = ok (some o, st2) ∧
    emitView demoCfg o = .result 7 (.failed .badRequest) := by
  obtain ⟨st0, hnew, _, h0⟩ := demo_start
  obtain ⟨o1, st1, s1, run1, t1, h1, r1⟩ :=
    step_refines h0 DnsEngine.Interface.Reachable.start (.Lookup noServers) trivial trivial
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
  obtain ⟨o2, st2, s2, run2, t2, _, _⟩ := step_refines h1 r1 .Drain trivial trivial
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

/-! ## An admitted lookup

A lookup of the root name with one valid server (an IPv4 address, port 53)
and a deadline in the future. The demo configuration has room for it:
`0 + 2 * 1 + 1 ≤ 3`. The spec must begin it, so the engine runs
`Slots::free`, `lookup::begin` and `Slots::take_free` on a real row. The
same handle again is a duplicate, and a connection loss runs
`lookup::lose_all` over the live row and keeps it. -/

def demoServer : Endpoint := { addr := Array.repeat 16#usize 10#u8, wide := false, port := 53#u16 }

def oneServer : Lookup 1#usize :=
  { handle := 7#u64, question := ⟨names.Name.ROOT, 1#u16, 1#u16⟩,
    servers := Array.repeat 1#usize demoServer, server_count := 1#usize,
    deadline := 1000#u64, tcp_first := false, edns := .Off }

theorem oneServer_servers : (lookupView oneServer).servers = [epView demoServer] := by
  simp [lookupView, oneServer, Array.repeat_val]

theorem oneServer_handle : (lookupView oneServer).handle = 7 := rfl

theorem oneServer_valid : DnsEngine.Lookup.Valid {} (lookupView oneServer) := by
  rw [lookup_valid_iff {} _ (by simp)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Dns.Name.Valid (nameView names.Name.ROOT)
    rw [nameView_root]
    simp [Dns.Name.Valid, Dns.Name.wireLength]
  · rw [oneServer_servers]; simp
  · rw [oneServer_servers]; simp
  · rw [oneServer_servers]
    intro e he
    rw [List.mem_singleton.mp he, epView_valid]
    simp [demoServer]
  · decide
  · decide

/-- The spec's only step from the start on `oneServer` begins it. -/
theorem demo_begin_forced : ∀ s i o t, DnsEngine.Transition demoCfg s i o t → s = {} →
    i = .lookup (lookupView oneServer) →
    o = none ∧ t = DnsEngine.beginLookup demoCfg {} (lookupView oneServer) := by
  intro s i o t ht hs hi
  cases ht <;> simp only [DnsEngine.Input.lookup.injEq, reduceCtorEq] at hi
  · subst hi hs; exact ⟨rfl, rfl⟩
  · rename_i hd _
    subst hi hs
    exact absurd hd (by show ¬ 1000 ≤ 0; omega)
  · rename_i hbad _ _
    subst hi hs; exact absurd oneServer_valid hbad
  · rename_i hdup
    subst hs; simp at hdup
  · rename_i _ hroom
    subst hs
    exact absurd (by unfold DnsEngine.LookupRoom DnsEngine.retainedCredits; decide) hroom

/-- Once `oneServer` is outstanding, the spec's only step on it again is
`duplicateHandle`. -/
theorem demo_duplicate_forced (s : DnsEngine.State) (hl : ∃ p ∈ s.lookups, p.request.handle = 7) :
    ∀ i o t, DnsEngine.Transition demoCfg s i o t → i = .lookup (lookupView oneServer) →
      o = none ∧ t = s := by
  obtain ⟨p, hp, hh⟩ := hl
  intro i o t ht hi
  cases ht <;> simp only [DnsEngine.Input.lookup.injEq, reduceCtorEq] at hi
  · rename_i hv _ _; subst hi; exact absurd hh (hv.2.2.2.2.2.2 p hp)
  · rename_i hv _ _; subst hi; exact absurd hh (hv.2.2.2.2.2.2 p hp)
  · rename_i _ hf _; subst hi; exact absurd hh (hf p hp)
  · exact ⟨rfl, rfl⟩
  · rename_i hf _; subst hi; exact absurd hh (hf p hp)

/-- The spec's only step on a connection loss is `loseConnection`. -/
theorem closed_forced : ∀ (s : DnsEngine.State) i o t, DnsEngine.Transition demoCfg s i o t →
    ∀ {key : Nat}, i = .closed key → o = none ∧ t = DnsEngine.loseConnection s key := by
  intro s i o t ht key hi
  cases ht <;> simp only [DnsEngine.Input.closed.injEq, reduceCtorEq] at hi
  subst hi; exact ⟨rfl, rfl⟩

theorem output_none {o : Option (Output (Slice U8))} {f : Output (Slice U8) → DnsEngine.Output} (h : o.map f = none) :
    o = none := by
  cases o with
  | none => rfl
  | some _ => simp at h

/-- The admitted run: the lookup begins in a real slot (`st1` holds one
lookup, the spec state holds `fresh`), the same handle again changes
nothing, and a connection loss keeps the row and its relation. -/
theorem demo_admit : ∃ (st0 st1 st2 st3 : DemoEngine) (s1 s3 : DnsEngine.State),
    Dns.new (Slice U8) 3#usize 1#usize 1#usize 3#usize 3#usize demoConfig = ok (some st0) ∧
    Dns.step sliceOctets st0 (.Lookup oneServer) = ok (none, st1) ∧
    s1 = DnsEngine.beginLookup demoCfg {} (lookupView oneServer) ∧
    s1.lookups = [fresh (lookupView oneServer) 0 1 512] ∧
    Rel demoCfg st1 s1 ∧ st1.lookups.count.val = 1 ∧
    Dns.step sliceOctets st1 (.Lookup oneServer) = ok (none, st2) ∧ Rel demoCfg st2 s1 ∧
    st2.lookups.count.val = 1 ∧
    Dns.step sliceOctets st2 (.Closed 5#u64) = ok (none, st3) ∧ Rel demoCfg st3 s3 ∧
    s3.lookups = s1.lookups ∧ st3.lookups.count.val = 1 := by
  obtain ⟨st0, hnew, _, h0⟩ := demo_start
  obtain ⟨o1, st1, s1, run1, t1, h1, r1⟩ :=
    step_refines h0 DnsEngine.Interface.Reachable.start (.Lookup oneServer) trivial trivial
  obtain ⟨ho1, hs1⟩ := demo_begin_forced _ _ _ _ t1 rfl rfl
  have ho1' := output_none ho1
  subst ho1'
  have hl1 : s1.lookups = [fresh (lookupView oneServer) 0 1 512] := by
    rw [hs1]; rfl
  have hc1 : st1.lookups.count.val = 1 := by rw [h1.lookups_length, hl1]; rfl
  obtain ⟨o2, st2, s2, run2, t2, h2, r2⟩ := step_refines h1 r1 (.Lookup oneServer) trivial trivial
  obtain ⟨ho2, hs2⟩ := demo_duplicate_forced s1 ⟨_, by rw [hl1]; exact List.mem_singleton_self _, rfl⟩
    _ _ _ t2 rfl
  have ho2' := output_none ho2
  subst ho2' hs2
  have hc2 : st2.lookups.count.val = 1 := by rw [h2.lookups_length, hl1]; rfl
  obtain ⟨o3, st3, s3, run3, t3, h3, _⟩ := step_refines h2 r2 (.Closed 5#u64) trivial trivial
  obtain ⟨ho3, hs3⟩ := closed_forced _ _ _ _ t3 rfl
  have ho3 := output_none ho3
  subst ho3
  have hl3 : s3.lookups = s2.lookups := by
    rw [hs3, hl1]
    simp [DnsEngine.loseConnection, hl1, fresh]
  have hc3 : st3.lookups.count.val = 1 := by rw [h3.lookups_length, hl3, hl1]; rfl
  exact ⟨st0, st1, st2, st3, s2, s3, hnew, run1, hs1, hl1, h1, hc1, run2, h2, hc2, run3, h3, hl3,
    hc3⟩

end DnsEngineRust

#print axioms DnsEngineRust.step_refines
#print axioms DnsEngineRust.new_starts
#print axioms DnsEngineRust.accepts_admitted
#print axioms DnsEngineRust.new_initial_of_accepts
#print axioms DnsEngineRust.accepts_admitted_exists
#print axioms DnsEngineRust.demo_run
#print axioms DnsEngineRust.lookup_room_spec
#print axioms DnsEngineRust.credit_room_spec
#print axioms DnsEngineRust.holds_spec
#print axioms DnsEngineRust.demo_admit
#print axioms DnsEngineRust.drain_query
