import DnsEngineRust.Witness
import DnsPortTrace

/-! # A run from `Dns::new` where a draw's source port is taken

RFC 5452 section 9.2: concurrent UDP lookups use different source ports
(`FreshAttempt`). The engine is `Dns<2, 1, 128, 1024, 1024, 1, 1>` with
`portEngineConfig`, which agrees with `DnsPortTrace.portConfig` (room for
two lookups at once). Every step goes through `step_refines`, and each spec
state is forced by inverting the spec (`DnsPortTrace`):

1. `Lookup` 7, `Entropy 4660/50001`, `Tick 0`, `Drain`: lookup 7 is sent
   from port 50001 with a retry delay `d` of 7500 to 10000 ms.
2. `Lookup` 8 for the same name, and `Entropy 4661/50001`.
3. `Tick 0`: lookup 7 is not due; every send of lookup 8 with this draw
   would reuse port 50001, which lookup 7's transmission holds, so the
   draw is used up unsent (`discardDraw`). Nothing is queued and the
   engine holds no draw.
4. `Entropy 4662/50002`, `Tick 0`, `Drain`: lookup 8 is sent from port
   50002 with ID 4662. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns
open DnsEngine.Satisfiable (lookupReq lookupReq_valid pending0 afterEntropy drawId drawPort drawId2
  drawPort2 drawId3 sentAttempt afterSend afterSend_output afterDrain queryRoute upstream
  wwwQuestion extraLookup tick_inv service_one_inv answerAll_nil_inv drain_inv lookup_inv
  entropy_inv serviceOne_send_inv)
open DnsEngine.PortTrace

set_option linter.unusedSimpArgs false

namespace DnsEngineRust.PortRun

open DnsEngineRust.Witness

/-- `config` with 1024 retained credits. -/
def portEngineConfig : Config 2#usize 1#usize := { config with max_retained := 1024#u64 }

abbrev PEngine := Dns (Slice U8) 2#usize 1#usize 128#usize 1024#usize 1024#usize 2#usize 1#usize

abbrev PReach := DnsEngine.Interface.Reachable portConfig

theorem port_agrees : Agrees portEngineConfig portConfig := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [portEngineConfig, config], ?_,
    by simp [portEngineConfig, config], ?_, by simp [portEngineConfig, config], ?_,
    by simp [portEngineConfig, config], ?_, rfl, rfl⟩
  · simp [portEngineConfig, config, Array.repeat_val, clientEp_view]; rfl
  · simp [portEngineConfig, config, Array.repeat_val]; rfl
  · simp [portEngineConfig, config, Array.repeat_val, serverEp_view]; rfl
  · simp only [portEngineConfig, config, Array.from_val]
    simp [addressView, serverA, clientA, ip4, width]
    rfl

theorem port_accepts :
    Accepts 2#usize 1#usize 128#usize 1024#usize 1024#usize portEngineConfig := by
  unfold Accepts TablesValid portEngineConfig config
  simp [clockLimit, Array.repeat_val, clientEp, serverEp]
  right
  rfl

/-- Lookup 8: `www.ex.` A IN at `192.0.2.99:53` over UDP, within 30 seconds. -/
def requestB : Lookup 1#usize := { request with handle := 8#u64 }

theorem requestB_view : lookupView requestB = extraLookup := by
  simp only [requestB, request, lookupView, Array.repeat_val, questionView, wwwName_view, ednsView]
  simp [upstreamEp_view]
  rfl

/-- The run. -/
theorem port_run : ∃ (st0 st1 st2 st3 st4 st5 st6 st7 st8 st9 st10 : PEngine) (d d' : Nat)
    (r1 : Route) (id1 : U16) (q1 : Question) (opt1 : Option U16)
    (r2 : Route) (id2 : U16) (q2 : Question) (opt2 : Option U16),
    Dns.new (Slice U8) 2#usize 1#usize 128#usize 1024#usize 1024#usize portEngineConfig = ok (some st0) ∧
    Dns.step sliceOctets st0 (.Lookup request) = ok (none, st1) ∧
    Dns.step sliceOctets st1 (.Entropy 4660#u16 50001#u16) = ok (none, st2) ∧
    Dns.step sliceOctets st2 (.Tick 0#u64) = ok (none, st3) ∧ 7500 ≤ d ∧ d ≤ 10000 ∧
    Dns.step sliceOctets st3 .Drain = ok (some (.Query r1 id1 q1 opt1), st4) ∧
      routeView r1 = queryRoute ∧ fin16 id1 = drawId ∧ questionView q1 = wwwQuestion ∧
      opt1 = none ∧ emitView (B := Slice U8) portConfig (.Query r1 id1 q1 opt1) = DnsEngine.Satisfiable.queryOut ∧
      Rel portConfig st4 (afterDrain d) ∧
    Dns.step sliceOctets st4 (.Lookup requestB) = ok (none, st5) ∧ Rel portConfig st5 (bothBegun d) ∧
    Dns.step sliceOctets st5 (.Entropy 4661#u16 50001#u16) = ok (none, st6) ∧
      Rel portConfig st6 (bothDrawn d drawId2 drawPort) ∧
    Dns.step sliceOctets st6 (.Tick 0#u64) = ok (none, st7) ∧ Rel portConfig st7 (bothBegun d) ∧
      st7.draw = none ∧ (live st7.lookups).length = 2 ∧
    Dns.step sliceOctets st7 (.Entropy 4662#u16 50002#u16) = ok (none, st8) ∧
    Dns.step sliceOctets st8 (.Tick 0#u64) = ok (none, st9) ∧ 7500 ≤ d' ∧ d' ≤ 10000 ∧
      Rel portConfig st9 (bothSent d d') ∧
    Dns.step sliceOctets st9 .Drain = ok (some (.Query r2 id2 q2 opt2), st10) ∧
      Rel portConfig st10 { bothSent d d' with output := [] } ∧
      PReach { bothSent d d' with output := [] } ∧
    routeView r2 = secondAttempt.route ∧ fin16 id2 = drawId3 ∧ questionView q2 = wwwQuestion ∧
      opt2 = none ∧ emitView (B := Slice U8) portConfig (.Query r2 id2 q2 opt2) = secondOut := by
  obtain ⟨st0, hnew, _, h0⟩ := new_initial (B := Slice U8) (L := 2#usize) (S := 1#usize) (A := 128#usize)
    (C := 1024#usize) (Q := 1024#usize) portEngineConfig portConfig port_agrees portConfig_admitted
    port_accepts
  -- Lookup 7.
  obtain ⟨o1, st1, s1, run1, t1, h1, r1⟩ :=
    step_refines h0 DnsEngine.Interface.Reachable.start (.Lookup request) trivial trivial
  rw [show inputView (.Lookup request : Input (Slice U8) 1#usize) = .lookup lookupReq by
    simp only [inputView, request_view]] at t1
  obtain ⟨ho1, hs1⟩ := lookup_inv lookupReq_valid (by decide) (by decide) t1
  rw [show DnsEngine.beginLookup portConfig {} lookupReq = { lookups := [pending0] } by decide] at hs1
  subst hs1
  have ho1 := output_none ho1
  subst ho1
  -- Its draw.
  obtain ⟨o2, st2, s2, run2, t2, h2, r2⟩ := step_refines h1 r1 (.Entropy 4660#u16 50001#u16) rfl trivial
  rw [show inputView (.Entropy 4660#u16 50001#u16 : Input (Slice U8) 1#usize) = .entropy drawId drawPort
    from rfl] at t2
  obtain ⟨ho2, hs2⟩ := entropy_inv t2
  have hs2' : s2 = afterEntropy := by rw [hs2]; decide
  subst hs2'
  have ho2 := output_none ho2
  subst ho2
  -- Tick 0: lookup 7 is sent from port 50001.
  obtain ⟨o3, st3, s3, run3, t3, h3, r3⟩ :=
    step_refines h2 r2 (.Tick 0#u64) trivial (show 0 + 0 < clockLimit by decide)
  rw [show inputView (.Tick 0#u64 : Input (Slice U8) 1#usize) = .tick 0 from rfl] at t3
  obtain ⟨ho3, d, hd1, hd2, hs3⟩ :
      o3.map (emitView portConfig) = none ∧ ∃ d, 7500 ≤ d ∧ d ≤ 10000 ∧ s3 = afterSend d := by
    obtain ⟨ho, mid, final, hs, ha, rfl⟩ := tick_inv t3
    rw [show DnsEngine.advance portConfig afterEntropy 0 = afterEntropy by decide] at hs
    obtain ⟨e, a, d, hallowed, rfl⟩ := serviceOne_send_inv (List.mem_singleton.mpr rfl)
      (by decide) rfl (by decide) ⟨_, _, _, first_allowed⟩ (service_one_inv hs)
    obtain ⟨rfl, rfl⟩ := first_forced hallowed
    obtain ⟨hd1, hd2⟩ := first_delay hallowed
    rw [answerAll_nil_inv (s := afterSend d) rfl ha]
    exact ⟨ho, d, hd1, hd2, rfl⟩
  subst hs3
  have ho3 := output_none ho3
  subst ho3
  -- Drain: lookup 7's query.
  obtain ⟨o4, st4, s4, run4, t4, h4, r4⟩ := step_refines h3 r3 .Drain trivial trivial
  obtain ⟨ho4, hs4⟩ := drain_inv (afterSend_output d) t4
  have hs4' : s4 = afterDrain d := hs4
  subst hs4'
  obtain ⟨r1', id1, q1, opt1, rfl, hr1, hid1, hq1, hopt1, he1⟩ : ∃ r id q opt,
      o4 = some (.Query r id q opt) ∧ routeView r = queryRoute ∧ fin16 id = drawId ∧
      questionView q = wwwQuestion ∧ opt = none ∧
      emitView (B := Slice U8) portConfig (.Query r id q opt) = DnsEngine.Satisfiable.queryOut := by
    cases o4 with
    | none => simp at ho4
    | some x =>
      simp only [Option.map_some, Option.some.injEq] at ho4
      cases x with
      | Query r id q opt =>
        have hq := ho4
        simp only [emitView, DnsEngine.Satisfiable.queryOut, DnsEngine.Output.query.injEq] at hq
        obtain ⟨hr, hm⟩ := hq
        have hid := congrArg (fun m : Dns.Message => m.header.id) hm
        have hques := congrArg (fun m : Dns.Message => m.question) hm
        have hadd := congrArg (fun m : Dns.Message => m.additional) hm
        simp only [DnsEngine.queryMessage, sentAttempt] at hid hques hadd
        have hopt : opt = none := by
          cases opt with
          | none => rfl
          | some v => simp [optView] at hadd
        simp only [List.cons.injEq, and_true] at hques
        exact ⟨r, id, q, opt, rfl, hr, hid, hques, hopt, ho4⟩
      | Connect l r => simp [emitView, DnsEngine.Satisfiable.queryOut] at ho4
      | Close k => simp [emitView, DnsEngine.Satisfiable.queryOut] at ho4
      | Failed h w => simp [emitView, DnsEngine.Satisfiable.queryOut] at ho4
      | Respond rr oo => cases oo <;> simp [DnsEngine.serverOutput, emitView, DnsEngine.Satisfiable.queryOut, respondView, DnsEngine.malformedOutput] at ho4
  -- Lookup 8 for the same name, while lookup 7 is in flight.
  obtain ⟨o5, st5, s5, run5, t5, h5, r5⟩ := step_refines h4 r4 (.Lookup requestB) trivial trivial
  rw [show inputView (.Lookup requestB : Input (Slice U8) 1#usize) = .lookup extraLookup by
    simp only [inputView, requestB_view]] at t5
  obtain ⟨ho5, hs5⟩ := lookup_inv (extra_valid d) (show (0 : Nat) < 30000 by decide) (extra_room d) t5
  rw [extra_begin] at hs5
  subst hs5
  have ho5 := output_none ho5
  subst ho5
  -- Its draw names port 50001.
  obtain ⟨o6, st6, s6, run6, t6, h6, r6⟩ := step_refines h5 r5 (.Entropy 4661#u16 50001#u16) rfl trivial
  rw [show inputView (.Entropy 4661#u16 50001#u16 : Input (Slice U8) 1#usize) = .entropy drawId2 drawPort
    from rfl] at t6
  obtain ⟨ho6, hs6⟩ := entropy_inv t6
  have hs6' : s6 = bothDrawn d drawId2 drawPort := hs6
  subst hs6'
  have ho6 := output_none ho6
  subst ho6
  -- Tick 0: the port is taken, so the draw is used up unsent.
  have hpos : 0 < d := by omega
  obtain ⟨o7, st7, s7, run7, t7, h7, r7⟩ :=
    step_refines h6 r6 (.Tick 0#u64) trivial (show 0 + 0 < clockLimit by decide)
  rw [show inputView (.Tick 0#u64 : Input (Slice U8) 1#usize) = .tick 0 from rfl] at t7
  obtain ⟨ho7, hs7⟩ := taken_tick hpos t7
  subst hs7
  have ho7 := output_none ho7
  subst ho7
  have hdraw7 : st7.draw = none := by
    have hd := h7.draws
    cases hw : st7.draw with
    | none => rfl
    | some w => rw [hw] at hd; simp [bothBegun] at hd
  have hlen7 : (live st7.lookups).length = 2 := by
    rw [← List.length_map (f := pendView), ← h7.lookups]
    rfl
  -- The next draw, from port 50002.
  obtain ⟨o8, st8, s8, run8, t8, h8, r8⟩ := step_refines h7 r7 (.Entropy 4662#u16 50002#u16) rfl trivial
  rw [show inputView (.Entropy 4662#u16 50002#u16 : Input (Slice U8) 1#usize) = .entropy drawId3 drawPort2
    from rfl] at t8
  obtain ⟨ho8, hs8⟩ := entropy_inv t8
  have hs8' : s8 = bothDrawn d drawId3 drawPort2 := hs8
  subst hs8'
  have ho8 := output_none ho8
  subst ho8
  -- Tick 0: lookup 8 is sent from port 50002.
  obtain ⟨o9, st9, s9, run9, t9, h9, r9⟩ :=
    step_refines h8 r8 (.Tick 0#u64) trivial (show 0 + 0 < clockLimit by decide)
  rw [show inputView (.Tick 0#u64 : Input (Slice U8) 1#usize) = .tick 0 from rfl] at t9
  obtain ⟨ho9, d', hd1', hd2', hs9⟩ := second_tick hpos t9
  subst hs9
  have ho9 := output_none ho9
  subst ho9
  -- Drain: lookup 8's query.
  obtain ⟨o10, st10, s10, run10, t10, h10, r10⟩ := step_refines h9 r9 .Drain trivial trivial
  obtain ⟨ho10, hs10⟩ := drain_inv (x := secondOut) (rest := []) rfl t10
  subst hs10
  cases o10 with
  | none => simp at ho10
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at ho10
    cases x with
    | Query r id q opt =>
      have hq := ho10
      simp only [emitView, secondOut, DnsEngine.Output.query.injEq] at hq
      obtain ⟨hr', hm⟩ := hq
      have hid := congrArg (fun m : Dns.Message => m.header.id) hm
      have hques := congrArg (fun m : Dns.Message => m.question) hm
      have hadd := congrArg (fun m : Dns.Message => m.additional) hm
      simp only [DnsEngine.queryMessage, secondAttempt, attemptB] at hid hques hadd
      have hopt : opt = none := by
        cases opt with
        | none => rfl
        | some v => simp [optView] at hadd
      simp only [List.cons.injEq, and_true] at hques
      exact ⟨st0, st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, d, d', r1', id1, q1, opt1, r, id,
        q, opt, hnew, run1, run2, run3, hd1, hd2, run4, hr1, hid1, hq1, hopt1, he1, h4, run5, h5,
        run6, h6, run7, h7, hdraw7, hlen7, run8, run9, hd1', hd2', h9, run10, h10, r10, hr', hid, hques, hopt, ho10⟩
    | Connect l r => simp [emitView, secondOut] at ho10
    | Close k => simp [emitView, secondOut] at ho10
    | Failed h w => simp [emitView, secondOut] at ho10
    | Respond rr oo => cases oo <;> simp [DnsEngine.serverOutput, emitView, secondOut, respondView, DnsEngine.malformedOutput] at ho10

end DnsEngineRust.PortRun

#print axioms DnsEngineRust.PortRun.port_run
