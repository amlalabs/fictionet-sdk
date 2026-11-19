import DnsEngineRust.Closing
import DnsEngineRust.MalformedRun

/-! # A run of the closing engine that sends

`Runs` and `rust_refines` speak of `rustEngine`, the `Interface.Engine`
built from the translated `Dns::new` and `Dns::step`. This file runs that
engine itself, from its start, under `creditConfig` with the Rust
configuration `Witness.config`: `lookup` (`www.ex.` A IN at
`192.0.2.99:53`), `entropy` (ID 4660, port 50001), `tick 0`, `drain`.
Every input is covered and fits, so every state is in `Runs`; the drain's
output is the spec's query for the lookup with the draw's ID and port, and
the states the engine shows are the spec states `DnsSpecTrace` reaches
(`afterSend d`, `afterDrain d`). So the run hypothesis of `rust_refines` is
met by a run that sends. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns
open DnsEngine.Satisfiable (creditConfig creditConfig_admitted lookupReq lookupReq_valid pending0
  afterEntropy drawId drawPort sentAttempt sentAttempt_allowed afterSend afterSend_output afterDrain
  upstream wwwQuestion www tick_inv service_one_inv answerAll_nil_inv drain_inv lookup_inv
  entropy_inv serviceOne_send_inv sendAllowed_forced sentAttempt_delay queryOut)

set_option linter.unusedSimpArgs false

namespace DnsEngineRust.Witness

/-- The configuration map: every spec configuration is run with `config`. -/
def c0 : DnsEngine.Config → Config 2#usize 1#usize := fun _ => config

/-- The closing engine with the witness sizes. -/
noncomputable abbrev E := rustEngine 2#usize 1#usize 128#usize 257#usize 257#usize c0

theorem fits0 : Fits 2#usize 1#usize 128#usize 257#usize 257#usize c0 creditConfig :=
  ⟨config_agrees, config_accepts⟩

theorem lookupReq_fits : InputFits (1#usize).val {} (.lookup lookupReq) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro e he
  simp only [DnsEngine.Satisfiable.lookupReq, List.mem_singleton] at he
  subst he
  left; decide

/-- One step of the closing engine from a run state: the next state is in
`Runs`, related, reachable, and the step is a spec transition. -/
theorem engine_step {st : Option (DnsEngine.Config × WEngine)} (hrun : Runs 2#usize 1#usize 128#usize 257#usize 257#usize c0 creditConfig st)
    (i : DnsEngine.Input) (hb : DnsEngine.Interface.InputBelow creditConfig (E.view st) i)
    (hc : Covered i) (hf : InputFits (1#usize).val (E.view st) i) :
    Runs 2#usize 1#usize 128#usize 257#usize 257#usize c0 creditConfig (E.step st i).2 ∧
      DnsEngine.Transition creditConfig (E.view st) i (E.step st i).1 (E.view (E.step st i).2) :=
  ⟨.step st i hrun hb hc hf, rust_refines creditConfig_admitted fits0 st i hrun hb hc hf⟩

/-- The run: `lookup`, `entropy`, `tick 0`, `drain` through the closing
engine. Each state is in `Runs`; the outputs are none, none, none and the
query for the lookup with the draw's ID and port. -/
theorem engine_send_run : ∃ (st1 st2 st3 st4 : Option (DnsEngine.Config × WEngine)) (d : Nat),
    st1 = (E.step (E.start creditConfig) (.lookup lookupReq)).2 ∧
      (E.step (E.start creditConfig) (.lookup lookupReq)).1 = none ∧
      E.view st1 = { lookups := [pending0] } ∧
    st2 = (E.step st1 (.entropy drawId drawPort)).2 ∧ (E.step st1 (.entropy drawId drawPort)).1 = none ∧
      E.view st2 = afterEntropy ∧
    st3 = (E.step st2 (.tick 0)).2 ∧ (E.step st2 (.tick 0)).1 = none ∧ E.view st3 = afterSend d ∧
      d ≤ 10000 ∧
    st4 = (E.step st3 .drain).2 ∧ (E.step st3 .drain).1 = some queryOut ∧ E.view st4 = afterDrain d ∧
    Runs 2#usize 1#usize 128#usize 257#usize 257#usize c0 creditConfig st4 := by
  have r0 := Runs.start (L := 2#usize) (S := 1#usize) (A := 128#usize) (C := 257#usize)
    (Q := 257#usize) (c := c0) (cfg := creditConfig)
  have hv0 : E.view (E.start creditConfig) = {} := (rust_start creditConfig_admitted fits0).2.2
  -- Lookup.
  obtain ⟨r1, t1⟩ := engine_step r0 (.lookup lookupReq) trivial trivial (by rw [hv0]; exact lookupReq_fits)
  rw [hv0] at t1
  obtain ⟨ho1, hs1⟩ := lookup_inv lookupReq_valid (by decide) (by decide) t1
  rw [show DnsEngine.beginLookup creditConfig {} lookupReq = { lookups := [pending0] } by decide] at hs1
  set st1 := (E.step (E.start creditConfig) (.lookup lookupReq)).2
  -- Entropy.
  obtain ⟨r2, t2⟩ := engine_step r1 (.entropy drawId drawPort) (by rw [hs1]; rfl) trivial trivial
  rw [hs1] at t2
  obtain ⟨ho2, hs2⟩ := entropy_inv t2
  rw [show ({ ({ lookups := [pending0] } : DnsEngine.State) with
      draws := ([] : List (Fin (2^16) × Fin (2^16))) ++ [(drawId, drawPort)] } : DnsEngine.State) =
      afterEntropy by decide] at hs2
  set st2 := (E.step st1 (.entropy drawId drawPort)).2
  -- Tick 0: the one allowed send.
  obtain ⟨r3, t3⟩ := engine_step r2 (.tick 0) (by rw [hs2]; trivial) trivial
    (by rw [hs2]; show 0 + 0 < clockLimit; decide)
  rw [hs2] at t3
  have hsend : DnsEngine.SendAllowed creditConfig afterEntropy pending0 upstream sentAttempt 7500 :=
    sentAttempt_allowed
  obtain ⟨ho3, d, hd, hs3⟩ : (E.step st2 (.tick 0)).1 = none ∧ ∃ d, d ≤ 10000 ∧
      E.view (E.step st2 (.tick 0)).2 = afterSend d := by
    obtain ⟨ho, mid, final, hs, ha, hfinal⟩ := tick_inv t3
    rw [show DnsEngine.advance creditConfig afterEntropy 0 = afterEntropy by decide] at hs
    obtain ⟨e, a, d, hallowed, rfl⟩ := serviceOne_send_inv (List.mem_singleton.mpr rfl)
      (by decide) rfl (by decide) ⟨_, _, _, hsend⟩ (service_one_inv hs)
    have hallowed' : DnsEngine.SendAllowed DnsEngine.Satisfiable.modelConfig afterEntropy pending0
        e a d := hallowed
    obtain ⟨rfl, rfl⟩ := sendAllowed_forced hallowed'
    rw [answerAll_nil_inv (s := afterSend d) rfl ha] at hfinal
    exact ⟨ho, d, sentAttempt_delay hallowed', hfinal⟩
  set st3 := (E.step st2 (.tick 0)).2
  -- Drain: the query.
  obtain ⟨r4, t4⟩ := engine_step r3 .drain trivial trivial trivial
  rw [hs3] at t4
  obtain ⟨ho4, hs4⟩ := drain_inv (afterSend_output d) t4
  exact ⟨st1, st2, st3, _, d, rfl, ho1, hs1, rfl, ho2, hs2, rfl, ho3, hs3, hd, rfl, ho4, hs4, r4⟩

theorem malformed_fits :
    InputFits (1#usize).val {} (.malformed DnsEngine.Satisfiable.serverRoute
      DnsEngine.Satisfiable.duplicateOptFailure) :=
  ⟨⟨Or.inl (by decide), Or.inl (by decide)⟩, DnsEngine.Satisfiable.duplicate_opt_below⟩

/-- The malformed query of `malformed_run` through the closing engine from
its start: `malformed` (covered, within `InputFits`) returns nothing and
shows the spec state holding the one FORMERR output, and `drain` returns
that output and shows the empty state. Both states are in `Runs`, so
`rust_refines` meets the FORMERR branch. -/
theorem engine_malformed_run : ∃ (st1 st2 : Option (DnsEngine.Config × WEngine)),
    st1 = (E.step (E.start creditConfig) (.malformed DnsEngine.Satisfiable.serverRoute
      DnsEngine.Satisfiable.duplicateOptFailure)).2 ∧
      (E.step (E.start creditConfig) (.malformed DnsEngine.Satisfiable.serverRoute
        DnsEngine.Satisfiable.duplicateOptFailure)).1 = none ∧
      E.view st1 = { output := [formErrOut] } ∧
    st2 = (E.step st1 .drain).2 ∧ (E.step st1 .drain).1 = some formErrOut ∧ E.view st2 = {} ∧
    Runs 2#usize 1#usize 128#usize 257#usize 257#usize c0 creditConfig st2 := by
  have r0 := Runs.start (L := 2#usize) (S := 1#usize) (A := 128#usize) (C := 257#usize)
    (Q := 257#usize) (c := c0) (cfg := creditConfig)
  have hv0 : E.view (E.start creditConfig) = {} := (rust_start creditConfig_admitted fits0).2.2
  obtain ⟨r1, t1⟩ := engine_step r0 (.malformed DnsEngine.Satisfiable.serverRoute
    DnsEngine.Satisfiable.duplicateOptFailure) (by rw [hv0]; exact malformed_below) trivial
    (by rw [hv0]; exact malformed_fits)
  rw [hv0] at t1
  obtain ⟨ho1, hs1⟩ := malformed_inv t1
  set st1 := (E.step (E.start creditConfig) (.malformed DnsEngine.Satisfiable.serverRoute
    DnsEngine.Satisfiable.duplicateOptFailure)).2
  obtain ⟨r2, t2⟩ := engine_step r1 .drain trivial trivial trivial
  rw [hs1] at t2
  obtain ⟨ho2, hs2⟩ := drain_inv (x := formErrOut) (rest := []) rfl t2
  exact ⟨st1, _, rfl, ho1, hs1, rfl, ho2, by rw [hs2], r2⟩

/-- With no held question, the spec's one transition on `answer` is
`staleAnswer`: no output, no change. -/
theorem stale_inv {s t : DnsEngine.State} {o : Option DnsEngine.Output} {handle : Nat}
    (hs : s.asked = []) (h : DnsEngine.Transition creditConfig s (.answer handle) o t) :
    o = none ∧ t = s := by
  cases h with
  | answer a hm => rw [hs] at hm; cases hm
  | staleAnswer => exact ⟨rfl, rfl⟩

/-- The closing engine takes `answer` (an application answer to handle 7,
which names no held question) through `Covered` and `InputFits`: no output,
no change, and the state stays in `Runs`. -/
theorem engine_stale_answer_run : ∃ st1 : Option (DnsEngine.Config × WEngine),
    st1 = (E.step (E.start creditConfig) (.answer 7)).2 ∧
      (E.step (E.start creditConfig) (.answer 7)).1 = none ∧ E.view st1 = {} ∧
      Runs 2#usize 1#usize 128#usize 257#usize 257#usize c0 creditConfig st1 := by
  have r0 := Runs.start (L := 2#usize) (S := 1#usize) (A := 128#usize) (C := 257#usize)
    (Q := 257#usize) (c := c0) (cfg := creditConfig)
  have hv0 : E.view (E.start creditConfig) = {} := (rust_start creditConfig_admitted fits0).2.2
  obtain ⟨r1, t1⟩ := engine_step r0 (.answer 7) trivial trivial (show 7 < 2^64 by decide)
  rw [hv0] at t1
  obtain ⟨ho1, hs1⟩ := stale_inv rfl t1
  exact ⟨_, rfl, ho1, hs1, r1⟩

end DnsEngineRust.Witness

#print axioms DnsEngineRust.Witness.engine_send_run
#print axioms DnsEngineRust.Witness.engine_malformed_run
#print axioms DnsEngineRust.Witness.engine_stale_answer_run
