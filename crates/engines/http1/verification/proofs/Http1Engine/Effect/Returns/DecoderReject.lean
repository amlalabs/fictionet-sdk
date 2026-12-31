import Http1Engine.Effect.Returns.DecoderExit

open Aeneas Aeneas.Std Result fictionet_proto_http1 http1.decoder
open Http1EnginePorts Http1EngineRuns
open Http1EngineLengthBody (bind_eq_ok ok_eq_ok)
open Http1Spec Http1Spec.Ref Http1Rfc Http1Rfc.Lines
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel

set_option autoImplicit false

namespace Http1EngineReturns

variable {H L : Usize} {d next : Decoder H L} {st : Step} {seg : Slice U8}

/-- Only a cut at the end of the stream may stop a request without
announcing a head or a rejection. -/
private theorem unfinished_cut {bytes lines rows cfg extent head rows' head'}
    (run : http1.head.request_head bytes lines rows cfg extent head =
      ok (.Unfinished, rows', head')) : extent = .Cut := by
  cases extent
  case Cut => rfl
  all_goals
    unfold http1.head.request_head at run
    simp only [Http1BridgeLines.started_eq, lift, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run
    repeat' (first
      | (simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at run)
      | (rw [bind_eq_ok] at run; obtain ⟨_, _, run⟩ := run)
      | (split at run)
      | (simp only [uncurry_eq] at run))

private theorem request_says {rest f} {out : Step} (finished : f ≠ http1.lines.Found.More)
    (clear : out.stop = none)
    (run : d.request_done rest f out = ok (next, st)) : st.event ≠ none := by
  rw [Http1DecoderBody.request_done_eq] at run
  cases f
  case More => contradiction
  case Start flaw =>
    cases flaw <;> simp [Http1DecoderBody.stop_eq] at run <;> rw [← run.2] <;> simp
  all_goals
    simp only [lift, Std.bind_ok] at run
    refine (bind_eq_ok.mp run).elim fun result pair => ?_
    obtain ⟨rh, a, verdict⟩ := result
    obtain ⟨read, run⟩ := pair
    simp only [uncurry_apply_pair] at run
    cases verdict
    · obtain ⟨_, _, event, _⟩ := Http1DecoderBody.enter_ok _ _ _ (by exact clear) run
      simp [event]
    · unfold Decoder.stop at run
      cases ok_eq_ok.mp run
      simp
    · obtain ⟨_, _, read⟩ := bind_eq_ok.mp read
      simp only [Http1BridgeLines.all_mut_eq, bind_ok, uncurry_eq] at read
      refine (bind_eq_ok.mp read).elim fun result pair => ?_
      obtain ⟨_, _, _⟩ := result
      obtain ⟨seen, read⟩ := pair
      simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at read
      obtain ⟨_, _, rfl⟩ := read
      cases unfinished_cut seen


theorem request_quiet (head : d.state = .Head) (server : d.server = true)
    (run : d.step seg = ok (st, next)) (silent : st.event = none) : st.stop = none := by
  have read := step_in_head d seg head run
  rw [Http1DecoderBody.head_eq] at read
  iterate 2 obtain ⟨_, _, read⟩ := bind_eq_ok.mp read
  split at read
  · cases ok_eq_ok.mp read
    rfl
  refine (bind_eq_ok.mp read).elim fun result pair => ?_
  obtain ⟨⟨f, n⟩, first⟩ := result
  obtain ⟨scanned, read⟩ := pair
  have onServer := (scan_meta d _ _ scanned).server.trans server
  simp only [uncurry_apply_pair, lift, bind_ok] at read
  obtain ⟨mid, origin, read⟩ := bind_eq_ok.mp read
  have which : mid.server = true := by
    split at origin <;> cases ok_eq_ok.mp origin <;> exact onServer
  obtain ⟨done, test, read⟩ := bind_eq_ok.mp read
  split at read
  · cases ok_eq_ok.mp read
    rfl
  rename_i no
  have finished : f ≠ .More := by
    intro more
    subst f
    exact no (ok_eq_ok.mp test).symm
  obtain ⟨pair, accepted, read⟩ := bind_eq_ok.mp read
  cases ok_eq_ok.mp read
  exact absurd silent (request_says (next := pair.1) finished rfl accepted)

end Http1EngineReturns
