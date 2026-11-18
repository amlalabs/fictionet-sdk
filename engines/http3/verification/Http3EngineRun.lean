import Http3EngineRefines

/-! # A concrete run meets the refinement's hypotheses

The translated constructor, on the configuration of the spec's own client
example (`Http3Engine.Examples.config`), returns an engine; `starts` relates
it to the spec's initial state; and the translated send opportunity takes a
step that the spec's `Step` relation allows, to a related state. So the
relation `Rel` holds of a real engine and the transition theorems' premises
are met by an actual run, with the step accepted. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)

namespace Http3EngineRun

open Http3EngineRefines

/-- The engine configuration of the spec's client example. -/
def config : fictionet_engine_http3.Config where
  role := .Client
  decoder_required := false
  max_bidirectional := 0#u64
  bidirectional_credit := 0#u64
  max_unidirectional := 3#u64
  unidirectional_credit := 1024#u64
  push_wait := 1#u64
  idle_timeout := 1000#u64
  maximum_remembered_pushes := 1#u64
  maximum_unknown_bytes := 1024#u64
  maximum_local_streams := 1024#u64

def setup : fictionet_engine_http3.Setup := ⟨false, false⟩

theorem config_rel : ConfigRel config Http3Engine.Examples.config where
  role := rfl
  decoder := by
    simp [config, Http3Engine.DecoderRequired, Http3Engine.settingsValues, Http3Engine.Examples.config]
  maxBidirectional := rfl
  bidirectionalCredit := rfl
  maxUnidirectional := rfl
  unidirectionalCredit := rfl
  pushWait := rfl
  idleTimeout := rfl
  rememberedPushes := rfl
  unknownBytes := rfl
  localStreams := rfl

theorem scalars : configScalars config = true := by
  simp [configScalars, config, role]

/-- The constructor builds an engine on this configuration. -/
theorem builds : ∃ s, Http3.new 4#usize 4#usize 4#usize config setup = ok (some s) := by
  unfold Http3.new
  rw [config_ok_spec, scalars]
  obtain ⟨t, ht, _⟩ := TableProofs.new_spec U64 fictionet_engine_http3.Row 4#usize
  obtain ⟨d, hd, _⟩ := Http3DequeProofs.new_spec fictionet_engine_http3.Lower 4#usize
  obtain ⟨q, hq, _⟩ := QueueProofs.new_spec fictionet_engine_http3.Upper 4#usize
  exact ⟨_, by simp only [↓reduceIte, client_spec, ht, hd, hq, bind_ok]; rfl⟩

/-- The engine built on this configuration is related to the spec's
initial state. -/
theorem built :
    ∃ s, Http3.new 4#usize 4#usize 4#usize config setup = ok (some s) ∧
      Rel Http3Engine.Examples.config s
        (Http3Engine.initial Http3Engine.Examples.config Http3Engine.Examples.negotiated) := by
  obtain ⟨s, hs⟩ := builds
  obtain ⟨result, hr, hm⟩ := starts (ROWS := 4#usize) (LOWER := 4#usize) (UPPER := 4#usize)
    config setup Http3Engine.Examples.negotiated config_rel ⟨rfl, rfl⟩
  rw [hs] at hr
  simp only [ok.injEq] at hr
  subst hr
  exact ⟨s, hs, hm⟩

/-- A concrete run meets the hypotheses of `handle_refines`: the built
engine is related to the spec's initial state, and its first event, a send
opportunity, is taken by `Http3.handle` (not refused) as a step of the
spec's `Step` relation to a state related to the engine after it. -/
theorem run :
    ∃ s s' a', Http3.new 4#usize 4#usize 4#usize config setup = ok (some s) ∧
      Rel Http3Engine.Examples.config s
        (Http3Engine.initial Http3Engine.Examples.config Http3Engine.Examples.negotiated) ∧
      Http3.handle s .SendOpportunity = ok (true, s') ∧
      Http3Engine.Step Http3Engine.Examples.config
        (Http3Engine.initial Http3Engine.Examples.config Http3Engine.Examples.negotiated)
        .sendOpportunity a' ∧
      Rel Http3Engine.Examples.config s' a' := by
  obtain ⟨s, hs, rel⟩ := built
  obtain ⟨r, hr, hiff⟩ := ready_spec rel .SendOpportunity .sendOpportunity rfl
  have hready : r = true := hiff.mpr ⟨rfl, by simp [Http3Engine.initial], by simp [Http3Engine.initial],
    by simp [Http3Engine.InputReady, Http3Engine.initial]⟩
  obtain ⟨b, s', hh, hstep, -⟩ := handle_refines rel .SendOpportunity .sendOpportunity rfl
  obtain ⟨s1, hs1, -⟩ := send_took rel (by simp [Http3Engine.initial]) rfl
  have hb : b = true := by
    unfold Http3.handle at hh
    rw [hr, hready] at hh
    simp only [bind_ok, ↓reduceIte, Http3.dispatch, hs1, ok.injEq, Prod.mk.injEq] at hh
    exact hh.1.symm
  subst hb
  obtain ⟨a', step, rel'⟩ := hstep rfl
  exact ⟨s, s', a', hs, rel, hh, step, rel'⟩

#print axioms Http3EngineRefines.handle_refines
#print axioms Http3EngineRefines.ready_spec
#print axioms Http3EngineRefines.allocate_took
#print axioms Http3EngineRefines.abandon_took
#print axioms Http3EngineRefines.application_opened_took
#print axioms Http3EngineRefines.open_failed_took
#print axioms Http3EngineRefines.retire_took
#print axioms run
#print axioms Http3EngineRefines.starts
#print axioms Http3EngineRefines.step_of_core
#print axioms Http3EngineRefines.pop_lower_refines
#print axioms Http3EngineRefines.pop_upper_refines
#print axioms Http3EngineRefines.send_took
#print axioms Http3EngineRefines.open_qpack_took
#print axioms Http3EngineRefines.critical_opened_took
#print axioms Http3EngineRefines.peer_open_took
#print axioms Http3EngineRefines.prefix_took
#print axioms Http3EngineRefines.finish_took
#print axioms Http3EngineRefines.reset_took
#print axioms Http3EngineRefines.stop_took
#print axioms Http3EngineRefines.unknown_data_took
#print axioms Http3EngineRefines.early_outcome_took
#print axioms Http3EngineRefines.early_restarted_took
#print axioms Http3EngineRefines.idle_close_took
#print axioms Http3EngineRefines.keepalive_took
#print axioms Http3EngineRefines.transport_closed_took

end Http3EngineRun
