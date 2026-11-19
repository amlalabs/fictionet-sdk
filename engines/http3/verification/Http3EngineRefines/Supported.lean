import Http3EngineRefines.Runs
import Http3EngineRefines.Instance
import Http3EngineSpec.Satisfiable

/-! # The instance's supported configurations are not empty

Owner decision 1 (2026-11-18): `Interface.Engine.supports` names the
configurations a build of fixed size starts, and the obligations are stated
for them. Here the instance's `supports` (`Supported`) holds for the spec's
default configuration (`Examples.config`, a client) at 1030 rows, 12 lower
and 16 notification slots, and for the example server (`serverConfig`) at 110,
27 and 16. For both, `start` is a running engine that `Http3.new`
returned, and the default configuration's start is reachable under the
spec's example setup trust. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

namespace Http3EngineRefines

/-- What `start` is under a supported configuration: a running engine that
`new` returned for a Rust configuration related to it. -/
theorem start_supported {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} (n : Http3Engine.Negotiated)
    (sup : Supported ROWS LOWER UPPER c) (valid : ScalarValid c) (hn : RememberedValid n) :
    ∃ st cfg setup, (rustEngine ROWS LOWER UPPER).start c n = .running st ∧ st.c = c ∧ ConfigRel cfg c ∧
      SetupRel setup n ∧ Http3.new ROWS LOWER UPPER cfg setup = ok (some st.s) := by
  classical
  obtain ⟨cfg, hc, sm, fl, f⟩ := sup
  obtain ⟨s, _, _, _, hs⟩ := started_of (ROWS := ROWS) (LOWER := LOWER) (UPPER := UPPER) hc valid sm fl f hn
  have hx : ∃ s : Engine ROWS LOWER UPPER, StartedBy c n s := ⟨s, hs⟩
  obtain ⟨cfg', setup', hc', hsr', hnew, _⟩ := Classical.choose_spec hx
  refine ⟨⟨c, Classical.choose hx, Http3Engine.initial c n, (Classical.choose_spec hx).rel⟩, cfg', setup', ?_,
    rfl, hc', hsr', hnew⟩
  show startInst c n = _
  unfold startInst
  simp only [hx, ↓reduceDIte]

/-- The spec's default configuration is supported by the 1030/12/16
build. -/
theorem example_supported : Supported 1030#usize 12#usize 16#usize Http3Engine.Examples.config := by
  refine ⟨exampleConfig, exampleConfig_rel, ⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨?_, ?_, ?_, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩⟩
  · simp [Output.startupCharge, capacity, exampleConfig, Http3Engine.Examples.config]
  · simp only [Output.receiveCharge, capacity, exampleConfig]
    decide
  · simp only [Output.receiveItems, capacity, exampleConfig]
    decide

/-- The example server is supported by the 110/27/16 build. -/
theorem example_server_supported : Supported 110#usize 27#usize 16#usize serverConfig := by
  refine ⟨exampleServerConfig, exampleServerConfig_rel, ⟨by decide, by decide, by decide, by decide, by decide⟩,
    ⟨?_, ?_, ?_, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩⟩
  · simp [Output.startupCharge, capacity, exampleServerConfig, serverConfig, Http3Engine.Examples.config]
  · simp only [Output.receiveCharge, capacity, exampleServerConfig]
    decide
  · simp only [Output.receiveItems, capacity, exampleServerConfig]
    decide

/-- The example negotiation (no early data, nothing remembered) is the
setup `noSetup`, and no other. -/
theorem setupRel_examples {setup : fictionet_engine_http3.Setup}
    (h : SetupRel setup Http3Engine.Examples.negotiated) : setup = noSetup := by
  obtain ⟨ha, hc, hr⟩ := h
  obtain ⟨attempted, accepted, remembered⟩ := setup
  have hr' : settings remembered = settings noRemembered := hr.symm.trans examples_remembered
  simp only [Http3Engine.Examples.negotiated] at ha hc
  simp only [noSetup, ← ha, ← hc, settings_inj hr']

/-- The default configuration starts the running engine `new` returns for
`noSetup`, and that start is reachable under the spec's example setup
trust. -/
theorem example_start : ∃ (st : State 1030#usize 12#usize 16#usize) (cfg : fictionet_engine_http3.Config),
    (rustEngine 1030#usize 12#usize 16#usize).start Http3Engine.Examples.config
      Http3Engine.Examples.negotiated = .running st ∧ ConfigRel cfg Http3Engine.Examples.config ∧
    Http3.new 1030#usize 12#usize 16#usize cfg noSetup = ok (some st.s) ∧
    (rustEngine 1030#usize 12#usize 16#usize).Reachable Http3Engine.Examples.setupTrust
      Http3Engine.Examples.config (.running st) := by
  obtain ⟨st, cfg, setup, hs, _, hc, hsr, hn⟩ := start_supported Http3Engine.Examples.negotiated example_supported
    (by simp [ScalarValid, Http3Engine.Examples.config]) Http3Engine.Satisfiable.negotiated_valid.2.1
  rw [setupRel_examples hsr] at hn
  refine ⟨st, cfg, hs, hc, hn, ?_⟩
  rw [← hs]
  exact .start _ Http3Engine.Satisfiable.config_valid Http3Engine.Satisfiable.negotiated_valid
    Http3Engine.Satisfiable.setup_evidence example_supported

/-- The example server starts the running engine `new` returns for
`noSetup`. -/
theorem example_server_start : ∃ (st : State 110#usize 27#usize 16#usize) (cfg : fictionet_engine_http3.Config),
    (rustEngine 110#usize 27#usize 16#usize).start serverConfig Http3Engine.Examples.negotiated =
      .running st ∧ ConfigRel cfg serverConfig ∧
    Http3.new 110#usize 27#usize 16#usize cfg noSetup = ok (some st.s) := by
  obtain ⟨st, cfg, setup, hs, _, hc, hsr, hn⟩ := start_supported Http3Engine.Examples.negotiated
    example_server_supported
    (by simp [ScalarValid, serverConfig, Http3Engine.Examples.config]) Http3Engine.Satisfiable.negotiated_valid.2.1
  rw [setupRel_examples hsr] at hn
  exact ⟨st, cfg, hs, hc, hn⟩

/-- A larger build supports every configuration a smaller one does. -/
theorem supported_mono {ROWS LOWER UPPER ROWS' LOWER' UPPER' : Usize} {c : Http3Engine.Config}
    (hr : ROWS.val ≤ ROWS'.val) (hl : LOWER.val ≤ LOWER'.val) (hu : UPPER.val ≤ UPPER'.val)
    (sup : Supported ROWS LOWER UPPER c) : Supported ROWS' LOWER' UPPER' c := by
  obtain ⟨cfg, hc, sm, fl, f⟩ := sup
  exact ⟨cfg, hc, sm, fl, ⟨by have := f.rows; omega, by have := f.pushes; omega, by have := f.lower; omega,
    by have := f.upper; omega,
    f.capacityLower, f.capacityMandatory, f.capacityUpper, f.lowerItems, f.upperItems, f.settings⟩⟩

/-- `Obligations.supported` for every build at or above 1030 rows, 12 lower
and 16 notification slots: the spec's default configuration is valid and
supported. -/
theorem rust_supported {ROWS LOWER UPPER : Usize} (hr : 1030 ≤ ROWS.val) (hl : 12 ≤ LOWER.val)
    (hu : 16 ≤ UPPER.val) :
    ∃ config n, Http3Engine.ConfigValid config ∧ Http3Engine.NegotiatedValid config n ∧
      (rustEngine ROWS LOWER UPPER).supports config :=
  ⟨_, _, Http3Engine.Satisfiable.config_valid, Http3Engine.Satisfiable.negotiated_valid,
    supported_mono (by simpa using hr) (by simpa using hl) (by simpa using hu) example_supported⟩

theorem serverConfig_valid : Http3Engine.ConfigValid serverConfig := by
  obtain ⟨a, b, c, d, _, f, g, h, i, j, k, l⟩ := Http3Engine.Satisfiable.config_valid
  exact ⟨a, b, c, d, fun _ => by simp [serverConfig], f, g, h, i, j, k, l⟩

theorem serverNegotiated_valid : Http3Engine.NegotiatedValid serverConfig Http3Engine.Examples.negotiated := by
  simp [Http3Engine.NegotiatedValid, serverConfig, Http3Engine.Examples.config, Http3Engine.Examples.negotiated,
    Http3Stream.counterBound]

/-- The example server build supports a valid configuration too. -/
theorem rust_server_supported :
    ∃ config n, Http3Engine.ConfigValid config ∧ Http3Engine.NegotiatedValid config n ∧
      (rustEngine 110#usize 27#usize 16#usize).supports config :=
  ⟨serverConfig, _, serverConfig_valid, serverNegotiated_valid, example_server_supported⟩

#print axioms rust_supported
#print axioms rust_server_supported

#print axioms start_supported
#print axioms example_supported
#print axioms example_server_supported
#print axioms example_start
#print axioms example_server_start

end Http3EngineRefines
