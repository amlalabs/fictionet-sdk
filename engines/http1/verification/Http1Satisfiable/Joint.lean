import Http1Satisfiable.Runs
import Http1Reference.Obligations

/-!
# The protocol and the engine, satisfied together

`http1_joint`: for the reference codec (`Http1Spec.Ref.refDec`,
`Http1Spec.Ref.refEnc`) and every decoder configuration of the strict profile
(`Http1Spec.Ref.RefConfig`), at once:

* the codec meets every field of `Http1Spec.Interface.CodecObligations`;
* the engine `satEngine`, writing through that encoder and reading that
  decoder, meets every field of `Interface.Obligations`, for every engine
  configuration, application facts and sender facts;
* and so the engine takes every input the lower layer offers while live and
  with room. This is `Obligations.consumes` with its `CodecObligations` premise
  discharged: no assumption about a codec is left.

`http1_joint_server` and `http1_joint_client` are the same for the two
configurations of `Http1Reference/Config.lean`, which shows the profile is
inhabited on both sides.
-/

namespace HttpSpec.Interface

open Http1Spec.Interface
open Http1Spec.Ref (refEnc refDec EncState RefConfig)

set_option autoImplicit false

/-- One codec and one engine meet the protocol's obligations and the engine's
obligations together. `server` is the side the decoder configuration is for;
the last part is for an engine on that side. -/
theorem http1_joint (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
    (dcfg : DecoderConfig) (server : Bool) (h : RefConfig dcfg server) :
    CodecObligations refDec dcfg server refEnc ∧
    Obligations cfg facts sf dcfg refDec refEnc (satEngine cfg facts sf refEnc) ∧
    ∀ (st : State × Option EncState) (w : Wire) (i : Input), st.1.server = server →
      Fed cfg facts dcfg refDec st.1 w → st.1.live = true → Offered dcfg refDec st.1 w i →
      InputRoom cfg facts st.1 i →
      ((satEngine cfg facts sf refEnc).step st i).isAccepted = true := by
  have hc := Http1Spec.Ref.ref_codec dcfg server h
  have ho := satEngine_obligations cfg facts sf dcfg refDec refEnc
  exact ⟨hc, ho, fun st w i hs hfed hl hoff hroom =>
    ho.consumes st w i (by rw [show ((satEngine cfg facts sf refEnc).view st).server = server from hs]
                           exact hc) hfed hl hoff hroom⟩

/-- The joint witness for a server. -/
theorem http1_joint_server (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts) :
    CodecObligations refDec Http1Spec.Ref.serverConfig true refEnc ∧
    Obligations cfg facts sf Http1Spec.Ref.serverConfig refDec refEnc
      (satEngine cfg facts sf refEnc) ∧
    ∀ (st : State × Option EncState) (w : Wire) (i : Input), st.1.server = true →
      Fed cfg facts Http1Spec.Ref.serverConfig refDec st.1 w → st.1.live = true →
      Offered Http1Spec.Ref.serverConfig refDec st.1 w i → InputRoom cfg facts st.1 i →
      ((satEngine cfg facts sf refEnc).step st i).isAccepted = true :=
  http1_joint cfg facts sf _ true Http1Spec.Ref.serverConfig_ok

/-- The joint witness for a client. -/
theorem http1_joint_client (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts) :
    CodecObligations refDec Http1Spec.Ref.clientConfig false refEnc ∧
    Obligations cfg facts sf Http1Spec.Ref.clientConfig refDec refEnc
      (satEngine cfg facts sf refEnc) ∧
    ∀ (st : State × Option EncState) (w : Wire) (i : Input), st.1.server = false →
      Fed cfg facts Http1Spec.Ref.clientConfig refDec st.1 w → st.1.live = true →
      Offered Http1Spec.Ref.clientConfig refDec st.1 w i → InputRoom cfg facts st.1 i →
      ((satEngine cfg facts sf refEnc).step st i).isAccepted = true :=
  http1_joint cfg facts sf _ false Http1Spec.Ref.clientConfig_ok

#print axioms http1_joint
#print axioms http1_joint_server
#print axioms http1_joint_client

end HttpSpec.Interface
