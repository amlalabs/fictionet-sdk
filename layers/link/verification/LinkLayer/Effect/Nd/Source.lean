import LinkLayer.Effect.Nd.SampleFrom
import LinkLayer.Effect.Constants

/-! # `NdSource::into_stream`, and the first `ReachableTime` drawn from it

The interface's `NdSource` becomes Neighbor Discovery's ChaCha20 stream,
which starts well formed. `Nd::new` draws its first `ReachableTime` from it
with `sample_from`; that draw always returns, in RFC 4861's range for the
default `REACHABLE_TIME` (section 10). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect.Nd

/-- `into_stream` returns a well-formed stream. -/
theorem into_stream_spec (source : fictionet_core.entropy.NdSource) :
    ∃ random, source.into_stream = ok random ∧ StreamOk random := by
  obtain ⟨r, hr, hinv, -⟩ := EntropyProofs.with_generator_spec _ EntropySpec.Generator.chacha20 ()
    EntropyProofs.chacha20_computes source.seed
  exact ⟨r, by unfold fictionet_core.entropy.NdSource.into_stream; rw [EntropyProofs.new_spec]; exact hr,
    hinv⟩

/-- `DadSource::into_stream` returns a well-formed stream. -/
theorem dad_into_stream_spec (source : fictionet_core.entropy.DadSource) :
    ∃ nonces, source.into_stream = ok nonces ∧ StreamOk nonces := by
  obtain ⟨r, hr, hinv, -⟩ := EntropyProofs.with_generator_spec _ EntropySpec.Generator.chacha20 ()
    EntropyProofs.chacha20_computes source.seed
  exact ⟨r, by unfold fictionet_core.entropy.DadSource.into_stream; rw [EntropyProofs.new_spec]; exact hr,
    hinv⟩

/-- The first `ReachableTime` drawn from a source returns, is in range for
the default `REACHABLE_TIME`, and leaves a well-formed stream. -/
theorem first_sample_spec (source : fictionet_core.entropy.NdSource) :
    ∃ rm random', (do let r ← source.into_stream; nd.sample_from r nd.REACHABLE_TIME_MS) =
        ok (rm, random') ∧
      _root_.Link.Nd.Host.ReachableTimeOk 30000 rm.val ∧ StreamOk random' := by
  obtain ⟨r, hr, hok⟩ := into_stream_spec source
  obtain ⟨rm, random', hsam, hrun⟩ := sample_from_spec r nd.REACHABLE_TIME_MS
    (by simp [LinkEffect.reachable_time_ms_eq, U32.max, U32.numBits, UScalarTy.numBits]) hok
  have hrt : nd.REACHABLE_TIME_MS.val = 30000 := by simp [LinkEffect.reachable_time_ms_eq]
  refine ⟨rm, random', by rw [hr, Std.bind_ok, hsam], ?_, hrun.ok⟩
  rw [← hrt]; exact hrun.inRange

end LinkEffect.Nd
