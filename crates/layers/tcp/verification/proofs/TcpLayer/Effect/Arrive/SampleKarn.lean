import FictionetLayerTcp.Groups.arrive_Conn_sample_karn
import TcpLayer.Effect.Arrive.SampleSent

/-! # `Conn::sample_karn`, the one place proofs read it

The sample of the segment Karn's algorithm times (RFC 6298 section 3): the
timer stops (`unkarned`) and the segment sent at `karn.sent_at` is sampled
(`sample_sent`). `sample_karn_effect` is the only proof that unfolds
`arrive.Conn.sample_karn`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row with Karn's timer stopped. -/
def unkarned (x : conn.Conn B E) : conn.Conn B E :=
  { x with incarnation := { x.incarnation with karn := { x.incarnation.karn with active := false } } }

/-- The effect lemma of `Conn::sample_karn`. -/
theorem sample_karn_effect (x d : conn.Conn B E) (r : U64) :
    arrive.Conn.sample_karn iR iM eR eM x = ok (r, d) ↔
      SampleSentRun iR iM eR eM (unkarned x) x.incarnation.karn.sent_at r d := by
  unfold arrive.Conn.sample_karn
  exact sample_sent_effect iR iM eR eM (unkarned x) d x.incarnation.karn.sent_at r

/-- What a Karn sample changes: the RTT estimator, the least sample and Karn's record. -/
theorem sample_karn_changes (x d : conn.Conn B E) (r : U64)
    (h : arrive.Conn.sample_karn iR iM eR eM x = ok (r, d)) :
    ∃ t m k, d = { x with
      incarnation.rtt := t, incarnation.min_rtt_sample := m, incarnation.karn := k } := by
  obtain ⟨t, m, k, rfl⟩ := ((sample_karn_effect iR iM eR eM x d r).mp h).changes
  exact ⟨t, m, _, rfl⟩

end TcpEffect
