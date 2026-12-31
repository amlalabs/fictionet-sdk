import TcpLayer.Effect.Output.NeedsFullHeader
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound

/-! # What a segment with the short header leaves out -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersBurstHost

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The segment is no SYN, and its row has no SACK block, ECN flag or urgent pointer to send. -/
structure ShortHeader (c : conn.Conn B E) (pl : output.Plan) : Prop where
  noSyn : pl.flags &&& arrive.SYN = 0#u8
  early : c.early.len = 0#usize
  ecn : c.incarnation.agreed.ecn = .Off
  urgent : c.incarnation.send_cold.urgent_active = false

theorem ShortHeader.of_run {c : conn.Conn B E} {pl : output.Plan} (sound : ColdTxSound c)
    (short : output.Conn.needs_full_header iR iM eR eM c pl = ok false) : ShortHeader c pl := by
  rw [TcpEffect.needs_full_header_val, Result.ok.injEq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at short
  obtain ⟨noSyn, warm | none⟩ := short
  · have clear := coldTxClear_of_bit sound (bne_eq_false_iff_eq.mp warm)
    exact ⟨bne_eq_false_iff_eq.mp noSyn, UScalar.eq_of_val_eq clear.early, clear.agreedEcn, clear.urgent⟩
  · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at none
    refine ⟨bne_eq_false_iff_eq.mp noSyn, by scalar_tac, ?_, none.2⟩
    cases ecn : c.incarnation.agreed.ecn <;> simp_all

end TcpLayerTopTimersBurstHost
