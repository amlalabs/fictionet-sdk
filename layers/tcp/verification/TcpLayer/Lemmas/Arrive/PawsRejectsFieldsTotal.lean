import FictionetLayerTcp
import Library
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.PawsRejectsFields
import TcpLayer.Effect.Seq.Lt32

/-! # `paws_rejects_fields` always answers

Read through its effect lemma: PAWS answers on every row and segment, and it
keeps every segment on a row without Timestamps agreed.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerPaws

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A run of `paws_rejects_fields` on every row and segment. -/
theorem paws_rejects_fields_run (row : conn.Conn B E) (flags : U8) (stamps : Option (U32 × U32)) :
    ∃ rejects, TcpEffect.PawsRejectsFieldsRun row flags stamps rejects := by
  obtain ⟨rst, readRst⟩ : ∃ rst, arrive.has flags arrive.RST = ok rst :=
    ⟨_, TcpLayerHas.has_eq flags arrive.RST⟩
  cases rst
  · cases agreed : row.incarnation.agreed.stamps
    · exact ⟨_, .off readRst agreed⟩
    · cases stamps with
      | none => exact ⟨_, .noStamp readRst agreed rfl⟩
      | some p =>
        obtain ⟨value, echo⟩ := p
        obtain ⟨older, lt32⟩ : ∃ older, seq.lt32 value row.incarnation.ts_recent = ok older := by
          exact ⟨_, TcpEffect.lt32_eq _ _⟩
        cases older
        · exact ⟨_, .notOlder readRst agreed rfl lt32⟩
        · obtain ⟨elapsed, sub0, -⟩ := Library.ok_of_spec
            (TcpLayerAcceptable.sub0_spec row.now row.incarnation.recv_cold.ts_recent_at)
          exact ⟨_, .older readRst agreed rfl lt32 sub0 arrive.TS_IDLE_LIMIT_MS_eq⟩
  · exact ⟨_, .reset readRst⟩

/-- `paws_rejects_fields` answers on every row and segment. -/
theorem paws_rejects_fields_total (row : conn.Conn B E) (flags : U8)
    (stamps : Option (U32 × U32)) :
    ∃ rejects, arrive.Conn.paws_rejects_fields iR iM eR eM row flags stamps = ok rejects := by
  obtain ⟨rejects, run⟩ := paws_rejects_fields_run row flags stamps
  exact ⟨rejects, (TcpEffect.paws_rejects_fields_effect iR iM eR eM row flags stamps rejects).mpr run⟩

/-- Without Timestamps agreed, PAWS keeps every segment. -/
theorem paws_rejects_fields_off (row : conn.Conn B E) (flags : U8) (stamps : Option (U32 × U32))
    (off : row.incarnation.agreed.stamps = .Off) :
    arrive.Conn.paws_rejects_fields iR iM eR eM row flags stamps = ok false := by
  rw [TcpEffect.paws_rejects_fields_effect]
  obtain ⟨rst, readRst⟩ : ∃ rst, arrive.has flags arrive.RST = ok rst :=
    ⟨_, TcpLayerHas.has_eq flags arrive.RST⟩
  cases rst
  · exact .off readRst off
  · exact .reset readRst

end TcpLayerPaws
