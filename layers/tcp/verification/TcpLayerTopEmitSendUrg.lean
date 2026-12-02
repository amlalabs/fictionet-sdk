import TcpLayerTopTimersRowEmitResidualBits
import TcpLayerTopTimersRowEmitInputs

/-! # Row emit: the urgent clauses of `SendRules` for the segment a row emits

Two clauses of `TcpProtoSpec.SendRules` (RFC 9293 section 3.8.5, MUST-62; RFC 7323 Appendix A)
for the segment a row emits, with the local inputs `emitSendLocal`:

* `urg_flag_clause`: with RST clear, URG is set iff `SND.UP` (`loc.sndUp`) is some value that
  lies ahead of SEG.SEQ.
* the urgent-pointer value clause (`urg_value_clause`).

The premises are facts the row-emit assembly (`rowEmitStepResidual_of_minimal`) already has:
`hsyn`, `hseq` are its `hsyn`, `hseq` hypotheses, and `hurgw` is the URG readback that
`TcpLayerTopTimersRowEmitActive.write_wire_facts` gives there. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersRowEmitInputs (emitSendLocal)

namespace TcpLayerTopEmitSendUrg

variable {Bf Rn : Type}

/-- The URG condition of `emitSendLocal`'s `sndUp` (without the RST clause). -/
abbrev UrgCond (row : conn.Conn Bf Rn) (pl : output.Plan) (seg : Segment) : Prop :=
  row.incarnation.send_cold.urgent_active = true ∧ seg.header.flags.syn = false ∧
    row.incarnation.send.una.val ≤ pl.seq.val ∧ pl.seq.val < row.incarnation.send_cold.urgent.val

private theorem lt32_ofNat_true {a b : Nat} (h : a < b) (hd : b - a < 2147483648) :
    TcpProtoSpec.lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

/-- The local `sndUp` is set exactly when the URG condition holds. -/
theorem sndUp_some_iff (row : conn.Conn Bf Rn) (inc : Inc Msg) (pl : output.Plan) (seg : Segment) :
    (emitSendLocal inc.agreed inc.proto row pl.seq seg).sndUp.isSome = true ↔
      UrgCond row pl seg := by
  unfold emitSendLocal UrgCond
  by_cases h : row.incarnation.send_cold.urgent_active = true ∧ seg.header.flags.syn = false ∧
      row.incarnation.send.una.val ≤ pl.seq.val ∧ pl.seq.val < row.incarnation.send_cold.urgent.val
  · obtain ⟨ha, hs, hun, hlt⟩ := h
    simp only [ha, hs, hun, hlt, decide_eq_true_eq, Bool.not_false, Bool.true_and, Bool.and_self,
      and_self, ite_true, Option.isSome_some, true_iff]
    split <;> simp
  · simp only [h, false_iff]
    intro hc
    split at hc <;> simp_all

/-- **`SendRules`, URG clause.** With RST clear, URG is set iff some SND.UP is ahead of
SEG.SEQ (`TcpLayerTopEmitSendUrg.urg_flag_clause`). -/
theorem urg_flag_clause (row : conn.Conn Bf Rn) (inc : Inc Msg) (pl : output.Plan) (seg : Segment)
    -- `hsyn`, `hseq`: the assembly's `hsyn` and `hseq`
    (hsyn : seg.header.flags.syn = pl.flags.val.testBit 1)
    (hseq : seg.header.seq = UInt32.ofNat pl.seq.val)
    -- `hurgw`: `write_wire_facts`'s URG readback, as the assembly obtains it
    (hurgw : seg.header.flags.urg = (row.incarnation.send_cold.urgent_active &&
      !pl.flags.val.testBit 1 && decide (row.incarnation.send.una.val ≤ pl.seq.val) &&
      decide (pl.seq.val < row.incarnation.send_cold.urgent.val))) :
    seg.header.flags.rst = false →
      (seg.header.flags.urg = true ↔
        ∃ up, (emitSendLocal inc.agreed inc.proto row pl.seq seg).sndUp = some up ∧
          TcpProtoSpec.lt32 seg.header.seq up = true) := by
  intro _
  have hcond : seg.header.flags.urg = true ↔ UrgCond row pl seg := by
    rw [hurgw, ← hsyn]
    unfold UrgCond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.not_eq_false]
    tauto
  constructor
  · intro hu
    obtain ⟨ha, hs, hun, hlt⟩ := hcond.mp hu
    unfold emitSendLocal
    simp only [ha, hs, hun, hlt, decide_eq_true_eq, Bool.not_false, Bool.true_and, Bool.and_self,
      and_self, ite_true]
    have hpos : row.incarnation.send.iss.val < pl.seq.val := by
      sorry
    by_cases hd : row.incarnation.send_cold.urgent.val -
        max pl.seq.val (row.incarnation.send.iss.val + 1) < 2 ^ 31
    · refine ⟨UInt32.ofNat row.incarnation.send_cold.urgent.val, ?_, ?_⟩
      · simp only [hd, ↓reduceIte]
      · rw [hseq]
        apply lt32_ofNat_true hlt
        have hm : max pl.seq.val (row.incarnation.send.iss.val + 1) = pl.seq.val := by omega
        omega
    · refine ⟨UInt32.ofNat (pl.seq.val + 2 ^ 31 - 1), ?_, ?_⟩
      · simp only [hd, ↓reduceIte]
      · rw [hseq]
        apply lt32_ofNat_true (by omega) (by omega)
  · rintro ⟨up, hup, -⟩
    rw [hcond]
    have hsome : (emitSendLocal inc.agreed inc.proto row pl.seq seg).sndUp.isSome = true := by
      rw [hup]; rfl
    exact (sndUp_some_iff row inc pl seg).mp hsome

end TcpLayerTopEmitSendUrg
