import CodecMeaning.Copy
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import TcpProtoSpec.Endpoint
import RttProofs
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Output.Sendable

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerSegmentOut

open TcpLayerAcceptable (sub0_spec ok_of_spec)
open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok mul_ok usize_lt cast_usize_u64
  cast_u64_usize)

set_option quotPrecheck false in
/-- The board of a table: its first `len` rows, each `(start, end)`. A
notation, so no statement mentions a definition of this package. -/
local notation "board⟦" rows ", " len "⟧" =>
  List.map
    (fun r : fictionet_layer_tcp.assemble.Run =>
      (UScalar.val (fictionet_layer_tcp.assemble.Run.start r),
        UScalar.val (fictionet_layer_tcp.assemble.Run.«end» r)))
    (List.take (UScalar.val len) (rows).val)

section plan
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- An exhausted initial count cannot extend the sender's previous maximum
unless the actual source has entered Fast recovery. -/
theorem sendable_counted_initial_cap (c : conn.Conn B E) (unsent mss v : U64)
    (outside : c.incarnation.congestion.recovery ≠ .Fast)
    (edge : c.incarnation.send.una.val = c.incarnation.send.iss.val + 1)
    (exhausted : TcpProtoSpec.initialWindowSegments c.incarnation.congestion.mss.val ≤
      c.incarnation.send_cold.iw_sent.val)
    (run : output.Conn.sendable_counted iR iM eR eM c unsent mss = ok v) :
    v.val ≤ c.incarnation.send.max.val - c.incarnation.send.next.val := by
  obtain ⟨_, _, _, cap⟩ := sendable_counted_bounds iR iM eR eM c unsent mss v run
  apply cap outside edge
  split
  · have positive : 1 ≤ TcpProtoSpec.initialWindowSegments c.incarnation.congestion.mss.val := by
      unfold TcpProtoSpec.initialWindowSegments
      split_ifs <;> omega
    exact positive.trans exhausted
  · exact exhausted

#print axioms sendable_counted_initial_cap

/-- The text `sendable` allows: none, or what `fits` allows. -/
theorem sendable_val (c : conn.Conn B E) (v : U64) (h : output.Conn.sendable iR iM eR eM c = ok v) :
    v.val = 0 ∨ (c.incarnation.send.next.val + v.val ≤ c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val ∧
      v.val ≤ c.incarnation.agreed.send_mss.val) := by
  match (TcpEffect.sendable_effect iR iM eR eM c v).mp h with
  | .mk (u := u) (dm := dm) (mss_ok := hdm) (counted_ok := hc) .. =>
    have hdm_le := data_mss_le iR iM eR eM c dm hdm
    rcases sendable_counted_val iR iM eR eM c u dm v hc with h0 | ⟨h1, h2⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, le_trans h2 hdm_le⟩

/-- A planned segment that consumes sequence space before SND.MAX has outstanding flight. -/
theorem plan_earlier_occupied_outstanding (c : conn.Conn B E) (pl : output.Plan)
    (facts : PlanOk c pl) (next : c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (earlier : pl.seq < c.incarnation.send.max)
    (occupies : (pl.text.val > 0) ∨ ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)) :
    c.incarnation.send.una.val < c.incarnation.send.max.val := by
  rcases facts with ⟨sequence, _⟩ | ⟨sequence, _⟩ | ⟨sequence, _⟩ | ⟨_, empty, _, ack⟩
  · rw [sequence] at earlier
    exact Nat.lt_of_le_of_lt next earlier
  · rw [sequence] at earlier
    exact (Nat.lt_irrefl _ earlier).elim
  · exact Nat.lt_of_le_of_lt sequence earlier
  · rcases occupies with text | occupies
    · rw [empty] at text
      exact (Nat.lt_irrefl _ text).elim
    · have ackMask : (arrive.ACK &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
        rewrite [arrive.ACK_eq, arrive.SYN_eq, arrive.FIN_eq]
        decide
      exact (occupies (ack.symm ▸ ackMask)).elim

/-! ## The text, read from the send buffer -/

theorem rem_ok {ty : UScalarTy} (x y z : UScalar ty) (h : x % y = ok z) :
    y.val ≠ 0 ∧ z.val = x.val % y.val := by
  by_cases hy : y.val = 0
  · exfalso
    have : x % y = UScalar.rem x y := rfl
    rw [this] at h
    simp [UScalar.rem, hy] at h
  · refine ⟨hy, ?_⟩
    obtain ⟨z', hz', hv⟩ := ok_of_spec (UScalar.rem_spec x hy)
    rw [h] at hz'
    rw [ok_inj hz']; exact hv

end plan

end TcpLayerSegmentOut

#print axioms TcpLayerSegmentOut.plan_earlier_occupied_outstanding
