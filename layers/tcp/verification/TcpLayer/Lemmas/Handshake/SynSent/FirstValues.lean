import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Arrive.CrossingHostReads
import TcpLayer.Inv.TopInv.FirstValues

/-! # In SYN-SENT the peer's SYN gives its first MSS and its first Window Scale

The decoded segment has the first value of each option (`TcpSegmentRfc.Rep`); the row agrees on them, from the
<SYN,ACK> (`synAckSpecAgreed`) or from a crossing <SYN> (`crossingAgreed`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentFirstValues

theorem capped_shift (sh : U8) : (if sh > 14#u8 then 14#u8 else sh).val = effectiveShift sh.val := by
  change _ = min sh.val 14
  split <;> rename_i above <;> scalar_tac

/-- The <SYN,ACK>'s values. -/
theorem synAck_firstOf {B E : Type} {c : conn.Conn B E} {mss : Option U16} {ws : Option U8} {shift : U8}
    {sg : arrive.Seg} {syn : Segment} (mssHead : mss.map (·.val) = syn.mssValues.head?)
    (wsHead : ws.map (·.val) = syn.wsValues.head?) :
    FirstOf (TcpLayerTopHandshakeSynSentEstFields.synAckSpecAgreed c mss ws shift sg) syn := by
  refine .of_heads mssHead wsHead (fun m found => ?_) (fun s found => ?_)
  · obtain ⟨value, rfl, rfl⟩ := Option.map_eq_some_iff.mp found
    rfl
  · obtain ⟨value, rfl, rfl⟩ := Option.map_eq_some_iff.mp found
    exact capped_shift value

/-- A crossing <SYN>'s values. -/
theorem crossing_firstOf {B E : Type} {after : conn.Conn B E} {v : IpVersion} {mss : Option U16}
    {ws : Option U8} {syn : Segment} (mssHead : mss.map (·.val) = syn.mssValues.head?)
    (wsHead : ws.map (·.val) = syn.wsValues.head?)
    (shift : ∀ sh, ws = some sh → after.agreed.send_shift = if sh > 14#u8 then 14#u8 else sh) :
    FirstOf (TcpLayerTopHandshakeSynSentCrossingArrive.crossingAgreed mss v after) syn := by
  refine .of_heads mssHead wsHead (fun m found => ?_) (fun s found => ?_)
  · obtain ⟨value, rfl, rfl⟩ := Option.map_eq_some_iff.mp found
    rfl
  · obtain ⟨value, rfl, rfl⟩ := Option.map_eq_some_iff.mp found
    exact (congrArg UScalar.val (shift value rfl)).trans (capped_shift value)

end TcpLayerTopHandshakeSynSentFirstValues
