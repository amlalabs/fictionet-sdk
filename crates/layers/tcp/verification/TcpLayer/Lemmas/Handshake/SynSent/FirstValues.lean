import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Arrive.CrossingHostReads
import TcpLayer.Inv.TopInv.FirstValues

/-! # In SYN-SENT the peer's SYN gives its first MSS, its first Window Scale and timestamps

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

/-- `agree` turns timestamps on only for a SYN that has them. -/
theorem stamped_of_agree {B E : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c' : conn.Conn B E} {mss : Option U16} {ws : Option U8} {stamps : Option (U32 × U32)}
    {sack : fictionet_proto_tcp.segment.Permitted} {shift : U8} {syn : Segment}
    {timestamps : Option fictionet_proto_tcp.segment.Timestamps}
    (run : arrive.Conn.agree bR bM eR eM c mss ws stamps sack shift = ok c')
    (read : stamps = timestamps.map fun ts => (ts.value, ts.echo))
    (head : timestamps.map TcpSegmentRfc.tsPair = syn.tsValues.head?) (on : c'.agreed.stamps = .On) :
    syn.tsValues ≠ [] := by
  intro none_
  rw [none_] at head
  rw [read, Option.map_eq_none_iff.mp head] at run
  obtain ⟨-, off, offered⟩ := TcpLayerTier1.agree_parts bR bM eR eM _ _ _ _ _ _ _ run
  have isOff : c'.agreed.stamps = .Off := by
    cases offers : TcpLayerUser.connSynTimestampOffer c with
    | false => exact (off offers).1
    | true => exact (offered offers).1 rfl
  rw [on] at isOff; cases isOff

/-- The <SYN,ACK>'s values. -/
theorem synAck_firstOf {B E : Type} {c : conn.Conn B E} {mss : Option U16} {ws : Option U8} {shift : U8}
    {sg : arrive.Seg} {syn : Segment} (mssHead : mss.map (·.val) = syn.mssValues.head?)
    (wsHead : ws.map (·.val) = syn.wsValues.head?) (stamps : sg.stamps.isSome = !syn.tsValues.isEmpty) :
    FirstOf (TcpLayerTopHandshakeSynSentEstFields.synAckSpecAgreed c mss ws shift sg) syn := by
  refine .of_heads mssHead wsHead (fun m found => ?_) (fun s found => ?_) (fun on none_ => ?_)
  · obtain ⟨value, rfl, rfl⟩ := Option.map_eq_some_iff.mp found
    rfl
  · obtain ⟨value, rfl, rfl⟩ := Option.map_eq_some_iff.mp found
    exact capped_shift value
  · have has := stamps.symm.trans ((Bool.and_eq_true _ _).mp on).2
    rw [none_] at has; cases has

/-- A crossing <SYN>'s values. -/
theorem crossing_firstOf {B E : Type} {after : conn.Conn B E} {v : IpVersion} {mss : Option U16}
    {ws : Option U8} {syn : Segment} (mssHead : mss.map (·.val) = syn.mssValues.head?)
    (wsHead : ws.map (·.val) = syn.wsValues.head?)
    (shift : ∀ sh, ws = some sh → after.agreed.send_shift = if sh > 14#u8 then 14#u8 else sh)
    (stamped : after.agreed.stamps = .On → syn.tsValues ≠ []) :
    FirstOf (TcpLayerTopHandshakeSynSentCrossingArrive.crossingAgreed mss v after) syn := by
  refine .of_heads mssHead wsHead (fun m found => ?_) (fun s found => ?_) (fun on none_ => ?_)
  · obtain ⟨value, rfl, rfl⟩ := Option.map_eq_some_iff.mp found
    rfl
  · obtain ⟨value, rfl, rfl⟩ := Option.map_eq_some_iff.mp found
    exact (congrArg UScalar.val (shift value rfl)).trans (capped_shift value)
  · refine stamped ?_ none_
    change (match after.agreed.stamps with | .On => true | .Off => false) = true at on
    cases is : after.agreed.stamps with
    | On => rfl
    | Off => rw [is] at on; cases on

end TcpLayerTopHandshakeSynSentFirstValues
