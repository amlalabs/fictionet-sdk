import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import TcpSegment

/-! # The SACK blocks the ACK check reads are the segment's -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSackInv

variable {seg : TcpProtoSpec.Segment} {decoded : fictionet_proto_tcp.segment.Summary} {mode : conn.Sack}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}

/-- The dispatch passes the decoded blocks to the ACK check, or none when SACK is off or the segment carries none. With
SACK on they are the segment's. -/
theorem sack_read (rep : TcpSegmentRfc.Rep decoded seg.options)
    (passed : (sack = decoded.sack ∧ sack_len = decoded.sack_len) ∨
      (sack_len = 0#u8 ∧ (mode = .Off ∨ decoded.sack_len = 0#u8))) (on : mode = .On) :
    (sack.val.take sack_len.val).map TcpSegmentRfc.blk = seg.sackValues.flatten := by
  have values : seg.sackValues = seg.options.filterMap TcpSegmentRfc.sackOf := by
    unfold TcpProtoSpec.Segment.sackValues
    refine congrArg (List.filterMap · seg.options) (funext fun o => ?_)
    cases o <;> rfl
  rw [values, ← rep.sack]
  rcases passed with ⟨rfl, rfl⟩ | ⟨rfl, off | none⟩
  · rfl
  · rw [off] at on
    cases on
  · rw [none]
    rfl

/-- A segment without SACK options gives the ACK check no block. -/
theorem no_sack_read (rep : TcpSegmentRfc.Rep decoded seg.options)
    (passed : (sack = decoded.sack ∧ sack_len = decoded.sack_len) ∨
      (sack_len = 0#u8 ∧ (mode = .Off ∨ decoded.sack_len = 0#u8))) (bare : seg.sackValues = []) :
    ¬ (0 < sack_len.val ∧ mode = .On) := by
  rintro ⟨some, on⟩
  have none := congrArg List.length (sack_read rep passed on)
  have size := sack.property
  simp only [bare, List.length_map, List.length_take, List.flatten_nil, List.length_nil] at none
  scalar_tac

end TcpLayerSackInv
