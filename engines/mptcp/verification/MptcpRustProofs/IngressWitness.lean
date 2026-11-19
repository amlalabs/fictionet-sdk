import MptcpRustProofs.Ingress
import Table

open Aeneas Aeneas.Std Result
open MptcpSpec MptcpEngine.Interface fictionet_engine_mptcp fictionet_proto_tcp

namespace MptcpRustProofs.Ingress

private def wire (version : U8) : Slice U8 :=
  Slice.from [2#u8, 4#u8, 5#u8, 180#u8, 1#u8, 1#u8,
    30#u8, 4#u8, 1#u8, 1#u8, 30#u8, 4#u8, version, 0x41#u8, 0#u8, 0#u8]
    (by change 16 ≤ Usize.max; scalar_tac)

private def descriptors : Slice tcp.TcpOption :=
  Slice.from [.MaximumSegmentSize 1460#u16, .Nop, .Nop,
    .Other 30#u8 ⟨8#usize, 10#usize⟩, .Other 30#u8 ⟨12#usize, 14#usize⟩, .End]
    (by change 6 ≤ Usize.max; scalar_tac)

private def segment (syn : Bool) (version : UInt8) : TcpSpec.Segment :=
  { header := { flags := { syn } },
    options := [.unknown 30 [1, 1], .unknown 30 [version, 0x41]] }

private def event (syn : Bool) (version : UInt8) : TcpSpec.Event :=
  .segment { segment := segment syn version } 0

private theorem v0_view : rawOptions (segment true 0) =
    descriptors.val.filterMap (optionView (wire 0#u8)) := by
  unfold descriptors wire optionView rawOptions segment optionBytes MptcpSpec.mptcpKind
  rfl

private theorem v1_view : rawOptions (segment true 1) =
    descriptors.val.filterMap (optionView (wire 1#u8)) := by
  unfold descriptors wire optionView rawOptions segment optionBytes MptcpSpec.mptcpKind
  rfl

theorem v0_syn_ignored : ingress.ignore_segment true descriptors (wire 0#u8) = ok true ∧
    EventIgnored (event true 0) := by
  have ignored : EventIgnored (event true 0) := by
    refine ⟨segment true 0, rfl, [30, 4, 0, 0x41], ?_, .capableExtensibility 0, rfl, ?_⟩
    · simp [rawOptions, optionBytes, segment, mptcpKind]
    · simp [CapableErrorReaction, tcpFlags, segment, TcpSpec.Segment.syn]
  have spec := ignore_event_spec (event true 0) (segment true 0) rfl descriptors (wire 0#u8) v0_view
  obtain ⟨out, actual, agrees⟩ := TableProofs.ok_of_spec spec
  rw [agrees.2 ignored] at actual
  exact ⟨actual, ignored⟩

theorem v1_syn_forwarded : ingress.ignore_segment true descriptors (wire 1#u8) = ok false ∧
    ¬ EventIgnored (event true 1) := by
  have forwarded : ¬ EventIgnored (event true 1) := by
    rintro ⟨p, arrives, raw, present, err, result, reject⟩
    change some (segment true 1) = some p at arrives
    cases arrives
    have included : raw = [30, 4, 1, 1] ∨ raw = [30, 4, 1, 0x41] := by
      simpa [rawOptions, optionBytes, segment, mptcpKind] using present
    rcases included with rfl | rfl
    · have parsed : decode (tcpFlags (segment true 1)) [30, 4, 1, 1] =
          .ok (.capable (.synV1 1 ⟨false, false, 1⟩)) := rfl
      rw [parsed] at result
      cases result
    · have parsed : decode (tcpFlags (segment true 1)) [30, 4, 1, 0x41] =
          .error (.capableExtensibility 1) := rfl
      rw [parsed] at result
      cases result
      exact reject (by simp [CapableErrorReaction])
  have spec := ignore_event_spec (event true 1) (segment true 1) rfl descriptors (wire 1#u8) v1_view
  obtain ⟨out, actual, agrees⟩ := TableProofs.ok_of_spec spec
  have no : out = false := Bool.eq_false_iff.mpr (forwarded ∘ agrees.1)
  rw [no] at actual
  exact ⟨actual, forwarded⟩

theorem ack_forwarded : ingress.ignore_segment false descriptors (wire 0#u8) = ok false := rfl

#print axioms v0_syn_ignored
#print axioms v1_syn_forwarded
#print axioms ack_forwarded

end MptcpRustProofs.Ingress
