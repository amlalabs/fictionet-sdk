import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Record.Responder.Arena

/-! # The conjunctions of `answer_overflow_rfc`, by name

`answer_overflow_rfc` (`Top/Responder/Overflow.lean`) is stated with two
conjunctions, kept as the acceptance file pins them: the six arenas lawful,
each spelled out, and the six facts of the reply. Here each gets a name:

* `arenas_lawful_iff`: the six spelled-out arenas are `MemoryLawful`.
* `OverflowReply`, `overflowReply_iff`: the reply's six facts, by name. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderOverflow

variable {M Z R B O S X : Type}

-- `MemoryLawful` as the conjunction of its six arenas.
mk_iff_of_inductive_prop DnsResponderArena.MemoryLawful DnsResponderOverflow.memoryLawful_iff

/-- An arena lawful as the theorem spells it: `as_mut` hands out what
`as_ref` reads, and the write-back stores the slice written. -/
def SpelledLawful {A T : Type} (r : core.convert.AsRef A (Slice T)) (m : core.convert.AsMut A (Slice T)) :
    Prop :=
  ∀ x, ∃ s back, m.as_mut x = ok (s, back) ∧ r.as_ref x = ok s ∧
    ∀ s', Slice.length s' = Slice.length s → r.as_ref (back s') = ok s'

/-- The six spelled-out arenas of `answer_overflow_rfc` are `MemoryLawful`. -/
theorem arenas_lawful_iff (MI : responder.Memory M Z R B O S X) :
    (SpelledLawful MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst
        MI.coreconvertAsMutSelf_ZonesSliceZoneRowInst ∧
      SpelledLawful MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst
        MI.coreconvertAsMutSelf_RecordsSliceRecordRowInst ∧
      SpelledLawful MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst
        MI.coreconvertAsMutSelf_BlockedSliceBlockedRowInst ∧
      SpelledLawful MI.coreconvertAsRefSelf_OctetsSliceU8Inst MI.coreconvertAsMutSelf_OctetsSliceU8Inst ∧
      SpelledLawful MI.coreconvertAsRefSelf_StageSliceU8Inst MI.coreconvertAsMutSelf_StageSliceU8Inst ∧
      SpelledLawful MI.coreconvertAsRefSelf_SectionsSliceRecordInst
        MI.coreconvertAsMutSelf_SectionsSliceRecordInst) ↔
      DnsResponderArena.MemoryLawful MI := by
  simp only [SpelledLawful, ← DnsResponderArena.lawful_iff_spelled]
  exact (memoryLawful_iff MI).symm

/-- The reply `answer_overflow_rfc` states: the first `length` octets of
`out'` decode to `r`, a FORMERR response (`Dns.StandardQuestionError`) with
QR set, the query's ID, no question, meeting the sender rules. -/
@[mk_iff overflowReply_fields]
structure OverflowReply (qm : Dns.Message) (length : Std.Usize) (out' : Slice Std.U8) (r : Dns.Message) :
    Prop where
  decode : Dns.decode ((List.map (fun b : U8 => UInt8.ofBitVec b.bv) out'.val).take length.val) = .ok r
  error : Dns.StandardQuestionError qm r
  qr : r.header.qr = true
  id : r.header.id = qm.header.id
  question : r.question = []
  sender : Dns.SenderRules r

/-- The reply conjunction of `answer_overflow_rfc` is `OverflowReply`. -/
theorem overflowReply_iff {qm : Dns.Message} {length : Std.Usize} {out' : Slice Std.U8} {r : Dns.Message} :
    (Dns.decode ((List.map (fun b : U8 => UInt8.ofBitVec b.bv) out'.val).take length.val) = .ok r ∧
      Dns.StandardQuestionError qm r ∧ r.header.qr = true ∧ r.header.id = qm.header.id ∧
      r.question = [] ∧ Dns.SenderRules r) ↔ OverflowReply qm length out' r :=
  (overflowReply_fields qm length out' r).symm

end DnsResponderOverflow
