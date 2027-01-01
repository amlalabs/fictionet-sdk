import FictionetProtoDnsCounted.dns_message_Compressed
import FictionetProtoDnsCounted.dns_message_NameScan_advance_byte
import FictionetProtoDnsCounted.dns_message_NameScan_at_tag
import FictionetProtoDnsCounted.dns_message_NameScan_byte
import FictionetProtoDnsCounted.dns_message_NameScan_octet
import FictionetProtoDnsCounted.dns_message_NameScan_record
import FictionetProtoDnsCounted.dns_message_NameScan_take
import ProtoDnsWork.Loops

/-! # One octet of a name

The last octet of a name also keeps its labels, at most 128. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_dns.Counted


theorem dns_message.NameScan.finish_name.bounded (scan : dns_message.NameScan) (suffix : U8) (lengths : Array U8 16384#usize)
    (labels : Array (U16 × U8) 128#usize) : Bounded (dns_message.NameScan.finish_name scan suffix lengths labels) 129 := by
  have few {all : Slice (U16 × U8)} {found result kept iter} (view : Std.lift (Array.to_slice labels) = ok all)
      (get : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice (U16 × U8)) all { «end» := scan.have } = ok found)
      (some : core.option.Option.ok_or found dns_message.Error.Length = ok result)
      (goes : core.result.Result.Insts.CoreOpsTry.branch result = ok (.Continue kept))
      (start : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter kept = ok iter) : iter.slice.len.val - iter.i ≤ 128 := by
    simp only [Std.lift, ok.injEq, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get] at view get
    split at get <;> simp only [ok.injEq] at get <;> subst get <;>
      simp only [core.option.Option.ok_or, ok.injEq] at some <;> subst some <;>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq, reduceCtorEq, core.ops.control_flow.ControlFlow.Continue.injEq] at goes
    subst goes
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, ok.injEq] at start
    subst start
    have places : all.val.length = 128 := by simp [← view]
    have := List.slice_length_le 0 scan.have.val all.val
    simp_all [Slice.len]
  unfold dns_message.NameScan.finish_name
  bound_walk
  · have := few (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    omega
  · decide

counted_cost dns_message.NameScan.octet
counted_cost dns_message.NameScan.advance_byte
counted_cost dns_message.NameScan.byte

end fictionet_proto_dns.Counted
