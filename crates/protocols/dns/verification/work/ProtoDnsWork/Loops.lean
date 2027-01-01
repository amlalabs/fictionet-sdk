import FictionetProtoDnsCounted.dns_message_NameScan_finish_name_loop
import FictionetProtoDnsCounted.dns_message_ReadMessage_advance_loop
import ProtoDnsWork.Taken

/-! # The two loops of the reader that take no octets

At the end of a name its labels are kept, at most 128. After an event, the sections with no records left are passed, at most four. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_dns.Counted

theorem dns_message.NameScan.finish_name_loop_rounds_le (iter : core.slice.iter.Iter (U16 × U8)) (lengths : Array U8 16384#usize) (total : U8)
    (valid : core.result.Result Bool dns_message.Error) :
    Bounded (dns_message.NameScan.finish_name_loop iter lengths total valid) (iter.slice.len - iter.i) := by
  generalize left : iter.slice.len.val - iter.i = n
  induction n using Nat.strongRecOn generalizing iter lengths valid with
  | ind n ih =>
  have more {x next} (step : core.slice.iter.IteratorSliceIter.next iter = ok (some x, next)) :
      iter.i < iter.slice.len.val ∧ next.slice.len.val - next.i = n - 1 := by
    simp only [core.slice.iter.IteratorSliceIter.next] at step
    split at step <;> simp only [ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at step
    obtain ⟨-, rfl⟩ := step
    exact ⟨by assumption, by simp only; omega⟩
  have rest {x next} (step : core.slice.iter.IteratorSliceIter.next iter = ok (some x, next)) lengths valid :
      Bounded (dns_message.NameScan.finish_name_loop next lengths total valid) (n - 1) :=
    ih _ (by have := more step; omega) next lengths valid (more step).2
  rw [dns_message.NameScan.finish_name_loop]
  bound_walk
  all_goals have := more (by assumption)
  all_goals omega

theorem dns_message.ReadMessage.advance_loop_rounds_le (reader : dns_message.ReadMessage) :
    Bounded (dns_message.ReadMessage.advance_loop reader) (4 - reader.section.val) := by
  generalize left : 4 - reader.section.val = n
  induction n using Nat.strongRecOn generalizing reader with
  | ind n ih =>
  rw [dns_message.ReadMessage.advance_loop]
  have four {s} (view : Std.lift (Array.to_slice reader.counts) = ok s) : s.len.val = 4 := by
    simp only [Std.lift, ok.injEq] at view
    simp [← view]
  have next {m} (step : Std.lift (core.num.Usize.saturating_add reader.section 1#usize) = ok m) (few : reader.section.val < 4) :
      m.val = reader.section.val + 1 := by
    rw [saturating_add_ok step]
    scalar_tac
  bound_walk
  all_goals have := four (by assumption)
  all_goals try have := next (by assumption) (by scalar_tac)
  all_goals scalar_tac

end fictionet_proto_dns.Counted
