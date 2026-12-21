import StackProofs.Top.Glue.PollEntryLiveDrain
import StackProofs.Top.Glue.PollEgressUdpLive

/-! Configuration drains old errors, applies size limits, drains new
errors, then checks sources. None of these steps can fill a send queue. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P D A : Type} {mem : memory.Memory UM U P D A}
  {u after : Udp UM U P D A} {named : Usize}

local notation "ops" => mem.fictionet_corelayerRowsSelf_RowsSocketInst

namespace PrefixUdp

private theorem check_loop (law : RowsLawful ops)
    (s4 : U32) (s6 : U128) (addresses : A) (count : Usize) (base : Udp UM U P D A) :
    ∀ t i out, Udp.check_sources_loop mem t s4 s6 addresses count i = ok out →
      PrefixUdp mem named { base with rows := t } → PrefixUdp mem named { base with rows := out } := by
  apply Udp.check_sources_loop.fixpoint_induct mem s4 s6 addresses count
    (motive := fun loop => ∀ t i out, loop t i = ok out →
      PrefixUdp mem named { base with rows := t } → PrefixUdp mem named { base with rows := out })
  · exact Loop.answers_admissible2 _
  · intro loop ih t i out run ready
    dsimp only at run
    split at run
    · obtain ⟨⟨o, back⟩, row, run⟩ := Library.bind_ok_inv run
      obtain ⟨newRows, update, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, _, run⟩ := Library.bind_ok_inv run
      apply ih newRows next out run
      cases o with
      | none =>
        cases Library.ok_inj update
        rw [law.2.2.2 _ _ _ row]
        exact ready
      | some old =>
        obtain ⟨_, checked, update⟩ := Library.bind_ok_inv update
        cases Library.ok_inj update
        exact write_same_length law ready row (checked_source_keeps_tx (mem := mem) checked)
    · cases Library.ok_inj run
      exact ready

theorem checked (law : RowsLawful ops) (live : PrefixUdp mem named u)
    (run : Udp.check_sources mem u = ok after) :
    PrefixUdp mem named after ∧ after.send_error = u.send_error ∧ after.too_big = u.too_big ∧
      after.chosen = u.chosen := by
  unfold Udp.check_sources at run
  obtain ⟨s4, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨n, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, loop, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  have kept := check_loop law s4 u.source6 u.addresses n u u.rows 0#usize out loop live
  exact ⟨⟨kept.readable, kept.empty⟩, rfl, rfl, rfl⟩

private theorem resized {max4 max6} (law : RowsLawful ops) (live : PrefixUdp mem named u)
    (run : Udp.set_sizes mem u max4 max6 = ok after) :
    PrefixUdp mem named after ∧ after.too_big = u.too_big ∧ after.chosen = u.chosen := by
  unfold Udp.set_sizes at run
  dsimp only at run
  split at run
  · have before : PrefixUdp mem named { u with size4_max := max4, size6_max := max6 } :=
      ⟨live.readable, live.empty⟩
    obtain ⟨kept, _, chosen⟩ := drop_unfit law before run
    have lesson := udp_drop_unfit_keeps_too_big mem run
    exact ⟨kept, lesson, chosen⟩
  · cases Library.ok_inj run
    exact ⟨⟨live.readable, live.empty⟩, rfl, rfl⟩

private theorem drained {now} (law : RowsLawful ops) (live : PrefixUdp mem named u)
    (run : UdpSendErrorDrain mem now u after) :
    PrefixUdp mem named after ∧ after.too_big = u.too_big ∧ after.chosen = u.chosen := by
  obtain ⟨kept, -, chosen⟩ := error_drain law live run
  refine ⟨kept, ?_, chosen⟩
  clear kept chosen live
  induction run with
  | done => rfl
  | step _ pull _ ih =>
    obtain ⟨_, read⟩ : ∃ p, (udpLayerTakes mem).pull _ _ = ok (p, _) := ⟨_, pull⟩
    exact ih.trans (udp_pull_keeps_too_big mem read)

theorem sizes {udp : sockets.UdpMemory UM UE U P D A}
    {before next : sockets.udp.UdpSockets UM UE U P D A} {max4 max6 now}
    (law : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (live : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst named before.udp)
    (run : sockets.udp.UdpSockets.set_sizes udp before max4 max6 now = ok next) :
    PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst named next.udp ∧ next.count = before.count ∧
      next.udp.send_error = none ∧ next.udp.too_big = before.udp.too_big ∧
      next.udp.chosen = before.udp.chosen := by
  unfold sockets.udp.UdpSockets.set_sizes at run
  obtain ⟨out, loop, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, resize, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨out', loop', run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨first, _, _, _, count, _⟩ := set_sizes_loop0_to_drain udp now before out loop
  obtain ⟨last, empty, _, _, count', _⟩ := set_sizes_loop1_to_drain udp now _ out' loop'
  obtain ⟨ready, lesson, pick⟩ := drained law live first
  obtain ⟨middle, lesson', pick'⟩ := resized law ready resize
  obtain ⟨final, lesson'', pick''⟩ := drained law middle last
  exact ⟨final, count'.trans count, empty, lesson''.trans (lesson'.trans lesson), pick''.trans (pick'.trans pick)⟩

#print axioms checked
#print axioms sizes

end PrefixUdp

end StackGlue.Poll
