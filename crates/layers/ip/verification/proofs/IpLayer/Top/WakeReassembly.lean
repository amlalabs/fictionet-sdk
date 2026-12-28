import IpLayer.Effect.Ip.Wake
import IpLayer.Lemmas.Queue.Front
import IpLayer.Lemmas.Queue.SlotPush
import IpLayer.Top.Routed.Inv

/-! # IP's wake against its open reassemblies

Whenever IP holds its routed invariant (`RoutedInv`), `Ip::wake` answers a finite time at or before
the deadline of every open reassembly. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `Ip::wake` answers a finite time at or before every open reassembly deadline. -/
theorem wake_le_reassembly {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : IpLayerHost.Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) :
    ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w ∧
      ∀ k r, (k, r) ∈ q.reasm → w.val ≠ U64.max ∧ w.val ≤ r.deadline := by
  obtain ⟨front, read, _⟩ := IpLayerQueue.front_spec mem s.host.icmp q.owed inv.owed
  obtain ⟨rows4, read4, _⟩ := inv.routes4Take
  obtain ⟨rows6, read6, _⟩ := inv.routes6Take
  obtain ⟨w, run, wakes⟩ :=
    IpEffect.ip_wake_effect mem s (Or.inr ⟨⟨rows4, read4⟩, rows6, read6⟩) ⟨front, read⟩
  refine ⟨w, run, fun k r inside => ?_⟩
  obtain ⟨_, hReasm⟩ := inv.reasm
  obtain ⟨ss, bs, hsl⟩ := hReasm.wf.memSlices
  obtain ⟨hearl, _, hqr_act⟩ := hReasm.matchSlices ss bs hsl.slots_ref hsl.memory_ref
  obtain ⟨i, hs⟩ := hqr_act k r inside
  have hmem_take : (ss.val[i]'hs.lt_len) ∈ ss.val.take s.reasm.count.val := by
    have htl : i < (ss.val.take s.reasm.count.val).length := by
      have hcnt := hsl.count_le; simp only [Slice.length] at hcnt
      have hlt := hs.lt_count; rw [List.length_take]; omega
    have heq : (ss.val.take s.reasm.count.val)[i]'htl = ss.val[i]'hs.lt_len := List.getElem_take
    rw [← heq]; exact List.getElem_mem htl
  have hle := IpLayerReassemble.minWake_le_mem _ _ hmem_take hs.active
  have hdl := hs.slot_matches.deadlineEq
  have hwake : IpLayerReassemble.slotWake (ss.val[i]'hs.lt_len).deadline ≤
      (ss.val[i]'hs.lt_len).deadline.val := by
    unfold IpLayerReassemble.slotWake; split_ifs <;> omega
  have hwake_lt : IpLayerReassemble.slotWake (ss.val[i]'hs.lt_len).deadline < U64.max := by
    unfold IpLayerReassemble.slotWake; split_ifs
    · have : 2 ≤ U64.max := by simp [U64.max, U64.numBits]
      omega
    · have : (ss.val[i]'hs.lt_len).deadline.val ≤ U64.max := by scalar_tac
      omega
  have early := wakes.le_earliest
  exact ⟨by omega, by omega⟩

end IpLayerTop
