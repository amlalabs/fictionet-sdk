import StackWork.Loops.DrainUdp
import StackWork.Udp.Pull
import UdpLayer.Step.NoHangs.Pull

/-! # Concrete work bound for the UDP report drain

Each continuing pull removes a queued send or consumes a pending send error.
The initial total send queue length bounds each individual queue throughout
the drain, so the same per-pull bound applies to every round. -/

open Aeneas Aeneas.Std Result Counted
open fictionet_layer_udp UdpLayerSim UdpLayerRfc UdpLayerNoHangs

set_option autoImplicit false

namespace fictionet_stack.Counted

variable {TM UM Buffer Runs TcpRows Owed Meta Payload UdpRows Addresses : Type}

unseal Bounded Down

/-- A drain uses at most one round more than the initial UDP rank. Its
per-round bound uses the initial total number of queued UDP datagrams. -/
theorem upper.drain_udp_sim_work
    (mem : memory.Memory UM Meta Payload UdpRows Addresses)
    (hMeta : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (s : upper.Transports TM UM Buffer Runs TcpRows Owed Meta Payload UdpRows Addresses)
    {c : Cfg} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s.udp q ups n) (now : U64) (facts : Udp.Host.Facts)
    (hSendFacts : facts.sendFacts = sendFactsOf c) (more : Bool) :
    Bounded (upper.Transports.Insts.Fictionet_stackUpper.pull_loop1 mem s now more)
      ((pullRank mem n s.udp + 1) *
        (StackWork.Udp.pullBound n.val (StackWork.Udp.addrLen c) (burst mem n s.udp) + 2)) := by
  let valid (u : Udp UM Meta Payload UdpRows Addresses) : Prop :=
    ∃ run above, Sim mem c u run above n ∧ burst mem n u ≤ burst mem n s.udp
  let cost := StackWork.Udp.pullBound n.val (StackWork.Udp.addrLen c) (burst mem n s.udp)
  refine upper.drain_udp_work mem now valid (pullRank mem n) cost ?_ ?_ s more ⟨q, ups, hs, Nat.le_refl _⟩
  · rintro u ⟨run, above, sim, length⟩ out work ran
    have queueBound (i : Usize) (sock : Socket Meta Payload)
        (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some sock)) :
        sock.tx.len.val ≤ burst mem n s.udp := by
      have below : i.val < n.val := by
        by_contra outside
        rw [hRows.past _ n i sim.count (Nat.le_of_not_gt outside)] at row
        simp at row
      exact (tx_len_le_burst mem below row).trans length
    obtain ⟨out', work', ran', bound⟩ :=
      StackWork.Udp.udp_pull_work mem hMeta hRows sim now facts hSendFacts queueBound
    have sameResult := ran.symm.trans ran'
    rw [Result.ok.injEq, Prod.mk.injEq] at sameResult
    rw [sameResult.2]
    exact bound
  · rintro u p u' work ⟨run, above, sim, length⟩ ran nonempty
    have pulled : udpPull mem u now = ok (p, u') :=
      (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull.down
        mem u now) (p, u') work ran
    cases p with
    | Nothing => exact False.elim (nonempty rfl)
    | Taken => exact False.elim (pull_not_taken mem hMeta hRows facts hSendFacts sim pulled)
    | Up report =>
      obtain ⟨⟨nextRun, nextSim⟩, lower⟩ :=
        up_preserves_and_lowers mem hMeta hRows facts hSendFacts sim pulled
      have kept : burst mem n u' ≤ burst mem n u := by
        have errorBound := errs_le u
        unfold pullRank at lower
        omega
      exact ⟨⟨nextRun, above ++ [.record report], nextSim, kept.trans length⟩, lower⟩

#print axioms upper.drain_udp_sim_work

end fictionet_stack.Counted
