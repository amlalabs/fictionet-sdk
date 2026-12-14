import RfcFormUdp.ResolutionReportSlot
import UdpLayer.Inv.CallRel
import UdpLayer.Lemmas.Bridge
import UdpLayer.Lemmas.Sim.ResolutionFailure

/-! Record the resolution wait of the selected socket in the UDP call history. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

theorem ResolutionCallRel.waiting {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {sock : Socket M P}
    (selected : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen = ok (some sock))
    (nonempty : sock.tx.len ≠ 0#usize)
    {packet : PendingSend} (head : (pendingAtRow s.chosen tagged).head? = some packet)
    (ipv6 : packet.request.destination.isV4 = false) (token : U64) :
    ∃ next after tagged',
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem s token = ok next ∧
      ResolutionCallRel mem c facts n next (l ++ [.notice (.waiting token.val)])
        (h ++ [.waiting token.val]) after tagged' ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  have within : s.chosen.val < n.val := by
    by_contra outside
    rw [rows.past s.rows n s.chosen related.sim.count (Nat.le_of_not_gt outside)] at selected
    cases Library.ok_inj selected
  obtain ⟨earlier, later, split, noEarlier, _⟩ := pendingAtRow_head_position head
  let marked : PendingSend := { packet with resolution := .waiting token.val }
  let tagged' := earlier ++ (s.chosen, marked) :: later
  let after := { q with pending := tagged'.map Prod.snd }
  have position : q.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd := by
    rw [← related.queueMap, split, List.map_append, List.map_cons]
  obtain ⟨next, run, heads, step⟩ := related.heads.waiting_step mem rows related.sim.count
    selected nonempty related.agrees head ipv6 position facts token
  obtain ⟨other, ran, sim⟩ := waiting_for_v6_sim mem rows related.sim token
  have sameNext := Library.ok_inj (ran.symm.trans run)
  subst other
  obtain ⟨other, ran, read⟩ := waiting_for_v6_effect mem rows s token
  have sameNext := Library.ok_inj (ran.symm.trans run)
  subst other
  obtain ⟨unchanged, absent⟩ | ⟨old, oldRead, _, _, read⟩ := read
  · rw [selected] at absent
    cases Library.ok_inj absent
  have sameSock : old = sock := (Option.some.inj (Library.ok_inj (selected.symm.trans oldRead))).symm
  subst old
  have rowQueues (i : Usize) :
      ((pendingAtRow i tagged').map PendingSend.requestAndSource) =
        (pendingAtRow i tagged).map PendingSend.requestAndSource := by
    by_cases chosen : i = s.chosen <;>
      simp [tagged', pendingAtRow, split, List.filterMap_append, chosen, eq_comm, marked,
        PendingSend.requestAndSource]
  have sameTail (i : Usize) :
      (pendingAtRow i tagged').drop 1 = (pendingAtRow i tagged).drop 1 := by
    by_cases chosen : i = s.chosen
    · subst i
      simp only [tagged', split, pendingAtRow, List.filterMap_append, List.filterMap_cons,
        ↓reduceIte]
      change (pendingAtRow s.chosen earlier ++ marked :: pendingAtRow s.chosen later).drop 1 =
        (pendingAtRow s.chosen earlier ++ packet :: pendingAtRow s.chosen later).drop 1
      rw [noEarlier]
      rfl
    · simp [tagged', split, pendingAtRow, List.filterMap_append, Ne.symm chosen]
  have nextHeads (i : Usize) :
      (pendingAtRow i tagged').head? =
        if i = s.chosen then some marked else (pendingAtRow i tagged).head? := by
    by_cases chosen : i = s.chosen
    · subst i
      simp only [tagged', pendingAtRow, List.filterMap_append, List.filterMap_cons, ↓reduceIte]
      change (pendingAtRow s.chosen earlier ++ marked :: pendingAtRow s.chosen later).head? = _
      rw [noEarlier]
      rfl
    · simp [tagged', split, pendingAtRow, List.filterMap_append, chosen, Ne.symm chosen]
  have committed : ResolutionEvent.step (Message := Msg) facts q (.notice (.waiting token.val)) after := by
    simpa only [after, tagged', marked, List.map_append, List.map_cons] using step
  have log := Rfc.Runs.snoc related.run committed
  have keep := extend_kept related.kept (es := [.notice (.waiting token.val)])
    (xs := [.waiting token.val]) ⟨after, log⟩ rfl rfl .nil .nil
  have sameUp : ups (h ++ [.waiting token.val]) = ups h := by
    rw [ups_append]
    exact List.append_nil _
  refine ⟨next, after, tagged', run,
    ⟨log, keep, ?_, committed.2.1, rfl, ?_, ?_, ?_, ?_, ?_⟩,
    fun stable => stable.waiting committed⟩
  · rw [sameUp]
    exact sim
  · simpa only [nextHeads] using heads
  · intro i new inside slot
    rw [rowQueues, sameUp]
    rw [read i] at slot
    by_cases chosen : i = s.chosen
    · subst i
      rw [ite_eq_left rfl, ite_eq_right nonempty] at slot
      obtain rfl := (Option.some.inj (Library.ok_inj slot)).symm
      have old := related.fifo s.chosen sock within selected
      exact ⟨old.handle, RxQueue.socket old.rx rfl rfl rfl rfl, old.tx⟩
    · rw [ite_eq_right chosen] at slot
      exact related.fifo i new inside slot
  · intro i p member
    rw [sameTail i] at member
    exact related.tailsReady i p member
  · intro entry member
    have source : entry.1.val < n.val ∧
        ∃ old, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows entry.1 = ok (some old) := by
      simp only [tagged', List.mem_append, List.mem_cons] at member
      rcases member with earlierMember | rfl | laterMember
      · exact related.tagPresent entry (by rw [split]; exact List.mem_append_left _ earlierMember)
      · exact ⟨within, sock, selected⟩
      · exact related.tagPresent entry
          (by rw [split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ laterMember))
    obtain ⟨inside, old, slot⟩ := source
    refine ⟨inside, ?_⟩
    rw [read entry.1]
    by_cases chosen : entry.1 = s.chosen
    · rw [ite_eq_left chosen]
      exact ⟨_, rfl⟩
    · rw [ite_eq_right chosen]
      exact ⟨old, slot⟩
  · intro i new inside slot empty
    rw [read i] at slot
    by_cases chosen : i = s.chosen
    · subst i
      rw [ite_eq_left rfl, ite_eq_right nonempty] at slot
      obtain rfl := (Option.some.inj (Library.ok_inj slot)).symm
      exact (nonempty empty).elim
    · rw [ite_eq_right chosen] at slot
      exact related.emptyReady i new inside slot empty

#print axioms ResolutionCallRel.waiting

end UdpLayerTop
