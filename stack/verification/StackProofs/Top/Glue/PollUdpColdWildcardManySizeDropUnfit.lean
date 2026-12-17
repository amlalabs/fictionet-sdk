import StackProofs.Top.Glue.PollUdpColdWildcardManySizePop
import StackProofs.Top.Glue.PollUdpColdWildcardManySizeState

/-! # One `Udp.drop_unfit` pass with queued cold UDP wildcards

The pass drops at most one entry. When that entry is a tracked wildcard the
ordinary run does not move; when it is an ordinary packet the run holds it until
the pull reports it (`StagedUnfit`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManySizeDropUnfit

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsSizeDu (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- A nonempty row, read as its first entry and the rest. -/
theorem ColdWildcardManyBody.head_queue {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n i : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {sock : Socket U P}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal)
    (inside : i.val < n.val) (hRow : (uRowsSizeDu mem).row s.rows i = ok (some sock))
    (hLen : sock.tx.len ≠ 0#usize) :
    ∃ m es met pay, ColdWildcardManyTxQueue mem c q.udp.host.ports q.udp.host.bootstrap tracked i
      sock.tx (pendingAtRow i tagged) (m :: es) met pay := by
  obtain ⟨es, met, pay, queue⟩ := (b.fifo i sock inside hRow).tx
  cases es with
  | nil => exact (hLen (UScalar.eq_of_val_eq queue.view.len)).elim
  | cons m es => exact ⟨m, es, met, pay, queue⟩

theorem ColdWildcardManyBody.drop_unfit_step {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s s' : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    (rows : RowsOk (uRowsSizeDu mem)) (free : s.send_error = none)
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked none)
    (run : Udp.drop_unfit mem s = ok s') :
    ∃ drops tracked' refusal',
      ColdWildcardManySizeOutcome mem s s' s.size4_max s.size6_max n tracked none
        drops tracked' refusal' ∧
      ColdWildcardManySizeMode mem c s' q ups n tagged tracked' refusal' := by
  have noErrors : q.udp.errors = [] := by
    have := b.report; rw [ColdWildcardManyReport, free] at this; exact this
  cases drop_unfit_exact mem b.count run with
  | none fit same_ => subst same_; exact ⟨_, _, _, .allFit free fit rfl, .normal (Or.inl free) b⟩
  | dropped i sock m popped lim lenLim inside earlierFit unfit refuse limEq lenEq next =>
    have hLen : sock.tx.len ≠ 0#usize := fun h => by
      have := unfit.front; unfold Queue.front at this
      simp only [h, ↓reduceIte] at this; cases Library.ok_inj this
    obtain ⟨m', es, met, pay, queue⟩ := b.head_queue inside unfit.row hLen
    obtain rfl : m' = m := Option.some.inj (Library.ok_inj ((front_view
      mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
      queue.view).symm.trans unfit.front))
    obtain ⟨tx', taken⟩ := refuse_takes_head rows unfit.row queue.view refuse
    let d : ColdWildcardManyDrop := ⟨i, m', coldWildcardOccAt tracked i 0, .Sent (.Refused .DoesNotFit)⟩
    have rowsEq : s'.rows = popped.rows := by rw [next]
    have gone : ColdWildcardDropAt mem s.size4_max s.size6_max s.rows tracked d s'.rows
        (coldWildcardAfterDrops (coldWildcardOneGone i) tracked) := by
      rw [rowsEq]
      exact ⟨⟨sock, tx', es, met, pay, unfit.row, taken.rowAt, .unfit unfit.notFailed unfit.unfit rfl,
        queue.view, taken.view, fun occ h => queue.head_match occ h⟩, taken.rowOther, taken.count, rfl, rfl⟩
    have frame : s' = { s with
        size4_max := s.size4_max, size6_max := s.size6_max, rows := s'.rows,
        send_error := some (.TooLarge lenLim), send_error_at := UNFIT } := by
      rw [rowsEq, next]; conv_lhs => rw [taken.frame]
    have outcome := ColdWildcardManySizeOutcome.dropped (refusal := none) d _ lenLim free inside
      earlierFit gone rfl frame
    refine ⟨[d], _, _, outcome, ?_⟩
    cases hFirst : coldWildcardAt tracked i 0 with
    | true =>
      obtain ⟨occ, hOcc⟩ := Option.isSome_iff_exists.mp ((coldWildcardAt_eq_isSome _ _ _).symm.trans hFirst)
      rw [show d.occ = some occ from hOcc, next]
      exact .unfitWildcard occ lenLim rfl rfl (b.pop_wildcard inside unfit.row queue hFirst taken free UNFIT)
    | false =>
      obtain ⟨earlier, packet, later, split, noEarlier, status, sent, body⟩ :=
        b.pop_ordinary inside unfit.row queue hFirst taken none UNFIT q.udp.host.sent [] rfl
          (Nat.zero_le _) (Or.inl rfl) (Or.inl free.symm)
      have hOcc : d.occ = none :=
        Option.not_isSome_iff_eq_none.mp (by rw [← coldWildcardAt_eq_isSome, hFirst]; simp)
      have notFailed : packet.resolution.isFailed = false := by
        have hWait := unfit.notFailed
        generalize sock.wait_v6 = w at status hWait
        generalize packet.resolution = r at status
        cases status with
        | failed _ => exact (hWait rfl).elim
        | _ => rfl
      have tooLarge : ¬ Udp.Host.SendFits
          (sendFactsOf c q.udp.host.ports q.udp.host.bootstrap packet.request) packet.request := by
        intro fits
        have hTrue := (sent.fits_family_iff (UdpRing.layout_bounds queue.view.layout (UdpQueue.run m')
          (List.mem_map.2 ⟨m', List.mem_cons_self, rfl⟩))).mpr fits
        rw [← b.config.size4_max, ← b.config.size6_max, unfit.unfit] at hTrue
        cases Library.ok_inj hTrue
      let st : StagedUnfit c q tagged :=
        ⟨i, packet, earlier, later, split, noEarlier, notFailed, tooLarge, .TooLarge lenLim⟩
      have popEq : st.poppedRun = coldWildcardRunWith q (earlier ++ later) q.udp.host.sent [] := by
        unfold StagedUnfit.poppedRun coldWildcardRunWith; rw [← noErrors]
      rw [hOcc, next]
      exact .unfitOrdinary st rfl rfl noErrors b.agrees b.queueMap (by rw [popEq]; exact body)

end ColdWildcardManySizeDropUnfit

#print axioms ColdWildcardManyBody.drop_unfit_step

end StackGlue.Poll
