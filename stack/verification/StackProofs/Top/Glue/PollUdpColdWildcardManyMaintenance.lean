import StackProofs.Top.Glue.PollUdpColdWildcardManyArriveBody
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFrame
import UdpLayer.Lemmas.Sim.Deferred

/-! # Native UDP `unblocked` and `learned` with any number of queued cold wildcards

`Layer.unblocked` clears the deferral marks and `LearnsTooBig.learned` takes the
stored path size notice. Neither is an event of the UDP model: the ordinary run,
the pull history, the wildcard log, every tracked wildcard with its index and
phase, and a pending local refusal are the same after the call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyMaintenance

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpLayer" mem =>
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal mem
local notation "UdpLearns" mem => Udp.Insts.Fictionet_coreLayerLearnsTooBig mem
private abbrev uRowsMt (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- What native `Layer.unblocked` returns on `s`. With no deferral recorded
(`deferred_at = U64::MAX`) the state is returned as it is, marks included.
Otherwise every socket's deferral mark is cleared and no other field changes. -/
structure UdpUnblocked (mem : memory.Memory UM U P Rows Addr) (s next : UdpState) : Prop where
  fields : next = { s with rows := next.rows, deferred_at := core.num.U64.MAX }
  count : (uRowsMt mem).count next.rows = (uRowsMt mem).count s.rows
  row : ∀ i, (uRowsMt mem).row next.rows i = do
    let place ← (uRowsMt mem).row s.rows i
    ok (place.map fun sock =>
      { sock with deferred := if s.deferred_at = core.num.U64.MAX then sock.deferred else false })
  quiet : s.deferred_at = core.num.U64.MAX → next = s

/-- The native run of `Layer.unblocked`, read back from its result. -/
theorem udp_unblocked_of_run {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsMt mem))
    {n : Usize} {s next : UdpState} (count : (uRowsMt mem).count s.rows = ok n)
    (run : (UdpLayer mem).unblocked s = ok next) :
    UdpUnblocked mem s next ∧ UdpEverySocket mem (fun sock =>
      { sock with deferred := if s.deferred_at = core.num.U64.MAX then sock.deferred else false })
      s.rows next.rows := by
  suffices read : UdpUnblocked mem s next from ⟨read, read.count, read.row⟩
  change Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok next at run
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked at run
  by_cases quiet : s.deferred_at = core.num.U64.MAX
  · simp only [quiet, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at run
    obtain rfl := Library.ok_inj run
    refine ⟨by rw [← quiet], rfl, fun i => ?_, fun _ => rfl⟩
    obtain ⟨place, _, acc⟩ := rows.law.agree s.rows i
    simp only [acc.row, Std.bind_ok, quiet, ↓reduceIte]
    cases place <;> rfl
  · obtain ⟨after, cleared⟩ := clear_deferred_loop_spec mem rows n n.val 0#usize s.rows
      (by simp) (by simp) count
    unfold Udp.clear_deferred at run
    simp only [bne_iff_ne, ne_eq, quiet, not_false_eq_true, ↓reduceIte, count, cleared.loop,
      Std.bind_ok] at run
    obtain rfl := Library.ok_inj run
    refine ⟨rfl, cleared.row_count.trans count.symm, fun i => ?_, fun h => (quiet h).elim⟩
    simp only [quiet, ↓reduceIte]
    obtain ⟨place, _, acc⟩ := rows.law.agree s.rows i
    rw [acc.row, Std.bind_ok]
    by_cases inside : i.val < n.val
    · cases place with
      | none => exact (cleared.after i (by simp) inside).1 acc.row
      | some sock => exact (cleared.after i (by simp) inside).2 sock acc.row
    · have past := fun r h => rows.past r n i h (Nat.le_of_not_gt inside)
      obtain rfl := Library.ok_inj ((past s.rows count).symm.trans acc.row)
      exact past after cleared.row_count

/-- Clear only native deferrals. The exact tracked queue and occupied report
slot survive whether or not the ordinary run's report slot is already sound. -/
theorem ColdWildcardManyBody.unblocked {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful (uRowsMt mem))
    {c₀ : Cfg} {n : Usize} {s next : UdpState}
    {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (body : ColdWildcardManyBody mem (cfgWithLive c₀ q.live) s q.res
      (ups (projectUdpHistory h)) n tagged tracked refusal)
    (run : (UdpLayer mem).unblocked s = ok next) :
    UdpUnblocked mem s next ∧ SameSendQueues mem s.rows next.rows ∧
    (∀ t ∈ tracked, t.Kept mem s.rows next.rows) ∧
    (next.send_error = s.send_error ∧ next.send_error_at = s.send_error_at) ∧
    ColdWildcardManyBody mem (cfgWithLive c₀ q.live) next q.res
      (ups (projectUdpHistory h)) n tagged tracked refusal := by
  obtain ⟨read, all⟩ := udp_unblocked_of_run (udpRowsOkOfLawful law) body.count run
  have sameTx := all.sameSendQueues (udpRowsOkOfLawful law) fun sock => ⟨rfl, rfl⟩
  rw [← coldWildcardOrdinaryState_rows refusal s] at all
  have table := body.toNonTx.1.with_sockets next.deferred_at all fun sock => ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  have sameFields : coldWildcardOrdinaryState refusal next =
      { coldWildcardOrdinaryState refusal s with rows := next.rows, deferred_at := next.deferred_at } := by
    conv_lhs => rw [read.fields]
    conv_rhs => rw [read.fields]
    cases refusal <;> rfl
  rw [← sameFields] at table
  have chosen : next.chosen = s.chosen := by rw [read.fields]
  have error : next.send_error = s.send_error ∧ next.send_error_at = s.send_error_at := by
    rw [read.fields]; exact ⟨rfl, rfl⟩
  obtain ⟨body, kept⟩ := body.with_nonTx table sameTx rfl chosen error
  exact ⟨read, sameTx, kept, error, body⟩

/-- Native `Layer.unblocked` on the table state: the same ordinary run `q` and
tagged packets. -/
theorem ColdWildcardManyTableState.unblocked {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful (uRowsMt mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent}
    (st : ColdWildcardManyTableState mem c₀ facts₀ n s l h q tagged tracked refusal wcLog)
    (run : (UdpLayer mem).unblocked s = ok next) :
    UdpUnblocked mem s next ∧ SameSendQueues mem s.rows next.rows ∧
    (∀ t ∈ tracked, t.Kept mem s.rows next.rows) ∧
    ColdWildcardManyTableState mem c₀ facts₀ n next l h q tagged tracked refusal wcLog := by
  obtain ⟨read, sameTx, kept, _, body⟩ := st.body.unblocked law run
  exact ⟨read, sameTx, kept, st.run, st.kept, body.config.send_error, body, st.slotSound⟩

/-- Native `Layer.unblocked` with any number of queued cold wildcards, none
included, in any queued phase, with or without a pending local refusal. -/
theorem coldWildcardMany_unblocked_of_run {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful (uRowsMt mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h tracked refusal wcLog)
    (run : (UdpLayer mem).unblocked s = ok next) :
    UdpUnblocked mem s next ∧ SameSendQueues mem s.rows next.rows ∧
    (next.send_error = s.send_error ∧ next.send_error_at = s.send_error_at) ∧
    (∀ t ∈ tracked, t.Kept mem s.rows next.rows) ∧
    ColdWildcardManyRel mem c₀ facts₀ n next l h tracked refusal wcLog := by
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨read, sameTx, kept, after⟩ := st.unblocked law run
  exact ⟨read, sameTx, by rw [read.fields]; exact ⟨rfl, rfl⟩, kept, q, tagged, after⟩

/-- Native `LearnsTooBig.learned` on the table state: the same ordinary run `q`
and tagged packets. -/
theorem ColdWildcardManyTableState.learned {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {lesson : Option fictionet_interface_datagrams.TooBig}
    (st : ColdWildcardManyTableState mem c₀ facts₀ n s l h q tagged tracked refusal wcLog)
    (run : (UdpLearns mem).learned s = ok (lesson, next)) :
    lesson = s.too_big ∧ next = { s with too_big := none } ∧
    ColdWildcardManyTableState mem c₀ facts₀ n next l h q tagged tracked refusal wcLog := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
  exact ⟨rfl, rfl, { st with body := { st.body with } }⟩

/-- Native `LearnsTooBig.learned` with any number of queued cold wildcards: it
returns the stored notice, empties that field, and changes nothing else. -/
theorem coldWildcardMany_learned_of_run {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful (uRowsMt mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {lesson : Option fictionet_interface_datagrams.TooBig}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h tracked refusal wcLog)
    (run : (UdpLearns mem).learned s = ok (lesson, next)) :
    lesson = s.too_big ∧ next = { s with too_big := none } ∧
    (∀ t ∈ tracked, t.Kept mem s.rows next.rows) ∧
    ColdWildcardManyRel mem c₀ facts₀ n next l h tracked refusal wcLog := by
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨answer, read, after⟩ := st.learned run
  refine ⟨answer, read, ?_, q, tagged, after⟩
  rw [read]
  exact st.body.kept_of_sameTx (.refl (udpRowsOkOfLawful law) s.rows)

/-- With nothing tracked both calls keep the ordinary retained relation. -/
theorem coldWildcardMany_unblocked_untracked {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful (uRowsMt mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (rel : RetainedUdpBundleRel mem c₀ facts₀ n s l h)
    (run : (UdpLayer mem).unblocked s = ok next) :
    UdpUnblocked mem s next ∧ RetainedUdpBundleRel mem c₀ facts₀ n next l h := by
  obtain ⟨read, _, _, _, after⟩ := coldWildcardMany_unblocked_of_run law
    (coldWildcardMany_nil_iff (wcLog := []).mpr rel) run
  exact ⟨read, coldWildcardMany_nil_iff.mp after⟩

theorem coldWildcardMany_learned_untracked {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful (uRowsMt mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {lesson : Option fictionet_interface_datagrams.TooBig}
    (rel : RetainedUdpBundleRel mem c₀ facts₀ n s l h)
    (run : (UdpLearns mem).learned s = ok (lesson, next)) :
    lesson = s.too_big ∧ next = { s with too_big := none } ∧
    RetainedUdpBundleRel mem c₀ facts₀ n next l h := by
  obtain ⟨answer, read, _, after⟩ := coldWildcardMany_learned_of_run law
    (coldWildcardMany_nil_iff (wcLog := []).mpr rel) run
  exact ⟨answer, read, coldWildcardMany_nil_iff.mp after⟩

end ColdWildcardManyMaintenance

#print axioms udp_unblocked_of_run
#print axioms ColdWildcardManyTableState.unblocked
#print axioms coldWildcardMany_unblocked_of_run
#print axioms ColdWildcardManyTableState.learned
#print axioms coldWildcardMany_learned_of_run
#print axioms coldWildcardMany_unblocked_untracked
#print axioms coldWildcardMany_learned_untracked

end StackGlue.Poll
