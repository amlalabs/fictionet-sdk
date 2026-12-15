import StackProofs.Top.Glue.PollEntryLiveUdp
import UdpLayer.Effect.ResolutionFailure
import UdpLayer.Effect.Unsendable

/-! Refusals can discard a queued packet. They cannot populate an empty
transmit queue or change the pass in which the sender was deferred. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll.PrefixUdp

variable {UM U P D A : Type} {mem : memory.Memory UM U P D A}
  {u after : Udp UM U P D A} {named : Usize}

local notation "ops" => mem.fictionet_corelayerRowsSelf_RowsSocketInst

theorem refuse {slot} (law : RowsLawful ops) (live : PrefixUdp mem named u)
    (run : Udp.refuse mem u slot = ok after) :
    PrefixUdp mem named after ∧ after.deferred_at = u.deferred_at ∧
      after.chosen = u.chosen := by
  unfold Udp.refuse at run
  obtain ⟨⟨o, back⟩, row, run⟩ := Library.bind_ok_inv run
  cases o with
  | none =>
    cases Library.ok_inj run
    rw [law.2.2.2 _ _ _ row]
    exact ⟨live, rfl, rfl⟩
  | some old =>
    obtain ⟨q, pop, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    obtain ⟨o, _, read, mutable⟩ := law.1 u.rows slot
    have same := (Library.ok_pair_inj (mutable.symm.trans row)).1
    subst o
    obtain ⟨count, writes⟩ := law.2.1 _ _ _ _ row { old with wait_v6 := .None, tx := q }
    refine ⟨⟨?_, ?_⟩, rfl, rfl⟩
    · obtain ⟨n, counted⟩ := live.readable
      exact ⟨n, count.trans counted⟩
    · intro n counted noneNamed i sock hi present
      have noTx := live.empty n (count.symm.trans counted) noneNamed i
      have atRow := (writes i).symm.trans present
      split at atRow
      · rename_i eq
        subst i
        cases Option.some.inj (Library.ok_inj atRow)
        have empty := noTx old hi read
        simp [Queue.pop, empty] at pop
        change q.len = 0#usize
        rw [← pop, empty]
      · exact noTx sock hi atRow

private theorem queue_failed (law : RowsLawful ops) (live : PrefixUdp mem named u)
    (run : Udp.queue_failed_v6 mem u = ok after) :
    PrefixUdp mem named after ∧ after.deferred_at = u.deferred_at ∧
      after.chosen = u.chosen := by
  obtain ⟨n, counted⟩ := live.readable
  cases UdpLayerSim.queue_failed_resolution_effect mem u after n counted run with
  | unchanged => exact ⟨live, rfl, rfl⟩
  | queued _ _ _ _ drop =>
    obtain ⟨kept, eq⟩ := refuse law live drop
    exact ⟨⟨kept.readable, kept.empty⟩, eq⟩

theorem failed_v6 {now hop} (law : RowsLawful ops) (live : PrefixUdp mem named u)
    (run : (udpLayerTakes mem).LayerInst.failed_v6 u now hop = ok after) :
    PrefixUdp mem named after ∧ after.deferred_at = u.deferred_at ∧
      after.chosen = u.chosen := by
  have rows : UdpLayerSim.RowsOk ops := by
    obtain ⟨read, write, past, noneBack⟩ := law
    exact ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨read, write⟩, past, noneBack⟩
  obtain ⟨n, counted⟩ := live.readable
  obtain ⟨newRows, marked, count, effect⟩ :=
    UdpLayerSim.failed_resolution_effect mem rows u now hop n counted
  have kept : PrefixUdp mem named { u with rows := newRows } := by
    refine ⟨⟨n, count⟩, ?_⟩
    intro k size noneNamed i sock hi present
    cases Library.ok_inj (count.symm.trans size)
    obtain ⟨o, _, read, _⟩ := law.1 u.rows i
    have matched := (marked i hi).symm.trans present
    rw [read, Std.bind_ok] at matched
    cases o with
    | none => cases Library.ok_inj matched
    | some old =>
      cases Option.some.inj (Library.ok_inj matched)
      exact live.empty n counted noneNamed i old hi read
  have out := queue_failed law kept (effect.symm.trans run)
  exact out

private theorem drop_unfit (law : RowsLawful ops) (live : PrefixUdp mem named u)
    (run : Udp.drop_unfit mem u = ok after) :
    PrefixUdp mem named after ∧ after.deferred_at = u.deferred_at ∧
      after.chosen = u.chosen := by
  rcases udp_drop_unfit_case mem run with rfl | ⟨_, _, _, refused, rfl⟩
  · exact ⟨live, rfl, rfl⟩
  · obtain ⟨kept, eq⟩ := refuse law live refused
    exact ⟨⟨kept.readable, kept.empty⟩, eq⟩

theorem pull_error {tick p why} (law : RowsLawful ops) (live : PrefixUdp mem named u)
    (pending : u.send_error = some why)
    (h : (udpLayerTakes mem).pull u tick = ok (p, after)) :
    PrefixUdp mem named after ∧ after.deferred_at = u.deferred_at ∧
      after.chosen = u.chosen := by
  dsimp only [udpLayerTakes,
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple] at h
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at h
  have start : PrefixUdp mem named { u with send_error := none } :=
    ⟨live.readable, live.empty⟩
  simp only [pending] at h
  split at h
  · obtain ⟨s1, hd, h⟩ := Library.bind_ok_inv h
    obtain ⟨s2, hq, h⟩ := Library.bind_ok_inv h
    cases (Library.ok_pair_inj h).2
    obtain ⟨middle, eq₁, chosen₁⟩ := drop_unfit law start hd
    obtain ⟨last, eq₂, chosen₂⟩ := queue_failed law middle hq
    exact ⟨last, eq₂.trans eq₁, chosen₂.trans chosen₁⟩
  · obtain ⟨s1, hq, h⟩ := Library.bind_ok_inv h
    cases (Library.ok_pair_inj h).2
    have out := queue_failed law start hq
    exact out

#print axioms pull_error
#print axioms refuse
#print axioms failed_v6

end StackGlue.Poll.PrefixUdp
