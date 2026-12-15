import StackProofs.Top.Glue.PollEntryLive
import UdpLayer.Lemmas.Sim.Deferred

/-! An arrival can write a UDP receive queue, and a lower notification
can clear deferrals. Neither operation adds a datagram to a transmit queue. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P D A : Type} {mem : fictionet_layer_udp.memory.Memory UM U P D A}

local notation "Udp" => fictionet_layer_udp.Udp UM U P D A
local notation "ops" => mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The scheduler's UDP facts, indexed by the number of named sockets. -/
structure PrefixUdp (mem : fictionet_layer_udp.memory.Memory UM U P D A)
    (named : Usize) (u : Udp) : Prop where
  readable : ∃ n, mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok n
  empty : ∀ n, mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok n →
    named = 0#usize → ∀ i sock, i < n →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some sock) → sock.tx.len = 0#usize

namespace PrefixUdp

variable {u next : fictionet_layer_udp.Udp UM U P D A} {named : Usize}

private theorem queued (law : RowsLawful ops) (live : PrefixUdp mem named u)
    {slot d s p port sp}
    (write : UdpEffect.QueueArrivalRun mem u slot d s p port sp next) :
    PrefixUdp mem named next ∧ next.chosen = u.chosen := by
  cases write with
  | empty _ row =>
    rw [law.2.2.2 _ _ _ row]
    exact ⟨live, rfl⟩
  | @queued _ _ old back _ q _ row _ =>
    obtain ⟨o, _, read, mutable⟩ := law.1 u.rows slot
    have same := (Library.ok_pair_inj (mutable.symm.trans row)).1
    subst o
    obtain ⟨count, writes⟩ := law.2.1 _ _ _ _ row { old with rx := q }
    refine ⟨⟨?_, ?_⟩, rfl⟩
    · obtain ⟨n, counted⟩ := live.readable
      exact ⟨n, count.trans counted⟩
    · intro n counted noneNamed i sock hi present
      have noTx := live.empty n (count.symm.trans counted) noneNamed i
      have atRow := (writes i).symm.trans present
      split at atRow
      · rename_i eq
        subst i
        cases Option.some.inj (Library.ok_inj atRow)
        exact live.empty n (count.symm.trans counted) noneNamed slot old hi read
      · exact noTx sock hi atRow

theorem take (law : RowsLawful ops) (live : PrefixUdp mem named u)
    {d answer} (run : UdpEffect.TakeRun mem u d (answer, next)) :
    PrefixUdp mem named next ∧ next.chosen = u.chosen := by
  cases run with
  | acquiring_branch _ acquiring =>
    cases acquiring with
    | matched _ _ _ queue =>
      cases queue with
      | mk _ write => exact queued law live write
    | _ => exact ⟨live, rfl⟩
  | matched _ _ _ write => exact queued law live write
  | _ => exact ⟨live, rfl⟩

theorem arrive (law : RowsLawful ops) (live : PrefixUdp mem named u)
    {tick record answer} (run : (udpLayerTakes mem).arrive u tick record = ok (answer, next)) :
    PrefixUdp mem named next ∧ next.chosen = u.chosen := by
  cases UdpEffect.arrive_to_run (now := tick) run with
  | transport received => exact take law live received
  | error _ _ => exact ⟨⟨live.readable, live.empty⟩, rfl⟩
  | probe_due => exact ⟨live, rfl⟩

theorem unblocked_fields (law : RowsLawful ops) (live : PrefixUdp mem named u)
    (run : (udpLayerTakes mem).LayerInst.unblocked u = ok next) :
    PrefixUdp mem named next ∧ next.chosen = u.chosen ∧
      next.send_error = u.send_error ∧ next.too_big = u.too_big := by
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
    mem u = ok next at run
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked at run
  split at run
  · have rows : UdpLayerSim.RowsOk ops := by
      obtain ⟨read, write, past, noneBack⟩ := law
      exact ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨read, write⟩, past, noneBack⟩
    obtain ⟨n, counted⟩ := live.readable
    obtain ⟨after, clear⟩ := UdpLayerSim.clear_deferred_loop_spec mem rows n n.val 0#usize u.rows
      (by simp) (by simp) counted
    unfold fictionet_layer_udp.Udp.clear_deferred at run
    rw [counted, Std.bind_ok, clear.loop, Std.bind_ok] at run
    cases Library.ok_inj run
    refine ⟨⟨⟨n, clear.row_count⟩, ?_⟩, rfl, rfl, rfl⟩
    intro n' read noneNamed i sock hi present
    cases Library.ok_inj (clear.row_count.symm.trans read)
    have atRow := clear.after i (by simp) hi
    obtain ⟨o, _, old, _⟩ := law.1 u.rows i
    cases o with
    | none => cases Library.ok_inj ((atRow.1 old).symm.trans present)
    | some prev =>
      cases Option.some.inj (Library.ok_inj ((atRow.2 prev old).symm.trans present))
      exact live.empty _ counted noneNamed i prev hi old
  · cases Library.ok_inj run
    exact ⟨live, rfl, rfl, rfl⟩

theorem unblocked (law : RowsLawful ops) (live : PrefixUdp mem named u)
    (run : (udpLayerTakes mem).LayerInst.unblocked u = ok next) :
    PrefixUdp mem named next ∧ next.chosen = u.chosen := by
  obtain ⟨kept, chosen, _⟩ := unblocked_fields law live run
  exact ⟨kept, chosen⟩

#print axioms take
#print axioms arrive
#print axioms unblocked

end PrefixUdp
end StackGlue.Poll
