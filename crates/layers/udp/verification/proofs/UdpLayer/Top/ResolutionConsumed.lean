import UdpLayer.Inv.CallRel
import UdpLayer.Lemmas.Sim.RowSends

/-! Match an actual native dequeue to the tagged occurrence and retain all
other FIFO entries. The unannotated simulation may have selected an equal
occurrence in another socket. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

theorem ResolutionCallRel.consumed_send {c : Cfg} {facts : Facts} {n at_ : Usize}
    {s next : Udp X M P R AD} {l h q tagged} {udp : Run} {taken : Taken} {place : Nat} {old new : Socket M P}
    {g : Nat → List Taken}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (canonical : ∀ i : Usize, g i.val = (pendingAtRow i tagged).map PendingSend.taken)
    (consumed : ConsumedSend mem c s next q.udp udp (ups h) n g taken at_ place old new)
    (sim : Sim mem c next udp (ups h) n) :
    ∃ earlier packet later,
      (pendingAtRow at_ tagged)[place]? = some packet ∧
      q.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd ∧
      packet.taken = taken ∧
      let tagged' := earlier ++ later
      let after : RunWithResolution :=
        { udp := { udp with sending := (tagged'.map Prod.snd).map PendingSend.taken }
          pending := tagged'.map Prod.snd }
      ∀ l' h', (∀ i, handlePort (ups h') i = handlePort (ups h) i) →
        Rfc.Runs (fun state : RunWithResolution =>
          facts.Coherent ∧ state = { udp := { host := { ports := [] } } })
          (ResolutionEvent.step facts) l' after →
        Kept (formWithResolution Msg facts) udpResolutionReading l' h' →
        ResolutionCallRel mem c facts n next l' h' after tagged' := by
  have here := consumed.here
  rw [canonical at_, List.getElem?_map, Option.map_eq_some_iff] at here
  obtain ⟨packet, here, rfl⟩ := here
  obtain ⟨earlier, later, rfl, rfl⟩ := pendingAtRow_split here
  have pending : q.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd := by
    rw [← related.queueMap, List.map_append, List.map_cons]
  refine ⟨earlier, packet, later, here, pending, rfl, ?_⟩
  intro tagged' after l' h' up run kept
  have permutation : udp.sending.Perm after.udp.sending := by
    obtain ⟨pre, post, whole, left⟩ := consumed.split
    rw [left]
    refine (List.perm_cons packet.taken).1 (List.perm_middle.symm.trans ?_)
    rw [← whole, ← related.agrees, pending, List.map_append, List.map_cons]
    refine List.perm_middle.trans (.of_eq ?_)
    simp only [after, tagged', List.map_append]
  have queues := pendingAtRow_erased (i := at_) (earlier := earlier) (later := later) packet
  refine .of_sends rows run kept (sim_ups (sim_sending_perm sim permutation) up) rfl rfl
    ((RowsWithSends.sending_perm consumed.left permutation).congr rfl rfl up) (fun j _ => ?_) (fun entry member => ?_)
    (related.waits_at consumed.within consumed.read consumed.rows queues (consumed.waits _))
  · rw [queues, canonical, canonical]
    by_cases this_ : j = at_
    · rw [ite_eq_left this_, ite_eq_left (congrArg _ this_), List.eraseIdx_map]
    · rw [ite_eq_right this_, ite_eq_right fun e => this_ (UScalar.eq_of_val_eq e)]
  · refine (related.tagPresent entry ?_).1
    exact (List.mem_append.1 member).elim (List.mem_append_left _)
      fun later => List.mem_append_right _ (List.mem_cons_of_mem _ later)

#print axioms ResolutionCallRel.consumed_send

end UdpLayerTop
