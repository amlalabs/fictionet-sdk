import StackProofs.Effect.Sockets.UdpPullAll
import UdpLayer.Inv.Sim
import UdpLayer.Lemmas.Rfc.OtherAddr
import UdpLayer.Lemmas.Memory
import UdpLayer.Lemmas.Queue

/-! The first row and its first entry can be read on every state of the UDP simulation. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace StackGlue

variable {X U P D A : Type}

theorem udp_first_reads (mem : memory.Memory X U P D A)
    (rowLaw : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {q : Udp.Host.Run} {ups : List Up'} {u : Udp X U P D A} (sim : Sim mem c u q ups 1#usize) :
    StackEffect.UdpFirstReads mem u := by
  obtain ⟨slot, _, access⟩ := rowLaw.law.agree u.rows 0#usize
  refine ⟨slot, access.row, ?_⟩
  rintro sock rfl
  obtain ⟨_, all, _, _⟩ := sim.rows
  obtain ⟨entries, _, _, view⟩ := (all 0#usize sock (by decide) access.row).tx
  cases entries with
  | nil =>
    have empty : sock.tx.len = 0#usize := UScalar.eq_of_val_eq (by rw [view.view.len]; rfl)
    exact ⟨none, by simp only [Queue.front, empty, ↓reduceIte], fun _ none_ => by cases none_⟩
  | cons head rest =>
    refine ⟨some head, UdpQueue.front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst view.view, fun m _ => ?_⟩
    have source : unspecified_source mem m u.bootstrap = ok (unspecOf m.entry && acquiringOf c.boot) := by
      rw [← UdpLayerMemory.with_boot mem sim.boot.mode]
      exact unspecified_source_spec mem c.boot m u.bootstrap sim.bootstrapMode
    obtain ⟨b, ready, _⟩ := sendable_spec mem u m
    simp only [Udp.queued_is_sendable, source, Std.bind_ok, ready]
    split <;> exact ⟨_, rfl⟩

#print axioms udp_first_reads

end StackGlue
