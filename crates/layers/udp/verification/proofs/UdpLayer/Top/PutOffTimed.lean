import UdpLayer.Effect.CheckSource
import UdpLayer.Lemmas.Sim.Lookup
import UdpLayer.Top.PutOffCalls

/-! # The time of a deferral, through a failed lookup and a check of the sources

After these two calls UDP is told to go on, and what was put off matters no more. Until then a datagram is put off only
while UDP keeps the time (`Timed`): each call goes through the rows and leaves of every socket as many datagrams
waiting. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpEffect UdpLayerRfc UdpLayerSim UdpQueue
open Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal (failed_v6)

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {s s' : Udp X M P R AD}
  (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
include laws

/-- Each socket has as many datagrams waiting as before. -/
private theorem Timed.waits_was (timed : Timed mem s) {rows : R} (was : EachRow mem (fun old new => old.waiting = new.waiting) s.rows rows)
    {s4 : U32} : Timed mem { s with rows, source4 := s4 } := fun i _ read on =>
  have ⟨old, before, same_⟩ := was.back laws read
  timed i old before (same_ ▸ on)

/-- A lookup failed. A row whose datagrams waited may still be put off: only the time is known. -/
theorem failed_v6_timed (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (timed : Timed mem s) {now : U64} {hop : U128} (run : failed_v6 mem s now hop = ok s') : Timed mem s' := by
  obtain ⟨_, rows, marks, run⟩ := failed_v6_run mem run
  have was := failed_v6_each mem laws (E := fun old new => old.waiting = new.waiting) (fun _ => rfl) Eq.trans
    (fun _ _ failed => by rw [failed.others]) marks
  exact (timed.waits_was laws was (s4 := s.source4)).kept (refill_kept metas payloads laws run).putsOffNone

/-- A check of the sources puts off nothing. -/
theorem check_sources_timed (timed : Timed mem s) (run : Udp.check_sources mem s = ok s') : Timed mem s' := by
  obtain ⟨_, _, rfl, was⟩ := check_sources_each laws (E := fun old new => old.waiting = new.waiting) (fun _ => rfl) Eq.trans
    (fun check => by obtain ⟨_, _, _, _, rfl⟩ := socket_check_source_writes check; rfl) run
  exact timed.waits_was laws was

end UdpLayerTop
