import UdpLayer.Effect.Arrive
import UdpLayer.Effect.Report
import UdpLayer.Lemmas.Sim.TakeReturns

/-! The native UDP arrival returns for every carrier record. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- UDP arrives with a native result for every record when its storage is lawful
and the starting state satisfies the layer invariant. -/
theorem arrive_returns
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) (now : U64) (b : Bl) :
    ∃ out,
      (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        mem).arrive s now b = ok out := by
  cases b with
  | Upward record =>
    cases record with
    | Transport proto dg =>
      obtain ⟨out, take⟩ := take_returns mem hM hP hRows hcfg hs dg
      exact ⟨out, UdpEffect.arrive_of_run (now := now) (.transport (proto := proto) take)⟩
    | Error proto e =>
      obtain ⟨answer, report, _⟩ := report_spec mem hRows hs.count hs.config.addresses e
      obtain ⟨slot, read⟩ := UdpEffect.reportSlot_total s.too_big e answer
      exact ⟨(answer, { s with too_big := slot }), UdpEffect.arrive_of_run (now := now) (.error (proto := proto) report read)⟩
  | ProbeDue proto notice =>
    exact ⟨(.Done, s), UdpEffect.arrive_of_run (mem := mem) (now := now)
      (.probe_due (proto := proto) (pn := notice))⟩

#print axioms arrive_returns

end UdpLayerSim
