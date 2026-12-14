import LayerJoin.PairLessons
import UdpLayer.Inv.CallRel
import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLearnsTooBig_learned

/-! # UDP's Too Big lesson

Reading a lesson clears only the Too Big slot. The RFC relation does not
read that slot, and UDP holds no unit across a call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp
open Machines.Calls

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- UDP's translated lesson read. -/
abbrev udpLearns (mem : memory.Memory X M P R AD) :=
  Udp.Insts.Fictionet_coreLayerLearnsTooBig mem

/-- Reading UDP's Too Big lesson is quiet for the same relation used by
`udp_meets_rfc`. The caller supplies the validity predicate for the lessons
that related states hold. -/
theorem udp_learns_quiet {c : UdpLayerSim.Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {valid : fictionet_interface_datagrams.TooBig → Prop}
    (good : ∀ s l h q, CallRel mem c facts n s l h q →
      ∀ x, s.too_big = some x → valid x) :
    LearnsQuiet
      (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem)
      (udpLearns mem) (fun s h => ∃ l q, CallRel mem c facts n s l h q) valid
      (fun s => s.too_big) (fun s => { s with too_big := none }) where
  learned _ := rfl
  keeps := fun ⟨l, q, h⟩ => ⟨l, q, h.clear_report mem⟩
  valid_of := fun ⟨l, q, h⟩ read => good _ l _ q h _ read
  held _ := rfl
  held_refused _ _ := rfl
  release := by
    intro s now k r done
    change ok s = ok r at done
    obtain rfl := Result.ok_injective done
    exact ⟨rfl, rfl⟩
  refused := by
    intro s now why r done
    change ok s = ok r at done
    obtain rfl := Result.ok_injective done
    exact ⟨rfl, rfl⟩

/-- Clearing the Too Big lesson also retains the indexed resolution history. -/
theorem udp_resolution_learns_quiet {c : UdpLayerSim.Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {valid : fictionet_interface_datagrams.TooBig → Prop}
    (good : ∀ s l h q tagged, StableCallRel mem c facts n s l h q tagged →
      ∀ x, s.too_big = some x → valid x) :
    LearnsQuiet
      (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem)
      (udpLearns mem) (fun s h => ∃ l q tagged, StableCallRel mem c facts n s l h q tagged)
      valid (fun s => s.too_big) (fun s => { s with too_big := none }) where
  learned _ := rfl
  keeps := fun ⟨l, q, tagged, related, stable⟩ => by
    refine ⟨l, q, tagged, { related with sim := ?_ }, stable⟩
    cases related.sim
    constructor <;> assumption
  valid_of := fun ⟨l, q, tagged, related⟩ read => good _ l _ q tagged related _ read
  held _ := rfl
  held_refused _ _ := rfl
  release := by
    intro s now k r done
    change ok s = ok r at done
    obtain rfl := Result.ok_injective done
    exact ⟨rfl, rfl⟩
  refused := by
    intro s now why r done
    change ok s = ok r at done
    obtain rfl := Result.ok_injective done
    exact ⟨rfl, rfl⟩

#print axioms udp_learns_quiet
#print axioms udp_resolution_learns_quiet

end UdpLayerTop
