import UdpLayer.Effect.Learned
import UdpLayer.Effect.Refused
import LayerJoin.PairLessons
import UdpLayer.Inv.CallRel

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
      (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple mem)
      (udpLearns mem) (fun s h => ∃ l q, CallRel mem c facts n s l h q) valid
      (fun s => s.too_big) (fun s => { s with too_big := none }) where
  learned := UdpEffect.learned_eq mem
  keeps := fun ⟨l, q, h⟩ => ⟨l, q, h.clear_report mem⟩
  valid_of := fun ⟨l, q, h⟩ read => good _ l _ q h _ read
  held s := (UdpEffect.held_eq mem _).trans (UdpEffect.held_eq mem s).symm
  held_refused s why := (UdpEffect.held_refused_eq mem _ why).trans (UdpEffect.held_refused_eq mem s why).symm
  release := by
    intro s now k r done
    rw [UdpEffect.release_eq] at done
    obtain rfl := Result.ok_injective done
    exact ⟨UdpEffect.release_eq mem _ now k, rfl⟩
  refused := by
    intro s now why r done
    rw [UdpEffect.refused_eq] at done
    obtain rfl := Result.ok_injective done
    exact ⟨UdpEffect.refused_eq mem _ now why, rfl⟩

/-- Clearing the Too Big lesson also retains the indexed resolution history. -/
theorem udp_resolution_learns_quiet {c : UdpLayerSim.Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {valid : fictionet_interface_datagrams.TooBig → Prop}
    (good : ∀ s l h q tagged, StableCallRel mem c facts n s l h q tagged →
      ∀ x, s.too_big = some x → valid x) :
    LearnsQuiet
      (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple mem)
      (udpLearns mem) (fun s h => ∃ l q tagged, StableCallRel mem c facts n s l h q tagged)
      valid (fun s => s.too_big) (fun s => { s with too_big := none }) where
  learned := UdpEffect.learned_eq mem
  keeps := fun ⟨l, q, tagged, related, stable⟩ => by
    refine ⟨l, q, tagged, { related with sim := ?_ }, stable⟩
    cases related.sim
    constructor <;> assumption
  valid_of := fun ⟨l, q, tagged, related⟩ read => good _ l _ q tagged related _ read
  held s := (UdpEffect.held_eq mem _).trans (UdpEffect.held_eq mem s).symm
  held_refused s why := (UdpEffect.held_refused_eq mem _ why).trans (UdpEffect.held_refused_eq mem s why).symm
  release := by
    intro s now k r done
    rw [UdpEffect.release_eq] at done
    obtain rfl := Result.ok_injective done
    exact ⟨UdpEffect.release_eq mem _ now k, rfl⟩
  refused := by
    intro s now why r done
    rw [UdpEffect.refused_eq] at done
    obtain rfl := Result.ok_injective done
    exact ⟨UdpEffect.refused_eq mem _ now why, rfl⟩

#print axioms udp_learns_quiet
#print axioms udp_resolution_learns_quiet

end UdpLayerTop
