import IpLayer.Top.Runs.FinishWitness
import IpLayer.Top.Runs.HandedUp4

/-! A run in which a whole UDP datagram comes and is handed up: a packet came with its sender and its
Identification. No packet came with the Identification of another. -/

open Aeneas.Std
open IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open AuditR3Witnesses ClassWitnesses

set_option autoImplicit false

namespace IpLayerTop.HandedUp4Witness

open FinishWitness

def datagram (identification : UInt8) : List UInt8 :=
  withChecksum [0x45, 0, 0, 36, 0, identification, 0, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10 ++ udp16Payload

def cfg : HostConfig := start.hostConfig settings

def handed : IpNativeRoutedEv := .evolved (.normal (.recv4 (datagram 42) .unicast
  (.transport 17 (received4 cfg (datagram 42) .unicast (some hostIp4) [hostIp4]))))

theorem handed_reached : IpNativeRoutedRuns settings addresses [] [] noAddress6 [handed] start := by
  have udp : v4Protocol (datagram 42) = 17 := by decide +kernel
  have to_ : destination4 (datagram 42) = hostIp4 := by decide +kernel
  have accepted : Accepted4 cfg (datagram 42) .unicast ipChoices.timestampOption := by
    unfold Accepted4 WellFormed4 Host.Whole4 Addressed4 Clean4 optionsFault4 routeOpen4 ChecksumVerifies
    decide +kernel
  refine .snoc start_reached.runsAny ⟨IpEvolvedStep.normal id _ (by intro h; cases h)
    ⟨.inl ⟨?_, .inl ⟨accepted, udp.symm, by decide, by decide +kernel, some hostIp4, [hostIp4], ?_, ?_, rfl⟩, ?_, ?_⟩,
      rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
  · show (options4 (datagram 42)).any sourceRoute = false
    decide +kernel
  · unfold SpecDest
    rw [to_]
    have plain : (broadcastTo4 cfg hostIp4 || multicast4 hostIp4) = false := by decide +kernel
    show if _ then _ else if (broadcastTo4 cfg hostIp4 || multicast4 hostIp4) = true then _ else _
    simp only [Bool.false_eq_true, ↓reduceIte, plain]
  · intro a
    have own : natBytes 4 (0xc0000202#u32 : U32).val = hostIp4 := by decide
    show a ∈ [hostIp4] ↔ (a == natBytes 4 (0xc0000202#u32 : U32).val || false) = true
    rw [own]
    simp
  · rintro ⟨icmp, -⟩
    exact absurd (udp.symm.trans icmp) (by decide)
  · exact fun fragment => (fragment.2.2.2 accepted.2.1).elim

theorem handed_sent : SenderCame4 ([handed].flatMap (ipNativeRoutedBelow settings)) (datagram 42) :=
  ipNativeRoutedRuns_handsUp4 handed_reached (List.mem_singleton_self _) rfl rfl

theorem other_not_sent : ¬ SenderCame4 ([handed].flatMap (ipNativeRoutedBelow settings)) (datagram 43) := by
  rintro ⟨p₀, ⟨link, input⟩, -, number⟩
  cases List.mem_singleton.mp input
  revert number
  decide +kernel

end IpLayerTop.HandedUp4Witness
