import IpHostClassWitnesses

/-!
# Witnesses for an IPv4 fragment with no data

* `not_taken`: no reassembly takes one in, so none becomes the header that a Time Exceeded quotes.
* `dropped`: with no other fragment of its datagram on hand it is dropped, and nothing changes.
* `ends`: with one on hand the reassembly ends with it, whatever the host does with overlaps.
* `not_ignored`: then it cannot be dropped alone.

The fixtures are those of `IpHostAuditR3Witnesses` and `IpHostClassWitnesses`.
-/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole.EmptyFragmentWitnesses

open FictionetSpec.Ip
open FictionetSpec.Ip.Host
open FictionetSpec.Ip.Host.Whole.AuditR3Witnesses
open FictionetSpec.Ip.Host.Whole.ClassWitnesses

/-- A first fragment of the datagram of `frag4a`, More Fragments set, with no data. -/
def empty4 : List UInt8 :=
  withChecksum [0x45, 0x02, 0, 20, 0, 42, 0x20, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10

theorem empty4_input : Frag4Input testCfg empty4 .unicast testCh.timestampOption := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold WellFormed4 ChecksumVerifies empty4; decide +kernel
  · unfold Clean4 optionsFault4 routeOpen4 testCh empty4; decide +kernel
  · unfold Addressed4 testCfg empty4 hostIp4 dirBcast4; decide +kernel
  · unfold Whole4 empty4; decide +kernel

theorem empty4_no_data : (piece4 empty4).bytes = [] := by unfold piece4 empty4; decide +kernel

theorem empty4_aligned : Aligned (piece4 empty4) := by unfold Aligned piece4 empty4; decide +kernel

theorem key4_empty4 : Host.key4 empty4 = Host.key4 frag4a := by
  unfold Host.key4 empty4 frag4a frag4aHdr udp16Payload; decide +kernel

theorem not_taken {cfg : HostConfig} {ch : Choices} {q q' : State} {now : Nat} {p : List UInt8} {link : StackBoundary.LinkCast}
    (empty : (piece4 p).bytes = []) : ¬ Step cfg ch q (.frag4 now p link) q' :=
  fun ⟨_, _, _, _, _, ⟨_, data⟩, _⟩ => data empty

theorem dropped : Step testCfg testCh initState (.recv4 empty4 .unicast .none) initState := by
  have part := empty4_input.2.2.2
  refine ⟨.inl ⟨trivial, ⟨fun ⟨accepted, _⟩ => part accepted.2.1, ?_⟩, fun ⟨_, accepted⟩ => part accepted.2.1,
    fun _ => .inr (.inr (.inr ⟨empty4_no_data, fun _ there => nomatch there⟩))⟩, rfl⟩
  rintro ⟨⟨_, _, _, _, takes⟩, _⟩
  exact absurd takes.1 (by simp [initState])

theorem ends (overlap : Bool) :
    Step testCfg { testCh with dropPartialOverlap4 := overlap } q4aInit (.discardOverlap4 10 empty4 .unicast)
      { q4aInit with reasm := [] } :=
  ⟨rfl, empty4_input, trivial, empty4_aligned, r4a, by simp [q4aInit, key4_empty4], by decide, .inl empty4_no_data,
    by simp [q4aInit, key4_empty4]⟩

theorem not_ignored : ¬ Step testCfg testCh q4aInit (.recv4 empty4 .unicast .none) q4aInit := by
  rintro ⟨⟨_, _, _, drop⟩ | ⟨forbidden, _⟩, _⟩
  · rcases drop empty4_input with unaligned | beyond | ⟨_, alone⟩ | ⟨_, alone⟩
    · exact unaligned empty4_aligned
    · exact absurd beyond (by
        change ¬ (limit4 testCfg < 20 + (piece4 empty4).finish)
        unfold limit4 testCfg piece4 Fragment.finish empty4; decide +kernel)
    · exact alone r4a (by simp [q4aInit, key4_empty4])
    · exact alone r4a (by simp [q4aInit, key4_empty4])
  · exact forbidden trivial

end FictionetSpec.Ip.Host.Whole.EmptyFragmentWitnesses
