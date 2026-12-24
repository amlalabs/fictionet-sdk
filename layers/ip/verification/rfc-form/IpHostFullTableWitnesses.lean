import IpHostClassWitnesses

/-!
# Witnesses for `dropFull4`

When every reassembly resource is in use, a fragment that would start a new
datagram is dropped, and every reassembly is kept.

* `full_table_drops`: two unfinished datagrams hold the two slots; the first
  fragment of a third is dropped.
* `expired_slot_not_full`: once the deadline of one of them has come the
  fragment cannot be dropped, that reassembly ends first.
* `free_slot_not_full`: with a third slot it cannot be dropped.
* `under_way_not_dropped`: a fragment of a datagram that has a slot cannot be
  dropped for a full table.
* `full_table_has_its_own_event`: `recv4` cannot drop it.
* `held_not_judged`: the rule says nothing while a completed datagram is held.

The fixtures are those of `IpHostAuditR3Witnesses` and `IpHostClassWitnesses`.
-/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole.FullTableWitnesses

open FictionetSpec.Ip
open FictionetSpec.Ip.Host
open FictionetSpec.Ip.Host.Whole
open FictionetSpec.Ip.Host.Whole.AuditR3Witnesses
open FictionetSpec.Ip.Host.Whole.ClassWitnesses

/-! ## Fixtures -/

/-- The first fragment of a third datagram: `frag4a` with Identification 43. -/
def frag4cHdr : List UInt8 :=
  withChecksum [0x45, 0x02, 0, 28, 0, 43, 0x20, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10

def frag4c : List UInt8 := frag4cHdr ++ udp16Payload.take 8

/-- Two slots: the ICMP datagram opened at 0 and `frag4a`'s opened at 3. -/
def qTwo : State :=
  { initState with
    slots := 2
    reasm := [(Host.key4 icmp4Frag0, rIcmp4a), (Host.key4 frag4a, { r4a with first := 3 })] }

/-! ## Facts about the fixtures -/

theorem frag4c_input : Frag4Input testCfg frag4c .unicast testCh.timestampOption := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold WellFormed4 ChecksumVerifies frag4c frag4cHdr udp16Payload; decide +kernel
  · unfold Clean4 optionsFault4 routeOpen4 testCh frag4c frag4cHdr udp16Payload; decide +kernel
  · unfold Addressed4 testCfg frag4c frag4cHdr udp16Payload hostIp4 dirBcast4; decide +kernel
  · unfold Whole4 frag4c frag4cHdr udp16Payload; decide +kernel

theorem frag4c_aligned : Aligned (piece4 frag4c) := by
  unfold Aligned piece4 frag4c frag4cHdr udp16Payload; decide +kernel

theorem key4_frag4c_ne_icmp : Host.key4 frag4c ≠ Host.key4 icmp4Frag0 := by
  unfold Host.key4 frag4c frag4cHdr icmp4Frag0 icmp4Frag0Hdr udp16Payload icmp4EchoReqMsg
  decide +kernel

theorem key4_frag4c_ne_frag4a : Host.key4 frag4c ≠ Host.key4 frag4a := by
  unfold Host.key4 frag4c frag4cHdr frag4a frag4aHdr udp16Payload
  decide +kernel

/-! ## A full table drops the new datagram, and only then -/

theorem full_table_drops : Step testCfg testCh qTwo (.dropFull4 5 frag4c .unicast) qTwo := by
  refine ⟨rfl, trivial, frag4c_input, by simp [qTwo], fun e he => ?_, rfl⟩
  simp only [qTwo, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨key4_frag4c_ne_icmp.symm, by decide +kernel⟩
  · exact ⟨key4_frag4c_ne_frag4a.symm, by decide +kernel⟩

theorem expired_slot_not_full (now : Nat) (due : rIcmp4a.deadline ≤ now) :
    ¬ ∃ q', Step testCfg testCh qTwo (.dropFull4 now frag4c .unicast) q' := by
  rintro ⟨q', _, _, _, _, in_use, _⟩
  exact Nat.not_lt.mpr due (in_use (Host.key4 icmp4Frag0, rIcmp4a) (by simp [qTwo])).2

theorem free_slot_not_full (now : Nat) :
    ¬ ∃ q', Step testCfg testCh { qTwo with slots := 3 } (.dropFull4 now frag4c .unicast) q' := by
  rintro ⟨q', _, _, _, full, _⟩
  simp [qTwo] at full

theorem under_way_not_dropped (now : Nat) :
    ¬ ∃ q', Step testCfg testCh qTwo (.dropFull4 now frag4a .unicast) q' := by
  rintro ⟨q', _, _, _, _, in_use, _⟩
  exact (in_use (Host.key4 frag4a, { r4a with first := 3 }) (by simp [qTwo])).1 rfl

theorem full_table_has_its_own_event :
    ¬ Step testCfg testCh qTwo (.recv4 frag4c .unicast .none) qTwo := by
  intro step
  rcases step.left with ⟨_, _, _, drop⟩ | ⟨forbidden, _⟩
  · rcases drop frag4c_input with unaligned | beyond
    · exact unaligned frag4c_aligned
    · exact absurd beyond (by
        change ¬ (limit4 testCfg < 20 + (piece4 frag4c).finish)
        unfold limit4 testCfg piece4 Fragment.finish frag4c frag4cHdr udp16Payload; decide +kernel)
  · exact forbidden trivial

/-! ## While a completed datagram is held -/

theorem held_not_judged {cfg : HostConfig} {ch : Choices} {q : State} (now : Nat) (p : List UInt8)
    (link : StackBoundary.LinkCast) (held : q.held ≠ none) :
    ¬ ∃ q', Step cfg ch q (.dropFull4 now p link) q' :=
  fun ⟨_, step⟩ => held step.1

#print axioms held_not_judged
#print axioms full_table_drops
#print axioms expired_slot_not_full
#print axioms free_slot_not_full
#print axioms under_way_not_dropped
#print axioms full_table_has_its_own_event

end FictionetSpec.Ip.Host.Whole.FullTableWitnesses
