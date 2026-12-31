import IpHostClassWitnesses

/-!
# Witnesses for a full reassembly table, IPv4

When every reassembly resource is in use, the first fragment of a new datagram
takes the place of the oldest datagram (`State.keep`).

* `oldest_given_up`: two unfinished datagrams that began in one millisecond hold
  the two slots; the one that came first is given up.
* `newer_not_given_up`: the other one cannot be.
* `ends_before`: once the deadline of one of them has come the fragment cannot be
  taken, that reassembly ends first.
* `none_given_up_with_a_free_slot`: with a third slot both stay.
* `place_kept`: a fragment of a datagram that has a slot gives none up, and that
  datagram stays the oldest.
* `not_dropped`: `recv4` cannot drop the fragment for the full table.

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

/-- Two slots: the ICMP datagram and then `frag4a`'s, both opened at 0. -/
def qTwo : State :=
  { initState with
    slots := 2
    reasm := [(Host.key4 icmp4Frag0, rIcmp4a), (Host.key4 frag4a, r4a)] }

/-- The reassembly `frag4c` opens at 5. -/
def r4c : Reassembly :=
  { first := 5, deadline := 60005, fragments := [piece4 frag4c], last := none, zero := zeroIf4 testCfg frag4c .unicast (piece4 frag4c),
    abandoned := false }

/-! ## Facts about the fixtures -/

theorem frag4c_input : Frag4Input testCfg frag4c .unicast testCh.timestampOption := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold WellFormed4 ChecksumVerifies frag4c frag4cHdr udp16Payload; decide +kernel
  · unfold Clean4 optionsFault4 routeOpen4 testCh frag4c frag4cHdr udp16Payload; decide +kernel
  · unfold Addressed4 testCfg frag4c frag4cHdr udp16Payload hostIp4 dirBcast4; decide +kernel
  · unfold Whole4 frag4c frag4cHdr udp16Payload; decide +kernel

theorem frag4c_aligned : Aligned (piece4 frag4c) := by
  unfold Aligned piece4 frag4c frag4cHdr udp16Payload; decide +kernel

theorem frag4c_data : (piece4 frag4c).bytes ≠ [] := by
  unfold piece4 frag4c frag4cHdr udp16Payload; decide +kernel

theorem key4_frag4c_ne_icmp : Host.key4 frag4c ≠ Host.key4 icmp4Frag0 := by
  unfold Host.key4 frag4c frag4cHdr icmp4Frag0 icmp4Frag0Hdr udp16Payload icmp4EchoReqMsg
  decide +kernel

theorem key4_frag4c_ne_frag4a : Host.key4 frag4c ≠ Host.key4 frag4a := by
  unfold Host.key4 frag4c frag4cHdr frag4a frag4aHdr udp16Payload
  decide +kernel

theorem key4_icmp_ne_frag4a : Host.key4 icmp4Frag0 ≠ Host.key4 frag4a := by
  unfold Host.key4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg frag4a frag4aHdr udp16Payload
  decide +kernel

theorem frag4c_more : (piece4 frag4c).more = true := by
  unfold piece4 frag4c frag4cHdr udp16Payload; decide +kernel

/-- `frag4c` opens a reassembly in a table that has these two datagrams and none past its deadline at 5. -/
theorem frag4c_opens (slots : Nat) :
    Step testCfg testCh { qTwo with slots } (.frag4 5 frag4c .unicast)
      { qTwo with slots, reasm := { qTwo with slots }.keep (Host.key4 frag4c) r4c } := by
  obtain ⟨well, clean, addressed, part⟩ := frag4c_input
  refine ⟨rfl, well, ⟨clean, trivial⟩, addressed, part, ⟨frag4c_aligned, frag4c_data⟩, r4c, .inl ⟨fun r there => ?_, ⟨.inl (by simp [State.waiting, State.messages, qTwo, initState]), fun _ e there => ?_⟩, ?_⟩,
    .inl ⟨not_finished_of_last_none r4c rfl, rfl⟩⟩
  · simp [qTwo, key4_frag4c_ne_icmp, key4_frag4c_ne_frag4a] at there
  · simp only [qTwo, List.mem_cons, List.not_mem_nil, or_false] at there
    rcases there with rfl | rfl <;> decide +kernel
  · simp [r4c, frag4c_more, timeout, testCfg]; split <;> rfl

/-! ## A full table gives up its oldest datagram, and only then -/

theorem oldest_given_up :
    Step testCfg testCh qTwo (.frag4 5 frag4c .unicast)
      { qTwo with reasm := [(Host.key4 frag4a, r4a), (Host.key4 frag4c, r4c)] } := by
  have opens := frag4c_opens 2
  simpa [State.keep, qTwo, key4_frag4c_ne_icmp.symm, key4_frag4c_ne_frag4a.symm] using opens

theorem newer_not_given_up (now : Nat) (r : Reassembly) :
    ¬ Step testCfg testCh qTwo (.frag4 now frag4c .unicast)
      { qTwo with reasm := [(Host.key4 icmp4Frag0, rIcmp4a), (Host.key4 frag4c, r)] } := by
  rintro ⟨_, _, _, _, _, _, r', _, ⟨_, same⟩ | ⟨_, same⟩⟩ <;>
  · have := congrArg State.reasm same
    simp [State.keep, qTwo, key4_frag4c_ne_icmp.symm, key4_frag4c_ne_frag4a.symm, key4_icmp_ne_frag4a] at this

theorem ends_before (now : Nat) (due : rIcmp4a.deadline ≤ now) :
    ¬ ∃ q', Step testCfg testCh qTwo (.frag4 now frag4c .unicast) q' := by
  rintro ⟨q', _, _, _, _, _, _, r', ⟨_, ⟨_, in_time⟩, _⟩ | ⟨r, there, _⟩, _⟩
  · exact Nat.not_lt.mpr due (in_time (by simp [qTwo]) (Host.key4 icmp4Frag0, rIcmp4a) (by simp [qTwo]))
  · simp [qTwo, key4_frag4c_ne_icmp, key4_frag4c_ne_frag4a] at there

theorem none_given_up_with_a_free_slot :
    Step testCfg testCh { qTwo with slots := 3 } (.frag4 5 frag4c .unicast)
      { qTwo with slots := 3, reasm := qTwo.reasm ++ [(Host.key4 frag4c, r4c)] } := by
  have opens := frag4c_opens 3
  simpa [State.keep, qTwo, key4_frag4c_ne_icmp.symm, key4_frag4c_ne_frag4a.symm] using opens

theorem place_kept (now : Nat) (q' : State) (step : Step testCfg testCh qTwo (.frag4 now icmp4Frag0 .unicast) q') :
    ∃ r, q'.reasm = [(Host.key4 icmp4Frag0, r), (Host.key4 frag4a, r4a)] := by
  obtain ⟨_, _, _, _, _, _, r', _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := step <;>
  exact ⟨r', by simp [State.keep, qTwo, key4_icmp_ne_frag4a.symm]⟩

theorem not_dropped :
    ¬ Step testCfg testCh qTwo (.recv4 frag4c .unicast .none) qTwo := by
  intro step
  rcases step.left with ⟨_, _, _, drop⟩ | ⟨forbidden, _⟩
  · rcases drop frag4c_input with unaligned | beyond | ⟨⟨waits, _⟩, _⟩ | ⟨empty, _⟩
    · exact unaligned frag4c_aligned
    · exact absurd beyond (by
        change ¬ (limit4 testCfg < 20 + (piece4 frag4c).finish)
        unfold limit4 testCfg piece4 Fragment.finish frag4c frag4cHdr udp16Payload; decide +kernel)
    · exact waits (by simp [State.waiting, State.messages, qTwo, initState])
    · exact frag4c_data empty
  · exact forbidden trivial

end FictionetSpec.Ip.Host.Whole.FullTableWitnesses
