import IpHostClassWitnesses

/-!
# Witnesses for `evictReasm4`

When every reassembly resource is in use and a fragment would start a new
datagram, the unfinished reassembly whose first fragment arrived earliest
gives way to it (`evictReasm4`, `OldestUnfinished`); a fragment is dropped for
want of a resource only when no unfinished reassembly is there to give up
(`FragDrop4`).

* `seed_run_accepted`: DST seed 300000005790 in small, with one slot: an
  unfinished datagram holds the only slot, a new datagram's first fragment
  takes its place, and its second fragment completes it.
* `full_table_fragment_not_dropped`: in that state the first fragment cannot
  be dropped by `recv4`.
* `non_oldest_not_evicted`: with two unfinished reassemblies, the later one
  cannot be given up; `oldest_evicted` gives up the earlier one.

The fixtures are those of `IpHostAuditR3Witnesses` and `IpHostClassWitnesses`.
-/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole.EvictWitnesses

open FictionetSpec.Ip
open FictionetSpec.Ip.Host
open FictionetSpec.Ip.Host.Whole
open FictionetSpec.Ip.Host.Whole.AuditR3Witnesses
open FictionetSpec.Ip.Host.Whole.ClassWitnesses

/-! ## Fixtures -/

/-- One slot, held by the unfinished ICMP datagram of `qIcmp4a` (first fragment at 0). -/
def qFull : State := { qIcmp4a with slots := 1 }

/-- `r4a`, opened at 5. -/
def r4a5 : Reassembly := { r4a with first := 5, deadline := 60005 }

/-- `r4ab`, opened at 5. -/
def r4ab5 : Reassembly := { r4ab with first := 5, deadline := 60005 }

/-- After `frag4a` took the ICMP datagram's slot. -/
def qEvicted : State := { qFull with reasm := [(Host.key4 frag4a, r4a5)] }

/-- After `frag4b` completed the datagram: held. -/
def qCompleted : State :=
  { qFull with reasm := [(Host.key4 frag4a, r4ab5)], held := some (Host.key4 frag4a) }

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

theorem key4_icmp_ne_frag4a : Host.key4 icmp4Frag0 ≠ Host.key4 frag4a :=
  fun h => key4_frag4a_ne_icmp h.symm

theorem rIcmp4a_open : ¬ ∃ n z, Finished rIcmp4a n z := not_finished_of_last_none rIcmp4a rfl

theorem finished_r4ab5 : Finished r4ab5 16 (zero4of testCfg frag4a .unicast) := finished_r4ab

/-! ## The seed's run, in small -/

/-- DST seed 300000005790 in small: with the only slot held by an unfinished
datagram, the first fragment of a new datagram takes its place (`evictReasm4`)
and the second completes it (`frag4`). -/
theorem seed_run_accepted :
    Step testCfg testCh qFull (.evictReasm4 5 frag4a .unicast (Host.key4 icmp4Frag0)) qEvicted ∧
    Step testCfg testCh qEvicted (.frag4 10 frag4b .unicast) qCompleted := by
  have hin := frag4a_input
  have hin2 := frag4b_input
  constructor
  · refine ⟨rfl, hin.1, ⟨hin.2.1, trivial⟩, hin.2.2.1, hin.2.2.2, frag4a_aligned, ?_, ?_, ?_,
      Or.inl ⟨not_finished_of_last_none _ (by simp [frag4a_more]), ?_⟩⟩
    · intro r hr
      simp only [qFull, qIcmp4a, List.mem_singleton, Prod.mk.injEq] at hr
      exact key4_frag4a_ne_icmp hr.1
    · simp [qFull, qIcmp4a]
    · refine ⟨rIcmp4a, by simp [qFull, qIcmp4a], rIcmp4a_open, fun e he _ => ?_⟩
      simp only [qFull, qIcmp4a, List.mem_singleton] at he
      subst he; exact le_refl _
    · simp [qEvicted, qFull, qIcmp4a, r4a5, r4a, frag4a_more, timeout, testCfg]; split <;> rfl
  · refine ⟨rfl, hin2.1, ⟨hin2.2.1, trivial⟩, hin2.2.2.1, hin2.2.2.2, frag4b_aligned, r4ab5,
      Or.inr ⟨r4a5, ?_, ?_, by simp [testCh], ?_⟩,
      Or.inr ⟨⟨16, zero4of testCfg frag4a .unicast, finished_r4ab5⟩, ?_⟩⟩
    · simp [qEvicted, key4_frag4b]
    · decide +kernel
    · simp [r4ab5, r4a5, r4ab, r4a, frag4b_more, frag4b_finish, zeroIf4_frag4a]
    · simp [qCompleted, qEvicted, qFull, key4_frag4b]

/-- In the full state the first fragment of the new datagram cannot be dropped:
an unfinished reassembly is there to give way. -/
theorem full_table_fragment_not_dropped :
    ¬ Step testCfg testCh qFull (.recv4 frag4a .unicast .none) qFull := by
  intro step
  rcases step.left with ⟨_, _, _, hdrop⟩ | ⟨forbidden, _⟩
  · rcases hdrop frag4a_input with hmis | hbig | ⟨_, _, hall⟩
    · exact hmis frag4a_aligned
    · exact absurd hbig (by
        change ¬ (limit4 testCfg < 20 + (piece4 frag4a).finish)
        unfold limit4 testCfg piece4 Fragment.finish frag4a frag4aHdr udp16Payload; decide +kernel)
    · exact rIcmp4a_open (hall (Host.key4 icmp4Frag0, rIcmp4a) (by simp [qFull, qIcmp4a]))
  · exact forbidden trivial

/-! ## Only the oldest gives way -/

/-- With the ICMP datagram opened at 0 and `frag4a`'s at 3, `frag4a`'s cannot be
given up for a third datagram. -/
theorem non_oldest_not_evicted :
    ¬ ∃ q', Step testCfg testCh qTwo (.evictReasm4 5 frag4c .unicast (Host.key4 frag4a)) q' := by
  rintro ⟨q', step⟩
  obtain ⟨_, _, _, _, _, _, _, _, ⟨r, hmem, _, hle⟩, _⟩ := step
  have hr : r = { r4a with first := 3 } := by
    simp only [qTwo, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨hk, _⟩ | ⟨_, hr⟩
    · exact absurd hk key4_frag4a_ne_icmp
    · exact hr
  have := hle (Host.key4 icmp4Frag0, rIcmp4a) (by simp [qTwo]) rIcmp4a_open
  rw [hr] at this
  simp [rIcmp4a] at this

/-- The ICMP datagram, opened first, is the one given up for the third datagram. -/
theorem oldest_evicted :
    Step testCfg testCh qTwo (.evictReasm4 5 frag4c .unicast (Host.key4 icmp4Frag0))
      { qTwo with reasm := [(Host.key4 frag4a, { r4a with first := 3 }),
          (Host.key4 frag4c,
            { first := 5, deadline := 60005, fragments := [piece4 frag4c], last := none,
              zero := zeroIf4 testCfg frag4c .unicast (piece4 frag4c), abandoned := false })] } := by
  have hin := frag4c_input
  have hmore : (piece4 frag4c).more = true := by
    unfold piece4 frag4c frag4cHdr udp16Payload; decide +kernel
  refine ⟨rfl, hin.1, ⟨hin.2.1, trivial⟩, hin.2.2.1, hin.2.2.2, frag4c_aligned, ?_, ?_, ?_,
    Or.inl ⟨not_finished_of_last_none _ (by simp [hmore]), ?_⟩⟩
  · intro r hr
    simp only [qTwo, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨hk, _⟩ | ⟨hk, _⟩
    · exact key4_frag4c_ne_icmp hk
    · exact key4_frag4c_ne_frag4a hk
  · simp [qTwo]
  · refine ⟨rIcmp4a, by simp [qTwo], rIcmp4a_open, fun e he _ => ?_⟩
    simp only [qTwo, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact le_refl _
    · simp [rIcmp4a]
  · simp [qTwo, hmore, key4_frag4a_ne_icmp, timeout, testCfg]; split <;> rfl

#print axioms seed_run_accepted
#print axioms full_table_fragment_not_dropped
#print axioms non_oldest_not_evicted
#print axioms oldest_evicted

end FictionetSpec.Ip.Host.Whole.EvictWitnesses
