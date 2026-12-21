import IpHostAuditR3Witnesses
import IpLayer.Lemmas.SpecFields.StepReasm6
import Ip.Facts.Paths

/-!
# Witnesses for the reassembly rules of the IP reading (`RfcFormIpHost`)

For each reassembly rule `RfcFormIpHost` states, a positive witness (the rule
holds on a concrete valid input that takes its real branch) and a negative
witness (the spec refuses a concrete input that breaks exactly that rule):

* `recv4` may drop an IPv4 fragment `frag4` could take only for an RFC
  reason (`FragDrop4`),
* a completed slot is always held, and a completed slot never expires,
* a fragment that arrives after the reassembly timeout does not join the
  old slot,
* the deadline of `whole`'s `Finished` (`OnTimeLog`),
* an abandoned slot of IPv6 is not droppable, only expirable,
* an ICMP reply is dropped only when the reply ring is full,
* `expireReasm4` with nothing owed needs a full ring, a missing fragment zero,
  or a Time Exceeded the host cannot send.

The fixtures are those of `IpHostAuditR3Witnesses`.
-/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole.ClassWitnesses

open FictionetSpec.Ip
open FictionetSpec.Ip.Host
open FictionetSpec.Ip.Host.Whole
open FictionetSpec.Ip.Host.Whole.AuditR3Witnesses

/-! ## Facts about the fixtures -/

theorem frag4a_input : Frag4Input testCfg frag4a .unicast testCh.timestampOption := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold WellFormed4 ChecksumVerifies frag4a frag4aHdr udp16Payload; decide +kernel
  · unfold Clean4 optionsFault4 routeOpen4 testCh frag4a frag4aHdr udp16Payload; decide +kernel
  · unfold Addressed4 testCfg frag4a frag4aHdr udp16Payload hostIp4 dirBcast4; decide +kernel
  · unfold Whole4 frag4a frag4aHdr udp16Payload; decide +kernel

theorem frag4b_input : Frag4Input testCfg frag4b .unicast testCh.timestampOption := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold WellFormed4 ChecksumVerifies frag4b frag4bHdr udp16Payload; decide +kernel
  · unfold Clean4 optionsFault4 routeOpen4 testCh frag4b frag4bHdr udp16Payload; decide +kernel
  · unfold Addressed4 testCfg frag4b frag4bHdr udp16Payload hostIp4 dirBcast4; decide +kernel
  · unfold Whole4 frag4b frag4bHdr udp16Payload; decide +kernel

theorem frag4a_aligned : Aligned (piece4 frag4a) := by
  unfold Aligned piece4 frag4a frag4aHdr udp16Payload; decide +kernel

theorem frag4b_aligned : Aligned (piece4 frag4b) := by
  unfold Aligned piece4 frag4b frag4bHdr udp16Payload; decide +kernel

theorem frag4a_more : (piece4 frag4a).more = true := by
  unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel

theorem frag4b_more : (piece4 frag4b).more = false := by
  unfold piece4 frag4b frag4bHdr udp16Payload; decide +kernel

theorem frag4b_finish : (piece4 frag4b).finish = 16 := by
  unfold piece4 Fragment.finish frag4b frag4bHdr udp16Payload; decide +kernel

theorem key4_frag4b : Host.key4 frag4b = Host.key4 frag4a := by
  unfold Host.key4 frag4a frag4aHdr frag4b frag4bHdr udp16Payload; decide +kernel

theorem key4_frag4a_ne_icmp : Host.key4 frag4a ≠ Host.key4 icmp4Frag0 := by
  unfold Host.key4 frag4a frag4aHdr icmp4Frag0 icmp4Frag0Hdr udp16Payload icmp4EchoReqMsg
  decide +kernel

theorem frag4a_zero : (piece4 frag4a).start = 0 := by
  unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel

theorem frag4b_not_zero : zeroIf4 testCfg frag4b .unicast (piece4 frag4b) = none := by
  have hs : (piece4 frag4b).start ≠ 0 := by
    unfold piece4 frag4b frag4bHdr udp16Payload; decide +kernel
  simp [zeroIf4, hs]

theorem r4a_open : ¬ ∃ n z, Finished r4a n z := not_finished_of_last_none r4a rfl

/-- The first fragment reaches its slot at time 0, so the slot of `q4aInit` is
due at 60000 ms (`timeout4`). -/
theorem timeout_r4a : r4a.first + timeout testCfg (Host.key4 frag4a) = 60000 := by
  decide +kernel

/-- What `frag4 now frag4b` does to the slot of `q4aInit`, whatever `now`: it
joins the slot and finishes it, holding it, and only before the deadline. -/
theorem frag4b_inv {now : Nat} {q' : State}
    (h : Step testCfg testCh q4aInit (.frag4 now frag4b .unicast) q') :
    now < 60000 ∧ q' = q4abHeld := by
  obtain ⟨_, _, _, _, _, _, r', hjoin, hq⟩ := h
  rcases hjoin with ⟨hnone, _⟩ | ⟨r, hmem, hnow, _, hr'⟩
  · exact absurd (by simp [q4aInit, key4_frag4b]) (hnone r4a)
  · have hr : r = r4a := by simpa [q4aInit, key4_frag4b] using hmem
    subst hr
    have hb : now < 60000 := by
      have h1 : r4a.first + timeout testCfg (Host.key4 frag4b) = 60000 := by
        rw [key4_frag4b]; exact timeout_r4a
      omega
    have hr'' : r' = r4ab := by
      rw [hr']
      simp [r4ab, r4a, frag4b_more, frag4b_finish, zeroIf4_frag4a]
    subst hr''
    rcases hq with ⟨hnf, _⟩ | ⟨_, hq'⟩
    · exact absurd ⟨16, _, finished_r4ab⟩ hnf
    · refine ⟨hb, ?_⟩
      rw [hq']
      simp [q4abHeld, q4abInit, q4aInit, key4_frag4b]

/-! ## `recv4` drops a fragment `frag4` could take only for an RFC reason -/

/-- Negative: a valid, aligned, small first fragment, with free slots,
cannot be dropped by `recv4 .none`. -/
theorem r4_1_negative_valid_first_fragment_not_dropped :
    ¬ Step testCfg testCh initState (.recv4 frag4a .unicast .none) initState := by
  intro step
  rcases step.left with ⟨_, _, _, hdrop⟩ | ⟨forbidden, _⟩
  · rcases hdrop frag4a_input with hmis | hbig | ⟨_, hfull⟩
    · exact hmis frag4a_aligned
    · exact absurd hbig (by
        change ¬ (limit4 testCfg < 20 + (piece4 frag4a).finish)
        unfold limit4 testCfg piece4 Fragment.finish frag4a frag4aHdr udp16Payload; decide +kernel)
    · simp [initState] at hfull
  · exact forbidden trivial

/-- Negative: a fragment of a datagram that already has a slot cannot be
dropped for "every slot in use": it needs no new slot. -/
theorem r4_1_negative_joining_fragment_not_dropped :
    ¬ Step testCfg testCh { q4aInit with slots := 1 } (.recv4 frag4b .unicast .none)
      { q4aInit with slots := 1 } := by
  intro step
  rcases step.left with ⟨_, _, _, hdrop⟩ | ⟨forbidden, _⟩
  · rcases hdrop frag4b_input with hmis | hbig | ⟨hnone, _⟩
    · exact hmis frag4b_aligned
    · exact absurd hbig (by
        change ¬ (limit4 testCfg < 20 + (piece4 frag4b).finish)
        unfold limit4 testCfg piece4 Fragment.finish frag4b frag4bHdr udp16Payload; decide +kernel)
    · exact hnone r4a (by simp [q4aInit, key4_frag4b])
  · exact forbidden trivial

/-- Positive: the same fragment is taken by `frag4` and opens a slot. -/
theorem r4_1_positive_fragment_taken :
    ∃ q', Step testCfg testCh initState (.frag4 0 frag4a .unicast) q' ∧ q'.reasm ≠ [] :=
  ⟨q4aInit, r3_c3_positive_2frag_udp4_complete.1, by simp [q4aInit]⟩

/-- Positive: with every slot in use and no unfinished reassembly to give
up for it (here the host has no slot at all), a fragment that would need a new
slot is dropped. (With an unfinished reassembly in the way, `evictReasm4` gives it
up instead: `EvictWitnesses.full_table_fragment_not_dropped`.) -/
theorem r4_1_positive_drop_when_no_slot_can_be_freed :
    Step testCfg testCh { initState with slots := 0 } (.recv4 frag4a .unicast .none)
      { initState with slots := 0 } := by
  refine ⟨Or.inl ⟨trivial, ?_, ?_, fun _ => Or.inr (Or.inr ⟨?_, ?_, ?_⟩)⟩, rfl⟩
  · apply (recv4WithAcquiring_disabled testCfg frag4a .unicast .none testCh.timestampOption).mpr
    unfold Recv4
    rintro ⟨⟨_, hw, _⟩, _⟩
    exact frag4a_input.2.2.2 hw
  · rintro ⟨_, ⟨_, hw, _⟩⟩
    exact frag4a_input.2.2.2 hw
  · intro r hr
    simp [initState] at hr
  · simp [initState]
  · intro e he
    simp [initState] at he

/-! ## a completed slot is held, and never expires -/

/-- Negative: the fragment that completes the slot cannot leave it
unheld. -/
theorem r4_2_negative_completed_slot_not_held :
    ¬ Step testCfg testCh q4aInit (.frag4 10 frag4b .unicast) q4abInit := by
  intro h
  have hq := (frag4b_inv h).2
  have hh := congrArg State.held hq
  simp [q4abHeld, q4abInit, initState] at hh

/-- Positive: the same fragment completes the slot and holds it. -/
theorem r4_2_positive_completed_slot_held :
    Step testCfg testCh q4aInit (.frag4 10 frag4b .unicast) q4abHeld := by
  refine ⟨rfl, frag4b_input.left, ⟨frag4b_input.right.left, trivial⟩,
    frag4b_input.right.right.left, frag4b_input.right.right.right,
    frag4b_aligned, r4ab, Or.inr ⟨r4a, ?_, ?_, by simp [testCh], ?_⟩,
    Or.inr ⟨⟨16, zero4of testCfg frag4a .unicast, finished_r4ab⟩, ?_⟩⟩
  · simp [q4aInit, key4_frag4b]
  · decide +kernel
  · simp [r4ab, r4a, frag4b_more, frag4b_finish, zeroIf4_frag4a]
  · simp [q4abHeld, q4abInit, q4aInit, key4_frag4b]

/-- Negative: a completed slot never expires (it is handed up, not timed
out), at any time and whatever is owed. -/
theorem r4_2_negative_completed_slot_never_expires :
    ¬ ∃ now owe q', Step testCfg testCh q4abHeld
      (.expireReasm4 now (Host.key4 frag4a) owe) q' := by
  rintro ⟨now, owe, q', r, hmem, _, _, hnf, _⟩
  have hr : r = r4ab := by simpa [q4abHeld, q4abInit] using hmem
  subst hr
  exact hnf ⟨16, _, finished_r4ab⟩

/-- A host with its reply ring full (one message owed, room for one). -/
def qFull4 : State := { q4aInit with owed := [dummyFrame], ring := 1 }

/-- `qFull4` after the slot expired with nothing owed. -/
def qExp4 : State := { initState with owed := [dummyFrame], ring := 1 }

/-- Positive: a slot still missing a fragment expires at its deadline (here
silently, since the ring is full). -/
theorem r4_2_positive_incomplete_slot_expires :
    Step testCfg testCh qFull4 (.expireReasm4 60000 (Host.key4 frag4a) []) qExp4 := by
  refine ⟨r4a, by simp [qFull4, q4aInit],
    ⟨source4 frag4a, destination4 frag4a, v4Protocol frag4a, v4Identification frag4a, rfl⟩,
    le_of_eq timeout_r4a, r4a_open,
    Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl (by simp [qFull4])))⟩, ?_⟩
  simp [qFull4, qExp4, q4aInit, initState]

/-! ## a fragment after the timeout does not join the old slot -/

/-- Negative: at 120000 ms the slot of `q4aInit` (first fragment at 0, 60000
ms timeout) is past its deadline, so the fragment cannot join it: there is no
state it leads to. -/
theorem r4_3_negative_late_fragment_does_not_join :
    ¬ ∃ q', Step testCfg testCh q4aInit (.frag4 120000 frag4b .unicast) q' := by
  rintro ⟨q', h⟩
  have := (frag4b_inv h).1
  omega

/-- Positive: at 10 ms the same fragment joins the slot. -/
theorem r4_3_positive_fragment_before_deadline_joins :
    Step testCfg testCh q4aInit (.frag4 10 frag4b .unicast) q4abHeld :=
  r4_2_positive_completed_slot_held

/-- The slot a fragment opens at 120000 ms. -/
def rFresh4b : Reassembly :=
  { first := 120000, fragments := [piece4 frag4b], last := some 16, zero := none,
    abandoned := false }

/-- Positive: once the slot expired, the same late fragment opens a fresh
slot that starts at its own arrival time, 120000 ms. -/
theorem r4_3_positive_late_fragment_opens_fresh_slot :
    Step testCfg testCh qFull4 (.expireReasm4 60000 (Host.key4 frag4a) []) qExp4 ∧
    ∃ q', Step testCfg testCh qExp4 (.frag4 120000 frag4b .unicast) q' ∧
      ∃ r, q'.reasm = [(Host.key4 frag4a, r)] ∧ r.first = 120000 := by
  refine ⟨r4_2_positive_incomplete_slot_expires,
    { qExp4 with reasm := [(Host.key4 frag4b, rFresh4b)] }, ?_,
    rFresh4b, by simp [key4_frag4b], rfl⟩
  have hnf : ¬ ∃ n z, Finished rFresh4b n z := by
    rintro ⟨n, z, _, _, hz⟩
    cases hz
  refine ⟨rfl, frag4b_input.left, ⟨frag4b_input.right.left, trivial⟩,
    frag4b_input.right.right.left, frag4b_input.right.right.right,
    frag4b_aligned, rFresh4b, Or.inl ⟨?_, ?_⟩, Or.inl ⟨hnf, ?_⟩⟩
  · intro r hr
    simp [qExp4, initState] at hr
  · simp [rFresh4b, frag4b_more, frag4b_finish, frag4b_not_zero]
  · simp [qExp4, initState]


/-! ## IPv6 completion and expiry -/

theorem icmp6Frag1_input :
    WellFormed6 icmp6Frag1 ∧ Addressed6 testCfg icmp6Frag1 ∧
    walkFrom testCfg icmp6Frag1 (limit6 icmp6Frag1) (byteAt icmp6Frag1 6) 40 6 true =
      .fragment 40 6 ∧
    Queueable testCfg icmp6Frag1 (limit6 icmp6Frag1) 40 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold WellFormed6 icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6
    decide +kernel
  · unfold Addressed6 testCfg icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6
      allNodes1 allNodes2 solicitedHost6
    decide +kernel
  · unfold testCfg icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel
  · unfold Queueable Aligned testCfg icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6
    decide +kernel

theorem icmp6Frag1_more : (piece6 icmp6Frag1 (limit6 icmp6Frag1) 40).more = false := by
  unfold piece6 icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel

theorem icmp6Frag1_finish : (piece6 icmp6Frag1 (limit6 icmp6Frag1) 40).finish = 16 := by
  unfold piece6 Fragment.finish icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6
  decide +kernel

theorem icmp6Frag1_key :
    Key.v6 (source6 icmp6Frag1) (destination6 icmp6Frag1) (fragId icmp6Frag1 40) = kIcmp6Echo := by
  unfold kIcmp6Echo icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel

theorem icmp6Frag1_not_zero :
    zeroIf6 testCfg icmp6Frag1 (limit6 icmp6Frag1) 40 6 false
      (piece6 icmp6Frag1 (limit6 icmp6Frag1) 40) = none := by
  have hs : (piece6 icmp6Frag1 (limit6 icmp6Frag1) 40).start ≠ 0 := by
    unfold piece6 icmp6Frag1 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6; decide +kernel
  simp [zeroIf6, hs]

theorem icmp6_no_bad_join :
    ¬ (rIcmp6a.abandoned = true ∨ ∃ h ∈ rIcmp6a.fragments,
      Overlap (piece6 icmp6Frag1 (limit6 icmp6Frag1) 40) h ∧
      (testCh.dropDuplicates6 = true ∨ ¬ SameFragment (piece6 icmp6Frag1 (limit6 icmp6Frag1) 40) h)) := by
  rintro (hc | ⟨h, hh, hov, _⟩)
  · cases hc
  · simp only [rIcmp6a, List.mem_singleton] at hh; subst hh
    revert hov
    unfold Overlap piece6 Fragment.finish icmp6Frag0 icmp6Frag1 icmp6EchoReqMsg
      withIcmp6Checksum peerIp6 hostIp6
    decide +kernel

theorem r_icmp6a_open : ¬ ∃ n z, Finished rIcmp6a n z := not_finished_of_last_none rIcmp6a rfl

theorem timeout_rIcmp6a : rIcmp6a.first + timeout testCfg kIcmp6Echo = 60000 := by
  decide +kernel

/-- What `frag6 now icmp6Frag1` does to the slot of `qIcmp6a`, whatever `now`: it
joins the slot and finishes it, holding it, and only before the deadline. -/
theorem frag6b_inv {now : Nat} {q' : State}
    (h : Step testCfg testCh qIcmp6a (.frag6 now icmp6Frag1 false 40 6) q') :
    now < 60000 ∧ q' = qIcmp6abHeld := by
  obtain ⟨_, _, _, _, _, r', hjoin, hq⟩ := h
  rcases hjoin with ⟨hnone, _⟩ | ⟨r, hmem, hnow, hcase⟩
  · exact absurd (by simp [qIcmp6a, icmp6Frag1_key]) (hnone rIcmp6a)
  · have hr : r = rIcmp6a := by simpa [qIcmp6a, icmp6Frag1_key] using hmem
    subst hr
    rw [icmp6Frag1_key] at hnow
    have hb : now < 60000 := by
      have h1 := timeout_rIcmp6a
      omega
    rcases hcase with ⟨hbad, _⟩ | ⟨_, hr'⟩
    · exact absurd hbad icmp6_no_bad_join
    · have hr'' : r' = rIcmp6ab := by
        rw [hr']
        simp only [rIcmp6ab, rIcmp6a, icmp6Frag1_more, icmp6Frag1_finish, zeroIf6_icmp6Frag0,
          Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      subst hr''
      rcases hq with ⟨hnf, _⟩ | ⟨_, hq'⟩
      · exact absurd ⟨16, _, finished_rIcmp6ab⟩ hnf
      · refine ⟨hb, ?_⟩
        rw [hq']
        simp [qIcmp6abHeld, qIcmp6ab, qIcmp6a, icmp6Frag1_key]

/-- Negative IPv6 witness: the fragment that completes the slot cannot leave it
unheld. -/
theorem r4_2_negative_completed_slot_not_held_v6 :
    ¬ Step testCfg testCh qIcmp6a (.frag6 5 icmp6Frag1 false 40 6) qIcmp6ab := by
  intro h
  have hq := (frag6b_inv h).2
  have hh := congrArg State.held hq
  simp [qIcmp6abHeld, qIcmp6ab, initState] at hh

/-- Positive IPv6 witness: the same fragment completes the slot and holds it. -/
theorem r4_2_positive_completed_slot_held_v6 :
    Step testCfg testCh qIcmp6a (.frag6 5 icmp6Frag1 false 40 6) qIcmp6abHeld :=
  r3_c4_positive_frag_icmp6_echo_reply.2.1

/-- Negative IPv6 witness: a completed slot never expires. -/
theorem r4_2_negative_completed_slot_never_expires_v6 :
    ¬ ∃ now owe q', Step testCfg testCh qIcmp6abHeld (.expireReasm6 now kIcmp6Echo owe) q' := by
  rintro ⟨now, owe, q', r, hmem, _, _, hnf, _⟩
  have hr : r = rIcmp6ab := by simpa [qIcmp6abHeld, qIcmp6ab] using hmem
  subst hr
  exact hnf ⟨16, _, finished_rIcmp6ab⟩

/-- Negative IPv6 witness: at 120000 ms the slot of `qIcmp6a` (first fragment at
0, 60000 ms) is past its deadline, so the fragment cannot join it. -/
theorem r4_3_negative_late_fragment_does_not_join_v6 :
    ¬ ∃ q', Step testCfg testCh qIcmp6a (.frag6 120000 icmp6Frag1 false 40 6) q' := by
  rintro ⟨q', h⟩
  have := (frag6b_inv h).1
  omega

/-- The slot a fragment opens at 120000 ms. -/
def rFresh6b : Reassembly :=
  { first := 120000, fragments := [piece6 icmp6Frag1 (limit6 icmp6Frag1) 40], last := some 16,
    zero := none, abandoned := false }

/-- Positive IPv6 witness: before the deadline the fragment joins; after the
slot expired (silently, `owe = none`), the same late fragment opens a fresh
slot that starts at 120000 ms. -/
theorem r4_3_positive_late_fragment_opens_fresh_slot_v6 :
    Step testCfg testCh qIcmp6a (.frag6 5 icmp6Frag1 false 40 6) qIcmp6abHeld ∧
    Step testCfg testCh qIcmp6a (.expireReasm6 60000 kIcmp6Echo none) initState ∧
    ∃ q', Step testCfg testCh initState (.frag6 120000 icmp6Frag1 false 40 6) q' ∧
      ∃ r, q'.reasm = [(kIcmp6Echo, r)] ∧ r.first = 120000 := by
  refine ⟨r4_2_positive_completed_slot_held_v6, ?_,
    { initState with reasm := [(kIcmp6Echo, rFresh6b)] }, ?_, rFresh6b, rfl, rfl⟩
  · refine ⟨rIcmp6a, by simp [qIcmp6a], ⟨peerIp6, hostIp6, 9, rfl⟩,
      le_of_eq timeout_rIcmp6a, r_icmp6a_open, trivial, ?_⟩
    simp [qIcmp6a, initState, State.owe]
  · have hnf : ¬ ∃ n z, Finished rFresh6b n z := by
      rintro ⟨n, z, _, _, hz⟩
      cases hz
    obtain ⟨hwf, had, hwalk, hq⟩ := icmp6Frag1_input
    refine ⟨rfl, hwf, had, hwalk, hq, rFresh6b, Or.inl ⟨?_, ?_⟩, Or.inl ⟨hnf, ?_⟩⟩
    · intro r hr
      simp [initState] at hr
    · simp [rFresh6b, icmp6Frag1_more, icmp6Frag1_finish, icmp6Frag1_not_zero]
    · simp [icmp6Frag1_key, initState]

/-! ## an abandoned IPv6 slot expires, it is not dropped -/

/-- The slot of `qIcmp6a` after a bad fragment abandoned it. -/
def rAband6 : Reassembly := { rIcmp6a with abandoned := true }

def qAband6 : State := { initState with reasm := [(kIcmp6Echo, rAband6)] }

theorem rAband6_ecn : ReassemblyEcn rAband6.fragments 0 := by
  unfold ReassemblyEcn EcnReassembly rAband6 rIcmp6a piece6 icmp6Frag0 icmp6EchoReqMsg
    withIcmp6Checksum peerIp6 hostIp6
  decide +kernel

theorem rAband6_more : ∀ f ∈ rAband6.fragments, f.more = true := by
  unfold rAband6 rIcmp6a piece6 icmp6Frag0 icmp6EchoReqMsg withIcmp6Checksum peerIp6 hostIp6
  decide +kernel

/-- Negative: nothing but its abandoned flag makes the slot droppable (it
holds no last fragment, its ECN codepoints agree, no fragment is the last one), so
`dropReasm6` refuses it. -/
theorem r4_12_negative_abandoned_slot_not_dropped :
    ¬ ∃ q', Step testCfg testCh qAband6 (.dropReasm6 kIcmp6Echo) q' := by
  rintro ⟨q', drop⟩
  obtain ⟨facts⟩ := step_drop_reasm6_facts drop
  have entry : facts.reassembly = rAband6 := by simpa [qAband6] using facts.mem
  have reason := facts.reason
  rw [entry] at reason
  cases reason with
  | finished outcome =>
    exact not_finished_of_last_none rAband6 rfl ⟨outcome.length, outcome.zero, outcome.finished⟩
  | conflictingEcn noCode => exact noCode ⟨0, rAband6_ecn⟩
  | pastLastFragment last _ outcome =>
    have := rAband6_more last outcome.final_mem
    rw [outcome.final] at this
    cases this

/-- Positive: at its deadline the abandoned slot expires and is removed,
silently (RFC 8200 4.5 sends the Time Exceeded only for a slot with fragment
zero that was not abandoned). -/
theorem r4_12_positive_abandoned_slot_expires :
    Step testCfg testCh qAband6 (.expireReasm6 60000 kIcmp6Echo none) initState := by
  refine ⟨rAband6, by simp [qAband6], ⟨peerIp6, hostIp6, 9, rfl⟩,
    le_of_eq timeout_rIcmp6a, not_finished_of_last_none rAband6 rfl, trivial, ?_⟩
  simp [qAband6, initState, State.owe]

/-! ## an ICMP slot is dropped only when the reply ring is full -/

/-- A host holding the finished ICMP Echo Request slot with `ring` replies of room
and one already owed. -/
def qDrop4 (ring : Nat) : State :=
  { qIcmp4abHeld with owed := [dummyFrame], ring := ring }

theorem rIcmp4ab_ecn : ReassemblyEcn rIcmp4ab.fragments 0 := by
  unfold ReassemblyEcn EcnReassembly rIcmp4ab piece4 icmp4Frag0 icmp4Frag0Hdr icmp4Frag1
    icmp4Frag1Hdr icmp4EchoReqMsg
  decide +kernel

theorem rIcmp4ab_reassembles : Reassembles rIcmp4ab.fragments 16 icmp4EchoReqMsg :=
  reassembles_two_8 (piece4 icmp4Frag0) (piece4 icmp4Frag1) icmp4EchoReqMsg
    (by unfold icmp4EchoReqMsg; decide +kernel)
    (by unfold piece4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel)
    (by unfold piece4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel)
    (by unfold piece4 icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel)
    (by unfold piece4 icmp4Frag1 icmp4Frag1Hdr icmp4EchoReqMsg; decide +kernel)

theorem rIcmp4ab_short : (zero4of testCfg icmp4Frag0 .unicast).header.length + 16 ≤ limit4 testCfg := by
  unfold zero4of limit4 testCfg icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel

theorem rIcmp4ab_protocol :
    v4Protocol (reassembledEcn4 (zero4of testCfg icmp4Frag0 .unicast).header 16 0 ++
      icmp4EchoReqMsg) = 1 := by
  unfold zero4of reassembledEcn4 reassembled4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg
  decide +kernel

theorem rIcmp4ab_finish_le : ∀ g ∈ rIcmp4ab.fragments, g.finish ≤ 16 := by
  unfold rIcmp4ab piece4 Fragment.finish icmp4Frag0 icmp4Frag0Hdr icmp4Frag1 icmp4Frag1Hdr
    icmp4EchoReqMsg
  decide +kernel

theorem rIcmp4ab_last_is_longest :
    ∀ f ∈ rIcmp4ab.fragments, f.more = false → ∀ g ∈ rIcmp4ab.fragments, g.finish ≤ f.finish := by
  unfold rIcmp4ab piece4 Fragment.finish icmp4Frag0 icmp4Frag0Hdr icmp4Frag1 icmp4Frag1Hdr
    icmp4EchoReqMsg
  decide +kernel

/-- Negative: a finished ICMP Echo slot with room for a reply (ring 2, one
owed) cannot be dropped; its reply is owed (`completeReasmIcmp4`). -/
theorem r4_13_negative_icmp_slot_not_dropped_with_ring_room :
    ¬ ∃ q', Step testCfg testCh (qDrop4 2) (.dropReasm4 (Host.key4 icmp4Frag0)) q' := by
  rintro ⟨q', r, hmem, _, hdrop, _⟩
  have hr : r = rIcmp4ab := by simpa [qDrop4, qIcmp4abHeld, qIcmp4ab] using hmem
  subst hr
  rcases hdrop with ⟨n, z, hfin, hcase⟩ | hnoecn | ⟨g, hg, n, hn, hlt⟩ | ⟨f, hf, hmore, g, hg, hlt⟩
  · have hn : n = 16 := by cases hfin.1; rfl
    have hz : z = zero4of testCfg icmp4Frag0 .unicast := by
      have := hfin.2.2
      have h0 : rIcmp4ab.zero = some (zero4of testCfg icmp4Frag0 .unicast) := zeroIf4_icmp4Frag0
      rw [h0] at this
      exact (Option.some.inj this).symm
    subst hn; subst hz
    rcases hcase with hbig | ⟨hring, _⟩
    · exact hbig rIcmp4ab_short
    · simp [qDrop4] at hring
  · exact hnoecn ⟨0, rIcmp4ab_ecn⟩
  · have hl : n = 16 := by simpa [rIcmp4ab] using hn
    have := rIcmp4ab_finish_le g hg
    omega
  · have := rIcmp4ab_last_is_longest f hf hmore g hg
    omega

/-- Positive: with the ring full (ring 1, one owed) the same slot is
dropped. -/
theorem r4_13_positive_icmp_slot_dropped_when_ring_full :
    Step testCfg testCh (qDrop4 1) (.dropReasm4 (Host.key4 icmp4Frag0))
      { initState with owed := [dummyFrame], ring := 1 } := by
  refine ⟨rIcmp4ab, by simp [qDrop4, qIcmp4abHeld, qIcmp4ab],
    ⟨source4 icmp4Frag0, destination4 icmp4Frag0, v4Protocol icmp4Frag0,
      v4Identification icmp4Frag0, rfl⟩,
    Or.inl ⟨16, zero4of testCfg icmp4Frag0 .unicast, finished_rIcmp4ab,
      Or.inr ⟨by simp [qDrop4], rIcmp4ab_short, icmp4EchoReqMsg, 0, rIcmp4ab_reassembles,
        rIcmp4ab_ecn, rIcmp4ab_protocol⟩⟩, ?_⟩
  simp [qDrop4, qIcmp4abHeld, qIcmp4ab, initState]

/-! ## `expireReasm4` with nothing owed needs a reason -/

/-- The zero fragment of `frag4a`'s datagram, as `Step.frag4` keeps it. -/
def zA : Zero := zero4of testCfg frag4a .unicast

/-- What an ICMP error about the datagram of `frag4a` is about, as `expireReasm4`
reads it. -/
def arrA : Ipv4Arrival :=
  ⟨zA.invoking, if zA.linkGroup then .broadcast else .unicast,
    broadcastTo4 testCfg (destination4 zA.header)⟩

/-- The Time Exceeded (code 1) the host owes about `frag4a`: the header and 8 data
octets of its first fragment, from 192.0.2.2 to 192.0.2.1. -/
def te4Msg : List UInt8 := withChecksum ([11, 1, 0, 0, 0, 0, 0, 0] ++ frag4a) 2

def te4Bytes : List UInt8 :=
  withChecksum [0x45, 0, 0, 56, 0, 12, 0, 0, 64, 1, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10 ++ te4Msg

def te4Out : Ipv4Datagram := Host.Witness.sentAs te4Bytes

def te4X : Icmp4Message := .timeExceeded 1 frag4a

theorem te4_not_suppressed :
    ¬ Icmp4ErrorSuppressed false (fun a => testCfg.broadcast4 (natBytes 4 a.toNat) = true) arrA := by
  unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden
  simp only [arrA, zA, v4IsMulticast, v4IsLimitedBroadcast, v4IsThisNetwork,
    v4IsLoopback, v4IsClassE, Bool.false_eq_true]
  decide +kernel

theorem te4_not_directed_broadcast :
    ¬ (hostAddresses testCfg).directedBroadcast (addr4 (destination4 zA.header)) := by
  unfold hostAddresses addr4 zA zero4of testCfg frag4a frag4aHdr udp16Payload
  decide +kernel

theorem te4_owed_about : ¬ zeroNoErrorAbout4 zA := by
  unfold zeroNoErrorAbout4 zA zero4of testCfg frag4a frag4aHdr udp16Payload
  decide +kernel

theorem te4_trusted : V4HeaderTrusted arrA.octets := by
  unfold V4HeaderTrusted ChecksumVerifies arrA zA
  decide +kernel

theorem te4Msg_encodes : Icmp4Encodes te4X te4Msg := by
  refine ⟨?_, by decide +kernel, by decide +kernel, ?_, ?_, by simp only [te4X]; decide⟩
  · intro e
    cases e <;> simp only [Icmp4HasError, ChecksumVerifies] <;> decide +kernel
  · have : icmp4UnusedOctets (icmpType te4Msg) (icmpCode te4Msg) = [4, 5, 6, 7] := by
      decide +kernel
    rw [this]
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> decide +kernel
  · simp only [te4X]; decide +kernel

/-- The host owes this Time Exceeded: it meets every requirement of
`Icmp4ErrorResponse`. -/
theorem te4_response :
    Icmp4ErrorResponse (errorContext4 testCfg testCfg.upper4) arrA .reassemblyTimeout te4Out te4X := by
  have src : te4Out.header.src = 0xC0000202 := by
    unfold te4Out Host.Witness.sentAs; decide +kernel
  have dst : te4Out.header.dst = 0xC0000201 := by
    unfold te4Out Host.Witness.sentAs; decide +kernel
  have ttl : te4Out.header.ttl = 64 := by
    unfold te4Out Host.Witness.sentAs; decide +kernel
  have opts : te4Out.header.options = [] := by
    unfold te4Out Host.Witness.sentAs; decide +kernel
  have hh : (errorContext4 testCfg testCfg.upper4).host = hostAddresses testCfg := rfl
  refine ⟨Or.inl te4_trusted, fun h => absurd h (by decide), te4_not_suppressed, ?_, ?_, ?_, ?_,
    ⟨te4Bytes, Host.Witness.sentAs_encodes (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) opts⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · show ¬ (testCfg.broadcast4 (natBytes 4 (BitVec.ofNat 32 (v4Dst arrA.octets)).toNat) = true)
    decide +kernel
  · show testCfg.local4 (natBytes 4 te4Out.header.src.toNat) = true
    rw [src]; decide +kernel
  · unfold Ipv4HostMaySend
    rw [hh, src, dst]
    have httl : te4Out.header.ttl.toNat ≠ 0 := by rw [ttl]; decide
    refine ⟨httl, Or.inl ?_, ?_, (fun _ => ?_), (fun h => nomatch h)⟩
    · unfold hostAddresses testCfg v4IsThisNetwork v4IsLimitedBroadcast v4IsMulticast
        hostIp4 dirBcast4
      decide +kernel
    · unfold v4IsThisNetwork; decide +kernel
    · unfold v4IsLoopback; decide +kernel
  · unfold Ipv4Whole te4Out Host.Witness.sentAs; decide +kernel
  · unfold te4Out Host.Witness.sentAs; decide +kernel
  · rw [dst]; decide +kernel
  · have : te4Out.payload = te4Msg := by
      unfold te4Out Host.Witness.sentAs; decide +kernel
    rw [this]; exact te4Msg_encodes
  · exact ⟨by decide +kernel, by decide +kernel, _, rfl⟩
  · show Icmp4Quote arrA.octets frag4a
    exact ⟨by decide +kernel, by decide +kernel⟩

theorem te4_key : key4Datagram te4Out = kOutHP := by
  unfold key4Datagram te4Out Host.Witness.sentAs kOutHP hostIp4 peerIp4
  decide +kernel

/-- The Time Exceeded can go out to 192.0.2.1: it is on the host's link. -/
theorem te4_first_hop :
    ∃ hop, FirstHop testCfg q4aInit.paths (key4Datagram te4Out) hop := by
  rw [te4_key]
  refine ⟨kOutHP.destination, FirstHop.onLink ?_⟩
  unfold direct kOutHP testCfg hostIp4 peerIp4; decide +kernel

/-- `expireReasm4` with nothing owed is for a slot whose Time Exceeded would not
go: here the host has room in its ring (4, nothing owed) and the Time Exceeded is
allowed and routable, so it must be owed. -/
theorem expire4_nothing_owed_negative_with_ring_room :
    ¬ ∃ q', Step testCfg testCh q4aInit (.expireReasm4 60000 (Host.key4 frag4a) []) q' := by
  rintro ⟨q', r, hmem, _, _, _, hcase, _⟩
  have hr : r = r4a := by simpa [q4aInit] using hmem
  subst hr
  rcases hcase with ⟨_, hA | hB | hC | ⟨z, hz, hcases⟩⟩ | ⟨hne, _⟩
  · simp [r4a, zeroIf4_frag4a] at hA
  · simp [r4a] at hB
  · simp [q4aInit, initState] at hC
  · have hzz : z = zA := by
      have h0 : r4a.zero = some zA := zeroIf4_frag4a
      rw [h0] at hz
      exact (Option.some.inj hz).symm
    subst hzz
    rcases hcases with (hsup | own) | hdb | habout | hall
    · exact te4_not_suppressed hsup
    · simp [testCfg] at own
    · exact te4_not_directed_broadcast hdb
    · exact te4_owed_about habout
    · obtain ⟨hop, hhop⟩ := te4_first_hop
      exact hall te4Out te4X te4_response ⟨hop, hhop⟩
  · exact hne rfl

/-- `expireReasm4` with nothing owed: positive, when the ring is full. -/
theorem expire4_nothing_owed_positive_ring_full :
    Step testCfg testCh qFull4 (.expireReasm4 60000 (Host.key4 frag4a) []) qExp4 :=
  r4_2_positive_incomplete_slot_expires

/-! ## The deadline of `whole`'s `Finished` (`OnTimeLog`) -/

/-- The slot a lone last fragment `frag4b` opens at `now`: no fragment zero, so
the slot can only end by expiring, and quietly. -/
def rB (now : Nat) : Reassembly :=
  { first := now, fragments := [piece4 frag4b], last := some 16, zero := none,
    abandoned := false }

theorem rB_open (now : Nat) : ¬ ∃ n z, Finished (rB now) n z := by
  rintro ⟨n, z, _, _, hz⟩
  cases hz

theorem timeout_rB (now : Nat) :
    (rB now).first + timeout testCfg (Host.key4 frag4b) = now + 60000 := rfl

theorem rB_ecn : ReassemblyEcn (rB 0).fragments 3 := by
  unfold ReassemblyEcn EcnReassembly rB piece4 frag4b frag4bHdr udp16Payload
  decide +kernel

theorem initState_initial : initState.Initial :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, rfl, rfl, rfl⟩

/-- A host with a free slot opens one for the last fragment, at any time. -/
theorem frag4b_opens (now : Nat) (q0 : State) (hheld : q0.held = none) (hre : q0.reasm = []) :
    Step testCfg testCh q0 (.frag4 now frag4b .unicast)
      { q0 with reasm := [(Host.key4 frag4b, rB now)] } := by
  have hnf := rB_open now
  refine ⟨hheld, frag4b_input.left, ⟨frag4b_input.right.left, trivial⟩,
    frag4b_input.right.right.left, frag4b_input.right.right.right,
    frag4b_aligned, rB now, Or.inl ⟨?_, ?_⟩, Or.inl ⟨hnf, ?_⟩⟩
  · intro r hr
    simp [hre] at hr
  · simp [rB, frag4b_more, frag4b_finish, frag4b_not_zero]
  · simp [hre]

/-- What the first step of a run of `frag4b` at 0 leaves. -/
theorem frag4b_first_inv {q0 q : State} (h0 : q0.Initial)
    (h : Step testCfg testCh q0 (.frag4 0 frag4b .unicast) q) :
    q.reasm = [(Host.key4 frag4b, rB 0)] ∧ q.held = none ∧ q.owed = [] := by
  obtain ⟨_, ho, _, _, _, _, hre, hhe, _, _⟩ := h0
  obtain ⟨_, _, _, _, _, _, r', hjoin, hq⟩ := h
  rcases hjoin with ⟨_, hr'⟩ | ⟨r, hmem, _⟩
  · have hr'' : r' = rB 0 := by
      rw [hr']
      simp [rB, frag4b_more, frag4b_finish, frag4b_not_zero]
    subst hr''
    rcases hq with ⟨_, hq'⟩ | ⟨⟨n, z, hfin⟩, _⟩
    · rw [hq']
      simp [hre, ho, hhe]
    · exact absurd ⟨n, z, hfin⟩ (rB_open 0)
  · simp [hre] at hmem

/-- The slot of the lone last fragment, opened at 0, is the only one for its key. -/
def SlotKept (q : State) : Prop := ∀ r, (Host.key4 frag4b, r) ∈ q.reasm ↔ r = rB 0

theorem kept_of_reasm {q : State} (h : q.reasm = [(Host.key4 frag4b, rB 0)]) : SlotKept q := by
  intro r
  simp [h]

theorem kept_filter {q' q : State} {k : Key} (hk : SlotKept q') (hne : Host.key4 frag4b ≠ k)
    (hq : q.reasm = q'.reasm.filter (fun e => decide (e.1 ≠ k))) : SlotKept q := by
  intro r
  rw [hq, List.mem_filter]
  simp only [decide_eq_true_eq]
  constructor
  · exact fun h => (hk r).1 h.1
  · intro h
    exact ⟨(hk r).2 h, hne⟩

theorem key4_ne_v6 {k : Key} {s d : List UInt8} {i : Nat} (hk : k = Key.v6 s d i) :
    Host.key4 frag4b ≠ k := by
  intro h
  rw [hk] at h
  unfold Host.key4 at h
  cases h

/-- No event the host owns and that has no time takes the slot away. -/
theorem kept_step {q' q : State} {e : Ev} (hk : SlotKept q')
    (hown : (whole testHosts testCh).Own e) (hu : ∀ t, (whole testHosts testCh).time e ≠ some t)
    (hs : HostStep testHosts testCh q' e q) : SlotKept q := by
  cases e with
  | completeReasm4 k full link out =>
    obtain ⟨r, n, z, body, code, hmem, _, hfin, _, _, _, _, _, _, _, hq⟩ := hs
    have hne : Host.key4 frag4b ≠ k := by
      rintro rfl
      have := (hk r).1 hmem
      subst this
      exact rB_open 0 ⟨n, z, hfin⟩
    exact kept_filter hk hne (by rw [hq])
  | dropReasm4 k =>
    obtain ⟨r, hmem, _, hdrop, hq⟩ := hs
    have hne : Host.key4 frag4b ≠ k := by
      rintro rfl
      have := (hk r).1 hmem
      subst this
      rcases hdrop with hfinp | hnoecn | hlast | hmore
      · obtain ⟨n, z, hfin, _⟩ := hfinp
        exact rB_open 0 ⟨n, z, hfin⟩
      · exact hnoecn ⟨3, rB_ecn⟩
      · obtain ⟨g, hg, n, hn, hlt⟩ := hlast
        simp only [rB, List.mem_singleton] at hg hn
        subst hg
        rw [frag4b_finish] at hlt
        have hn16 : n = 16 := (Option.some.inj hn).symm
        omega
      · obtain ⟨f, hf, _, g, hg, hlt⟩ := hmore
        simp only [rB, List.mem_singleton] at hf hg
        subst hf; subst hg
        exact lt_irrefl _ hlt
    exact kept_filter hk hne (by rw [hq])
  | completeReasm6 k full group out =>
    obtain ⟨r, n, z, body, code, hmem, ⟨s, d, i, hk6⟩, _, _, _, _, _, _, _, _, _, hq⟩ := hs
    exact kept_filter hk (key4_ne_v6 hk6) (by rw [hq])
  | dropReasm6 k =>
    obtain ⟨facts⟩ := step_drop_reasm6_facts hs
    obtain ⟨s, d, i, hk6⟩ := facts.key_v6
    exact kept_filter hk (key4_ne_v6 hk6) (by rw [facts.state_eq])
  | _ =>
    exfalso
    simp [whole, Machines.Rfc.ofSteps, Machines.Rfc.Own] at hown hu

theorem runs_nil_inv {q : State} (h : Machines.Rfc.Runs (fun q₀ => State.Initial q₀ ∧ q₀.six = testHosts.six₀) (HostStep testHosts testCh) [] q) :
    q.Initial := by
  generalize hl : ([] : List Ev) = l at h
  cases h with
  | nil hi => exact hi.1
  | snoc _ _ => exact absurd hl (by simp)

theorem runs_snoc_inv {log : List Ev} {e : Ev} {q' : State}
    (h : Machines.Rfc.Runs (fun q₀ => State.Initial q₀ ∧ q₀.six = testHosts.six₀) (HostStep testHosts testCh) (log ++ [e]) q') :
    ∃ q, Machines.Rfc.Runs (fun q₀ => State.Initial q₀ ∧ q₀.six = testHosts.six₀) (HostStep testHosts testCh) log q ∧ HostStep testHosts testCh q e q' := by
  generalize hl : log ++ [e] = l at h
  cases h with
  | nil _ => exact absurd hl (by simp)
  | snoc hr hs =>
    obtain ⟨h1, h2⟩ := List.append_inj' hl rfl
    obtain rfl := h1
    obtain rfl := List.singleton_inj.1 h2
    exact ⟨_, hr, hs⟩

theorem onTime_prefix {c : Hosts} {ch : Choices} {time : Ev → Option Nat} {log : List Ev}
    {e : Ev} (h : OnTimeLog c ch time (log ++ [e])) : OnTimeLog c ch time log := by
  intro pre e' post q t hl hr ht
  exact h pre e' (post ++ [e]) q t (by rw [hl]; simp) hr ht

/-- The log: the last fragment arrives at 0 and opens a slot. -/
def dl : List Ev := [Ev.frag4 0 frag4b .unicast]

theorem dl_runs : ∃ q, Machines.Rfc.Runs (fun q₀ => State.Initial q₀ ∧ q₀.six = testHosts.six₀) (HostStep testHosts testCh) dl q :=
  ⟨{ initState with reasm := [(Host.key4 frag4b, rB 0)] },
    Machines.Rfc.Runs.snoc (log := []) (e := Ev.frag4 0 frag4b .unicast)
      (Machines.Rfc.Runs.nil ⟨initState_initial, rfl⟩) (frag4b_opens 0 initState rfl rfl)⟩

/-- Along any run that goes on from `dl` by events the host owns, at 60001 ms or
later, and keeps every deadline, the slot is still there. -/
theorem kept_run (ext : List Ev) :
    (∀ e ∈ ext, (whole testHosts testCh).Own e) → (whole testHosts testCh).From 60001 ext →
    OnTimeLog testHosts testCh (whole testHosts testCh).time (dl ++ ext) →
    ∀ q, Machines.Rfc.Runs (fun q₀ => State.Initial q₀ ∧ q₀.six = testHosts.six₀) (HostStep testHosts testCh) (dl ++ ext) q → SlotKept q := by
  refine List.reverseRecOn (motive := fun ext =>
    (∀ e ∈ ext, (whole testHosts testCh).Own e) → (whole testHosts testCh).From 60001 ext →
    OnTimeLog testHosts testCh (whole testHosts testCh).time (dl ++ ext) →
    ∀ q, Machines.Rfc.Runs (fun q₀ => State.Initial q₀ ∧ q₀.six = testHosts.six₀) (HostStep testHosts testCh) (dl ++ ext) q → SlotKept q)
    ext ?_ ?_
  · intro _ _ _ q hrun
    rw [List.append_nil] at hrun
    have h1 : Machines.Rfc.Runs (fun q₀ => State.Initial q₀ ∧ q₀.six = testHosts.six₀) (HostStep testHosts testCh) ([] ++ [Ev.frag4 0 frag4b .unicast]) q :=
      hrun
    obtain ⟨q0, hr0, hs⟩ := runs_snoc_inv h1
    exact kept_of_reasm (frag4b_first_inv (runs_nil_inv hr0) hs).1
  · intro ext' e ih hown hfrom hon q hrun
    rw [← List.append_assoc] at hrun hon
    obtain ⟨q', hrun', hs⟩ := runs_snoc_inv hrun
    have hk := ih (fun e' he' => hown e' (List.mem_append_left _ he'))
      (fun e' he' => hfrom e' (List.mem_append_left _ he')) (onTime_prefix hon) q'
      hrun'
    by_cases ht : ∃ t, (whole testHosts testCh).time e = some t
    · exfalso
      obtain ⟨t, htm⟩ := ht
      have h1 : 60001 ≤ t := hfrom e (List.mem_append_right _ (List.mem_singleton_self _)) t htm
      have h2 := hon (dl ++ ext') e [] q' t rfl hrun' htm
      refine h2 ⟨Host.key4 frag4b, rB 0, (hk (rB 0)).2 rfl, rB_open 0, ?_⟩
      have h3 := timeout_rB 0
      simp only [show ∀ v, testHosts.now v = testCfg from fun _ => rfl] at *
      omega
    · exact kept_step hk (hown e (List.mem_append_right _ (List.mem_singleton_self _)))
        (fun t h => ht ⟨t, h⟩) hs

/-- Deadline nonvacuity, negative: a log with an open slot is not recoverable
after the slot's deadline (60000 ms after its first fragment at 0): the slot
cannot be ended before the deadline by anything the host does without being
asked, and ending it at or after 60001 ms misses the deadline. -/
theorem deadline_negative_open_slot_unrecoverable_after_deadline :
    ∃ l t, (whole testHosts testCh).Allowed l ∧ ¬ (whole testHosts testCh).Recoverable l t := by
  refine ⟨dl, 60001, dl_runs, ?_⟩
  rintro ⟨ext, hown, hfrom, ⟨q, hrun, hdone⟩, hon⟩
  have hk := kept_run ext hown hfrom hon q hrun
  have hm := (hk (rB 0)).2 rfl
  rw [hdone.2.1] at hm
  simp at hm

theorem two_decomp {α : Type} {a b e : α} {pre post : List α} (h : [a, b] = pre ++ e :: post) :
    (pre = [] ∧ e = a) ∨ (pre = [a] ∧ e = b) := by
  rcases pre with _ | ⟨p, pre⟩
  · simp at h
    exact Or.inl ⟨rfl, h.1.symm⟩
  · rcases pre with _ | ⟨p2, pre⟩
    · simp at h
      exact Or.inr ⟨by simp [h.1], h.2.1.symm⟩
    · have := congrArg List.length h
      simp only [List.length_cons, List.length_append, List.length_nil] at this
      omega

/-- What the host does at the deadline: the slot expires, with nothing owed (there
is no fragment zero to report). -/
def extB : List Ev := [Ev.expireReasm4 60000 (Host.key4 frag4b) []]

/-- Deadline nonvacuity, positive: the same log is recoverable at a time before the
deadline (at 1000 ms): the host ends the slot by expiring it at 60000 ms, and no
deadline of the finished log is missed. -/
theorem deadline_positive_open_slot_recoverable_before_deadline :
    (whole testHosts testCh).Recoverable dl 1000 := by
  have hq1 : Machines.Rfc.Runs (fun q₀ => State.Initial q₀ ∧ q₀.six = testHosts.six₀) (HostStep testHosts testCh) dl
      { initState with reasm := [(Host.key4 frag4b, rB 0)] } :=
    Machines.Rfc.Runs.snoc (log := []) (e := Ev.frag4 0 frag4b .unicast)
      (Machines.Rfc.Runs.nil ⟨initState_initial, rfl⟩) (frag4b_opens 0 initState rfl rfl)
  refine ⟨extB, ?_, ?_, ?_⟩
  · intro e he
    simp only [extB, List.mem_singleton] at he
    subst he
    simp [Machines.Rfc.Own, whole, Machines.Rfc.ofSteps]
  · intro e he t ht
    simp only [extB, List.mem_singleton] at he
    subst he
    simp [whole, Machines.Rfc.ofSteps] at ht
    omega
  · refine ⟨⟨initState, ?_, rfl, rfl, rfl⟩, ?_⟩
    · refine Machines.Rfc.Runs.snoc (log := dl) (e := Ev.expireReasm4 60000 (Host.key4 frag4b) [])
        hq1 ?_
      refine ⟨rB 0, by simp, ⟨source4 frag4b, destination4 frag4b, v4Protocol frag4b,
        v4Identification frag4b, rfl⟩, ?_, rB_open 0, Or.inl ⟨rfl, Or.inl rfl⟩, ?_⟩
      · have := timeout_rB 0
        simp only [show ∀ v, testHosts.now v = testCfg from fun _ => rfl] at *
        omega
      · simp [initState]
    · intro pre e post q t hl hr ht
      have hl' : [Ev.frag4 0 frag4b .unicast, Ev.expireReasm4 60000 (Host.key4 frag4b) []] =
          pre ++ e :: post := hl
      rcases two_decomp hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rintro ⟨k, r, hmem, _⟩
        have hre := (runs_nil_inv hr).2.2.2.2.2.2.1
        simp [hre] at hmem
      · have ht60 : t = 60000 := by
          simp [Machines.Rfc.ofSteps] at ht
          omega
        subst ht60
        obtain ⟨q0, hr0, hs⟩ := runs_snoc_inv (log := []) hr
        have hre := (frag4b_first_inv (runs_nil_inv hr0) hs).1
        rintro ⟨k, r, hmem, _, hlt⟩
        rw [hre] at hmem
        simp only [List.mem_singleton, Prod.mk.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        have := timeout_rB 0
        simp only [show ∀ v, testHosts.now v = testCfg from fun _ => rfl] at *
        omega

/-! ## Redirect moves the messages owed on its path (`Rerouted`) -/

/-- An ICMP reply owed on path `k0`, next hop the old gateway. -/
def owedOldGw : StackBoundary.Frame := ⟨Witness.gw2, Witness.wire 40 2, 0⟩

theorem owedOldGw_key : frameKey owedOldGw = Witness.k0 := by
  unfold frameKey owedOldGw; decide +kernel

/-- After the Redirect (`Witness.st5`: the route of `k0` goes through `gw3`) the
owed message may go to `gw3`, the new first hop of its path. -/
theorem rerouted_positive_owed_moves_to_new_gateway :
    Rerouted Witness.cfg0 Witness.st5 [owedOldGw] [{ owedOldGw with nextHop := Witness.gw3 }] := by
  refine .cons ⟨rfl, rfl, Or.inr ?_⟩ .nil
  rw [owedOldGw_key]
  have route : Witness.st5.route Witness.k0 = some ⟨Witness.k0, Witness.gw3⟩ := by decide +kernel
  exact .cached ⟨Witness.k0, Witness.gw3⟩ Witness.far_remote route
    (fun ⟨_, f, _⟩ => by revert f; decide +kernel) (by decide +kernel)

/-- A hop that is not a first hop of the path (`gw1`, while the cache holds
`gw3`) is refused for a message that was owed to another hop. -/
theorem rerouted_negative_owed_moved_to_non_first_hop :
    ¬ Rerouted Witness.cfg0 Witness.st5 [owedOldGw] [{ owedOldGw with nextHop := Witness.gw1 }] := by
  intro h
  obtain ⟨_, _, hop | hop⟩ := (List.forall₂_cons.mp h).1
  · revert hop; decide +kernel
  · rw [owedOldGw_key] at hop
    have route : Witness.st5.route Witness.k0 = some ⟨Witness.k0, Witness.gw3⟩ := by decide +kernel
    have usable : ¬ Replaceable Witness.cfg0 Witness.st5 false Witness.gw3 :=
      fun ⟨_, f, _⟩ => by revert f; decide +kernel
    generalize hg : Witness.gw1 = g at hop
    cases hop with
    | onLink here => exact absurd (here.symm.trans Witness.far_remote) (by decide)
    | cached e _ found _ =>
      rw [route] at found; cases found; revert hg; decide +kernel
    | byDefault g _ noEntry _ _ => exact usable (noEntry _ route)

/-! ## Axioms -/

#print axioms r4_1_negative_valid_first_fragment_not_dropped
#print axioms r4_1_negative_joining_fragment_not_dropped
#print axioms r4_1_positive_fragment_taken
#print axioms r4_1_positive_drop_when_no_slot_can_be_freed
#print axioms r4_2_negative_completed_slot_not_held
#print axioms r4_2_positive_completed_slot_held
#print axioms r4_2_negative_completed_slot_never_expires
#print axioms r4_2_positive_incomplete_slot_expires
#print axioms r4_3_negative_late_fragment_does_not_join
#print axioms r4_3_positive_fragment_before_deadline_joins
#print axioms r4_3_positive_late_fragment_opens_fresh_slot
#print axioms r4_2_negative_completed_slot_not_held_v6
#print axioms r4_2_positive_completed_slot_held_v6
#print axioms r4_2_negative_completed_slot_never_expires_v6
#print axioms r4_3_negative_late_fragment_does_not_join_v6
#print axioms r4_3_positive_late_fragment_opens_fresh_slot_v6
#print axioms r4_12_negative_abandoned_slot_not_dropped
#print axioms r4_12_positive_abandoned_slot_expires
#print axioms r4_13_negative_icmp_slot_not_dropped_with_ring_room
#print axioms r4_13_positive_icmp_slot_dropped_when_ring_full
#print axioms te4_response
#print axioms deadline_positive_open_slot_recoverable_before_deadline
#print axioms deadline_negative_open_slot_unrecoverable_after_deadline
#print axioms expire4_nothing_owed_negative_with_ring_room
#print axioms expire4_nothing_owed_positive_ring_full
#print axioms rerouted_positive_owed_moves_to_new_gateway
#print axioms rerouted_negative_owed_moved_to_non_first_hop

end FictionetSpec.Ip.Host.Whole.ClassWitnesses
