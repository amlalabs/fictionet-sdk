import IpHostClassWitnesses

/-!
# Witnesses for a full reassembly table, IPv6, and for `FragDrop6`

When every reassembly resource is in use, the first fragment of a new packet
takes the place of the oldest one, abandoned for an overlap or not
(`oldest_given_up`). It cannot be taken so once that one's deadline has come
(`ends_before`). `recv6` drops a fragment in silence for the reasons of
`FragDrop6` alone: no data (`empty_dropped`), a packet over 1500 octets
(`long_dropped`), a link below 1280 (`narrow_link_dropped`) or a Fragment header
past the host's own limit (`far_header_dropped`). A fragment with none of them is
not dropped (`sound_not_dropped`).

The fixtures are those of `IpHostAuditR3Witnesses` and `IpHostClassWitnesses`.
-/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole.FullTable6Witnesses

open FictionetSpec.Ip
open FictionetSpec.Ip.Host
open FictionetSpec.Ip.Host.Whole
open FictionetSpec.Ip.Host.Whole.AuditR3Witnesses
open FictionetSpec.Ip.Host.Whole.ClassWitnesses

/-! ## Fixtures -/

/-- An IPv6 packet from the peer to the host with a Fragment header for UDP, Identification 7. -/
def packet (offset more : UInt8) (offsetHigh : UInt8) (data : List UInt8) : List UInt8 :=
  [0x60, 0, 0, 0, 0, UInt8.ofNat (8 + data.length), 44, 64] ++ peerIp6 ++ hostIp6 ++
    [17, 0, offsetHigh, offset + more, 0, 0, 0, 7] ++ data

/-- The last fragment at 8, without data. -/
def empty : List UInt8 := packet 8 0 0 []

/-- Eight octets at 1496, the last fragment: 1544 octets in the whole packet. -/
def long : List UInt8 := packet 0xd8 0 5 (udp16Payload.take 8)

/-- One slot, held by the unfinished ICMPv6 packet of `qIcmp6a`, abandoned or not. -/
def qFull (abandoned : Bool) : State := { initState with slots := 1, reasm := [(kIcmp6Echo, { rIcmp6a with abandoned })] }

/-- The reassembly `frag6a` opens at 5. -/
def rNew : Reassembly := { r6a with first := 5, deadline := 60005 }

/-! ## Facts about the fixtures -/

theorem frag6a_input : Frag6Input testCfg frag6a 40 := by
  refine ⟨?_, ?_, ⟨6, ?_⟩, ?_⟩
  · unfold WellFormed6 frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  · unfold Addressed6 testCfg frag6a peerIp6 hostIp6 allNodes1 allNodes2 solicitedHost6 udp16Payload; decide +kernel
  · unfold testCfg frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  · unfold Queueable Aligned testCfg frag6a peerIp6 hostIp6 udp16Payload; decide +kernel

/-- The same on a link of fewer than 1280 octets. -/
theorem frag6a_narrow_input : Frag6Input { testCfg with mtu6 := 1279 } frag6a 40 := by
  refine ⟨frag6a_input.1, ?_, ⟨6, ?_⟩, ?_⟩
  · unfold Addressed6 testCfg frag6a peerIp6 hostIp6 allNodes1 allNodes2 solicitedHost6 udp16Payload; decide +kernel
  · unfold testCfg frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  · unfold Queueable Aligned testCfg frag6a peerIp6 hostIp6 udp16Payload; decide +kernel

theorem empty_input : Frag6Input testCfg empty 40 := by
  refine ⟨?_, ?_, ⟨6, ?_⟩, ?_⟩
  · unfold WellFormed6 empty packet peerIp6 hostIp6; decide +kernel
  · unfold Addressed6 testCfg empty packet peerIp6 hostIp6 allNodes1 allNodes2 solicitedHost6; decide +kernel
  · unfold testCfg empty packet peerIp6 hostIp6; decide +kernel
  · unfold Queueable Aligned testCfg empty packet peerIp6 hostIp6; decide +kernel

theorem long_input : Frag6Input testCfg long 40 := by
  refine ⟨?_, ?_, ⟨6, ?_⟩, ?_⟩
  · unfold WellFormed6 long packet peerIp6 hostIp6 udp16Payload; decide +kernel
  · unfold Addressed6 testCfg long packet peerIp6 hostIp6 allNodes1 allNodes2 solicitedHost6 udp16Payload; decide +kernel
  · unfold testCfg long packet peerIp6 hostIp6 udp16Payload; decide +kernel
  · unfold Queueable Aligned testCfg long packet peerIp6 hostIp6 udp16Payload; decide +kernel

/-- One packet has one Fragment header where the walk ends. -/
theorem Frag6Input.here {cfg : HostConfig} {p : List UInt8} {position other : Nat} (one : Frag6Input cfg p position)
    (two : Frag6Input cfg p other) : other = position := by
  obtain ⟨_, _, ⟨_, walk⟩, _⟩ := one
  obtain ⟨_, _, ⟨_, walk'⟩, _⟩ := two
  cases walk.symm.trans walk'; rfl

theorem frag6a_key_ne : kIcmp6Echo ≠ Key.v6 (source6 frag6a) (destination6 frag6a) (fragId frag6a 40) := by
  unfold kIcmp6Echo frag6a peerIp6 hostIp6 udp16Payload; decide +kernel

/-! ## A full table gives up its oldest packet -/

theorem oldest_given_up (abandoned : Bool) :
    Step testCfg testCh (qFull abandoned) (.frag6 5 frag6a false 40 6)
      { qFull abandoned with reasm := [(Key.v6 (source6 frag6a) (destination6 frag6a) (fragId frag6a 40), rNew)] } := by
  obtain ⟨well, addressed, _, queueable⟩ := frag6a_input
  have walk : walkFrom testCfg frag6a (limit6 frag6a) (byteAt frag6a 6) 40 6 true = .fragment 40 6 := by
    unfold testCfg frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  have more : (piece6 frag6a (limit6 frag6a) 40).more = true := by
    unfold piece6 frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  refine ⟨rfl, well, addressed, walk, queueable, rNew, .inl ⟨fun r there => ?_, ⟨.inl (by simp [State.waiting, State.messages, qFull, initState]), fun _ e there => ?_⟩, ?_⟩,
    .inl ⟨not_finished_of_last_none rNew rfl, ?_⟩⟩
  · simp [qFull, frag6a_key_ne.symm] at there
  · obtain rfl : e = (kIcmp6Echo, { rIcmp6a with abandoned }) := by simpa [qFull] using there
    exact (by decide +kernel : 5 < rIcmp6a.deadline)
  · simp [rNew, r6a, more, timeout]
  · simp [State.keep, qFull, frag6a_key_ne]

theorem ends_before (abandoned : Bool) (now : Nat) (due : 60000 ≤ now) :
    ¬ ∃ q', Step testCfg testCh (qFull abandoned) (.frag6 now frag6a false 40 6) q' := by
  rintro ⟨q', _, _, _, _, _, r', ⟨_, ⟨_, in_time⟩, _⟩ | ⟨r, there, _⟩, _⟩
  · exact Nat.not_lt.mpr due (in_time (by simp [qFull]) (kIcmp6Echo, { rIcmp6a with abandoned }) (by simp [qFull]))
  · simp [qFull, frag6a_key_ne.symm] at there

/-! ## A fragment dropped in silence has a reason of the rule -/

/-- A fragment that has a reason is dropped by `recv6`. -/
theorem dropped {cfg : HostConfig} {ch : Choices} {q : State} {p : List UInt8} {position : Nat}
    (input : Frag6Input cfg p position) (why : FragDrop6 cfg ch q p position) :
    Step cfg ch q (.recv6 p false .none) q := by
  obtain ⟨_, _, ⟨_, walk⟩, _⟩ := id input
  refine ⟨.inl ⟨?_, ?_, fun other there => Frag6Input.here input there ▸ why⟩, rfl⟩
  · rintro ⟨_, _, accepted, _⟩; cases walk.symm.trans accepted.2.2
  · rintro ⟨_, accepted⟩; cases walk.symm.trans accepted.2.2

theorem empty_dropped : Step testCfg testCh initState (.recv6 empty false .none) initState :=
  dropped empty_input (.inl (by unfold empty packet peerIp6 hostIp6; decide +kernel))

theorem long_dropped : Step testCfg testCh initState (.recv6 long false .none) initState :=
  dropped long_input (.inr (.inl (by unfold long packet peerIp6 hostIp6 udp16Payload; decide +kernel)))

theorem narrow_link_dropped :
    Step { testCfg with mtu6 := 1279 } testCh initState (.recv6 frag6a false .none) initState :=
  dropped frag6a_narrow_input (.inr (.inr (.inl (by decide))))

theorem far_header_dropped :
    Step testCfg { testCh with lastFragmentHeader6 := some 39 } initState (.recv6 frag6a false .none) initState :=
  dropped frag6a_input (.inr (.inr (.inr (.inl ⟨39, rfl, by decide⟩))))

theorem frag6a_data : (piece6 frag6a (limit6 frag6a) 40).bytes ≠ [] ∧ (piece6 frag6a (limit6 frag6a) 40).finish = 8 := by
  unfold frag6a peerIp6 hostIp6 udp16Payload; decide +kernel

/-- A fragment with none of the reasons cannot be dropped in silence, also when the host's own limit is
where its Fragment header starts, and also when the table is full, as long as no message past the ring waits
or a place is free. -/
theorem sound_not_dropped (q q' : State) (last : Option Nat) (reaches : ∀ at_, last = some at_ → 40 ≤ at_)
    (free : q.waiting = 0 ∨ q.taken < q.slots) :
    ¬ Step testCfg { testCh with lastFragmentHeader6 := last } q (.recv6 frag6a false .none) q' := by
  rintro ⟨⟨_, _, named⟩ | ⟨_, _, long⟩, _⟩
  · rcases named 40 frag6a_input with none_ | long | narrow | ⟨at_, limit, past⟩ | ⟨⟨waits, full⟩, _⟩
    · exact frag6a_data.1 none_
    · rw [frag6a_data.2] at long; omega
    · exact absurd narrow (by decide)
    · have := reaches at_ limit; omega
    · omega
  · exact absurd long (by unfold frag6a peerIp6 hostIp6 udp16Payload; decide +kernel)

end FictionetSpec.Ip.Host.Whole.FullTable6Witnesses
