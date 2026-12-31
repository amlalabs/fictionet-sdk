import IpHostAuditR3Witnesses.FragIcmp

/-! # A packet made from fragments that is a fragment itself

The packet from `peerIp6` has the Fragment header of the first fragment of a UDP datagram, with more to
come, and comes in two fragments of its own. Its reassembly is let go and one for the datagram is open. -/

namespace FictionetSpec.Ip.Host.Whole.AuditR3Witnesses

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

/-- What the two fragments carry: a Fragment header with offset 0 and more to come, and a UDP header. -/
def innerFragment : List UInt8 := [17, 0, 0, 1, 0, 0, 0, 5, 0, 7, 0, 9, 0, 16, 0, 0]

def nested0 : List UInt8 :=
  [0x60, 0, 0, 0, 0, 16, 44, 64] ++ peerIp6 ++ hostIp6 ++ [44, 0, 0, 1, 0, 0, 0, 9] ++ innerFragment.take 8

def nested1 : List UInt8 :=
  [0x60, 0, 0, 0, 0, 16, 44, 64] ++ peerIp6 ++ hostIp6 ++ [44, 0, 0, 8, 0, 0, 0, 9] ++ innerFragment.drop 8

/-- The packet the two make. -/
def nestedFull : List UInt8 := rebuildEcn6 (zero6of testCfg nested0 (limit6 nested0) 40 6 false) innerFragment 0

def rNested : Reassembly :=
  { first := 0, deadline := 60000, fragments := [piece6 nested0 (limit6 nested0) 40, piece6 nested1 (limit6 nested1) 40],
    last := some 16, zero := some (zero6of testCfg nested0 (limit6 nested0) 40 6 false), abandoned := false }

/-- The reassembly the packet opens at 10 ms. -/
def rInner : Reassembly :=
  { first := 10, deadline := 60010, fragments := [piece6 nestedFull (limit6 nestedFull) 40], last := none,
    zero := zeroIf6 testCfg nestedFull (limit6 nestedFull) 40 6 false (piece6 nestedFull (limit6 nestedFull) 40),
    abandoned := false }

def qNested : State :=
  { initState with reasm := [(.v6 peerIp6 hostIp6 9, rNested)], held := some (.v6 peerIp6 hostIp6 9) }

/-- The packet is kept as the fragment it is. -/
theorem positive_completed_packet_kept_as_fragment :
    Step testCfg testCh qNested (.completeReasmFrag6 10 (.v6 peerIp6 hostIp6 9) nestedFull false 40 6)
      { initState with reasm := [(.v6 peerIp6 hostIp6 5, rInner)] } := by
  have finished : Finished rNested 16 (zero6of testCfg nested0 (limit6 nested0) 40 6 false) :=
    ⟨rfl, complete_two_8 (piece6 nested0 (limit6 nested0) 40) (piece6 nested1 (limit6 nested1) 40)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), rfl⟩
  have made : Reassembles rNested.fragments 16 innerFragment :=
    reassembles_two_8 (piece6 nested0 (limit6 nested0) 40) (piece6 nested1 (limit6 nested1) 40) innerFragment
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have key : Key.v6 (source6 nestedFull) (destination6 nestedFull) (fragId nestedFull 40) = .v6 peerIp6 hostIp6 5 := by
    decide +kernel
  have more : (piece6 nestedFull (limit6 nestedFull) 40).more = true := by decide +kernel
  refine ⟨rNested, 16, _, innerFragment, 0, by simp [qNested], ⟨_, _, _, rfl⟩, rfl, ?_, finished, made, ?_, rfl, rfl, ?_⟩
  · unfold Reassembly.TooLong Reassembly.reach; decide +kernel
  · unfold ReassemblyEcn EcnReassembly; decide +kernel
  · refine ⟨by simp [qNested], by unfold WellFormed6; decide +kernel, by unfold Addressed6; decide +kernel, by decide +kernel,
      by unfold Queueable Aligned; decide +kernel, rInner, .inl ⟨by simp [qNested], by simp [qNested, initState, State.waiting, State.messages], ?_⟩,
      .inl ⟨not_finished_of_last_none rInner rfl, ?_⟩⟩
    · simp [rInner, more, timeout, testCfg]
    · simp [qNested, initState, key, State.keep]

end FictionetSpec.Ip.Host.Whole.AuditR3Witnesses
