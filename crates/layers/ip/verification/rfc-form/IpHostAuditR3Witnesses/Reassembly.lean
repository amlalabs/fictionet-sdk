import IpHostAuditR3Witnesses.Shared

/-! # `Step.frag4`, `Step.frag6`, and `completeReasm4` witnesses -/

namespace FictionetSpec.Ip.Host.Whole.AuditR3Witnesses

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines.Rfc

/-! ## `Step.frag4` and `Step.frag6` `∨`/`∧` precedence -/

def udp16Payload : List UInt8 :=
  [0x13, 0x88, 0x00, 0x35, 0x00, 0x10, 0x00, 0x00, 1, 2, 3, 4, 5, 6, 7, 8]

/-- First IPv4 fragment of a 36-byte UDP datagram: Total Length 28, ID 42, MF=1, Offset=0, ECN=2. -/
def frag4aHdr : List UInt8 :=
  withChecksum [0x45, 0x02, 0, 28, 0, 42, 0x20, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10

def frag4a : List UInt8 := frag4aHdr ++ udp16Payload.take 8

/-- Second IPv4 fragment of the same UDP datagram: Total Length 28, ID 42, MF=0, Offset=1, ECN=3. -/
def frag4bHdr : List UInt8 :=
  withChecksum [0x45, 0x03, 0, 28, 0, 42, 0x00, 1, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10

def frag4b : List UInt8 := frag4bHdr ++ udp16Payload.drop 8

/-- First IPv6 fragment of a UDP packet: Next Header 44 at offset 40, `field = 6`, M=1, Offset=0. -/
def frag6a : List UInt8 :=
  [0x60, 0, 0, 0, 0, 16, 44, 64] ++ peerIp6 ++ hostIp6 ++
    [17, 0, 0, 1, 0, 0, 0, 7] ++ udp16Payload.take 8

def qWithOwed : State := { initState with owed := [dummyFrame] }

def r4a : Reassembly :=
  { first := 0
    deadline := 60000
    fragments := [piece4 frag4a]
    last := none
    zero := zeroIf4 testCfg frag4a .unicast (piece4 frag4a)
    abandoned := false }

def q4aAfterOwed : State :=
  { qWithOwed with reasm := [(Host.key4 frag4a, r4a)] }

def r6a : Reassembly :=
  { first := 0
    deadline := 60000
    fragments := [piece6 frag6a (limit6 frag6a) 40]
    last := none
    zero := zeroIf6 testCfg frag6a (limit6 frag6a) 40 6 false (piece6 frag6a (limit6 frag6a) 40)
    abandoned := false }

def q6aAfterOwed : State :=
  { qWithOwed with reasm := [(Key.v6 (source6 frag6a) (destination6 frag6a) (fragId frag6a 40), r6a)] }

/-- Positive witness 1: a valid first IPv4 fragment transitions cleanly via
`Step.frag4`, storing the new reassembly entry and preserving `q.owed`. -/
theorem r3_c1_positive_frag4_first :
    Step testCfg testCh qWithOwed (.frag4 0 frag4a .unicast) q4aAfterOwed ∧
    q4aAfterOwed.owed = qWithOwed.owed := by
  refine ⟨?_, rfl⟩
  have hwf : WellFormed4 frag4a := by
    unfold WellFormed4 ChecksumVerifies frag4a frag4aHdr udp16Payload; decide +kernel
  have hcl : Clean4 frag4a testCh.timestampOption := by
    unfold Clean4 optionsFault4 routeOpen4 testCh frag4a frag4aHdr udp16Payload; decide +kernel
  have had : Addressed4 testCfg frag4a .unicast := by
    unfold Addressed4 testCfg frag4a frag4aHdr udp16Payload hostIp4 dirBcast4; decide +kernel
  have hnw : ¬ Whole4 frag4a := by
    unfold Whole4 frag4a frag4aHdr udp16Payload; decide +kernel
  have hal : Aligned (piece4 frag4a) ∧ (piece4 frag4a).bytes ≠ [] := by
    unfold Aligned piece4 frag4a frag4aHdr udp16Payload; decide +kernel
  have hm : (piece4 frag4a).more = true := by
    unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel
  refine ⟨rfl, hwf, ⟨hcl, trivial⟩, had, hnw, hal, r4a, Or.inl ⟨(fun _ hr => nomatch hr), ⟨by decide, fun _ _ he => nomatch he⟩, ?_⟩, Or.inl ⟨not_finished_of_last_none r4a rfl, rfl⟩⟩
  simp [r4a, hm, timeout, testCfg]; split <;> rfl

/-- Positive witness 2: a valid first IPv6 fragment transitions cleanly via
`Step.frag6`, storing the new reassembly entry and preserving `q.owed`. -/
theorem r3_c1_positive_frag6_first :
    Step testCfg testCh qWithOwed (.frag6 0 frag6a false 40 6) q6aAfterOwed ∧
    q6aAfterOwed.owed = qWithOwed.owed := by
  refine ⟨?_, rfl⟩
  have hwf : WellFormed6 frag6a := by
    unfold WellFormed6 frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  have had : Addressed6 testCfg frag6a := by
    unfold Addressed6 testCfg frag6a peerIp6 hostIp6 allNodes1 allNodes2 solicitedHost6 udp16Payload
    decide +kernel
  have hwalk : walkFrom testCfg frag6a (limit6 frag6a) (byteAt frag6a 6) 40 6 true = .fragment 40 6 := by
    unfold testCfg frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  have hq : Queueable testCfg frag6a (limit6 frag6a) 40 := by
    unfold Queueable Aligned testCfg frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  have hm : (piece6 frag6a (limit6 frag6a) 40).more = true := by
    unfold piece6 frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  refine ⟨rfl, hwf, had, hwalk, hq, r6a, Or.inl ⟨(fun _ hr => nomatch hr), ⟨by decide, fun _ _ he => nomatch he⟩, ?_⟩, Or.inl ⟨not_finished_of_last_none r6a rfl, rfl⟩⟩
  simp [r6a, hm, timeout, testCfg]

/-- Negative witness 1: on the exact same first IPv4 fragment from a state
with `owed = [dummyFrame]`, wiping `owed := []` or `reasm := []` is REJECTED by
`Step.frag4` (the parenthesized disjunction binds `q'` in both branches). -/
theorem r3_c1_negative_frag4_corrupt_state_rejected :
    ¬ Step testCfg testCh qWithOwed (.frag4 0 frag4a .unicast) { qWithOwed with owed := [] } ∧
    ¬ Step testCfg testCh qWithOwed (.frag4 0 frag4a .unicast) { qWithOwed with reasm := [] } := by
  constructor
  · rintro ⟨_, _, _, _, _, _, r', _, ⟨_, hq⟩ | ⟨_, hq⟩⟩
    · have howed := congrArg State.owed hq; simp [qWithOwed] at howed
    · have howed := congrArg State.owed hq; simp [qWithOwed] at howed
  · rintro ⟨_, _, _, _, _, _, r', _, ⟨_, hq⟩ | ⟨_, hq⟩⟩
    · have hreasm := congrArg State.reasm hq; simp [qWithOwed, initState, State.keep] at hreasm
    · have hreasm := congrArg State.reasm hq; simp [qWithOwed, initState, State.keep] at hreasm

/-- Negative witness 2: on the exact same first IPv6 fragment from a state
with `owed = [dummyFrame]`, wiping `owed := []` or `reasm := []` is REJECTED by
`Step.frag6`. -/
theorem r3_c1_negative_frag6_corrupt_state_rejected :
    ¬ Step testCfg testCh qWithOwed (.frag6 0 frag6a false 40 6) { qWithOwed with owed := [] } ∧
    ¬ Step testCfg testCh qWithOwed (.frag6 0 frag6a false 40 6) { qWithOwed with reasm := [] } := by
  constructor
  · rintro ⟨_, _, _, _, _, r', _, ⟨_, hq⟩ | ⟨_, hq⟩⟩
    · have howed := congrArg State.owed hq; simp [qWithOwed] at howed
    · have howed := congrArg State.owed hq; simp [qWithOwed] at howed
  · rintro ⟨_, _, _, _, _, r', _, ⟨_, hq⟩ | ⟨_, hq⟩⟩
    · have hreasm := congrArg State.reasm hq; simp [qWithOwed, initState, State.keep] at hreasm
    · have hreasm := congrArg State.reasm hq; simp [qWithOwed, initState, State.keep] at hreasm

/-! ## `Step.frag6` requires `WellFormed6` and `walkFrom = .fragment` -/

def q6aInit : State :=
  { initState with reasm := [(Key.v6 (source6 frag6a) (destination6 frag6a) (fragId frag6a 40), r6a)] }

/-- Positive witness: a valid IPv6 fragment packet (Next Header = 44 at
offset 40, `field = 6`) satisfies `Step.frag6`. -/
theorem r3_c2_positive_valid_frag6 :
    Step testCfg testCh initState (.frag6 0 frag6a false 40 6) q6aInit := by
  have hwf : WellFormed6 frag6a := by
    unfold WellFormed6 frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  have had : Addressed6 testCfg frag6a := by
    unfold Addressed6 testCfg frag6a peerIp6 hostIp6 allNodes1 allNodes2 solicitedHost6 udp16Payload
    decide +kernel
  have hwalk : walkFrom testCfg frag6a (limit6 frag6a) (byteAt frag6a 6) 40 6 true = .fragment 40 6 := by
    unfold testCfg frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  have hq : Queueable testCfg frag6a (limit6 frag6a) 40 := by
    unfold Queueable Aligned testCfg frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  have hm : (piece6 frag6a (limit6 frag6a) 40).more = true := by
    unfold piece6 frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  refine ⟨rfl, hwf, had, hwalk, hq, r6a, Or.inl ⟨(fun _ hr => nomatch hr), ⟨by decide, fun _ _ he => nomatch he⟩, ?_⟩, Or.inl ⟨not_finished_of_last_none r6a rfl, rfl⟩⟩
  simp [r6a, hm, timeout, testCfg]

/-- The counterexample: an unfragmented IPv6 TCP packet (Next Header = 6)
with TCP destination port 80 (`0x0050`) at bytes 42–43. -/
def unfragTcp6 : List UInt8 :=
  [0x60, 0, 0, 0, 0, 20, 6, 64] ++ peerIp6 ++ hostIp6 ++
    [0x30, 0x39, 0x00, 0x50, 0, 0, 0, 1, 0, 0, 0, 0, 0x50, 0x02, 0x10, 0x00, 0, 0, 0, 0]

/-- Negative witness: the unfragmented IPv6 TCP packet (dst port 80 = `0x0050`)
is REJECTED by `Step.frag6`. -/
theorem r3_c2_negative_unfrag_tcp6_rejected :
    ¬ ∃ q', Step testCfg testCh initState (.frag6 0 unfragTcp6 false 40 6) q' := by
  rintro ⟨q', _, _, _, hwalk, _⟩
  revert hwalk
  unfold testCfg unfragTcp6 peerIp6 hostIp6
  decide +kernel

/-! ## `completeReasm4` checksum recomputation & `≤ limit4 cfg` / `≤ 65535` -/

def q4aInit : State :=
  { initState with reasm := [(Host.key4 frag4a, r4a)] }

def r4ab : Reassembly :=
  { first := 0
    deadline := 60000
    fragments := [piece4 frag4a, piece4 frag4b]
    last := some 16
    zero := zeroIf4 testCfg frag4a .unicast (piece4 frag4a)
    abandoned := false }

def q4abInit : State :=
  { initState with reasm := [(Host.key4 frag4a, r4ab)] }

/-- `q4abInit` after the second fragment completed the slot: the host holds it. -/
def q4abHeld : State := { q4abInit with held := some (Host.key4 frag4a) }

theorem zeroIf4_frag4a : zeroIf4 testCfg frag4a .unicast (piece4 frag4a) =
    some (zero4of testCfg frag4a .unicast) := by
  have hs0 : (piece4 frag4a).start = 0 := by
    unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel
  simp [zeroIf4, hs0]

theorem finished_r4ab : Finished r4ab 16 (zero4of testCfg frag4a .unicast) := by
  refine ⟨rfl, ?_, zeroIf4_frag4a⟩
  exact complete_two_8 (piece4 frag4a) (piece4 frag4b)
    (by unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel)
    (by unfold piece4 Fragment.finish frag4a frag4aHdr udp16Payload; decide +kernel)
    (by unfold piece4 frag4b frag4bHdr udp16Payload; decide +kernel)
    (by unfold piece4 Fragment.finish frag4b frag4bHdr udp16Payload; decide +kernel)

def fullUdp4 : List UInt8 :=
  reassembledEcn4 (header4 frag4a) 16 3 ++ udp16Payload

/-- Positive witness: a concrete 2-fragment IPv4 UDP datagram (20 + 8 + 8 = 36
bytes) reassembles through `Step.frag4` → `Step.frag4` → `Step.completeReasm4`,
recomputing a valid IPv4 header checksum and delivering `.transport 17 d ≠ .none`. -/
theorem r3_c3_positive_2frag_udp4_complete :
    Step testCfg testCh initState (.frag4 0 frag4a .unicast) q4aInit ∧
    Step testCfg testCh q4aInit (.frag4 10 frag4b .unicast) q4abHeld ∧
    ChecksumVerifies (header4 fullUdp4) ∧
    ∃ d, Step testCfg testCh q4abHeld
      (.completeReasm4 (Host.key4 frag4a) fullUdp4 .unicast (.transport 17 d)) initState ∧
      ((.transport 17 d : Upward) ≠ .none) := by
  have hzero4a : zeroIf4 testCfg frag4a .unicast (piece4 frag4a) =
      some (zero4of testCfg frag4a .unicast) := by
    have hs0 : (piece4 frag4a).start = 0 := by
      unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel
    simp [zeroIf4, hs0]
  have hstep1 : Step testCfg testCh initState (.frag4 0 frag4a .unicast) q4aInit := by
    have hwf : WellFormed4 frag4a := by
      unfold WellFormed4 ChecksumVerifies frag4a frag4aHdr udp16Payload; decide +kernel
    have hcl : Clean4 frag4a testCh.timestampOption := by
      unfold Clean4 optionsFault4 routeOpen4 testCh frag4a frag4aHdr udp16Payload; decide +kernel
    have had : Addressed4 testCfg frag4a .unicast := by
      unfold Addressed4 testCfg frag4a frag4aHdr udp16Payload hostIp4 dirBcast4; decide +kernel
    have hnw : ¬ Whole4 frag4a := by
      unfold Whole4 frag4a frag4aHdr udp16Payload; decide +kernel
    have hal : Aligned (piece4 frag4a) ∧ (piece4 frag4a).bytes ≠ [] := by
      unfold Aligned piece4 frag4a frag4aHdr udp16Payload; decide +kernel
    have hm : (piece4 frag4a).more = true := by
      unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel
    refine ⟨rfl, hwf, ⟨hcl, trivial⟩, had, hnw, hal, r4a, Or.inl ⟨(fun _ hr => nomatch hr), ⟨by decide, fun _ _ he => nomatch he⟩, ?_⟩, Or.inl ⟨not_finished_of_last_none r4a rfl, rfl⟩⟩
    simp [r4a, hm, timeout, testCfg]; split <;> rfl
  have hstep2 : Step testCfg testCh q4aInit (.frag4 10 frag4b .unicast) q4abHeld := by
    have hwf : WellFormed4 frag4b := by
      unfold WellFormed4 ChecksumVerifies frag4b frag4bHdr udp16Payload; decide +kernel
    have hcl : Clean4 frag4b testCh.timestampOption := by
      unfold Clean4 optionsFault4 routeOpen4 testCh frag4b frag4bHdr udp16Payload; decide +kernel
    have had : Addressed4 testCfg frag4b .unicast := by
      unfold Addressed4 testCfg frag4b frag4bHdr udp16Payload hostIp4 dirBcast4; decide +kernel
    have hnw : ¬ Whole4 frag4b := by
      unfold Whole4 frag4b frag4bHdr udp16Payload; decide +kernel
    have hal : Aligned (piece4 frag4b) ∧ (piece4 frag4b).bytes ≠ [] := by
      unfold Aligned piece4 frag4b frag4bHdr udp16Payload; decide +kernel
    have hkeq : Host.key4 frag4b = Host.key4 frag4a := by
      unfold Host.key4 frag4a frag4aHdr frag4b frag4bHdr udp16Payload; decide +kernel
    have hm : (piece4 frag4b).more = false := by
      unfold piece4 frag4b frag4bHdr udp16Payload; decide +kernel
    have hf : (piece4 frag4b).finish = 16 := by
      unfold piece4 Fragment.finish frag4b frag4bHdr udp16Payload; decide +kernel
    refine ⟨rfl, hwf, ⟨hcl, trivial⟩, had, hnw, hal, r4ab, Or.inr ⟨r4a, ?_, ?_, by simp [testCh], ?_⟩,
      Or.inr ⟨⟨16, zero4of testCfg frag4a .unicast, finished_r4ab⟩, ?_⟩⟩
    · simp [q4aInit, hkeq]
    · decide +kernel
    · simp [r4ab, r4a, hm, hf, hzero4a]
    · simp [q4abHeld, q4abInit, q4aInit, hkeq, State.keep]
  have hck : ChecksumVerifies (header4 fullUdp4) := by
    unfold ChecksumVerifies fullUdp4 reassembledEcn4 reassembled4 frag4a frag4aHdr udp16Payload
    decide +kernel
  have hacc : Accepted4 testCfg fullUdp4 .unicast testCh.timestampOption := by
    unfold Accepted4 WellFormed4 Whole4 Addressed4 Clean4 optionsFault4 routeOpen4
      ChecksumVerifies testCfg testCh fullUdp4 reassembledEcn4 reassembled4 frag4a frag4aHdr
      udp16Payload hostIp4 dirBcast4
    decide +kernel
  refine ⟨hstep1, hstep2, hck, received4 testCfg fullUdp4 .unicast (some hostIp4) [hostIp4], ?_,
    (fun h => nomatch h)⟩
  have hfin : Finished r4ab 16 (zero4of testCfg frag4a .unicast) := by
    refine ⟨rfl, ?_, hzero4a⟩
    exact complete_two_8 (piece4 frag4a) (piece4 frag4b)
      (by unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel)
      (by unfold piece4 Fragment.finish frag4a frag4aHdr udp16Payload; decide +kernel)
      (by unfold piece4 frag4b frag4bHdr udp16Payload; decide +kernel)
      (by unfold piece4 Fragment.finish frag4b frag4bHdr udp16Payload; decide +kernel)
  have hreasm : Reassembles r4ab.fragments 16 udp16Payload :=
    reassembles_two_8 (piece4 frag4a) (piece4 frag4b) udp16Payload rfl
      (by unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel)
      (by unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel)
      (by unfold piece4 frag4b frag4bHdr udp16Payload; decide +kernel)
      (by unfold piece4 frag4b frag4bHdr udp16Payload; decide +kernel)
  have hecn : ReassemblyEcn r4ab.fragments 3 := by
    unfold ReassemblyEcn EcnReassembly r4ab piece4 frag4a frag4aHdr frag4b frag4bHdr udp16Payload
    decide +kernel
  have hlim : (zero4of testCfg frag4a .unicast).header.length + 16 ≤ limit4 testCfg := by
    unfold zero4of limit4 testCfg frag4a frag4aHdr udp16Payload; decide +kernel
  have hproto : v4Protocol fullUdp4 = 17 := by
    unfold fullUdp4 reassembledEcn4 reassembled4 frag4a frag4aHdr udp16Payload; decide +kernel
  have hdst : destination4 fullUdp4 = hostIp4 := by
    unfold fullUdp4 reassembledEcn4 reassembled4 frag4a frag4aHdr udp16Payload hostIp4
    decide +kernel
  refine ⟨r4ab, 16, zero4of testCfg frag4a .unicast, udp16Payload, 3,
    by simp [q4abHeld, q4abInit],
    ⟨source4 frag4a, destination4 frag4a, v4Protocol frag4a, v4Identification frag4a, rfl⟩,
    hfin, hlim, hreasm, hecn, rfl, rfl,
    ⟨hacc, by omega, by omega, by simp [testCfg], some hostIp4, [hostIp4],
      by rw [hdst]; exact specDest_hostIp4, ifaceAddrs4, rfl⟩,
    (fun h => by omega),
    by simp [q4abHeld, q4abInit, initState]⟩

/-- Stale (pre-fix) reassembled IPv4 datagram whose header checksum was NOT recomputed. -/
def staleFullUdp4 : List UInt8 :=
  let h := header4 frag4a
  let total := h.length + 16
  let raw := (((h.set 2 (UInt8.ofNat (total / 256))).set 3 (UInt8.ofNat total)).set 6
    (UInt8.ofNat (byteAt h 6 / 64 * 64))).set 7 0
  let staleHdr := raw.set 1 (UInt8.ofNat (byteAt h 1 / 4 * 4 + 3))
  staleHdr ++ udp16Payload

/-- Negative witness 1: a stale un-recomputed IPv4 header checksum fails
both `WellFormed4` and `Step.completeReasm4`. -/
theorem r3_c3_negative_stale_checksum_rejected :
    ¬ WellFormed4 staleFullUdp4 ∧
    ¬ ∃ out q', Step testCfg testCh q4abInit
      (.completeReasm4 (Host.key4 frag4a) staleFullUdp4 .unicast out) q' := by
  have hnwf : ¬ WellFormed4 staleFullUdp4 := by
    unfold WellFormed4 ChecksumVerifies staleFullUdp4 frag4a frag4aHdr udp16Payload
    decide +kernel
  refine ⟨hnwf, ?_⟩
  rintro ⟨out, q', r, n, z, body, code, hmem, _, hfin, _, _, hecn, hfull, _, _, _, _, _⟩
  simp only [q4abInit, List.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, rfl⟩
  have hn : n = 16 := by cases hfin.1; rfl
  subst hn
  have hz0 : r4ab.zero = some (zero4of testCfg frag4a .unicast) := by
    have hs0 : (piece4 frag4a).start = 0 := by
      unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel
    simp [r4ab, zeroIf4, hs0]
  have hz : z = zero4of testCfg frag4a .unicast := by
    have := hfin.2.2; rw [hz0] at this; cases this; rfl
  subst hz
  have hcode : code = 3 := by
    unfold ReassemblyEcn EcnReassembly at hecn
    have hmap : r4ab.fragments.map Fragment.ecn = [2, 3] := by
      unfold r4ab piece4 frag4a frag4aHdr frag4b frag4bHdr udp16Payload; decide +kernel
    rw [hmap] at hecn
    exact (hecn.2.1 (by simp)).2
  subst hcode
  have htake : staleFullUdp4.take 20 = reassembledEcn4 (header4 frag4a) 16 3 := by
    have hlen : (reassembledEcn4 (header4 frag4a) 16 3).length = 20 := by
      unfold reassembledEcn4 reassembled4 frag4a frag4aHdr udp16Payload; decide +kernel
    rw [hfull]
    exact List.take_left' hlen
  revert htake
  unfold staleFullUdp4 reassembledEcn4 reassembled4 frag4a frag4aHdr udp16Payload
  decide +kernel

/-- Host config with `emtu4 = 70000` so `limit4 cfgHuge = min 70000 65535 = 65535`. -/
def cfgHuge : HostConfig := { testCfg with emtu4 := 70000 }

def bigFrag0 : Fragment := { start := 0, bytes := List.replicate 65504 0, more := true, ecn := 0 }
def bigFrag1 : Fragment := { start := 65504, bytes := List.replicate 16 0, more := false, ecn := 0 }

def rOversize4 : Reassembly :=
  { first := 0
    deadline := 60000
    fragments := [bigFrag0, bigFrag1]
    last := some 65520
    zero := some (zero4of cfgHuge frag4a .unicast)
    abandoned := false }

def qOversize4 : State :=
  { initState with reasm := [(Host.key4 frag4a, rOversize4)] }

/-- Negative witness 2: an oversized finished IPv4 reassembly
(`20 + 65520 = 65540 > 65535 = limit4 cfgHuge`) is REJECTED by `Step.completeReasm4`
and cleanly dropped via `Step.dropReasm4`. -/
theorem r3_c3_negative_oversized_rejected_and_drops :
    (¬ ∃ full link out q',
      Step cfgHuge testCh qOversize4 (.completeReasm4 (Host.key4 frag4a) full link out) q') ∧
    Step cfgHuge testCh qOversize4 (.dropReasm4 (Host.key4 frag4a)) initState := by
  have hhdrLen : (zero4of cfgHuge frag4a .unicast).header.length = 20 := by
    unfold zero4of cfgHuge frag4a frag4aHdr udp16Payload; decide +kernel
  have hlim : limit4 cfgHuge = 65535 := by
    unfold limit4 cfgHuge testCfg; decide
  have too_large : ¬ FitsReassembly4 cfgHuge qOversize4.reassembly_data4
      (zero4of cfgHuge frag4a .unicast).header.length 65520 := by
    change ¬ ((zero4of cfgHuge frag4a .unicast).header.length + 65520 ≤ limit4 cfgHuge)
    omega
  have hf0s : bigFrag0.start = 0 := rfl
  have hf0f : bigFrag0.finish = 65504 := by
    simp only [Fragment.finish, bigFrag0, List.length_replicate, Nat.zero_add]
  have hf1s : bigFrag1.start = 65504 := rfl
  have hf1f : bigFrag1.finish = 65520 := by
    simp only [Fragment.finish, bigFrag1, List.length_replicate]
  constructor
  · rintro ⟨full, link, out, q', r, n, z, _, _, hmem, _, hfin, hle, _⟩
    simp only [qOversize4, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    have hn : n = 65520 := by cases hfin.1; rfl
    have hz : z = zero4of cfgHuge frag4a .unicast := by cases hfin.2.2; rfl
    subst hn; subst hz
    exact too_large hle
  · refine ⟨rOversize4, by simp [qOversize4],
      ⟨source4 frag4a, destination4 frag4a, v4Protocol frag4a, v4Identification frag4a, rfl⟩,
      Or.inl ⟨65520, zero4of cfgHuge frag4a .unicast, ⟨rfl, ⟨65520, rfl, fun pos hpos => ?_⟩, rfl⟩, Or.inl too_large⟩,
      by simp [qOversize4, initState]⟩
    by_cases h : pos < 65504
    · exact ⟨bigFrag0, List.mem_cons_self, by omega, by omega⟩
    · exact ⟨bigFrag1, List.mem_cons_of_mem _ List.mem_cons_self, by omega, by omega⟩


end FictionetSpec.Ip.Host.Whole.AuditR3Witnesses
