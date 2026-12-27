import IpHostAuditR3Witnesses

/-!
# Witnesses: a held reassembled Packet Too Big let go without being handed up (`HeldReleased`)

RFC 8201 4: "When a node receives a Packet Too Big message, it must reduce its
estimate of the PMTU for the relevant path, based on the value of the MTU field
in the message." A Packet Too Big that arrived in two fragments and was held for
the transports is received whether or not a transport takes it: when the caller
lets it go (`releaseHeld`), the path it quotes is lowered, and keeping the path
as it was is refused.
-/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole.HeldTooBigWitnesses

open FictionetSpec.Ip
open FictionetSpec.Ip.Host
open FictionetSpec.Ip.Host.Whole
open FictionetSpec.Ip.Host.Whole.AuditR3Witnesses

/-- The witnesses' host: `testCfg` on a link of 1500 octets, so a Packet Too
Big reporting 1280 lowers a path. -/
def ptbCfg : HostConfig := { testCfg with mtu6 := 1500 }

/-- ICMPv6 Packet Too Big from `peerIp6` reporting MTU 1280, quoting
`quotedTcp6` (a packet from this host to `peerIp6`). -/
def ptb1280Msg : List UInt8 :=
  withIcmp6Checksum peerIp6 hostIp6 ([2, 0, 0, 0, 0, 0, 5, 0] ++ quotedTcp6)

/-- Its first fragment: the first 8 octets of the message. -/
def ptbFrag0 : List UInt8 :=
  [0x60, 0, 0, 0, 0, 16, 44, 64] ++ peerIp6 ++ hostIp6 ++
    [58, 0, 0, 1, 0, 0, 0, 7] ++ ptb1280Msg.take 8

/-- Its second and last fragment: the other 60 octets, at offset 8. -/
def ptbFrag1 : List UInt8 :=
  [0x60, 0, 0, 0, 0, 68, 44, 64] ++ peerIp6 ++ hostIp6 ++
    [58, 0, 0, 8, 0, 0, 0, 7] ++ ptb1280Msg.drop 8

def kPtb : Key := Key.v6 peerIp6 hostIp6 7

def zPtb : Zero := zero6of ptbCfg ptbFrag0 (limit6 ptbFrag0) 40 6 false

/-- The finished reassembly of the two fragments. -/
def rPtb : Reassembly :=
  { first := 0
    deadline := 60000
    fragments := [piece6 ptbFrag0 (limit6 ptbFrag0) 40, piece6 ptbFrag1 (limit6 ptbFrag1) 40]
    last := some 68
    zero := zeroIf6 ptbCfg ptbFrag0 (limit6 ptbFrag0) 40 6 false
      (piece6 ptbFrag0 (limit6 ptbFrag0) 40)
    abandoned := false }

/-- The packet rebuilt from it. -/
def fullPtb : List UInt8 := rebuildEcn6 zPtb ptb1280Msg 0

/-- The reassembly held for the transports, this host having sent the packet
the message quotes. -/
def qPtbHeld : State :=
  { initState with reasm := [(kPtb, rPtb)], sent6 := [(hostIp6, peerIp6)], held := some kPtb }

/-- The quoted packet's path, lowered to 1280 at time 7. -/
def ptbLowered : HostPaths :=
  ⟨[], [], [], [⟨pmtuKey ptbCfg (Whole.key6 quotedTcp6), 1280, some 7, none, false⟩]⟩

private theorem reassembles_two (g0 g1 : Fragment) (body : List UInt8)
    (h0s : g0.start = 0) (h0b : g0.bytes = body.take 8)
    (h1s : g1.start = 8) (h1b : g1.bytes = body.drop 8) :
    Reassembles [g0, g1] body.length body := by
  refine ⟨rfl, fun pos byte hget => ?_⟩
  by_cases h8 : pos < 8
  · refine ⟨g0, by simp, ?_⟩
    unfold Fragment.byteAt
    rw [h0s, h0b, Nat.sub_zero]
    simp only [Nat.zero_le, ↓reduceIte]
    rw [List.getElem?_take_of_lt h8]
    exact hget
  · refine ⟨g1, by simp, ?_⟩
    unfold Fragment.byteAt
    rw [h1s, h1b]
    have hge8 : 8 ≤ pos := by omega
    simp only [hge8, ↓reduceIte]
    rw [List.getElem?_drop, Nat.add_sub_cancel' hge8]
    exact hget

/-- Two fragments that meet at 8 octets reassemble to one body only. -/
private theorem reassembles_two_eq (g0 g1 : Fragment) (n : Nat) (body : List UInt8)
    (h0s : g0.start = 0) (h0l : g0.bytes.length = 8) (h1s : g1.start = 8)
    (hn : n = 8 + g1.bytes.length) (hb : Reassembles [g0, g1] n body) :
    body = g0.bytes ++ g1.bytes := by
  obtain ⟨hlen, hget⟩ := hb
  apply List.ext_getElem?
  intro i
  cases hbi : body[i]? with
  | none =>
    rw [List.getElem?_eq_none_iff] at hbi
    symm
    rw [List.getElem?_eq_none_iff, List.length_append]
    omega
  | some b =>
    obtain ⟨f, hf, hfb⟩ := hget i b hbi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    unfold Fragment.byteAt at hfb
    rcases hf with rfl | rfl
    · rw [h0s, Nat.sub_zero] at hfb
      simp only [Nat.zero_le, ↓reduceIte] at hfb
      have hi : i < f.bytes.length := by
        rcases List.getElem?_eq_some_iff.mp hfb with ⟨hi, _⟩; exact hi
      rw [List.getElem?_append_left hi, hfb]
    · rw [h1s] at hfb
      by_cases h8 : 8 ≤ i
      · simp only [h8, ↓reduceIte] at hfb
        rw [List.getElem?_append_right (by omega), h0l, hfb]
      · simp only [h8, ↓reduceIte, reduceCtorEq] at hfb

private theorem complete_two (g0 g1 : Fragment) (n : Nat)
    (h0s : g0.start = 0) (h0f : g0.finish = 8)
    (h1s : g1.start = 8) (h1f : g1.finish = n) :
    Complete [g0, g1] (some n) := by
  refine ⟨n, rfl, fun pos hpos => ?_⟩
  by_cases h8 : pos < 8
  · exact ⟨g0, by simp, by omega, by omega⟩
  · exact ⟨g1, by simp, by omega, by omega⟩

private theorem hzero : zeroIf6 ptbCfg ptbFrag0 (limit6 ptbFrag0) 40 6 false
    (piece6 ptbFrag0 (limit6 ptbFrag0) 40) = some zPtb := by
  have hs0 : (piece6 ptbFrag0 (limit6 ptbFrag0) 40).start = 0 := by
    unfold piece6 ptbFrag0 ptb1280Msg quotedTcp6 withIcmp6Checksum peerIp6 hostIp6; decide +kernel
  simp [zeroIf6, hs0, zPtb]

private theorem hfin : Finished rPtb 68 zPtb := by
  refine ⟨rfl, ?_, hzero⟩
  exact complete_two _ _ 68
    (by unfold piece6 ptbFrag0 ptb1280Msg quotedTcp6 withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
    (by unfold piece6 Fragment.finish ptbFrag0 ptb1280Msg quotedTcp6 withIcmp6Checksum peerIp6 hostIp6
        decide +kernel)
    (by unfold piece6 ptbFrag1 ptb1280Msg quotedTcp6 withIcmp6Checksum peerIp6 hostIp6; decide +kernel)
    (by unfold piece6 Fragment.finish ptbFrag1 ptb1280Msg quotedTcp6 withIcmp6Checksum peerIp6 hostIp6
        decide +kernel)

private theorem hmsg_len : ptb1280Msg.length = 68 := by
  unfold ptb1280Msg quotedTcp6 withIcmp6Checksum peerIp6 hostIp6; decide +kernel

private theorem hb0 : (piece6 ptbFrag0 (limit6 ptbFrag0) 40).bytes = ptb1280Msg.take 8 := by
  unfold piece6 ptbFrag0 ptb1280Msg quotedTcp6 withIcmp6Checksum peerIp6 hostIp6; decide +kernel

private theorem hb1 : (piece6 ptbFrag1 (limit6 ptbFrag1) 40).bytes = ptb1280Msg.drop 8 := by
  unfold piece6 ptbFrag1 ptb1280Msg quotedTcp6 withIcmp6Checksum peerIp6 hostIp6; decide +kernel

private theorem hs0 : (piece6 ptbFrag0 (limit6 ptbFrag0) 40).start = 0 := by
  unfold piece6 ptbFrag0 ptb1280Msg quotedTcp6 withIcmp6Checksum peerIp6 hostIp6; decide +kernel

private theorem hs1 : (piece6 ptbFrag1 (limit6 ptbFrag1) 40).start = 8 := by
  unfold piece6 ptbFrag1 ptb1280Msg quotedTcp6 withIcmp6Checksum peerIp6 hostIp6; decide +kernel

private theorem hreasm : Reassembles rPtb.fragments 68 ptb1280Msg := by
  have h := reassembles_two _ _ ptb1280Msg hs0 hb0 hs1 hb1
  rwa [hmsg_len] at h

private theorem hecn : ReassemblyEcn rPtb.fragments 0 := by
  unfold ReassemblyEcn EcnReassembly rPtb piece6 ptbFrag0 ptbFrag1 ptb1280Msg quotedTcp6
    withIcmp6Checksum peerIp6 hostIp6
  decide +kernel

private theorem hmean40 : FictionetSpec.Ip.icmp6Meaning (slice fullPtb 40 (limit6 fullPtb - 40)) =
    some (.packetTooBig 1280#32 quotedTcp6) := by
  unfold fullPtb rebuildEcn6 rebuild zPtb zero6of ptbFrag0 ptb1280Msg quotedTcp6
    withIcmp6Checksum peerIp6 hostIp6
  decide +kernel

/-- The rebuilt packet is an accepted Packet Too Big reporting 1280 about
`quotedTcp6`. -/
private theorem htoobig : HeldTooBig6 ptbCfg rPtb fullPtb 1280#32 quotedTcp6 := by
  refine ⟨rfl, ?_, 40, ?_, ?_, ?_⟩
  · unfold Reassembly.TooLong Reassembly.reach rPtb piece6 Fragment.finish ptbFrag0 ptbFrag1
      ptb1280Msg quotedTcp6 withIcmp6Checksum peerIp6 hostIp6
    decide +kernel
  · unfold Accepted6 WellFormed6 Addressed6 ptbCfg testCfg fullPtb rebuildEcn6 rebuild zPtb zero6of
      ptbFrag0 ptb1280Msg quotedTcp6 withIcmp6Checksum peerIp6 hostIp6 allNodes1 allNodes2
      solicitedHost6
    decide +kernel
  · intro e
    cases e <;> (
      unfold Icmp6HasError Icmp6ChecksumVerifies ChecksumVerifies fullPtb rebuildEcn6 rebuild zPtb
        zero6of ptbFrag0 ptb1280Msg quotedTcp6 withIcmp6Checksum peerIp6 hostIp6
      decide +kernel)
  · exact hmean40

private theorem hquoted_sent :
    decide ((source6 quotedTcp6, destination6 quotedTcp6) ∈ qPtbHeld.sent6) = true := by
  unfold qPtbHeld quotedTcp6 hostIp6 peerIp6; decide +kernel

/-- Positive witness (RFC 8201 4): letting go of the held reassembled Packet Too
Big lowers the quoted packet's path from the link's 1500 octets to 1280. -/
theorem held_too_big_release_lowers :
    Step ptbCfg testCh qPtbHeld (.releaseHeld 7 kPtb)
      { qPtbHeld with paths := ptbLowered, reasm := [], held := none } ∧
    ptbLowered.estimate ptbCfg (Whole.key6 quotedTcp6) = 1280 := by
  refine ⟨⟨rfl, rPtb, 68, zPtb, ptbLowered, qPtbHeld.pmtu4, by simp [qPtbHeld], hfin, ?_, by simp [testCh, HeldReleasedCache4, kPtb],
    by simp [qPtbHeld, kPtb]⟩, by unfold ptbLowered; decide +kernel⟩
  simp only [testCh, Bool.false_eq_true, ↓reduceIte, HeldReleased, kPtb]
  rw [show qPtbHeld.cfg6 ptbCfg = ptbCfg from rfl]
  refine ⟨ptb1280Msg, 0, hreasm, hecn, Or.inl ⟨1280#32, quotedTcp6, htoobig, ?_⟩⟩
  change TooBigReceived6 ptbCfg qPtbHeld.paths 7 (Whole.key6 quotedTcp6) (1280#32 : BitVec 32).toNat
    (decide ((source6 quotedTcp6, destination6 quotedTcp6) ∈ qPtbHeld.sent6)) ptbLowered
  unfold TooBigReceived6
  rw [hquoted_sent]
  have hcond : (Whole.key6 quotedTcp6).ipv6 = true ∧ ptbCfg.discover6 = true ∧
      1280 ≤ (1280#32 : BitVec 32).toNat := by
    unfold Whole.key6 ptbCfg testCfg; decide
  split
  case isFalse hn => exact absurd hcond hn
  refine Or.inr ⟨1280, ?_, ?_⟩
  · unfold Ipv6PmtuAfterTooBig HostPaths.estimate HostPaths.pmtuOf HostPaths.pathOf qPtbHeld initState
      initPaths firstHopMtu ptbCfg testCfg Whole.key6
    decide
  · refine ⟨?_, fun k hk => ?_, rfl, rfl, rfl⟩
    · simp [ptbLowered, HostPaths.pathOf, HostPaths.pmtuOf, qPtbHeld, initState, initPaths]
    · simp only [ptbLowered, HostPaths.pathOf, qPtbHeld, initState, initPaths, List.find?_nil,
        List.find?_cons, List.find?_nil]
      simp [Ne.symm hk]

/-- Negative witness (RFC 8201 4): the same release that keeps the path's
estimate as it was is refused, the node having received the Packet Too Big. -/
theorem held_too_big_release_keeps_rejected :
    ¬ Step ptbCfg testCh qPtbHeld (.releaseHeld 7 kPtb)
      { qPtbHeld with reasm := [], held := none } := by
  rintro ⟨-, r, n, z, paths, _, hmem, hf, hrel, _, hq'⟩
  have hr : r = rPtb := by
    simp only [qPtbHeld, List.mem_singleton, Prod.mk.injEq] at hmem; exact hmem.2
  subst hr
  have hnz : n = 68 ∧ z = zPtb := by
    obtain ⟨hl, -, hz⟩ := hf
    obtain ⟨hl0, -, hz0⟩ := hfin
    rw [hl0, Option.some.injEq] at hl
    rw [hz0, Option.some.injEq] at hz
    exact ⟨hl.symm, hz.symm⟩
  obtain ⟨rfl, rfl⟩ := hnz
  have hpaths : paths = qPtbHeld.paths := by
    have := congrArg State.paths hq'; simpa using this.symm
  simp only [testCh, Bool.false_eq_true, ↓reduceIte, HeldReleased, kPtb] at hrel
  obtain ⟨body, code, hbody, hcode, hcase⟩ := hrel
  have hbody_eq : body = ptb1280Msg := by
    rw [reassembles_two_eq _ _ 68 body hs0 (by rw [hb0, List.length_take, hmsg_len]; rfl) hs1
      (by rw [hb1, List.length_drop, hmsg_len]) hbody, hb0, hb1, List.take_append_drop]
  have hcode_eq : code = 0 := by
    obtain ⟨-, -, hall⟩ := hcode
    have hcodes : rPtb.fragments.map Fragment.ecn = [0, 0] := by
      unfold rPtb piece6 ptbFrag0 ptbFrag1 ptb1280Msg quotedTcp6 withIcmp6Checksum peerIp6 hostIp6
      decide +kernel
    rw [hcodes] at hall
    exact hall 0 (by simp) (by simp)
  subst hbody_eq; subst hcode_eq
  rcases hcase with ⟨mtu, q0, ⟨-, -, pos, hacc, -, hmean⟩, htb⟩ | ⟨hnot, -⟩
  · have hpos : pos = 40 := by
      have hw := hacc.2.2
      have h40 : walkFrom ptbCfg fullPtb (limit6 fullPtb) (byteAt fullPtb 6) 40 6 true =
          .upper 58 40 := by
        unfold ptbCfg testCfg fullPtb rebuildEcn6 rebuild zPtb zero6of ptbFrag0 ptb1280Msg quotedTcp6
          withIcmp6Checksum peerIp6 hostIp6
        decide +kernel
      change walkFrom ptbCfg fullPtb (limit6 fullPtb) (byteAt fullPtb 6) 40 6 true = _ at hw
      rw [h40] at hw; cases hw; rfl
    subst hpos
    change FictionetSpec.Ip.icmp6Meaning (slice fullPtb 40 (limit6 fullPtb - 40)) = _ at hmean
    rw [hmean40, Option.some.injEq] at hmean
    injection hmean with hmtu hq0
    subst hmtu; subst hq0
    change TooBigReceived6 ptbCfg qPtbHeld.paths 7 (Whole.key6 quotedTcp6) 1280
      (decide ((source6 quotedTcp6, destination6 quotedTcp6) ∈ qPtbHeld.sent6)) paths at htb
    unfold TooBigReceived6 at htb
    rw [hquoted_sent] at htb
    have hcond : (Whole.key6 quotedTcp6).ipv6 = true ∧ ptbCfg.discover6 = true ∧
        1280 ≤ (1280 : Nat) := by
      unfold Whole.key6 ptbCfg testCfg; decide
    split at htb
    case isFalse hn => exact absurd hcond hn
    rcases htb with ⟨hf', -⟩ | ⟨after, -, hupd, -⟩
    · cases hf'
    · have hsome := hupd
      rw [hpaths] at hsome
      simp [qPtbHeld, initState, initPaths, HostPaths.pathOf] at hsome
  · exact hnot ⟨1280#32, quotedTcp6, htoobig⟩

#print axioms held_too_big_release_lowers
#print axioms held_too_big_release_keeps_rejected

end FictionetSpec.Ip.Host.Whole.HeldTooBigWitnesses
