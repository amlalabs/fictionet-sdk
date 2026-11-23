import RouterSatisfiable

/-!
# A router that does nothing breaks the rules

Where the RFCs require the router to act, the router that takes the packet
and does nothing with it fails `Arrives`. Shown on the router of
`RouterSatisfiable`, where the router that acts meets every rule:

* a datagram it can forward must be forwarded (RFC 1812 5.2.1.2, 5.2.4.3):
  every allowed decision for it forwards it and puts it on storage
  (`forwardable_must_forward`), so discarding it, for any reason, is refused
  (`dropped_refused`);
* a datagram whose TTL expires must be answered with Time Exceeded when the
  restrictions, the rate limit and the storage allow one (RFC 1812 5.3.1,
  5.2.7.3: "MUST send"); discarding it silently is refused
  (`silent_ttl_refused`).
-/

namespace FictionetSpec.Router.DoNothing

open FictionetSpec.Ip FictionetSpec.Ip.RfcExamples FictionetSpec.Router.Satisfiable

/-- RFC 1812 5.3.1: "If the TTL is reduced to zero (or less), the packet MUST
be discarded, and if the destination is not a multicast address the router
MUST send an ICMP Time Exceeded message". The router that discards the
TTL-1 datagram and sends nothing, with an empty bucket and room on port 0,
is refused. -/
theorem silent_ttl_refused (st' : State) :
    ¬ Arrives cfg st2 a2 ⟨.discard .ttl, [], .nothing, [], [], none, 0⟩ st' := by
  rintro ⟨-, -, -, -, ⟨p, wires, h, -⟩, -⟩
  rcases h with ⟨-, hdec⟩ | ⟨hc, -⟩
  · have b4 : (a2.octets ≠ [] ∧ v4Version a2.octets = 4) := by decide +kernel
    unfold Decides at hdec
    simp only [b4, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hdec
    rcases hdec with ⟨hfate, -⟩ | ⟨-, d, hd, hcases⟩
    · cases hfate
    rw [show a2.octets = udp 1 from rfl, udp1_meaning] at hd
    cases hd
    rcases hcases with ⟨-, hl⟩ | ⟨dst, sr, fr, -, hfw⟩ | ⟨-, hfate, -⟩
    · unfold Local4 at hl; exact hl
    · unfold Forward4 at hfw
      obtain ⟨-, -, -, -, -, -, must⟩ := hfw
      exact must rfl ⟨_, _, te_error st2 ⟨rfl, rfl⟩, te_fits⟩
    · cases hfate
  · cases hc

/-- RFC 1812 5.2.1.2 and 5.2.4.3: every decision the rules allow for the
forwardable datagram `a1` forwards it, putting packets on storage. -/
theorem forwardable_must_forward (dec : Decision) (st' : State)
    (h : Arrives cfg st0 a1 dec st') : dec.fate = .forward ∧ dec.forwarded ≠ [] := by
  obtain ⟨-, -, -, -, ⟨p, wires, hd, hfwd⟩, -⟩ := h
  have b4 : (a1.octets ≠ [] ∧ v4Version a1.octets = 4) := by decide +kernel
  have notBad : ¬ Header4Discard (udp 64) := by
    rintro (hb | ⟨e, he, -⟩)
    · exact not_bad_of_valid udp_valid64 udp_passes64 (by decide +kernel)
        (by rw [udp64_meaning]; simp) hb
    · exact udp_valid64 e he
  -- the rules for `a1`, whatever the fate in them
  have rules : ∀ dec', Decides cfg st0 a1 dec' p wires →
      dec'.fate = .forward ∧ wires.length = 1 ∧ p < 2 := by
    intro dec' hdec
    unfold Decides at hdec
    simp only [b4, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hdec
    rcases hdec with ⟨-, hdis, -⟩ | ⟨-, d, hd, hcases⟩
    · exact absurd hdis notBad
    rw [show a1.octets = udp 64 from rfl, udp64_meaning] at hd
    cases hd
    rcases hcases with ⟨hloc, -⟩ | ⟨dst, sr, fr, hcl, hfw⟩ | ⟨hog, -⟩
    · exfalso
      rcases hloc with ⟨h, -⟩ | h | h | ⟨h, -⟩
      · exact absurd h (by simp only [udpMeaning, cfg]; decide)
      · exact absurd h (by simp only [udpMeaning, v4IsLimitedBroadcast]; decide)
      · exact absurd h (by simp only [udpMeaning, v4IsZeroBroadcast]; decide)
      · exact absurd h (by simp only [udpMeaning, v4IsMulticast]; decide)
    · rcases hcl with ⟨-, -, -, -, rfl, rfl, rfl⟩ | ⟨heq, -⟩
      · unfold Forward4 at hfw
        cases hf : dec'.fate with
        | forward =>
          rw [hf] at hfw
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, d', ⟨-, -, -, hhdr⟩, pc, hpc, hout⟩ := hfw
          refine ⟨rfl, ?_⟩
          have tl : d'.header.totalLength.toNat = 28 := by rw [hhdr]; rfl
          have mtu : 28 ≤ pc.mtu := by
            match p, hpc with
            | 0, hpc => simp only [cfg, Config.port] at hpc; cases hpc; decide
            | 1, hpc => simp only [cfg, Config.port] at hpc; cases hpc; decide
            | n + 2, hpc => simp [cfg, Config.port] at hpc
          have hp : p < 2 := by
            match p, hpc with
            | 0, _ => decide
            | 1, _ => decide
            | n + 2, hpc => simp [cfg, Config.port] at hpc
          rw [tl] at hout
          simp only [mtu, ↓reduceIte] at hout
          obtain ⟨w, rfl, -⟩ := hout
          exact ⟨rfl, hp⟩
        | deliver => rw [hf] at hfw; exact hfw.elim
        | discard why =>
          rw [hf] at hfw
          cases why with
          | header => exact absurd hfw.2.2.2.2.1 (by simp [TimestampOverflows, udpMeaning])
          | address =>
            rcases hfw with ⟨hg, -⟩ | ⟨hs, -⟩ | ⟨hgd, -⟩ | ⟨hm, -⟩
            · exact absurd hg (by decide)
            · exact absurd hs.1 (by simp [cfg, Switches.rfcDefaults])
            · exact absurd hgd (by simp only [udpMeaning, v4IsLimitedBroadcast, v4IsZeroBroadcast, v4IsMulticast]; decide)
            · have : ¬ Martian4 (udpMeaning 64 0x8e2b) (udpMeaning 64 0x8e2b).header.dst := by
                simp only [Martian4, udpMeaning, v4IsThisNetwork, v4IsLoopback,
                  v4IsLimitedBroadcast, v4IsMulticast, v4IsClassE]
                decide
              exact absurd hm.2 this
          | ttl => exact absurd hfw.2.2.2.2.1 (by simp only [Ipv4TtlExpires, udpMeaning]; decide)
          | noRoute => exact absurd hfw.2.2.2.2.1 (by decide)
          | sourceRoute =>
            rcases hfw.2.2.2.2 with ⟨hs, -⟩ | ⟨-, ⟨ptr, route, hm⟩, -⟩ | ⟨⟨⟨i, ptr, route, hsr⟩, -⟩, -⟩
            · exact absurd hs (by simp [cfg, Switches.rfcDefaults])
            · simp [udpMeaning] at hm
            · simp [firstSourceRoute, udpMeaning] at hsr
          | tooBig =>
            obtain ⟨-, -, -, -, -, -, -, -, -, -, hdf, -⟩ := hfw
            simp [udpMeaning] at hdf
          | congestion => exact hfw.elim
      · exact absurd heq (by simp only [udpMeaning, cfg]; decide)
    · exact absurd hog.1 (by simp only [udpMeaning, v4IsMulticast]; decide)
  rcases hd with ⟨-, hdec⟩ | ⟨-, hdec, -, -, pc, hpc, hfull⟩
  · obtain ⟨hf, hw, -⟩ := rules dec hdec
    refine ⟨hf, ?_⟩
    rw [hfwd]
    simp only [hf, ↓reduceIte]
    intro hnil
    rw [hnil] at hw
    cases hw
  · obtain ⟨-, hw, hp⟩ := rules _ hdec
    rw [hw] at hfull
    match p, hp, hpc with
    | 0, _, hpc =>
      simp only [cfg, Config.port] at hpc; cases hpc; exact absurd hfull (by decide)
    | 1, _, hpc =>
      simp only [cfg, Config.port] at hpc; cases hpc; exact absurd hfull (by decide)

/-- Discarding the forwardable datagram, for any reason, is refused. -/
theorem dropped_refused (why : Discard) (dec : Decision) (st' : State)
    (hf : dec.fate = .discard why) : ¬ Arrives cfg st0 a1 dec st' := by
  intro h
  have := (forwardable_must_forward dec st' h).1
  rw [hf] at this
  cases this

end FictionetSpec.Router.DoNothing
