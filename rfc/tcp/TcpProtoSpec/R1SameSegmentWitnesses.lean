import TcpProtoSpec.R1R2TimeWaitWitnesses

/-!
# R1 witnesses: a held data segment's stall, and the first <SYN,ACK>

Positive and negative witnesses for two readings of RFC 9293 §3.8.3 in `R1Ok`.

* The report of a stall that began while the first data segment was held by the
  lower layer belongs to that stall after the segment's first wire send
  (`sameDeferredSynStall` for any held first segment): the timeouts counted while
  it was held carry across that send, so R1 is reported once.
* The first <SYN,ACK> is not a transmission of the SYN (§3.8.3 (b),
  "transmissions of the same segment"): it may follow a SYN that reached R1
  with no new negative advice. A second <SYN,ACK> may not.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace TcpProtoSpec.R1SameSegmentWitnesses

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.TcpAuditR3Witnesses TcpProtoSpec.Progress
open TcpProtoSpec.R1R2TimeWaitWitnesses

private theorem inRange32_some' {lo : UInt32} {n : Nat} {y : UInt32}
    (h : inRange32 lo n y = true) : ∃ k < n, y = lo + UInt32.ofNat k := by
  unfold inRange32 at h
  rw [Option.any_eq_true] at h
  obtain ⟨d, hd, hlt⟩ := h
  refine ⟨d, of_decide_eq_true hlt, ?_⟩
  unfold SerialArithmetic.distance at hd
  split at hd
  · cases hd
    have hlo : lo.toNat < 4294967296 := lo.toNat_lt
    have hy : y.toNat < 4294967296 := y.toNat_lt
    have hm : SerialArithmetic.modulus SerialArithmetic.tcpBits = 4294967296 := rfl
    rw [hm]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat']
    have h2 : (2 : Nat) ^ 32 = 4294967296 := rfl
    rw [h2]
    omega
  · cases hd

private theorem occupies_one {s : Segment} {y : UInt32} (hlen : s.segLen = 1)
    (h : occupies s y = true) : y = s.header.seq := by
  obtain ⟨k, hk, rfl⟩ := inRange32_some' h
  obtain rfl : k = 0 := by omega
  simp

private theorem occupies_none {s : Segment} {y : UInt32} (hlen : s.segLen = 0)
    (h : occupies s y = true) : False := by
  obtain ⟨k, hk, -⟩ := inRange32_some' h
  omega

/-! ## A held data segment: one stall across its first wire send -/

/-- The handshake; one data octet held by the lower layer at 1000; three expiries
while it is held (R1 at the third: negative advice and the report); its first
wire send at 9000; the next expiry with negative advice; the octet again. -/
def heldDataResent : List (Entry Unit) :=
  [.sent openSyn sMore,                           -- 0
   .received peerSynAck rMore,                    -- 1
   .sent synAckAck sMore,                         -- 2
   .lowerDeferred 1000 1001 false,                -- 3
   .timerExpired 2000,                            -- 4
   .timerExpired 4000,                            -- 5
   .timerExpired 8000,                            -- 6
   .negativeAdvice 8000,                          -- 7
   .report 8000 .excessiveRetransmission,         -- 8
   .sent (rData 9000) sMore,                      -- 9
   .timerExpired 17000,                           -- 10
   .negativeAdvice 17000,                         -- 11
   .sent (rData 17000) sMore]                     -- 12

/-- The timeouts counted while the octet was held carry across its first wire
send, and the report was made when nothing was outstanding. -/
theorem held_data_count_carries :
    retransmissionTimeouts agreed (heldDataResent.take 9) 1001 = 3 ∧
      retransmissionTimeouts agreed (heldDataResent.take 10) 1001 = 3 ∧
      retransmissionTimeouts agreed (heldDataResent.take 12) 1001 = 4 ∧
      outstanding (sndState agreed (proj (heldDataResent.take 8))) 1001 = false := by
  decide +kernel

/-- The report made while the octet was held is not in the physical stall of the
later resend: nothing was outstanding then. -/
theorem held_data_report_not_in_physical_stall :
    ¬ sameStall agreed heldDataResent 1001 8 12 := by
  intro physical
  have flight := (physical.2.1 8 (by decide) (by decide)).1
  have noFlight : outstanding (sndState agreed (proj (heldDataResent.take 8))) 1001 = false := by
    decide +kernel
  rw [noFlight] at flight
  cases flight

/-- R1 is reported once for the stall: the report made while the octet was held
serves the resend after the first wire send. -/
theorem held_data_r1_report_survives_first_wire_send :
    R1Ok ecfgR agreed heldDataResent := by
  have sendIndex : ∀ i x m, heldDataResent[i]? = some (.sent x m) →
      i = 0 ∨ i = 2 ∨ i = 9 ∨ i = 12 := by
    intro i x m seen
    have inside : i < 13 := (List.getElem?_eq_some_iff.mp seen).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
        i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [heldDataResent, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, reduceCtorEq] at seen <;> omega
  intro i j x m z n y order first retry _ occupiesFirst _ occupiesRetry _ _ _ _
  obtain rfl | rfl | rfl | rfl := sendIndex i x m first <;>
    obtain rfl | rfl | rfl | rfl := sendIndex j z n retry <;>
    try omega
  all_goals cases first
  all_goals cases retry
  · exact (occupies_none (by decide +kernel) occupiesRetry).elim
  · obtain rfl : y = 1000 := (occupies_one (by decide +kernel) occupiesFirst).trans rfl
    exact absurd ((occupies_one (by decide +kernel) occupiesRetry).trans rfl)
      (by decide : (1000 : UInt32) ≠ 1001)
  · obtain rfl : y = 1000 := (occupies_one (by decide +kernel) occupiesFirst).trans rfl
    exact absurd ((occupies_one (by decide +kernel) occupiesRetry).trans rfl)
      (by decide : (1000 : UInt32) ≠ 1001)
  · exact (occupies_none (by decide +kernel) occupiesFirst).elim
  · exact (occupies_none (by decide +kernel) occupiesFirst).elim
  · obtain rfl : y = 1001 := (occupies_one (by decide +kernel) occupiesRetry).trans rfl
    refine ⟨⟨11, 17000, by decide, by decide, rfl⟩, fun _ _ _ _ _ _ => ?_⟩
    refine ⟨8, 8000, Or.inr ⟨by decide, ⟨⟨1000, 1001, false, none⟩, rfl, rfl, ?_⟩, ?_⟩,
      by decide +kernel, rfl⟩
    · intro l first last
      rcases (show l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · intro l rx m first last received
      rcases (show l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 by omega) with
        rfl | rfl | rfl | rfl <;> cases received

/-! ## The first <SYN,ACK> is not a transmission of the SYN -/

/-- The peer's SYN crossing ours (no ACK). -/
def crossingSyn : Rx := mkRx 8001 5000 0 fSyn 0

/-- Our <SYN,ACK> answering it, at our SYN's sequence number. -/
def crossSynAck (t : Nat) : Tx := mkTx t 1000 5001 fSynAck

/-- An active OPEN whose SYN reaches R1 at its third timeout (negative advice, the
report, the SYN again), then the peer's SYN crosses and the <SYN,ACK> answers it
at once. -/
def crossedAtR1 : List (Entry Unit) :=
  [.sent openSyn sMore,                           -- 0
   .timerExpired 1001,                            -- 1
   .sent (mkTx 1001 1000 0 fSyn) sMore,           -- 2
   .timerExpired 3001,                            -- 3
   .sent (mkTx 3001 1000 0 fSyn) sMore,           -- 4
   .timerExpired 7001,                            -- 5
   .negativeAdvice 7001,                          -- 6
   .report 7001 .excessiveRetransmission,         -- 7
   .sent (mkTx 7001 1000 0 fSyn) sMore,           -- 8
   .received crossingSyn rMore,                   -- 9
   .sent (crossSynAck 8001) sMore]                -- 10

/-- R1 is still reached for the SYN's position when the <SYN,ACK> goes, and no
negative advice lies between the last SYN and it. -/
theorem crossed_synAck_at_r1_without_advice :
    reached agreed (crossedAtR1.take 10) 1000 8001
        (thresholds ecfgR agreed (crossedAtR1.take 10) 1000).1 = true ∧
      probesAnswered agreed (proj (crossedAtR1.take 10)) = false ∧
      (crossSynAck 8001).seg.isSynAck = true ∧
      (sndState agreed (proj (crossedAtR1.take 10))).iss = some 1000 ∧
      (ourSyns (proj (crossedAtR1.take 10))).any (·.isSynAck) = false := by
  decide +kernel

/-- The first <SYN,ACK> after a SYN that reached R1 needs no new negative advice. -/
theorem first_synAck_is_not_the_syn : R1Ok ecfgR agreed crossedAtR1 := by
  have sendIndex : ∀ i x m, crossedAtR1[i]? = some (.sent x m) →
      i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 8 ∨ i = 10 := by
    intro i x m seen
    have inside : i < 11 := (List.getElem?_eq_some_iff.mp seen).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
        i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [crossedAtR1, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, reduceCtorEq] at seen <;> omega
  intro i j x m z n y order first retry _ _ _ occupiesRetry notFirstSynAck reachedR1 _ previous
  obtain rfl | rfl | rfl | rfl | rfl := sendIndex i x m first <;>
    obtain rfl | rfl | rfl | rfl | rfl := sendIndex j z n retry <;>
    try omega
  all_goals cases first
  all_goals cases retry
  all_goals obtain rfl : y = 1000 := (occupies_one (by decide +kernel) occupiesRetry).trans rfl
  -- (0,2), (0,4): R1 is not reached before the third timeout
  · exact absurd reachedR1 (by decide +kernel)
  · exact absurd reachedR1 (by decide +kernel)
  -- (0,8): the SYN at 4 lies between
  · exact absurd (previous 4 (by decide) (by decide) _ _ rfl (by decide +kernel))
      (by decide +kernel)
  -- (0,10): the first <SYN,ACK> is not a transmission of the SYN
  · exact absurd (by decide +kernel) notFirstSynAck
  -- (2,4)
  · exact absurd reachedR1 (by decide +kernel)
  -- (2,8): the SYN at 4 lies between
  · exact absurd (previous 4 (by decide) (by decide) _ _ rfl (by decide +kernel))
      (by decide +kernel)
  -- (2,10)
  · exact absurd (by decide +kernel) notFirstSynAck
  -- (4,8): the SYN after the third timeout
  · refine ⟨⟨6, 7001, by decide, by decide, rfl⟩, fun _ _ _ _ _ _ => ?_⟩
    refine ⟨7, 7001, Or.inl ⟨by decide, ?_, ?_⟩, by decide +kernel, rfl⟩
    · intro l first last
      rcases (show l = 7 ∨ l = 8 by omega) with rfl | rfl <;> decide +kernel
    · intro l rx m first last received
      rcases (show l = 7 by omega) with rfl
      cases received
  -- (4,10), (8,10)
  · exact absurd (by decide +kernel) notFirstSynAck
  · exact absurd (by decide +kernel) notFirstSynAck

/-- A second <SYN,ACK> with no negative advice since the first is a transmission
of the same segment at R1: rejected. -/
theorem second_synAck_without_advice_rejected :
    ¬ R1Ok ecfgR agreed (crossedAtR1 ++ [.sent (crossSynAck 8002) sMore]) := by
  intro good
  obtain ⟨k, t, later, earlier, advised⟩ :=
    (good 10 11 (crossSynAck 8001) sMore (crossSynAck 8002) sMore 1000 (by decide) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun k later earlier => by omega)).1
  omega

#print axioms held_data_count_carries
#print axioms held_data_report_not_in_physical_stall
#print axioms held_data_r1_report_survives_first_wire_send
#print axioms crossed_synAck_at_r1_without_advice
#print axioms first_synAck_is_not_the_syn
#print axioms second_synAck_without_advice_rejected

end TcpProtoSpec.R1SameSegmentWitnesses
