import IpHostClassWitnesses

/-!
# A Destination Unreachable in two fragments is not dropped for want of a place

RFC 1122 3.2.2.1: "A Destination Unreachable message that is received MUST be reported to the transport layer." It asks for
no reply, so a full queue for replies is no reason to drop it (`not_dropped`). An Echo Request that came the same way may be
dropped then (`ClassWitnesses.r4_13_positive_icmp_slot_dropped_when_ring_full`).
-/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole.ErrorInFragmentsWitnesses

open FictionetSpec.Ip FictionetSpec.Ip.Host
open AuditR3Witnesses

/-- A Destination Unreachable, code 3, about a UDP datagram of this host. -/
def message : List UInt8 :=
  withChecksum ([3, 3, 0, 0, 0, 0, 0, 0] ++
    withChecksum [0x45, 0, 0, 28, 0, 9, 0, 0, 64, 17, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10 ++ [0, 53, 0, 54, 0, 8, 0, 0]) 2

/-- Its first 24 octets. -/
def first : List UInt8 :=
  withChecksum [0x45, 0, 0, 44, 0, 55, 0x20, 0, 64, 1, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10 ++ message.take 24

/-- The twelve that are left. -/
def second : List UInt8 :=
  withChecksum [0x45, 0, 0, 32, 0, 55, 0, 3, 64, 1, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10 ++ message.drop 24

/-- Both have come. -/
def both : Reassembly where
  first := 0
  deadline := 60000
  fragments := [piece4 first, piece4 second]
  last := some 36
  zero := zeroIf4 testCfg first .unicast (piece4 first)
  abandoned := false

/-- The queue for replies has one place, and it is taken. -/
def full : State := { initState with reasm := [(Host.key4 first, both)], owed := [dummyFrame], ring := 1 }

theorem first_piece : piece4 first = { start := 0, bytes := message.take 24, more := true, ecn := 0 } := by decide +kernel

theorem second_piece : piece4 second = { start := 24, bytes := message.drop 24, more := false, ecn := 0 } := by decide +kernel

theorem header : reassembledEcn4 (header4 first) 36 0 =
    [69, 0, 0, 56, 0, 55, 0, 0, 64, 1, 246, 138, 192, 0, 2, 1, 192, 0, 2, 2] := by decide +kernel

theorem first_kept : both.zero = some (zero4of testCfg first .unicast) := by
  show zeroIf4 testCfg first .unicast (piece4 first) = _
  exact ite_eq_left (by rw [first_piece])

/-- The fragments have all 36 octets, their ECN codepoints agree, and none ends after the last. -/
theorem sound : (∃ n z, Finished both n z) ∧ ReassemblyEcn both.fragments 0 ∧ ∀ g ∈ both.fragments, g.finish ≤ 36 := by
  refine ⟨⟨36, zero4of testCfg first .unicast, rfl, ⟨36, rfl, fun at_ below => ?_⟩, first_kept⟩, ?_, ?_⟩
  · by_cases early : at_ < 24
    · exact ⟨_, .head _, by rw [first_piece]; exact Nat.zero_le _, by rw [first_piece]; exact early⟩
    · exact ⟨_, .tail _ (.head _), by rw [second_piece]; exact Nat.le_of_not_lt early, by rw [second_piece]; exact below⟩
  · unfold ReassemblyEcn EcnReassembly; decide +kernel
  · decide +kernel

/-- What they make begins with the type of a Destination Unreachable. -/
theorem first_octet {body : List UInt8} (made : Reassembles both.fragments 36 body) : body[0]? = some 3 := by
  obtain ⟨b, is⟩ : ∃ b, body[0]? = some b := ⟨_, List.getElem?_eq_getElem (by rw [made.1]; decide)⟩
  obtain ⟨f, there, has⟩ := made.2 0 b is
  rcases List.mem_pair.mp there with rfl | rfl
  · rw [first_piece] at has
    exact is.trans (has.symm.trans rfl)
  · rw [second_piece] at has; cases has

/-- And so does the datagram they make. -/
theorem datagram_type {body : List UInt8} (made : Reassembles both.fragments 36 body) :
    byteAt (payload4 (reassembledEcn4 (header4 first) 36 0 ++ body)) 0 = 3 := by
  obtain ⟨rest, rfl⟩ : ∃ rest, body = 3 :: rest := by
    cases body with
    | nil => cases first_octet made
    | cons b rest => exact ⟨rest, by rw [Option.some.inj (first_octet made)]⟩
  rw [header]
  simp [payload4, slice, v4Ihl, v4TotalLength, be16, beNat, byteAt, List.range_succ]

theorem not_dropped : ¬ ∃ q', Step testCfg testCh full (.dropReasm4 (Host.key4 first)) q' := by
  rintro ⟨_, r, there, -, why, -⟩
  obtain rfl : r = both := congrArg Prod.snd (List.mem_singleton.mp there)
  obtain ⟨-, ecn, ends⟩ := sound
  rcases why with ⟨n, z, ⟨last, -, zero⟩, why⟩ | none_ | ⟨g, g_in, n, last, past⟩ | ⟨f, f_in, more, g, g_in, past⟩
  · cases last
    obtain rfl : zero4of testCfg first .unicast = z := Option.some.inj (first_kept.symm.trans zero)
    rcases why with long | ⟨-, -, body, code, made, same, -, echo⟩
    · exact long (show _ + 36 ≤ limit4 _ by decide +kernel)
    · obtain rfl : code = 0 := same.2.2 0 (by decide +kernel) (by decide +kernel)
      exact absurd ((datagram_type made).symm.trans echo) (by decide)
  · exact none_ ⟨0, ecn⟩
  · cases last
    exact absurd (ends g g_in) (Nat.not_le.mpr past)
  · rcases List.mem_pair.mp f_in with rfl | rfl
    · rw [first_piece] at more; cases more
    · exact absurd (ends g g_in) (Nat.not_le.mpr (by rwa [second_piece] at past))

end FictionetSpec.Ip.Host.Whole.ErrorInFragmentsWitnesses
