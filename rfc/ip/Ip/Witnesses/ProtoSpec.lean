import Ip.Witnesses.Fixtures
import Ip.Facts.IdentificationUnique

section

namespace FictionetSpec.Ip
/-- RFC 2675 section 5.2: a large urgent offset inside the segment needs a split. -/
example : ¬ JumboTcpUrgentSend 70000 80000 65535 none := by
  simp [JumboTcpUrgentSend]

namespace RfcExamples
/-- RFC 1122 section 3.2.1.8(c), correct form A and incorrect form B,
instantiated with S=1, D=9, and gateways 2,3,4. -/
example : OriginatedSourceRoute [2, 3, 4] 9 2 4 [3, 4, 9] := by
  exact ⟨2, [3, 4], rfl, rfl, rfl, rfl⟩

example : ¬ OriginatedSourceRoute [2, 3, 4] 9 2 8 [1, 3, 4, 9] := by
  simp [OriginatedSourceRoute]

example : ReturnSourceRoute 1 [2, 3, 4] 4 [3, 2, 1] ∧
    ReturnSourceRoute 1 [1, 2, 3, 4] 4 [3, 2, 1] := by
  simp [ReturnSourceRoute]

/-- RFC 1122 3.2.2.8(a), (b): a value on a 60 Hz clock, 16 ms behind the
operator-set clock within the same 64 ms step, is standard; one a full step
behind is not. -/
example : StandardTimestamp 3600050 3600034 ∧ ¬ StandardTimestamp 3600050 3599986 := by
  unfold StandardTimestamp
  decide

/-- RFC 1122 3.2.1.8(e): a node whose time is a full 64 ms step behind its
operator-set clock may not stamp a Timestamp option with it when forwarding. -/
example (sr : Ipv4Option) (after : List Ipv4Option) :
    ¬ Ipv4ForwardedOptions
      { outgoingAddress := 0, timestampTime := some 3599986, clockMs := 3600050,
        residenceSeconds := none, arrivalInterface := 0, outgoingInterface := 0 }
      sr [.timestamp 5 0 0 [0, 0, 0, 0]] after := by
  rintro ⟨hlen, hall⟩
  match after, hlen with
  | [op'], _ =>
    have h := hall 0 (.timestamp 5 0 0 [0, 0, 0, 0]) op' rfl rfl
    simp only [Ipv4Option.isSourceRoute] at h
    obtain ⟨_, _, _, _, _, hs, _⟩ := h
    exact absurd (hs 3599986 rfl) (by unfold StandardTimestamp; decide)

/-- RFC 1122 3.2.1.8(e), originating host: a composed flag 0 Timestamp option
(pointer 5, one empty slot) leaves with the host's nonstandard timestamp
(high bit set) in the slot and the pointer at 9. -/
example : Ipv4OriginatedOptions 0x0A000001 0 none
    [.timestamp 5 0 0 [0, 0, 0, 0]] [.timestamp 9 0 0 [128, 0, 0, 0]] := by
  refine ⟨fun _ h => (nomatch h), rfl, ?_⟩
  intro i op op' h1 h2
  match i with
  | 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1; subst h2
    exact ⟨9, 0, [128, 0, 0, 0], 0x80000000, rfl, by unfold TimestampValue; decide,
      by unfold TimestampStep; decide⟩
  | _ + 1 => simp at h1

/-- RFC 1122 3.2.1.8(e), destination host: a received Timestamp option with
room for a stamp may not be passed up unstamped. -/
example (d : Ipv4Datagram) (h : d.header.options = [.timestamp 5 0 0 [0, 0, 0, 0]]) :
    ¬ Ipv4DestinationOptions 0x0A000001 0 none d [.timestamp 5 0 0 [0, 0, 0, 0]] := by
  rintro ⟨-, stamped, hlen, hall, hpass⟩
  rw [h] at hlen hall
  match stamped, hlen with
  | [op'], _ =>
    have hop : op' = .timestamp 5 0 0 [0, 0, 0, 0] := by
      have key : ∀ (p : Ipv4Option → Bool) (x y : Ipv4Option), [y] = [x].filter p → x = y := by
        intro p x y hxy
        by_cases hx : p x = true
        · simp [hx] at hxy; exact hxy.symm
        · simp [hx] at hxy
      exact key _ _ _ hpass
    subst hop
    rcases hall 0 _ _ rfl rfl with ⟨_, _, _, _, heq, _, hstep⟩ | ⟨hnone, -⟩
    · cases heq
      unfold TimestampStep at hstep
      simp at hstep
    · exact hnone ⟨_, 9, 0, [128, 0, 0, 0], 0x80000000, rfl, by unfold TimestampValue; decide,
        by unfold TimestampStep; decide⟩

example : ¬ Icmp4ErrorSuppressed true (fun _ => False) viaLinkUnicast ∧
    Icmp4ErrorSuppressed true (fun _ => False) viaLinkMulticast ∧
    ¬ Icmp4ErrorSuppressed false (fun _ => False) viaLinkMulticast := by
  simp only [Icmp4ErrorSuppressed, Icmp4ErrorForbidden, v4IsMulticast, v4IsLimitedBroadcast,
    v4IsLoopback, v4IsClassE, v4IsThisNetwork, Ipv4Arrival.linkLayerBroadcast,
    Ipv4Arrival.linkLayerMulticast]
  decide +kernel

end RfcExamples
end FictionetSpec.Ip

end

section

set_option autoImplicit false
namespace FictionetSpec.Ip.AuditR3Witnesses
open FictionetSpec.Ip
open FictionetSpec.Ip.Host
/-- `JumboTcpUrgentSend 65535 0 65535 none` is satisfiable (zero-payload
ACK with urgent byte at offset 65535), while splitting a 0-length segment is rejected. -/
theorem r3_m2_jumbo_urgent_65535_zero :
    JumboTcpUrgentSend 65535 0 65535 none ∧
    (∀ n, ¬ JumboTcpUrgentSend 65535 0 65535 (some n)) := by
  constructor
  · simp [JumboTcpUrgentSend]
  · intro n h; simp [JumboTcpUrgentSend] at h

end FictionetSpec.Ip.AuditR3Witnesses

end

section

set_option autoImplicit false
namespace FictionetSpec.Ip.AuditClaudeWitnesses
open FictionetSpec.Ip
open FictionetSpec.Ip.Host
open FictionetSpec.Ip.AuditR3Witnesses
open FictionetSpec.Ip.Witness
/-- Negative witness 1 (refuting `ttl_64_to_1_forward`): with
`residenceSeconds = none`, dropping TTL from 64 to 1 is REJECTED. -/
theorem m_ip_2_neg_ttl_64_to_1_none_rejected :
    ¬ Ipv4TtlForward none ⟨ttlHeader 64, []⟩ ⟨ttlHeader 1, []⟩ := by
  unfold Ipv4TtlForward ttlHeader; decide

/-- Negative witness 2: with `residenceSeconds = some 4`, dropping TTL
by 5 (`64 -> 59`) exceeds the residence time and is REJECTED. -/
theorem m_ip_2_neg_ttl_64_to_59_res4_rejected :
    ¬ Ipv4TtlForward (some 4) ⟨ttlHeader 64, []⟩ ⟨ttlHeader 59, []⟩ := by
  unfold Ipv4TtlForward ttlHeader; decide

/-- Negative witness 3: leaving TTL unchanged (`64 -> 64`) is REJECTED. -/
theorem m_ip_2_neg_ttl_unchanged_rejected :
    ¬ Ipv4TtlForward none ⟨ttlHeader 64, []⟩ ⟨ttlHeader 64, []⟩ := by
  unfold Ipv4TtlForward ttlHeader; decide

/-- Positive witness 1: with `residenceSeconds = none`, exact decrement
by 1 (`64 -> 63`) is accepted. -/
theorem m_ip_2_pos_ttl_64_to_63_none_accepted :
    Ipv4TtlForward none ⟨ttlHeader 64, []⟩ ⟨ttlHeader 63, []⟩ := by
  unfold Ipv4TtlForward ttlHeader; decide

/-- Positive witness 2: with `residenceSeconds = some 4`, decrementing
by 1 (`64 -> 63`) or by 4 (`64 -> 60`) is accepted (RFC 1812 5.3.1). -/
theorem m_ip_2_pos_ttl_res4_accepted :
    Ipv4TtlForward (some 4) ⟨ttlHeader 64, []⟩ ⟨ttlHeader 63, []⟩ ∧
    Ipv4TtlForward (some 4) ⟨ttlHeader 64, []⟩ ⟨ttlHeader 60, []⟩ := by
  unfold Ipv4TtlForward ttlHeader; decide

end FictionetSpec.Ip.AuditClaudeWitnesses

end

section

set_option autoImplicit false
namespace FictionetSpec.Ip.TxFragWitnesses
open FictionetSpec.Ip
open FictionetSpec.Ip.Witness
/-- Positive witness 1 (RFC 791 §3.2): valid 2-fragment split of a 60-byte
payload over MTU 68 (`48 + 12`, offsets `0` and `6`, `MF = true` then `false`). -/
theorem tx_frag_pos_two_fragments_mtu68 :
    Ipv4Fragmentation 68 orig60 [frag0_48, frag1_12] := by
  refine ⟨by decide +kernel, by decide, by decide, ⟨_, orig60_enc⟩, by decide +kernel, ?_⟩
  intro i f hi
  match i with
  | 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    refine ⟨⟨_, frag0_48_enc⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  | 1 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    refine ⟨⟨_, frag1_12_enc⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  | n + 2 => simp at hi

/-- Positive witness 2 (RFC 791 §3.2): valid 3-fragment split of a 100-byte
payload over MTU 68 (`48 + 48 + 4`, offsets `0, 6, 12`, `MF = true, true, false`). -/
theorem tx_frag_pos_three_fragments_mtu68 :
    Ipv4Fragmentation 68 orig100 [f3_0, f3_1, f3_2] := by
  have heOrig : Ipv4Encodes orig100 (mkV4Wire 99 false false 0 pay100) :=
    mkV4Wire_encodes 99 false false 0 pay100
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have he0 : Ipv4Encodes f3_0 (mkV4Wire 99 false true 0 pay48b) :=
    mkV4Wire_encodes 99 false true 0 pay48b
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have he1 : Ipv4Encodes f3_1 (mkV4Wire 99 false true 6 pay48b) :=
    mkV4Wire_encodes 99 false true 6 pay48b
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have he2 : Ipv4Encodes f3_2 (mkV4Wire 99 false false 12 pay4b) :=
    mkV4Wire_encodes 99 false false 12 pay4b
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨by decide +kernel, by decide, by decide, ⟨_, heOrig⟩, by decide +kernel, ?_⟩
  intro i f hi
  match i with
  | 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
    refine ⟨⟨_, he0⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  | 1 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
    refine ⟨⟨_, he1⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  | 2 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
    refine ⟨⟨_, he2⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  | n + 3 => simp at hi

/-- Positive witness 3 (RFC 791 §3.2 / RFC 792): an 80-byte datagram with
`DF = true` over MTU 68 satisfies `Ipv4MustNotFragment`. -/
theorem tx_frag_pos_df_must_not_fragment :
    Ipv4MustNotFragment 68 orig60Df := by
  unfold Ipv4MustNotFragment orig60Df; decide +kernel

/-- Negative witness 3 (RFC 791 §3.2): non-8-byte-aligned non-final fragment
(50 bytes) is rejected by `Ipv4Fragmentation`. -/
theorem tx_frag_neg_unaligned_chunk_rejected :
    ¬ Ipv4Fragmentation 100 orig60
        [mkV4Dg 42 false true 0 pay50, mkV4Dg 42 false false 6 pay10] := by
  intro h
  have h0 := h.2.2.2.2.2 0 (mkV4Dg 42 false true 0 pay50) rfl
  have hal := (h0.2.2.2.2.1 (by decide)).2
  revert hal; decide +kernel

/-- Negative witness 4 (RFC 791 §3.2): changing the `identification` field on
fragment 1 (`43 ≠ 42`) is rejected by `Ipv4Fragmentation`. -/
theorem tx_frag_neg_mismatched_id_rejected :
    ¬ Ipv4Fragmentation 68 orig60 [frag0_48, mkV4Dg 43 false false 6 pay12] := by
  intro h
  have h1 := h.2.2.2.2.2 1 (mkV4Dg 43 false false 6 pay12) rfl
  have hid := h1.2.2.2.2.2.2.2.2.2.1
  revert hid; decide +kernel

/-- Negative witness 5 (RFC 791 §3.2): a single unfragmented 80-byte datagram
exceeding `mtu = 68` is rejected by `Ipv4Fragmentation`. -/
theorem tx_frag_neg_exceeds_mtu_rejected :
    ¬ Ipv4Fragmentation 68 orig60 [orig60] := by
  intro h
  have h0 := h.2.2.2.2.2 0 orig60 rfl
  have hle := h0.2.2.2.2.2.2.1
  revert hle; decide +kernel

/-- Negative witness 6 (RFC 791 §3.2): MTU below 68 octets is rejected by
`Ipv4Fragmentation`. -/
theorem tx_frag_neg_mtu_below_68_rejected (frags : List Ipv4Datagram) :
    ¬ Ipv4Fragmentation 60 orig60 frags := by
  intro h
  have := h.2.2.1
  omega

/-- Negative witness (RFC 6864 §4.3): repeating `ID = 7` on two non-atomic
(`DF = 0`) datagrams within one MDL is rejected by `Ipv4IdentificationUnique`. -/
theorem rfc6864_neg_nonatomic_repeat_id_rejected :
    ¬ Ipv4IdentificationUnique 120000 [(0, nonAtomicId7), (1, nonAtomicId7)] := by
  intro unique
  obtain ⟨_, huniq⟩ := Ipv4IdentificationUnique.iff_pairs.mp unique
  have h := huniq 0 1 0 1 nonAtomicId7 nonAtomicId7 (by decide) rfl rfl
    rfc6864_neg_df0_not_atomic rfc6864_neg_df0_not_atomic (by decide) (by decide)
  apply h
  unfold SameIpv4Datagram nonAtomicId7
  decide +kernel

end FictionetSpec.Ip.TxFragWitnesses

end
