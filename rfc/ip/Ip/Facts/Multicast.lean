module

public import AddressesRoutes
public import Ip.Spec.Multicast

section

@[expose] public section

set_option autoImplicit false
namespace FictionetSpec.Ip
namespace MulticastWire
/-- `v4IsMulticast` agrees with `AddressesRoutes.classify (.v4 a) = .multicast`. -/
theorem v4IsMulticast_iff_classify (a : BitVec 32) :
    v4IsMulticast a ↔ AddressesRoutes.classify (.v4 a) = .multicast := by
  unfold v4IsMulticast AddressesRoutes.classify
  constructor
  · intro h
    have hnz : a.toNat ≠ 0 := by omega
    have h127 : a.toNat / 2 ^ 24 ≠ 127 := by omega
    simp only [hnz, h127, h, ↓reduceIte]
  · intro h
    by_cases h0 : a.toNat = 0
    · simp only [h0, ↓reduceIte] at h; cases h
    · by_cases h127 : a.toNat / 2 ^ 24 = 127
      · simp only [h0, h127, ↓reduceIte] at h; cases h
      · by_cases h14 : a.toNat / 2 ^ 28 = 14
        · exact h14
        · simp only [h0, h127, h14, ↓reduceIte] at h
          split at h
          · cases h
          · split at h <;> cases h

/-- `v6IsMulticast` agrees with `AddressesRoutes.classify (.v6 a) = .multicast`. -/
theorem v6IsMulticast_iff_classify (a : BitVec 128) :
    v6IsMulticast a.toNat = true ↔ AddressesRoutes.classify (.v6 a) = .multicast := by
  unfold v6IsMulticast AddressesRoutes.classify
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have h0 : a.toNat ≠ 0 := by omega
    have h1 : a.toNat ≠ 1 := by omega
    simp only [h0, h1, h, ↓reduceIte]
  · intro h
    by_cases h0 : a.toNat = 0
    · simp only [h0, ↓reduceIte] at h; cases h
    · by_cases h1 : a.toNat = 1
      · simp only [h1, ↓reduceIte] at h; cases h
      · by_cases h255 : a.toNat / 2 ^ 120 = 255
        · exact h255
        · simp only [h0, h1, h255, ↓reduceIte] at h
          split at h <;> cases h

/-- `v6MulticastScope` agrees with `AddressesRoutes.scope6`. -/
theorem v6MulticastScope_eq_scope6 (a : BitVec 128) :
    v6MulticastScope a.toNat = AddressesRoutes.scope6 a := rfl

/-- `v6IsLinkLocal` agrees with `AddressesRoutes.classify (.v6 a) = .linkLocal`. -/
theorem v6IsLinkLocal_iff_classify (a : BitVec 128) :
    v6IsLinkLocal a.toNat = true ↔ AddressesRoutes.classify (.v6 a) = .linkLocal := by
  unfold v6IsLinkLocal AddressesRoutes.classify
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have h0 : a.toNat ≠ 0 := by omega
    have h1 : a.toNat ≠ 1 := by omega
    have h255 : a.toNat / 2 ^ 120 ≠ 255 := by omega
    have hll : a.toNat / 2 ^ 118 = 0x3fa := by omega
    simp only [h0, h1, h255, hll, ↓reduceIte]
  · intro h
    by_cases h0 : a.toNat = 0
    · simp only [h0, ↓reduceIte] at h; cases h
    · by_cases h1 : a.toNat = 1
      · simp only [h1, ↓reduceIte] at h; cases h
      · by_cases h255 : a.toNat / 2 ^ 120 = 255
        · simp only [h0, h1, h255, ↓reduceIte] at h; cases h
        · by_cases hll : a.toNat / 2 ^ 118 = 0x3fa
          · omega
          · simp only [h0, h1, h255, hll, ↓reduceIte] at h; cases h

end MulticastWire
namespace MulticastWitnesses
open MulticastWire

/-! ## Kernel-fast checksum reduction helpers -/

def foldFast (s : Nat) : Nat :=
  if s = 0 then 0 else (s - 1) % 65535 + 1

theorem onesSum_fast (l : Wire.Bytes) :
    Wire.onesSum l = foldFast (Wire.words16 l).sum := by
  unfold Wire.onesSum foldFast
  exact Wire.foldCarries_eq _

theorem internetChecksum_fast (l : Wire.Bytes) :
    Wire.internetChecksum l = 65535 - foldFast (Wire.words16 l).sum := by
  unfold Wire.internetChecksum
  rw [onesSum_fast]

theorem checksumVerifies_iff_fast (b : List UInt8) :
    checksumVerifies b ↔ foldFast (Wire.words16 (toWire b)).sum = 65535 := by
  unfold checksumVerifies
  rw [onesSum_fast]

theorem withChecksum_eq_fast (b : List UInt8) (off : Nat) :
    withChecksum b off =
      let z := overwrite b off [0, 0]
      overwrite z off (natBytes 2 (65535 - foldFast (Wire.words16 (toWire z)).sum)) := by
  dsimp only [withChecksum]
  rw [internetChecksum_fast]

/-! ## Part 1 Witnesses: IGMPv2 (RFC 2236) -/

/-! ### 1. `Igmp2Kind` wire type recognition (RFC 2236 §2.1) -/

/-- Positive witness: all four RFC 2236 §2.1 message types roundtrip via
`wireType` and `ofWireType`. -/
theorem igmp2Kind_pos_roundtrip :
    Igmp2Kind.ofWireType (Igmp2Kind.wireType .query) = some .query ∧
    Igmp2Kind.ofWireType (Igmp2Kind.wireType .v1Report) = some .v1Report ∧
    Igmp2Kind.ofWireType (Igmp2Kind.wireType .v2Report) = some .v2Report ∧
    Igmp2Kind.ofWireType (Igmp2Kind.wireType .leave) = some .leave := by
  decide

/-- Negative witness: unrecognized Type `0x22` returns `none` (silently
ignored per RFC 2236 §2.1). -/
theorem igmp2Kind_neg_unrecognized :
    Igmp2Kind.ofWireType 0x22 = none := by
  decide

/-! ### 2. IGMPv2 Internet checksum (RFC 2236 §2.3) -/

/-- Positive witness: valid 8-octet IGMPv2 V2 Report passes checksum verification. -/
theorem igmp2Checksum_pos_valid :
    checksumVerifies igmpV2ReportBytes := by
  rw [checksumVerifies_iff_fast]
  decide

/-- Negative witness: 1-bit corruption in IGMPv2 checksum fails verification. -/
theorem igmp2Checksum_neg_corrupted :
    ¬ checksumVerifies igmpV2ReportBadCsum := by
  rw [checksumVerifies_iff_fast]
  decide

/-! ### 3. `Igmp2Valid` (RFC 2236 §§2.1, 2.3, 2.5, 6) -/

/-- Positive witness: valid 8-octet IGMPv2 General Query satisfies `Igmp2Valid`. -/
theorem igmp2Valid_pos_general_query :
    Igmp2Valid igmpGeneralQueryBytes := by
  unfold Igmp2Valid
  rw [checksumVerifies_iff_fast]
  decide

/-- Positive witness: valid 12-octet IGMPv2 packet with checksum over all 12
octets satisfies `Igmp2Valid` (RFC 2236 §2.5). -/
theorem igmp2Valid_pos_trailing_octets :
    Igmp2Valid igmpExtendedReportBytes := by
  unfold Igmp2Valid
  rw [checksumVerifies_iff_fast]
  decide

/-- Negative witness: truncated 7-octet IGMP packet fails `Igmp2Valid`. -/
theorem igmp2Valid_neg_truncated :
    ¬ Igmp2Valid igmpTruncatedBytes := by
  intro h
  exact absurd h.1 (by decide)

/-- Negative witness: corrupted checksum fails `Igmp2Valid`. -/
theorem igmp2Valid_neg_bad_checksum :
    ¬ Igmp2Valid igmpV2ReportBadCsum := by
  intro h
  exact igmp2Checksum_neg_corrupted h.2.1

/-- Negative witness: unrecognized Type `0x22` fails `Igmp2Valid` even with a
valid checksum. -/
theorem igmp2Valid_neg_unrecognized_type :
    ¬ Igmp2Valid igmpUnknownTypeBytes := by
  intro h
  exact absurd h.2.2 (by decide)

/-! ### 4. `Igmp2Meaning` (RFC 2236 §§2.2, 2.4, 2.5) -/

/-- Positive witness: General Query decodes `kind = .query`, `maxRespTime = 100`,
`group = 0`. -/
theorem igmp2Meaning_pos_general_query :
    Igmp2Meaning igmpGeneralQueryBytes =
      some { kind := .query, maxRespTime := 100#8, group := 0#32 } := by
  decide

/-- Positive witness: 12-octet V2 Report with nonzero Max Resp Time decodes with
`maxRespTime = 0` and ignores octets past byte 8 (RFC 2236 §§2.2, 2.5). -/
theorem igmp2Meaning_pos_ignores_mrt_and_trailing :
    Igmp2Meaning igmpExtendedReportBytes =
      some { kind := .v2Report, maxRespTime := 0#8, group := v4GroupA } := by
  decide

/-- Negative witness: truncated 7-octet packet decodes to `none`. -/
theorem igmp2Meaning_neg_truncated :
    Igmp2Meaning igmpTruncatedBytes = none := by
  decide

/-- Negative witness: unrecognized Type `0x22` decodes to `none`. -/
theorem igmp2Meaning_neg_unrecognized_type :
    Igmp2Meaning igmpUnknownTypeBytes = none := by
  decide

/-! ### 5. `Igmp2Encodes` (RFC 2236 §§2.2, 2.3) -/

/-- Positive witness: exact 8-octet V2 Report satisfies `Igmp2Encodes`. -/
theorem igmp2Encodes_pos_v2_report :
    Igmp2Encodes { kind := .v2Report, maxRespTime := 0#8, group := v4GroupA }
      igmpV2ReportBytes := by
  refine ⟨by decide, ?_, by decide, ?_, by intro _; decide⟩
  · unfold Igmp2Valid
    rw [checksumVerifies_iff_fast]
    decide
  · rw [withChecksum_eq_fast]
    decide

/-- Negative witness: non-Query V2 Report with nonzero Max Resp Time fails
`Igmp2Encodes` (sender MUST zero it, RFC 2236 §2.2). -/
theorem igmp2Encodes_neg_nonzero_mrt :
    ¬ Igmp2Encodes { kind := .v2Report, maxRespTime := 0#8, group := v4GroupA }
      igmpV2ReportNonzeroMrt := by
  intro h
  have hzero := h.2.2.2.2 (by decide)
  exact absurd hzero (by decide)

/-- Negative witness: 12-octet report with trailing bytes fails `Igmp2Encodes`. -/
theorem igmp2Encodes_neg_wrong_length :
    ¬ Igmp2Encodes { kind := .v2Report, maxRespTime := 0#8, group := v4GroupA }
      igmpExtendedReportBytes := by
  intro h
  exact absurd h.1 (by decide)

/-- Negative witness: report with corrupted checksum fails `Igmp2Encodes`. -/
theorem igmp2Encodes_neg_bad_checksum :
    ¬ Igmp2Encodes { kind := .v2Report, maxRespTime := 0#8, group := v4GroupA }
      igmpV2ReportBadCsum := by
  intro h
  exact igmp2Valid_neg_bad_checksum h.2.1

/-! ### 6. `igmpReportableGroup` (RFC 2236 §§2.4, 6) -/

/-- Positive witness: `239.1.2.3` is a valid reportable IPv4 multicast group. -/
theorem igmpReportableGroup_pos_classD :
    igmpReportableGroup v4GroupA := by
  unfold igmpReportableGroup v4IsMulticast igmpAllSystems v4GroupA
  decide

/-- Negative witness: `224.0.0.1` (all-systems) is NOT reportable (RFC 2236 §6). -/
theorem igmpReportableGroup_neg_all_systems :
    ¬ igmpReportableGroup igmpAllSystems := by
  intro h
  exact h.2 rfl

/-- Negative witness: unicast `192.0.2.1` is NOT a reportable multicast group. -/
theorem igmpReportableGroup_neg_unicast :
    ¬ igmpReportableGroup v4Unicast := by
  unfold igmpReportableGroup v4IsMulticast v4Unicast
  decide

/-- Negative witness: Class E `240.0.0.1` is NOT a reportable multicast group. -/
theorem igmpReportableGroup_neg_classE :
    ¬ igmpReportableGroup v4ClassE := by
  unfold igmpReportableGroup v4IsMulticast v4ClassE
  decide

/-! ### 7. `Igmp2HostFilter` (RFC 2236 §6) -/

/-- Positive witness: `224.0.0.1` is always accepted even with empty memberships. -/
theorem igmp2HostFilter_pos_all_systems :
    Igmp2HostFilter (fun _ => False) igmpAllSystems :=
  Or.inl rfl

/-- Positive witness: joined Class D group `239.1.2.3` is accepted. -/
theorem igmp2HostFilter_pos_joined_group :
    Igmp2HostFilter (fun g => g = v4GroupA) v4GroupA :=
  Or.inr ⟨igmpReportableGroup_pos_classD.1, rfl⟩

/-- Negative witness: unjoined Class D group `239.2.2.2` is rejected. -/
theorem igmp2HostFilter_neg_unjoined_group :
    ¬ Igmp2HostFilter (fun g => g = v4GroupA) v4GroupB := by
  rintro (h | ⟨_, h⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- Negative witness: unicast `192.0.2.1` is rejected even if in `joined`. -/
theorem igmp2HostFilter_neg_unicast :
    ¬ Igmp2HostFilter (fun _ => True) v4Unicast := by
  rintro (h | ⟨hm, _⟩)
  · exact absurd h (by decide)
  · exact absurd hm (by unfold v4IsMulticast v4Unicast; decide)

/-! ### 8. `Igmp2JoinTransition` and `Igmp2LeaveTransition` (RFC 2236 §§3, 6) -/

/-- Positive witness: joining `239.1.2.3` transitions `{}` to `{239.1.2.3}`. -/
theorem igmp2JoinTransition_pos :
    Igmp2JoinTransition (fun _ => False) (fun g => g = v4GroupA) v4GroupA := by
  refine ⟨igmpReportableGroup_pos_classD, fun a => ?_⟩
  simp

/-- Negative witness: `224.0.0.1` never transitions on join (RFC 2236 §6). -/
theorem igmp2JoinTransition_neg_all_systems :
    ¬ Igmp2JoinTransition (fun _ => False) (fun g => g = igmpAllSystems) igmpAllSystems := by
  intro h
  exact igmpReportableGroup_neg_all_systems h.1

/-- Negative witness: unicast address cannot be joined via IGMPv2. -/
theorem igmp2JoinTransition_neg_unicast :
    ¬ Igmp2JoinTransition (fun _ => False) (fun g => g = v4Unicast) v4Unicast := by
  intro h
  exact igmpReportableGroup_neg_unicast h.1

/-- Positive witness: leaving `239.1.2.3` transitions `{239.1.2.3, 239.2.2.2}`
to `{239.2.2.2}` without removing `239.2.2.2`. -/
theorem igmp2LeaveTransition_pos :
    Igmp2LeaveTransition
      (fun g => g = v4GroupA ∨ g = v4GroupB)
      (fun g => g = v4GroupB)
      v4GroupA := by
  refine ⟨igmpReportableGroup_pos_classD, fun a => ?_⟩
  constructor
  · intro ha
    refine ⟨Or.inr ha, ?_⟩
    rw [ha]
    decide
  · rintro ⟨ha | hb, hne⟩
    · exact absurd ha hne
    · exact hb

/-- Negative witness: `224.0.0.1` can never be left (RFC 2236 §6). -/
theorem igmp2LeaveTransition_neg_all_systems :
    ¬ Igmp2LeaveTransition (fun g => g = igmpAllSystems) (fun _ => False) igmpAllSystems := by
  intro h
  exact igmpReportableGroup_neg_all_systems h.1

/-- Negative witness: leave transition fails if the left group remains in `joined'`. -/
theorem igmp2LeaveTransition_neg_not_removed :
    ¬ Igmp2LeaveTransition (fun g => g = v4GroupA) (fun g => g = v4GroupA) v4GroupA := by
  intro h
  have := (h.2 v4GroupA).mp rfl
  exact this.2 rfl

/-! ### 9. `Igmp2JoinReport` (RFC 2236 §§2, 3, 6) -/

/-- Positive witness: unsolicited V2 Report for `239.1.2.3` sent to `239.1.2.3`
with TTL 1 and protocol 2 satisfies `Igmp2JoinReport`. -/
theorem igmp2JoinReport_pos :
    Igmp2JoinReport v4GroupA v4GroupA 1 2 igmpV2ReportBytes :=
  ⟨igmpReportableGroup_pos_classD, rfl, rfl, rfl, igmp2Encodes_pos_v2_report⟩

/-- Negative witness: IP TTL 64 (`≠ 1`) fails `Igmp2JoinReport` (RFC 2236 §2). -/
theorem igmp2JoinReport_neg_bad_ttl :
    ¬ Igmp2JoinReport v4GroupA v4GroupA 64 2 igmpV2ReportBytes := by
  intro h
  exact absurd h.2.2.1 (by decide)

/-- Negative witness: destination `224.0.0.2` (`≠ group`) fails `Igmp2JoinReport`. -/
theorem igmp2JoinReport_neg_wrong_dst :
    ¬ Igmp2JoinReport v4GroupA igmpAllRouters 1 2 igmpV2ReportBytes := by
  intro h
  exact absurd h.2.1 (by decide)

/-- Negative witness: never send a Join Report for `224.0.0.1` (RFC 2236 §6). -/
theorem igmp2JoinReport_neg_all_systems :
    ¬ Igmp2JoinReport igmpAllSystems igmpAllSystems 1 2 igmpV2ReportBytes := by
  intro h
  exact igmpReportableGroup_neg_all_systems h.1

/-! ### 10. `Igmp2LeaveMessage` (RFC 2236 §§2, 3, 6) -/

/-- Positive witness: Leave Group for `239.1.2.3` sent to `224.0.0.2` with
TTL 1 and protocol 2 satisfies `Igmp2LeaveMessage`. -/
theorem igmp2LeaveMessage_pos :
    Igmp2LeaveMessage v4GroupA igmpAllRouters 1 2 igmpLeaveBytes := by
  refine ⟨igmpReportableGroup_pos_classD, rfl, rfl, rfl,
    ⟨by decide, ?_, by decide, ?_, by intro _; decide⟩⟩
  · unfold Igmp2Valid
    rw [checksumVerifies_iff_fast]
    decide
  · rw [withChecksum_eq_fast]
    decide

/-- Negative witness: Leave Group addressed to `group` instead of `224.0.0.2`
fails `Igmp2LeaveMessage` (RFC 2236 §§3, 6). -/
theorem igmp2LeaveMessage_neg_wrong_dst :
    ¬ Igmp2LeaveMessage v4GroupA v4GroupA 1 2 igmpLeaveBytes := by
  intro h
  exact absurd h.2.1 (by decide)

/-- Negative witness: Leave Group for `224.0.0.1` fails `Igmp2LeaveMessage`. -/
theorem igmp2LeaveMessage_neg_all_systems :
    ¬ Igmp2LeaveMessage igmpAllSystems igmpAllRouters 1 2 igmpLeaveBytes := by
  intro h
  exact igmpReportableGroup_neg_all_systems h.1

/-- Positive witness: V2 Report for joined group `239.1.2.3` in response to a
General Query satisfies `Igmp2QueryResponse`. -/
theorem igmp2QueryResponse_pos_general :
    Igmp2QueryResponse (fun g => g = v4GroupA) igmpGenQueryMsg
      v4GroupA v4GroupA 1 2 igmpV2ReportBytes :=
  ⟨rfl, igmpReportableGroup_pos_classD, rfl, Or.inl rfl, rfl, rfl, rfl,
    igmp2Encodes_pos_v2_report⟩

/-- Positive witness: V2 Report for joined group `239.1.2.3` in response to a
Group-Specific Query for `239.1.2.3` satisfies `Igmp2QueryResponse`. -/
theorem igmp2QueryResponse_pos_group_specific :
    Igmp2QueryResponse (fun g => g = v4GroupA) igmpGroupQueryMsgA
      v4GroupA v4GroupA 1 2 igmpV2ReportBytes :=
  ⟨rfl, igmpReportableGroup_pos_classD, rfl, Or.inr rfl, rfl, rfl, rfl,
    igmp2Encodes_pos_v2_report⟩

/-- Negative witness: Group-Specific Query for `239.2.2.2` does not justify
responding for `239.1.2.3`. -/
theorem igmp2QueryResponse_neg_other_group_query :
    ¬ Igmp2QueryResponse (fun g => g = v4GroupA) igmpGroupQueryMsgB
      v4GroupA v4GroupA 1 2 igmpV2ReportBytes := by
  intro h
  rcases h.2.2.2.1 with h0 | heq
  · exact absurd h0 (by decide)
  · exact absurd heq (by decide)

/-- Negative witness: Non-Member ignores Queries (unjoined group fails
`Igmp2QueryResponse`, RFC 2236 §6). -/
theorem igmp2QueryResponse_neg_not_joined :
    ¬ Igmp2QueryResponse (fun _ => False) igmpGenQueryMsg
      v4GroupA v4GroupA 1 2 igmpV2ReportBytes := by
  intro h
  exact h.2.2.1

/-- Negative witness: never report `224.0.0.1` in response to a Query
(RFC 2236 §§3, 6). -/
theorem igmp2QueryResponse_neg_all_systems :
    ¬ Igmp2QueryResponse (fun _ => True) igmpGenQueryMsg
      igmpAllSystems igmpAllSystems 1 2 igmpV2ReportBytes := by
  intro h
  exact igmpReportableGroup_neg_all_systems h.2.1

/-! ## Part 2 Witnesses: MLDv2 (RFC 3810) -/

/-! ### 12. `Mld2RecordType` wire type recognition (RFC 3810 §5.2.12) -/

/-- Positive witness: all six RFC 3810 §5.2.12 Record Types roundtrip cleanly. -/
theorem mld2RecordType_pos_roundtrip :
    Mld2RecordType.ofWireType (Mld2RecordType.wireType .modeIsInclude) = some .modeIsInclude ∧
    Mld2RecordType.ofWireType (Mld2RecordType.wireType .modeIsExclude) = some .modeIsExclude ∧
    Mld2RecordType.ofWireType (Mld2RecordType.wireType .changeToInclude) = some .changeToInclude ∧
    Mld2RecordType.ofWireType (Mld2RecordType.wireType .changeToExclude) = some .changeToExclude ∧
    Mld2RecordType.ofWireType (Mld2RecordType.wireType .allowNewSources) = some .allowNewSources ∧
    Mld2RecordType.ofWireType (Mld2RecordType.wireType .blockOldSources) = some .blockOldSources := by
  decide

/-- Negative witness: unrecognized Record Types `0` and `7` return `none`
(silently ignored per RFC 3810 §5.2.12). -/
theorem mld2RecordType_neg_unrecognized :
    Mld2RecordType.ofWireType 0 = none ∧ Mld2RecordType.ofWireType 7 = none := by
  decide

/-! ### 13. `mldMaxResponseDelayMs` (RFC 3810 §5.1.3) -/

/-- Positive witness: linear range (`< 32768`) returns code directly, and
floating-point range (`≥ 32768`) evaluates `(mant | 0x1000) << (exp + 3)`. -/
theorem mldMaxResponseDelayMs_pos :
    mldMaxResponseDelayMs 10000 = 10000 ∧
    mldMaxResponseDelayMs 0x8000 = 32768 ∧
    mldMaxResponseDelayMs 0x9001 = 65552 := by
  decide

/-- Negative witness: floating-point code `0x9001` does not equal raw `0x9001`. -/
theorem mldMaxResponseDelayMs_neg_not_raw_when_high_bit :
    mldMaxResponseDelayMs 0x9001 ≠ 0x9001 := by
  decide

/-! ### 14. MLDv2 ICMPv6 pseudo-header checksum (RFC 3810 §§5.1.2, 5.2.2) -/

/-- Positive witness: valid MLDv2 Report verifies against its `(fe80::1, ff02::16)`
ICMPv6 pseudo-header. -/
theorem mld2Checksum_pos_valid :
    icmp6ChecksumVerifies v6LinkLocalHost mldAllMldv2Routers mldJoinReportBytes := by
  unfold icmp6ChecksumVerifies
  rw [checksumVerifies_iff_fast]
  decide

/-- Negative witness: changing the pseudo-header destination from `ff02::16` to
`ff02::1` invalidates the ICMPv6 checksum. -/
theorem mld2Checksum_neg_wrong_pseudo_dst :
    ¬ icmp6ChecksumVerifies v6LinkLocalHost mldAllNodes mldJoinReportBytes := by
  unfold icmp6ChecksumVerifies
  rw [checksumVerifies_iff_fast]
  decide

/-! ### 15. `Mld2QueryValid` (RFC 3810 §§5.1, 5.1.2, 5.1.10, 5.1.12) -/

/-- Positive witness: valid 28-octet MLDv2 General Query satisfies `Mld2QueryValid`. -/
theorem mld2QueryValid_pos_general :
    Mld2QueryValid v6LinkLocalRouter mldAllNodes mldGenQueryBytes := by
  unfold Mld2QueryValid icmp6ChecksumVerifies
  rw [checksumVerifies_iff_fast]
  decide

/-- Positive witness: valid 32-octet MLDv2 Query with 4 trailing octets covered
by the checksum satisfies `Mld2QueryValid` (RFC 3810 §5.1.12). -/
theorem mld2QueryValid_pos_trailing_octets :
    Mld2QueryValid v6LinkLocalRouter mldAllNodes mldGenQueryTrailingBytes := by
  unfold Mld2QueryValid icmp6ChecksumVerifies
  rw [checksumVerifies_iff_fast]
  decide

/-- Negative witness: truncated 27-octet packet fails `Mld2QueryValid`. -/
theorem mld2QueryValid_neg_truncated :
    ¬ Mld2QueryValid v6LinkLocalRouter mldAllNodes (mldGenQueryBytes.take 27) := by
  intro h
  exact absurd h.1 (by decide)

/-- Negative witness: 28-octet Query claiming `N = 1` source (needs 44 octets)
fails `Mld2QueryValid`. -/
theorem mld2QueryValid_neg_missing_sources :
    ¬ Mld2QueryValid v6LinkLocalRouter mldAllNodes mldQueryMissingSrcBytes := by
  intro h
  exact absurd h.2.2.2 (by decide)

/-- Negative witness: Type 143 (Report) fails `Mld2QueryValid` (requires Type 130). -/
theorem mld2QueryValid_neg_wrong_type :
    ¬ Mld2QueryValid v6LinkLocalHost mldAllMldv2Routers mldJoinReportBytes := by
  intro h
  exact absurd h.2.2.1 (by decide)

/-- Negative witness: corrupted checksum fails `Mld2QueryValid`. -/
theorem mld2QueryValid_neg_bad_checksum :
    ¬ Mld2QueryValid v6LinkLocalRouter mldAllNodes mldGenQueryBadCsum := by
  intro h
  have hc := h.2.1
  unfold icmp6ChecksumVerifies at hc
  rw [checksumVerifies_iff_fast] at hc
  exact absurd hc (by decide)

/-! ### 16. `Mld2QueryMeaning` (RFC 3810 §5.1) -/

/-- Positive witness: General Query decodes `maxRespCode = 10000`,
`multicastAddress = 0`, `numSources = 0`. -/
theorem mld2QueryMeaning_pos_general :
    Mld2QueryMeaning mldGenQueryBytes =
      some { maxRespCode := 10000#16, multicastAddress := 0#128, numSources := 0#16 } := by
  decide

/-- Negative witness: Type 143 packet decodes to `none` as a Query. -/
theorem mld2QueryMeaning_neg_wrong_type :
    Mld2QueryMeaning mldJoinReportBytes = none := by
  decide

/-- Negative witness: Query with `N = 1` and only 28 octets decodes to `none`. -/
theorem mld2QueryMeaning_neg_missing_sources :
    Mld2QueryMeaning mldQueryMissingSrcBytes = none := by
  decide

/-! ### 17. `Mld2ReportValid` (RFC 3810 §§5.2, 5.2.2, 5.2.11) -/

/-- Positive witness: valid 28-octet MLDv2 Report satisfies `Mld2ReportValid`. -/
theorem mld2ReportValid_pos :
    Mld2ReportValid v6LinkLocalHost mldAllMldv2Routers mldJoinReportBytes :=
  ⟨by decide, mld2Checksum_pos_valid, by decide⟩

/-- Negative witness: truncated 7-octet packet fails `Mld2ReportValid`. -/
theorem mld2ReportValid_neg_truncated :
    ¬ Mld2ReportValid v6LinkLocalHost mldAllMldv2Routers (mldJoinReportBytes.take 7) := by
  intro h
  exact absurd h.1 (by decide)

/-- Negative witness: Type 130 (Query) fails `Mld2ReportValid`. -/
theorem mld2ReportValid_neg_wrong_type :
    ¬ Mld2ReportValid v6LinkLocalRouter mldAllNodes mldGenQueryBytes := by
  intro h
  exact absurd h.2.2 (by decide)

/-- Negative witness: corrupted checksum fails `Mld2ReportValid`. -/
theorem mld2ReportValid_neg_bad_checksum :
    ¬ Mld2ReportValid v6LinkLocalHost mldAllMldv2Routers mldJoinReportBadCsum := by
  intro h
  have hc := h.2.1
  unfold icmp6ChecksumVerifies at hc
  rw [checksumVerifies_iff_fast] at hc
  exact absurd hc (by decide)

/-! ### 18. `Mld2SingleReportMeaning` (RFC 3810 §§5.2, 5.2.10, 5.2.12) -/

/-- Positive witness: valid 28-octet single-record Report decodes
`CHANGE_TO_EXCLUDE_MODE` for `ff02::1234`. -/
theorem mld2SingleReportMeaning_pos :
    Mld2SingleReportMeaning mldJoinReportBytes =
      some { recordType := .changeToExclude, multicastAddress := v6GroupA } := by
  decide

/-- Positive witness: received 32-octet Report with `Aux Data Len = 1` ignores
auxiliary data and decodes the record (RFC 3810 §5.2.10). -/
theorem mld2SingleReportMeaning_pos_ignores_aux :
    Mld2SingleReportMeaning mldReportWithAuxBytes =
      some { recordType := .changeToExclude, multicastAddress := v6GroupA } := by
  decide

/-- Negative witness: Report with `Nr of Mcast Address Records = 0` decodes to `none`. -/
theorem mld2SingleReportMeaning_neg_zero_records :
    Mld2SingleReportMeaning mldReportZeroRecsBytes = none := by
  decide

/-- Negative witness: Report with unrecognized Record Type `9` decodes to `none`
(RFC 3810 §5.2.12). -/
theorem mld2SingleReportMeaning_neg_unknown_record_type :
    Mld2SingleReportMeaning mldReportUnknownRecTypeBytes = none := by
  decide

/-- Negative witness: Report declaring `Aux Data Len = 1` without the 4 aux
octets decodes to `none`. -/
theorem mld2SingleReportMeaning_neg_truncated_aux :
    Mld2SingleReportMeaning mldReportTruncAuxBytes = none := by
  decide

/-! ### 19. `Mld2SingleReportEncodes` (RFC 3810 §§5.2.1, 5.2.2, 5.2.10, 5.2.11) -/

/-- Positive witness: exact 28-octet `CHANGE_TO_EXCLUDE_MODE` Report satisfies
`Mld2SingleReportEncodes`. -/
theorem mld2SingleReportEncodes_pos_join :
    Mld2SingleReportEncodes v6LinkLocalHost mldAllMldv2Routers
      { recordType := .changeToExclude, multicastAddress := v6GroupA }
      mldJoinReportBytes := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, mld2Checksum_pos_valid, ?_⟩
  rw [withChecksum_eq_fast]
  decide

/-- Negative witness: nonzero Reserved byte fails `Mld2SingleReportEncodes`
(RFC 3810 §5.2.1). -/
theorem mld2SingleReportEncodes_neg_nonzero_reserved :
    ¬ Mld2SingleReportEncodes v6LinkLocalHost mldAllMldv2Routers
      { recordType := .changeToExclude, multicastAddress := v6GroupA }
      mldReportNonzeroResvBytes := by
  intro h
  exact absurd h.2.2.1 (by decide)

/-- Negative witness: nonzero `Aux Data Len` fails `Mld2SingleReportEncodes`
(RFC 3810 §5.2.10: MUST set Aux Data Len to zero on transmit). -/
theorem mld2SingleReportEncodes_neg_nonzero_aux :
    ¬ Mld2SingleReportEncodes v6LinkLocalHost mldAllMldv2Routers
      { recordType := .changeToExclude, multicastAddress := v6GroupA }
      mldReportTruncAuxBytes := by
  intro h
  exact absurd h.2.2.2.2.2.2.1 (by decide)

/-- Negative witness: wrong pseudo-header destination fails
`Mld2SingleReportEncodes` (RFC 3810 §5.2.2). -/
theorem mld2SingleReportEncodes_neg_wrong_dst_checksum :
    ¬ Mld2SingleReportEncodes v6LinkLocalHost mldAllNodes
      { recordType := .changeToExclude, multicastAddress := v6GroupA }
      mldJoinReportBytes := by
  intro h
  exact mld2Checksum_neg_wrong_pseudo_dst h.2.2.2.2.2.2.2.2.2.1

/-! ### 20. `mldReportableGroup` (RFC 3810 §6) -/

/-- Positive witness: `ff02::1234` (link-local scope 2, not `ff02::1`) and
`ff0e::1` (global scope 14) are reportable IPv6 multicast groups. -/
theorem mldReportableGroup_pos :
    mldReportableGroup v6GroupA ∧ mldReportableGroup v6GroupB := by
  unfold mldReportableGroup v6IsMulticast v6MulticastScope mldAllNodes v6GroupA v6GroupB
  decide

/-- Negative witness: `ff02::1` (`mldAllNodes`) is NOT reportable (RFC 3810 §6). -/
theorem mldReportableGroup_neg_all_nodes :
    ¬ mldReportableGroup mldAllNodes := by
  intro h
  exact h.2.1 rfl

/-- Negative witness: scope-0 reserved multicast `ff00::1` is NOT reportable. -/
theorem mldReportableGroup_neg_scope0 :
    ¬ mldReportableGroup v6Scope0Group := by
  unfold mldReportableGroup v6MulticastScope v6Scope0Group
  decide

/-- Negative witness: scope-1 interface-local multicast `ff01::1` is NOT reportable. -/
theorem mldReportableGroup_neg_scope1 :
    ¬ mldReportableGroup v6Scope1Group := by
  unfold mldReportableGroup v6MulticastScope v6Scope1Group
  decide

/-- Negative witness: global unicast `2001:db8::1` is NOT reportable. -/
theorem mldReportableGroup_neg_unicast :
    ¬ mldReportableGroup v6GlobalUnicast := by
  unfold mldReportableGroup v6IsMulticast v6GlobalUnicast
  decide

/-! ### 21. `Mld2HostFilter` (RFC 3810 §6) -/

/-- Positive witness: `ff02::1` is permanently accepted even with empty memberships. -/
theorem mld2HostFilter_pos_all_nodes :
    Mld2HostFilter (fun _ => False) mldAllNodes :=
  Or.inl rfl

/-- Positive witness: joined IPv6 multicast group `ff02::1234` is accepted. -/
theorem mld2HostFilter_pos_joined_group :
    Mld2HostFilter (fun g => g = v6GroupA) v6GroupA :=
  Or.inr ⟨mldReportableGroup_pos.1.1, rfl⟩

/-- Negative witness: unjoined IPv6 multicast group `ff0e::1` is rejected. -/
theorem mld2HostFilter_neg_unjoined_group :
    ¬ Mld2HostFilter (fun g => g = v6GroupA) v6GroupB := by
  rintro (h | ⟨_, h⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- Negative witness: unicast `2001:db8::1` is rejected even if in `joined`. -/
theorem mld2HostFilter_neg_unicast :
    ¬ Mld2HostFilter (fun _ => True) v6GlobalUnicast := by
  rintro (h | ⟨hm, _⟩)
  · exact absurd h (by decide)
  · exact absurd hm (by unfold v6IsMulticast v6GlobalUnicast; decide)

/-! ### 22. `mldValidReportSource` (RFC 3810 §5.2.13) -/

/-- Positive witness: link-local `fe80::1` and unspecified `::` are both valid
MLDv2 Report source addresses (RFC 3810 §5.2.13). -/
theorem mldValidReportSource_pos :
    mldValidReportSource v6LinkLocalHost ∧ mldValidReportSource 0#128 := by
  unfold mldValidReportSource v6IsLinkLocal v6LinkLocalHost
  decide

/-- Negative witness: global unicast `2001:db8::1` is NOT a valid MLDv2 Report
source address (RFC 3810 §5.2.13). -/
theorem mldValidReportSource_neg_global_unicast :
    ¬ mldValidReportSource v6GlobalUnicast := by
  unfold mldValidReportSource v6IsLinkLocal v6GlobalUnicast
  decide

/-! ### 23. `Mld2JoinTransition` and `Mld2LeaveTransition` (RFC 3810 §§3, 6) -/

/-- Positive witness: joining `ff02::1234` transitions `{}` to `{ff02::1234}`. -/
theorem mld2JoinTransition_pos :
    Mld2JoinTransition (fun _ => False) (fun g => g = v6GroupA) v6GroupA := by
  refine ⟨mldReportableGroup_pos.1, fun a => ?_⟩
  simp

/-- Negative witness: `ff02::1` fails `Mld2JoinTransition` (permanently enabled,
no MLD state-change report). -/
theorem mld2JoinTransition_neg_all_nodes :
    ¬ Mld2JoinTransition (fun _ => False) (fun g => g = mldAllNodes) mldAllNodes := by
  intro h
  exact mldReportableGroup_neg_all_nodes h.1

/-- Negative witness: scope-1 `ff01::1` fails `Mld2JoinTransition` (RFC 3810 §6). -/
theorem mld2JoinTransition_neg_scope1 :
    ¬ Mld2JoinTransition (fun _ => False) (fun g => g = v6Scope1Group) v6Scope1Group := by
  intro h
  exact mldReportableGroup_neg_scope1 h.1

/-- Positive witness: leaving `ff02::1234` transitions `{ff02::1234, ff0e::1}`
to `{ff0e::1}` without disturbing `ff0e::1`. -/
theorem mld2LeaveTransition_pos :
    Mld2LeaveTransition
      (fun g => g = v6GroupA ∨ g = v6GroupB)
      (fun g => g = v6GroupB)
      v6GroupA := by
  refine ⟨mldReportableGroup_pos.1, fun a => ?_⟩
  constructor
  · intro ha
    refine ⟨Or.inr ha, ?_⟩
    rw [ha]
    decide
  · rintro ⟨ha | hb, hne⟩
    · exact absurd ha hne
    · exact hb

/-- Negative witness: `ff02::1` cannot be left (RFC 3810 §6). -/
theorem mld2LeaveTransition_neg_all_nodes :
    ¬ Mld2LeaveTransition (fun g => g = mldAllNodes) (fun _ => False) mldAllNodes := by
  intro h
  exact mldReportableGroup_neg_all_nodes h.1

/-- Negative witness: leave transition fails if the left group remains in `joined'`. -/
theorem mld2LeaveTransition_neg_not_removed :
    ¬ Mld2LeaveTransition (fun g => g = v6GroupA) (fun g => g = v6GroupA) v6GroupA := by
  intro h
  have := (h.2 v6GroupA).mp rfl
  exact this.2 rfl

/-! ### 24. `Mld2JoinReport` (RFC 3810 §§3, 5, 5.2.13, 5.2.14, 6.1) -/

/-- Positive witness: `CHANGE_TO_EXCLUDE_MODE` Report for `ff02::1234` from
`fe80::1` to `ff02::16`, Hop Limit 1, NH 58 satisfies `Mld2JoinReport`. -/
theorem mld2JoinReport_pos_link_local :
    Mld2JoinReport v6LinkLocalHost mldAllMldv2Routers v6GroupA 1 58 mldJoinReportBytes :=
  ⟨mldReportableGroup_pos.1, mldValidReportSource_pos.1, rfl, rfl, rfl,
    mld2SingleReportEncodes_pos_join⟩

/-- Positive witness: `CHANGE_TO_EXCLUDE_MODE` Report from unspecified `::`
(before link-local acquisition, RFC 3810 §5.2.13) satisfies `Mld2JoinReport`. -/
theorem mld2JoinReport_pos_unspecified_src :
    Mld2JoinReport 0#128 mldAllMldv2Routers v6GroupA 1 58 mldJoinReportUnspecBytes := by
  refine ⟨mldReportableGroup_pos.1, mldValidReportSource_pos.2, rfl, rfl, rfl,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, ?_, ?_⟩⟩
  · unfold icmp6ChecksumVerifies
    rw [checksumVerifies_iff_fast]
    decide
  · rw [withChecksum_eq_fast]
    decide

/-- Negative witness: wrong destination (`ff02::1` instead of `ff02::16`) fails
`Mld2JoinReport` (RFC 3810 §5.2.14). -/
theorem mld2JoinReport_neg_wrong_dst :
    ¬ Mld2JoinReport v6LinkLocalHost mldAllNodes v6GroupA 1 58 mldJoinReportBytes := by
  intro h
  exact absurd h.2.2.1 (by decide)

/-- Negative witness: Hop Limit 64 (`≠ 1`) fails `Mld2JoinReport` (RFC 3810 §5). -/
theorem mld2JoinReport_neg_bad_hop_limit :
    ¬ Mld2JoinReport v6LinkLocalHost mldAllMldv2Routers v6GroupA 64 58 mldJoinReportBytes := by
  intro h
  exact absurd h.2.2.2.1 (by decide)

/-- Negative witness: global unicast source (`2001:db8::1`) fails
`Mld2JoinReport` (RFC 3810 §5.2.13). -/
theorem mld2JoinReport_neg_global_src :
    ¬ Mld2JoinReport v6GlobalUnicast mldAllMldv2Routers v6GroupA 1 58 mldJoinReportBytes := by
  intro h
  exact mldValidReportSource_neg_global_unicast h.2.1

/-- Negative witness: reporting `ff02::1` fails `Mld2JoinReport` (RFC 3810 §6). -/
theorem mld2JoinReport_neg_all_nodes :
    ¬ Mld2JoinReport v6LinkLocalHost mldAllMldv2Routers mldAllNodes 1 58 mldJoinReportBytes := by
  intro h
  exact mldReportableGroup_neg_all_nodes h.1

/-! ### 25. `Mld2LeaveReport` (RFC 3810 §§3, 6.1) -/

/-- Positive witness: `CHANGE_TO_INCLUDE_MODE` Report for `ff02::1234` from
`fe80::1` to `ff02::16`, Hop Limit 1, NH 58 satisfies `Mld2LeaveReport`. -/
theorem mld2LeaveReport_pos :
    Mld2LeaveReport v6LinkLocalHost mldAllMldv2Routers v6GroupA 1 58 mldLeaveReportBytes := by
  refine ⟨mldReportableGroup_pos.1, mldValidReportSource_pos.1, rfl, rfl, rfl,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, ?_, ?_⟩⟩
  · unfold icmp6ChecksumVerifies
    rw [checksumVerifies_iff_fast]
    decide
  · rw [withChecksum_eq_fast]
    decide

/-- Negative witness: sending a `CHANGE_TO_EXCLUDE_MODE` wire report fails
`Mld2LeaveReport` (requires `CHANGE_TO_INCLUDE_MODE`, RFC 3810 §6.1). -/
theorem mld2LeaveReport_neg_wrong_record_type :
    ¬ Mld2LeaveReport v6LinkLocalHost mldAllMldv2Routers v6GroupA 1 58 mldJoinReportBytes := by
  intro h
  exact absurd h.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Negative witness: leaving scope-1 group `ff01::1` fails `Mld2LeaveReport`. -/
theorem mld2LeaveReport_neg_scope1 :
    ¬ Mld2LeaveReport v6LinkLocalHost mldAllMldv2Routers v6Scope1Group 1 58 mldLeaveReportBytes := by
  intro h
  exact mldReportableGroup_neg_scope1 h.1

theorem mld2SingleReportEncodes_pos_modeIsExclude :
    Mld2SingleReportEncodes v6LinkLocalHost mldAllMldv2Routers
      { recordType := .modeIsExclude, multicastAddress := v6GroupA }
      mldQueryRespBytes := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_⟩
  · unfold icmp6ChecksumVerifies
    rw [checksumVerifies_iff_fast]
    decide
  · rw [withChecksum_eq_fast]
    decide

/-- Positive witness: `MODE_IS_EXCLUDE` response for joined `ff02::1234` to a
valid General Query from `fe80::2` with Hop Limit 1 satisfies `Mld2QueryResponse`. -/
theorem mld2QueryResponse_pos_general :
    Mld2QueryResponse (fun g => g = v6GroupA)
      v6LinkLocalRouter 1 mldGenQueryMsg
      v6LinkLocalHost mldAllMldv2Routers v6GroupA 1 58 mldQueryRespBytes :=
  ⟨by unfold v6IsLinkLocal v6LinkLocalRouter; decide, rfl,
    mldReportableGroup_pos.1, rfl, Or.inl ⟨rfl, rfl⟩,
    mldValidReportSource_pos.1, rfl, rfl, rfl,
    mld2SingleReportEncodes_pos_modeIsExclude⟩

/-- Positive witness: `MODE_IS_EXCLUDE` response to a Multicast Address Specific
Query for `ff02::1234` satisfies `Mld2QueryResponse`. -/
theorem mld2QueryResponse_pos_masq :
    Mld2QueryResponse (fun g => g = v6GroupA)
      v6LinkLocalRouter 1 mldMasqMsgA
      v6LinkLocalHost mldAllMldv2Routers v6GroupA 1 58 mldQueryRespBytes :=
  ⟨by unfold v6IsLinkLocal v6LinkLocalRouter; decide, rfl,
    mldReportableGroup_pos.1, rfl, Or.inr rfl,
    mldValidReportSource_pos.1, rfl, rfl, rfl,
    mld2SingleReportEncodes_pos_modeIsExclude⟩

/-- Negative witness: Query from non-link-local source `2001:db8::1` MUST be
discarded (RFC 3810 §§5.1.14, 6.2). -/
theorem mld2QueryResponse_neg_non_link_local_query_src :
    ¬ Mld2QueryResponse (fun g => g = v6GroupA)
      v6GlobalUnicast 1 mldGenQueryMsg
      v6LinkLocalHost mldAllMldv2Routers v6GroupA 1 58 mldQueryRespBytes := by
  intro h
  exact absurd h.1 (by unfold v6IsLinkLocal v6GlobalUnicast; decide)

/-- Negative witness: Query from unspecified source `::` MUST be discarded
(RFC 3810 §5.1.14). -/
theorem mld2QueryResponse_neg_unspec_query_src :
    ¬ Mld2QueryResponse (fun g => g = v6GroupA)
      0#128 1 mldGenQueryMsg
      v6LinkLocalHost mldAllMldv2Routers v6GroupA 1 58 mldQueryRespBytes := by
  intro h
  exact absurd h.1 (by unfold v6IsLinkLocal; decide)

/-- Negative witness: Query with Hop Limit 2 (`≠ 1`) MUST be dropped
(RFC 3810 §6.2). -/
theorem mld2QueryResponse_neg_bad_query_hop_limit :
    ¬ Mld2QueryResponse (fun g => g = v6GroupA)
      v6LinkLocalRouter 2 mldGenQueryMsg
      v6LinkLocalHost mldAllMldv2Routers v6GroupA 1 58 mldQueryRespBytes := by
  intro h
  exact absurd h.2.1 (by decide)

/-- Negative witness: malformed General Query (`multicastAddress = ::` with
`numSources = 1`) fails `Mld2QueryResponse` (RFC 3810 §5.1.13). -/
theorem mld2QueryResponse_neg_malformed_general_query :
    ¬ Mld2QueryResponse (fun g => g = v6GroupA)
      v6LinkLocalRouter 1 mldMalformedGenQueryMsg
      v6LinkLocalHost mldAllMldv2Routers v6GroupA 1 58 mldQueryRespBytes := by
  intro h
  rcases h.2.2.2.2.1 with ⟨_, hns⟩ | haddr
  · exact absurd hns (by decide)
  · exact absurd haddr (by decide)

/-- Negative witness: unjoined group does not respond to a Query. -/
theorem mld2QueryResponse_neg_not_joined :
    ¬ Mld2QueryResponse (fun _ => False)
      v6LinkLocalRouter 1 mldGenQueryMsg
      v6LinkLocalHost mldAllMldv2Routers v6GroupA 1 58 mldQueryRespBytes := by
  intro h
  exact h.2.2.2.1

/-- Negative witness: never send a Query response for `ff02::1` (RFC 3810 §6). -/
theorem mld2QueryResponse_neg_all_nodes :
    ¬ Mld2QueryResponse (fun _ => True)
      v6LinkLocalRouter 1 mldGenQueryMsg
      v6LinkLocalHost mldAllMldv2Routers mldAllNodes 1 58 mldQueryRespBytes := by
  intro h
  exact mldReportableGroup_neg_all_nodes h.2.2.1

end MulticastWitnesses
end FictionetSpec.Ip

end
