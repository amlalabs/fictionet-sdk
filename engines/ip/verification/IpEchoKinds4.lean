import IpEchoOptions

namespace IpSpec.Interface

open FictionetSpec.Ip

def optionBytesMeaning4 (bytes : List UInt8) : Ipv4Option :=
  decodeIpv4Option (.tlv (byteAt bytes 0) (byteAt bytes 1) (bytes.drop 2))

theorem echo_option_kind4 (bytes : List UInt8)
    (kind : byteAt bytes 0 = 131 ∨ byteAt bytes 0 = 137 ∨
      byteAt bytes 0 = 7 ∨ byteAt bytes 0 = 68) :
    (optionBytesMeaning4 bytes).onceKind = some (byteAt bytes 0) ∧
    ((optionBytesMeaning4 bytes).isSourceRoute = true ↔
      byteAt bytes 0 = 131 ∨ byteAt bytes 0 = 137) ∧
    (match optionBytesMeaning4 bytes with
      | .security .. => False
      | .other 130 _ => False
      | _ => True) := by
  rcases kind with loose | strict | record | timestamp
  all_goals simp [optionBytesMeaning4, decodeIpv4Option, Ipv4Option.onceKind,
    Ipv4Option.isSourceRoute, *]

theorem echo_option_apart4 (first second : List UInt8)
    (firstKind : byteAt first 0 = 131 ∨ byteAt first 0 = 137 ∨
      byteAt first 0 = 7 ∨ byteAt first 0 = 68)
    (secondKind : byteAt second 0 = 131 ∨ byteAt second 0 = 137 ∨
      byteAt second 0 = 7 ∨ byteAt second 0 = 68)
    (different : byteAt first 0 ≠ byteAt second 0)
    (sources : ¬ ((byteAt first 0 = 131 ∨ byteAt first 0 = 137) ∧
      (byteAt second 0 = 131 ∨ byteAt second 0 = 137))) :
    SenderApart (optionBytesMeaning4 first) (optionBytesMeaning4 second) := by
  obtain ⟨firstOnce, firstSource, _⟩ := echo_option_kind4 first firstKind
  obtain ⟨secondOnce, secondSource, _⟩ := echo_option_kind4 second secondKind
  refine ⟨?_, ?_⟩
  · intro kind chosen same
    rw [firstOnce] at chosen
    rw [secondOnce] at same
    exact different ((Option.some.inj chosen).trans (Option.some.inj same).symm)
  · rintro ⟨firstIsSource, secondIsSource⟩
    exact sources ⟨firstSource.mp firstIsSource, secondSource.mp secondIsSource⟩

theorem single_option_list_pairwise4 (options : List (List UInt8)) (short : options.length ≤ 1) :
    (options.map optionBytesMeaning4).Pairwise SenderApart := by
  apply List.pairwise_iff_getElem.mpr
  intro i j firstBound secondBound ordered
  simp only [List.length_map] at firstBound secondBound
  omega

/-- Echo retains at most one reversed source route, one Record Route and one
Timestamp. Their separate option kinds satisfy both sender multiplicity rules. -/
theorem echo_option_lists_pairwise4 (source record timestamp : List (List UInt8))
    (sourceCount : source.length ≤ 1) (recordCount : record.length ≤ 1)
    (timestampCount : timestamp.length ≤ 1)
    (sourceKind : ∀ bytes ∈ source, byteAt bytes 0 = 131 ∨ byteAt bytes 0 = 137)
    (recordKind : ∀ bytes ∈ record, byteAt bytes 0 = 7)
    (timestampKind : ∀ bytes ∈ timestamp, byteAt bytes 0 = 68) :
    ((source ++ record ++ timestamp).map optionBytesMeaning4).Pairwise SenderApart := by
  have sourceRecord : ∀ first ∈ source, ∀ second ∈ record,
      SenderApart (optionBytesMeaning4 first) (optionBytesMeaning4 second) := by
    intro first firstMember second secondMember
    have firstType := sourceKind first firstMember
    have secondType := recordKind second secondMember
    apply echo_option_apart4 first second (by tauto) (by tauto)
    · omega
    · omega
  have sourceTimestamp : ∀ first ∈ source, ∀ second ∈ timestamp,
      SenderApart (optionBytesMeaning4 first) (optionBytesMeaning4 second) := by
    intro first firstMember second secondMember
    have firstType := sourceKind first firstMember
    have secondType := timestampKind second secondMember
    apply echo_option_apart4 first second (by tauto) (by tauto)
    · omega
    · omega
  have recordTimestamp : ∀ first ∈ record, ∀ second ∈ timestamp,
      SenderApart (optionBytesMeaning4 first) (optionBytesMeaning4 second) := by
    intro first firstMember second secondMember
    have firstType := recordKind first firstMember
    have secondType := timestampKind second secondMember
    apply echo_option_apart4 first second (by tauto) (by tauto)
    · omega
    · omega
  simp only [List.map_append, List.pairwise_append]
  refine ⟨⟨single_option_list_pairwise4 source sourceCount,
    single_option_list_pairwise4 record recordCount, ?_⟩,
    single_option_list_pairwise4 timestamp timestampCount, ?_⟩
  · simpa only [List.forall_mem_map] using sourceRecord
  · intro first firstMember second secondMember
    rcases List.mem_append.mp firstMember with sourceMember | recordMember
    · obtain ⟨a, member, rfl⟩ := List.mem_map.mp sourceMember
      obtain ⟨b, memberB, rfl⟩ := List.mem_map.mp secondMember
      exact sourceTimestamp a member b memberB
    · obtain ⟨a, member, rfl⟩ := List.mem_map.mp recordMember
      obtain ⟨b, memberB, rfl⟩ := List.mem_map.mp secondMember
      exact recordTimestamp a member b memberB

theorem echo_option_lists_no_security4 (source record timestamp : List (List UInt8))
    (sourceKind : ∀ bytes ∈ source, byteAt bytes 0 = 131 ∨ byteAt bytes 0 = 137)
    (recordKind : ∀ bytes ∈ record, byteAt bytes 0 = 7)
    (timestampKind : ∀ bytes ∈ timestamp, byteAt bytes 0 = 68) :
    ∀ option ∈ (source ++ record ++ timestamp).map optionBytesMeaning4,
      match option with
      | .security .. => False
      | .other 130 _ => False
      | _ => True := by
  intro option member
  obtain ⟨bytes, among, rfl⟩ := List.mem_map.mp member
  have kind : byteAt bytes 0 = 131 ∨ byteAt bytes 0 = 137 ∨
      byteAt bytes 0 = 7 ∨ byteAt bytes 0 = 68 := by
    rcases List.mem_append.mp among with earlier | timestampMember
    · rcases List.mem_append.mp earlier with sourceMember | recordMember
      · rcases sourceKind bytes sourceMember with loose | strict
        · exact Or.inl loose
        · exact Or.inr (Or.inl strict)
      · exact Or.inr (Or.inr (Or.inl (recordKind bytes recordMember)))
    · exact Or.inr (Or.inr (Or.inr (timestampKind bytes timestampMember)))
  exact (echo_option_kind4 bytes kind).2.2

theorem echo_no_security_of_kind4 (option : Ipv4Option)
    (kind : ∃ k, k ∈ [131, 137, 7, 68] ∧ option.onceKind = some k) :
    match option with
    | .security .. => False
    | .other 130 _ => False
    | _ => True := by
  obtain ⟨k, member, chosen⟩ := kind
  cases option <;> simp_all [Ipv4Option.onceKind]
  change some 130 = some k at chosen
  have same := Option.some.inj chosen
  rw [← same] at member
  simp at member

#print axioms echo_option_lists_pairwise4
#print axioms echo_option_lists_no_security4

end IpSpec.Interface
