import IpEchoAssembly4
import IpEchoEncoded
import IpEchoSenderOptions
import IpEchoKinds4

namespace IpSpec.Interface

open FictionetSpec.Ip

theorem returnRouteBytes4_chunks (source : List UInt8) (sourceLength : source.length = 4)
    (kind : UInt8) (recorded : List (BitVec 32)) (kindValue : kind.toNat = 131 ∨ kind.toNat = 137)
    (small : (returnRouteBytes4 source kind recorded).2.flatten.length ≤ 40) :
    (returnRouteBytes4 source kind recorded).2.length ≤ 1 ∧
      ∀ bytes ∈ (returnRouteBytes4 source kind recorded).2,
        SenderChunk bytes ∧ (byteAt bytes 0 = 131 ∨ byteAt bytes 0 = 137) := by
  obtain ⟨dst, route, _, _, options⟩ := return_route_bytes_sound source sourceLength kind recorded
  change (returnRouteBytes4 source kind recorded).2 = [routeChunk kind route] at options
  rw [options] at small ⊢
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at small
  refine ⟨by simp, ?_⟩
  intro bytes member
  have same : bytes = routeChunk kind route := by simpa using member
  subst bytes
  refine ⟨routeChunk_sender kind route kindValue small, ?_⟩
  simpa only [routeChunk, byteAt, List.getElem?_append, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.zero_lt_succ, ite_true, List.getElem?_cons_zero,
    Option.map_some, Option.getD_some] using kindValue

theorem returnRoute4_chunks (c : Control) (sourceLength : c.source.length = 4)
    (small : (returnRoute4 c).2.flatten.length ≤ 40) :
    (returnRoute4 c).2.length ≤ 1 ∧ ∀ bytes ∈ (returnRoute4 c).2,
      SenderChunk bytes ∧ (byteAt bytes 0 = 131 ∨ byteAt bytes 0 = 137) := by
  cases found : (options4 c.header).find? sourceRoute with
  | none => simp [returnRoute4, found]
  | some option =>
    cases decoded : decodeIpv4Option
        (.tlv (byteAt option 0) (byteAt option 1) (option.drop 2)) <;>
      simp only [returnRoute4, found, decoded] at small ⊢
    all_goals try simp
    all_goals exact returnRouteBytes4_chunks c.source sourceLength _ _ (by decide) small

def echoRecordChunks (s : Machine) (c : Control) (source : List UInt8) : List (List UInt8) :=
  ((options4 c.header).find? (fun option => byteAt option 0 == 7)).toList.map
    (fun option => if byteAt option 0 = 7 then reflectOption4 s.now source option else option)

def echoTimestampChunks (s : Machine) (c : Control) (source : List UInt8) : List (List UInt8) :=
  ((options4 c.header).find? (fun option => byteAt option 0 == 68)).toList.map
    (fun option => if byteAt option 0 = 7 then reflectOption4 s.now source option else option)

theorem echoOptions4_chunks (s : Machine) (c : Control) (source : List UInt8) :
    echoOptions4 s c source =
      ((returnRoute4 c).2 ++ echoRecordChunks s c source ++ echoTimestampChunks s c source).flatten := by
  simp [echoOptions4, echoRecordChunks, echoTimestampChunks, List.map_append, List.append_assoc]

theorem echo_selected_chunk (s : Machine) (c : Control) (source header : List UInt8)
    (receivedAt : Nat) (sourceLength : source.length = 4) (long : 20 ≤ header.length)
    (exactHeader : header.length = v4Ihl header * 4)
    (accepted : optionFault header.length (header.drop 20) 20 = none)
    (context : c.header = stampHeader4 receivedAt (some source) header)
    (kind : Nat) (supported : kind = 7 ∨ kind = 68)
    (bytes : List UInt8) (selected : (options4 c.header).find? (fun o => byteAt o 0 == kind) = some bytes) :
    let out := if byteAt bytes 0 = 7 then reflectOption4 s.now source bytes else bytes
    SenderChunk out ∧ byteAt out 0 = kind := by
  have kindValue : byteAt bytes 0 = kind := by simpa using List.find?_some selected
  have member := List.mem_of_find?_eq_some selected
  rw [context] at member
  have kinds : byteAt bytes 0 = 7 ∨ byteAt bytes 0 = 68 := by omega
  obtain ⟨size, first, lengthField, clear⟩ := stamped_echo_option_sender receivedAt s.now
    source header bytes sourceLength long exactHeader accepted member kinds
  dsimp only
  have firstKind := first.trans kindValue
  refine ⟨⟨size, ?_, ?_, lengthField, clear⟩, firstKind⟩ <;> omega

theorem echo_selected_chunks (s : Machine) (c : Control) (source header : List UInt8)
    (receivedAt : Nat) (sourceLength : source.length = 4) (long : 20 ≤ header.length)
    (exactHeader : header.length = v4Ihl header * 4)
    (accepted : optionFault header.length (header.drop 20) 20 = none)
    (context : c.header = stampHeader4 receivedAt (some source) header)
    (kind : Nat) (supported : kind = 7 ∨ kind = 68) :
    ∀ out ∈ ((options4 c.header).find? (fun o => byteAt o 0 == kind)).toList.map
      (fun option => if byteAt option 0 = 7 then reflectOption4 s.now source option else option),
      SenderChunk out ∧ byteAt out 0 = kind := by
  cases found : (options4 c.header).find? (fun o => byteAt o 0 == kind) with
  | none => simp
  | some option =>
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq]
    exact echo_selected_chunk s c source header receivedAt sourceLength long exactHeader
      accepted context kind supported option found

theorem echo_chunk_validity (s : Machine) (c : Control) (source header : List UInt8)
    (receivedAt : Nat) (sourceLength : source.length = 4) (peerLength : c.source.length = 4)
    (long : 20 ≤ header.length) (exactHeader : header.length = v4Ihl header * 4)
    (accepted : optionFault header.length (header.drop 20) 20 = none)
    (context : c.header = stampHeader4 receivedAt (some source) header) :
    (returnRoute4 c).2.length ≤ 1 ∧
      (∀ bytes ∈ (returnRoute4 c).2, SenderChunk bytes ∧
        (byteAt bytes 0 = 131 ∨ byteAt bytes 0 = 137)) ∧
      (echoRecordChunks s c source).length ≤ 1 ∧
      (∀ bytes ∈ echoRecordChunks s c source, SenderChunk bytes ∧ byteAt bytes 0 = 7) ∧
      (echoTimestampChunks s c source).length ≤ 1 ∧
      (∀ bytes ∈ echoTimestampChunks s c source, SenderChunk bytes ∧ byteAt bytes 0 = 68) := by
  have short := echoOptions4_received_budget s c source header receivedAt sourceLength long exactHeader
    accepted context
  rw [echoOptions4_chunks] at short
  simp only [List.flatten_append, List.length_append] at short
  have source := returnRoute4_chunks c peerLength (by omega)
  refine ⟨source.1, source.2, ?_, ?_, ?_, ?_⟩
  · simp [echoRecordChunks, Option.length_toList_le]
  · exact echo_selected_chunks s c _ _ receivedAt sourceLength long exactHeader accepted context 7
      (Or.inl rfl)
  · simp [echoTimestampChunks, Option.length_toList_le]
  · exact echo_selected_chunks s c _ _ receivedAt sourceLength long exactHeader accepted context 68
      (Or.inr rfl)

theorem echo_options_sender_valid (s : Machine) (c : Control) (source header : List UInt8)
    (receivedAt : Nat) (sourceLength : source.length = 4) (peerLength : c.source.length = 4)
    (long : 20 ≤ header.length) (exactHeader : header.length = v4Ihl header * 4)
    (accepted : optionFault header.length (header.drop 20) 20 = none)
    (context : c.header = stampHeader4 receivedAt (some source) header) (padding : Nat) :
    ∀ error, ¬ Ipv4OptionsError (echoOptions4 s c source ++ List.replicate padding 0) error true := by
  obtain ⟨sourceCount, sourceGood, recordCount, recordGood, timestampCount, timestampGood⟩ :=
    echo_chunk_validity s c source header receivedAt sourceLength peerLength long exactHeader
      accepted context
  obtain ⟨sourceCount, sourceGood, recordCount, recordGood, timestampCount, timestampGood⟩ :=
    echo_chunk_validity s c source header receivedAt sourceLength peerLength long exactHeader
      accepted context
  rw [echoOptions4_chunks]
  apply chunks_sender_valid
  · intro bytes member
    rcases List.mem_append.mp member with earlier | timestampMember
    · rcases List.mem_append.mp earlier with sourceMember | recordMember
      · exact (sourceGood bytes sourceMember).1
      · exact (recordGood bytes recordMember).1
    · exact (timestampGood bytes timestampMember).1
  · exact echo_option_lists_pairwise4 _ _ _ sourceCount recordCount timestampCount
      (fun bytes member => (sourceGood bytes member).2)
      (fun bytes member => (recordGood bytes member).2)
      (fun bytes member => (timestampGood bytes member).2)

#print axioms echo_options_sender_valid
theorem padded_stamp_routes (now : Nat) (source area : List UInt8) (sourceLength : source.length = 4)
    (padding : Nat) (validArea : ∀ error, ¬ Ipv4OptionsError area error true)
    (validPadded : ∀ error, ¬ Ipv4OptionsError (area ++ List.replicate padding 0) error true) :
    framedSourceRoutes 20
      (stampArea now (some source) true area.length area ++ List.replicate padding 0) =
      framedSourceRoutes 20 (area ++ List.replicate padding 0) := by
  obtain ⟨framed, clear, _, _⟩ := sender_options_facts _ validPadded
  have result := (stampArea_routes_mode now source sourceLength
    (area ++ List.replicate padding 0) 20 (area.length + padding) true true
    (by simp) framed clear).2.2
  rw [stampArea_append_zeros now (some source) true area.length area 20 padding
    (Nat.le_refl _) (sender_options_facts area validArea).1] at result
  exact result

theorem echo_wire_sender_valid (s sending : Machine) (c : Control) (source header : List UInt8)
    (receivedAt : Nat) (sourceLength : source.length = 4) (peerLength : c.source.length = 4)
    (long : 20 ≤ header.length) (exactHeader : header.length = v4Ihl header * 4)
    (accepted : optionFault header.length (header.drop 20) 20 = none)
    (context : c.header = stampHeader4 receivedAt (some source) header) :
    let area := echoOptions4 s c source
    let padding := 4 * ((area.length + 3) / 4) - area.length
    ∀ error, ¬ Ipv4OptionsError
      (stampArea sending.now (some source) true area.length area ++ List.replicate padding 0) error true := by
  dsimp only
  have small := echoOptions4_received_budget s c source header receivedAt sourceLength long exactHeader
    accepted context
  apply stampArea_sender_padded_of_valid
  · exact sourceLength
  · omega
  · simpa using echo_options_sender_valid s c source header receivedAt sourceLength peerLength
      long exactHeader accepted context 0
  · exact echo_options_sender_valid s c source header receivedAt sourceLength peerLength
      long exactHeader accepted context _

#print axioms padded_stamp_routes
theorem source_chunks_filter (chunks : List (List UInt8))
    (kind : ∀ bytes ∈ chunks, byteAt bytes 0 = 131 ∨ byteAt bytes 0 = 137) :
    (chunks.map optionBytesMeaning4).filter Ipv4Option.isSourceRoute = chunks.map optionBytesMeaning4 := by
  apply List.filter_eq_self.mpr
  intro option member
  obtain ⟨bytes, among, rfl⟩ := List.mem_map.mp member
  have source := kind bytes among
  exact (echo_option_kind4 bytes (by tauto)).2.1.mpr source

theorem nonsource_chunks_filter (chunks : List (List UInt8))
    (kind : ∀ bytes ∈ chunks, byteAt bytes 0 = 7 ∨ byteAt bytes 0 = 68) :
    (chunks.map optionBytesMeaning4).filter Ipv4Option.isSourceRoute = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro option member
  obtain ⟨bytes, among, rfl⟩ := List.mem_map.mp member
  have other := kind bytes among
  rcases other with record | timestamp
  · simp [optionBytesMeaning4, decodeIpv4Option, record, Ipv4Option.isSourceRoute]
  · simp [optionBytesMeaning4, decodeIpv4Option, timestamp, Ipv4Option.isSourceRoute]

theorem echo_options_routes (s : Machine) (c : Control) (source header : List UInt8)
    (receivedAt : Nat) (sourceLength : source.length = 4) (peerLength : c.source.length = 4)
    (long : 20 ≤ header.length) (exactHeader : header.length = v4Ihl header * 4)
    (accepted : optionFault header.length (header.drop 20) 20 = none)
    (context : c.header = stampHeader4 receivedAt (some source) header) (padding : Nat) :
    framedSourceRoutes 20 (echoOptions4 s c source ++ List.replicate padding 0) =
      (returnRoute4 c).2.map optionBytesMeaning4 := by
  obtain ⟨_, sourceGood, _, recordGood, _, timestampGood⟩ :=
    echo_chunk_validity s c source header receivedAt sourceLength peerLength long exactHeader accepted context
  let chunks := (returnRoute4 c).2 ++ echoRecordChunks s c source ++ echoTimestampChunks s c source
  have valid : ∀ bytes ∈ chunks, SenderChunk bytes := by
    intro bytes member
    rcases List.mem_append.mp member with earlier | last
    · rcases List.mem_append.mp earlier with first | second
      · exact (sourceGood bytes first).1
      · exact (recordGood bytes second).1
    · exact (timestampGood bytes last).1
  rw [echoOptions4_chunks]
  unfold framedSourceRoutes
  rw [chunks_frame 20 chunks _ valid]
  simp only [List.map_append, List.filter_append, chunkItems_meaning]
  have sourceFilter := source_chunks_filter _ (fun bytes member => (sourceGood bytes member).2)
  have recordFilter := nonsource_chunks_filter _ (fun bytes member => Or.inl (recordGood bytes member).2)
  have timestampFilter := nonsource_chunks_filter _ (fun bytes member => Or.inr (timestampGood bytes member).2)
  change ((chunks.map optionBytesMeaning4).filter Ipv4Option.isSourceRoute ++ _) = _
  dsimp only [chunks]
  rw [List.map_append, List.map_append, List.filter_append, List.filter_append,
    sourceFilter, recordFilter, timestampFilter]
  cases padding <;> simp [frame_zeros, frameIpv4Options, decodeIpv4Option, Ipv4Option.isSourceRoute]

#print axioms echo_options_routes
def EchoNoSecurity4 : Ipv4Option → Prop
  | .security .. => False
  | .other 130 _ => False
  | _ => True

set_option maxRecDepth 2048 in
theorem raw_no_security_data (kind length : Nat) (first second : List UInt8) :
    EchoNoSecurity4 (decodeIpv4Option (.tlv kind length first)) ↔
      EchoNoSecurity4 (decodeIpv4Option (.tlv kind length second)) := by
  simp only [decodeIpv4Option]
  split_ifs <;> try rfl
  by_cases same : kind = 130 <;> simp [EchoNoSecurity4, same]

theorem stamped_item_no_security (now : Nat) (source : List UInt8) (before after : Nat × RawOption)
    (related : StampedItem now source before after)
    (valid : EchoNoSecurity4 (decodeIpv4Option before.2)) :
    EchoNoSecurity4 (decodeIpv4Option after.2) := by
  rcases related.2 with same | reflected
  · rw [same]; exact valid
  · rw [reflected]
    cases raw : before.2 with
    | single kind => simpa only [reflectedRawOption, ← raw] using valid
    | tlv kind length data =>
      exact (raw_no_security_data kind length data _).mp (by simpa only [raw] using valid)

theorem stampArea_no_security (now : Nat) (source area : List UInt8)
    (sourceLength : source.length = 4) (fresh : Bool)
    (valid : ∀ error, ¬ Ipv4OptionsError area error true)
    (security : ∀ option ∈ (frameIpv4Options 20 area).items.map (fun item => decodeIpv4Option item.2),
      EchoNoSecurity4 option) :
    ∀ option ∈ (frameIpv4Options 20 (stampArea now (some source) fresh area.length area)).items.map
      (fun item => decodeIpv4Option item.2), EchoNoSecurity4 option := by
  obtain ⟨framed, clear, _, _⟩ := sender_options_facts area valid
  obtain ⟨_, _, _, provenance⟩ := stampArea_routes_provenance now source sourceLength area
    20 area.length fresh true (Nat.le_refl _) framed clear
  intro option member
  obtain ⟨item, among, rfl⟩ := List.mem_map.mp member
  obtain ⟨before, beforeMember, related⟩ := provenance item among
  apply stamped_item_no_security now source before item related
  exact security _ (List.mem_map.mpr ⟨before, beforeMember, rfl⟩)

#print axioms stampArea_no_security
theorem chunks_no_security (chunks : List (List UInt8)) (padding : Nat)
    (valid : ∀ bytes ∈ chunks, SenderChunk bytes)
    (clear : ∀ bytes ∈ chunks, EchoNoSecurity4 (optionBytesMeaning4 bytes)) :
    ∀ option ∈ (frameIpv4Options 20 (chunks.flatten ++ List.replicate padding 0)).items.map
      (fun item => decodeIpv4Option item.2), EchoNoSecurity4 option := by
  intro option member
  rw [chunks_frame 20 chunks _ valid] at member
  simp only [List.map_append, chunkItems_meaning, List.mem_append] at member
  rcases member with actual | zero
  · obtain ⟨bytes, among, rfl⟩ := List.mem_map.mp actual
    exact clear bytes among
  · cases padding with
    | zero => simp [frameIpv4Options] at zero
    | succ count =>
      have same : option = .endOfList := by
        simpa [frame_zeros, decodeIpv4Option] using zero
      rw [same]
      trivial

theorem echo_options_no_security (s : Machine) (c : Control) (source header : List UInt8)
    (receivedAt : Nat) (sourceLength : source.length = 4) (peerLength : c.source.length = 4)
    (long : 20 ≤ header.length) (exactHeader : header.length = v4Ihl header * 4)
    (accepted : optionFault header.length (header.drop 20) 20 = none)
    (context : c.header = stampHeader4 receivedAt (some source) header) (padding : Nat) :
    ∀ option ∈ (frameIpv4Options 20 (echoOptions4 s c source ++ List.replicate padding 0)).items.map
      (fun item => decodeIpv4Option item.2), EchoNoSecurity4 option := by
  obtain ⟨_, sourceGood, _, recordGood, _, timestampGood⟩ :=
    echo_chunk_validity s c source header receivedAt sourceLength peerLength long exactHeader accepted context
  rw [echoOptions4_chunks]
  apply chunks_no_security
  · intro bytes member
    rcases List.mem_append.mp member with earlier | last
    · rcases List.mem_append.mp earlier with first | second
      · exact (sourceGood bytes first).1
      · exact (recordGood bytes second).1
    · exact (timestampGood bytes last).1
  · intro bytes member
    apply echo_option_lists_no_security4 (returnRoute4 c).2 (echoRecordChunks s c source)
      (echoTimestampChunks s c source)
      (fun bytes among => (sourceGood bytes among).2)
      (fun bytes among => (recordGood bytes among).2)
      (fun bytes among => (timestampGood bytes among).2)
    exact List.mem_map.mpr ⟨bytes, member, rfl⟩

theorem echo_wire_context (s : Machine) (c : Control) (source header : List UInt8)
    (receivedAt sendingAt : Nat) (sourceLength : source.length = 4) (peerLength : c.source.length = 4)
    (long : 20 ≤ header.length) (exactHeader : header.length = v4Ihl header * 4)
    (accepted : optionFault header.length (header.drop 20) 20 = none)
    (context : c.header = stampHeader4 receivedAt (some source) header) :
    let area := echoOptions4 s c source
    let padding := 4 * ((area.length + 3) / 4) - area.length
    let wire := stampArea sendingAt (some source) true (area ++ List.replicate padding 0).length
      (area ++ List.replicate padding 0)
    (∀ error, ¬ Ipv4OptionsError wire error true) ∧
      (∀ option ∈ (frameIpv4Options 20 wire).items.map (fun item => decodeIpv4Option item.2),
        EchoNoSecurity4 option) ∧
      framedSourceRoutes 20 wire = (returnRoute4 c).2.map optionBytesMeaning4 := by
  dsimp only
  let area := echoOptions4 s c source
  let padding := 4 * ((area.length + 3) / 4) - area.length
  have validArea : ∀ error, ¬ Ipv4OptionsError area error true := by
    simpa using echo_options_sender_valid s c source header receivedAt sourceLength peerLength long
      exactHeader accepted context 0
  -- The echoed area frames by itself, so stamping it with its padding is stamping it, then padding.
  rw [List.length_append, List.length_replicate,
    stampArea_append_zeros sendingAt (some source) true area.length area 20 padding (Nat.le_refl _)
      (sender_options_facts area validArea).1]
  have validPadded := echo_options_sender_valid s c source header receivedAt sourceLength peerLength
    long exactHeader accepted context padding
  have short := echoOptions4_received_budget s c source header receivedAt sourceLength long exactHeader
    accepted context
  have small : area.length + padding ≤ 40 := by dsimp [area, padding]; omega
  refine ⟨stampArea_sender_padded_of_valid sendingAt source area sourceLength true padding small
    validArea validPadded, ?_, ?_⟩
  · have noSecurity := echo_options_no_security s c source header receivedAt sourceLength peerLength
      long exactHeader accepted context padding
    have output := stampArea_no_security sendingAt source (area ++ List.replicate padding 0)
      sourceLength true validPadded noSecurity
    have framed := (sender_options_facts area validArea).1
    rw [List.length_append, List.length_replicate,
      stampArea_append_zeros sendingAt (some source) true area.length area 20 padding (Nat.le_refl _) framed]
      at output
    exact output
  · rw [padded_stamp_routes sendingAt source area sourceLength padding validArea validPadded]
    exact echo_options_routes s c source header receivedAt sourceLength peerLength long exactHeader
      accepted context padding

#print axioms echo_options_no_security
#print axioms echo_wire_context
#print axioms echo_wire_sender_valid
#print axioms echo_chunk_validity
#print axioms returnRoute4_chunks
#print axioms echo_selected_chunk

end IpSpec.Interface
