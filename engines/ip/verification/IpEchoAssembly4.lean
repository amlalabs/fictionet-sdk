import IpEchoOptions
import IpReassembly4

namespace IpSpec.Interface

open FictionetSpec.Ip

def chunkRaw (bytes : List UInt8) : RawOption :=
  .tlv (byteAt bytes 0) (byteAt bytes 1) (bytes.drop 2)

def routeChunk (kind : UInt8) (route : List (BitVec 32)) : List UInt8 :=
  [kind, UInt8.ofNat (3 + 4 * route.length), 4] ++
    route.flatMap (fun address => natBytes 4 address.toNat)

structure SenderChunk (bytes : List UInt8) : Prop where
  long : 2 ≤ bytes.length
  notEnd : byteAt bytes 0 ≠ 0
  notNop : byteAt bytes 0 ≠ 1
  lengthField : byteAt bytes 1 = bytes.length
  clear : ∀ position, ipv4OptionErrors position (chunkRaw bytes) true = []

theorem routeChunk_length (kind : UInt8) (route : List (BitVec 32)) :
    (routeChunk kind route).length = 3 + 4 * route.length := by
  simp [routeChunk, natBytes, List.length_flatMap, Nat.mul_comm]
  omega

theorem routeChunk_sender (kind : UInt8) (route : List (BitVec 32))
    (sourceKind : kind.toNat = 131 ∨ kind.toNat = 137)
    (small : (routeChunk kind route).length ≤ 40) :
    SenderChunk (routeChunk kind route) := by
  have size := routeChunk_length kind route
  have bound : 3 + 4 * route.length < 256 := by omega
  have field : byteAt (routeChunk kind route) 1 = 3 + 4 * route.length := by
    simp [routeChunk, byteAt, Nat.mod_eq_of_lt bound]
  refine ⟨by omega, ?_, ?_, field.trans size.symm, ?_⟩
  · simp only [routeChunk, byteAt, List.getElem?_append, List.length_cons,
      List.length_nil, Nat.reduceAdd, Nat.zero_lt_succ, ite_true, List.getElem?_cons_zero,
      Option.map_some, Option.getD_some]
    omega
  · simp only [routeChunk, byteAt, List.getElem?_append, List.length_cons,
      List.length_nil, Nat.reduceAdd, Nat.zero_lt_succ, ite_true, List.getElem?_cons_zero,
      Option.map_some, Option.getD_some]
    omega
  · intro position
    have room : 4 ≤ 3 + 4 * route.length → 7 ≤ 3 + 4 * route.length := by omega
    rcases sourceKind with kind131 | kind137
    all_goals simp_all [chunkRaw, routeChunk, byteAt, Nat.mod_eq_of_lt bound,
      ipv4OptionErrors]

def chunkItems (position : Nat) : List (List UInt8) → List (Nat × RawOption)
  | [] => []
  | bytes :: rest => (position, chunkRaw bytes) :: chunkItems (position + bytes.length) rest

theorem chunk_octets (bytes : List UInt8) (long : 2 ≤ bytes.length) :
    [UInt8.ofNat (byteAt bytes 0), UInt8.ofNat (byteAt bytes 1)] ++ bytes.drop 2 = bytes := by
  match bytes with
  | [] => simp at long
  | [_] => simp at long
  | first :: second :: rest => simp [byteAt]

theorem chunk_frame (position : Nat) (bytes tail : List UInt8) (valid : SenderChunk bytes) :
    frameIpv4Options position (bytes ++ tail) =
      { frameIpv4Options (position + bytes.length) tail with
        items := (position, chunkRaw bytes) ::
          (frameIpv4Options (position + bytes.length) tail).items } := by
  have kind : (UInt8.ofNat (byteAt bytes 0)).toNat = byteAt bytes 0 := by
    simp [Nat.mod_eq_of_lt (Reassembly4.byteAt_lt bytes 0)]
  have size : bytes.length = (bytes.drop 2).length + 2 := by
    have := valid.long
    simp only [List.length_drop]
    omega
  have bound : bytes.length < 256 := by
    rw [← valid.lengthField]
    exact Reassembly4.byteAt_lt bytes 1
  have wire : [UInt8.ofNat (byteAt bytes 0), UInt8.ofNat bytes.length] ++ bytes.drop 2 = bytes := by
    rw [← valid.lengthField]
    exact chunk_octets bytes valid.long
  have frame := frame_tlv_append position (UInt8.ofNat (byteAt bytes 0)) bytes.length
    (bytes.drop 2) tail (by rw [kind]; exact valid.notEnd) (by rw [kind]; exact valid.notNop) size bound
  simpa only [wire, kind, chunkRaw, valid.lengthField] using frame

theorem chunks_frame (position : Nat) (chunks : List (List UInt8)) (tail : List UInt8)
    (valid : ∀ bytes ∈ chunks, SenderChunk bytes) :
    frameIpv4Options position (chunks.flatten ++ tail) =
      { frameIpv4Options (position + chunks.flatten.length) tail with
        items := chunkItems position chunks ++
          (frameIpv4Options (position + chunks.flatten.length) tail).items } := by
  induction chunks generalizing position with
  | nil => simp [chunkItems]
  | cons bytes rest ih =>
    have head := valid bytes (by simp)
    have nested : ∀ bytes ∈ rest, SenderChunk bytes := fun bytes member => valid bytes (by simp [member])
    simp only [List.flatten_cons, List.append_assoc]
    rw [chunk_frame position bytes _ head, ih _ nested]
    simp [chunkItems, List.length_append, Nat.add_assoc]

theorem chunkItems_meaning (position : Nat) (chunks : List (List UInt8)) :
    (chunkItems position chunks).map (fun item => decodeIpv4Option item.2) =
      chunks.map (fun bytes => decodeIpv4Option (chunkRaw bytes)) := by
  induction chunks generalizing position with
  | nil => rfl
  | cons bytes rest ih => simp [chunkItems, ih]

theorem chunkItems_clear (position : Nat) (chunks : List (List UInt8))
    (valid : ∀ bytes ∈ chunks, SenderChunk bytes) :
    ∀ item ∈ chunkItems position chunks, ipv4OptionErrors item.1 item.2 true = [] := by
  induction chunks generalizing position with
  | nil => simp [chunkItems]
  | cons bytes rest ih =>
    intro item member
    simp only [chunkItems, List.mem_cons] at member
    rcases member with rfl | later
    · exact (valid bytes (by simp)).clear position
    · exact ih _ (fun bytes member => valid bytes (by simp [member])) item later

theorem chunkItems_apart (position : Nat) (chunks : List (List UInt8))
    (apart : (chunks.map (fun bytes => decodeIpv4Option (chunkRaw bytes))).Pairwise SenderApart) :
    (chunkItems position chunks).Pairwise
      (fun a b => SenderApart (decodeIpv4Option a.2) (decodeIpv4Option b.2)) := by
  rw [← List.pairwise_map]
  rw [chunkItems_meaning]
  exact apart

theorem senderApart_end (option : Ipv4Option) : SenderApart option .endOfList := by
  simp [SenderApart, Ipv4Option.onceKind, Ipv4Option.isSourceRoute]

theorem frame_zeros (position count : Nat) :
    frameIpv4Options position (List.replicate count 0) =
      match count with
      | 0 => { items := [], padStart := position, padding := [], error := none }
      | n + 1 => { items := [(position, .single 0)], padStart := position + 1, padding := List.replicate n 0, error := none } := by
  cases count <;> simp [List.replicate_succ, frameIpv4Options.eq_def]

/-- Concatenated complete option areas with distinct sender kinds, followed
only by zero padding, satisfy the complete sender option contract. -/
theorem chunks_sender_valid (chunks : List (List UInt8)) (padding : Nat)
    (valid : ∀ bytes ∈ chunks, SenderChunk bytes)
    (apart : (chunks.map (fun bytes => decodeIpv4Option (chunkRaw bytes))).Pairwise SenderApart) :
    ∀ error, ¬ Ipv4OptionsError (chunks.flatten ++ List.replicate padding 0) error true := by
  have framed := chunks_frame 20 chunks (List.replicate padding 0) valid
  apply sender_options_no_errors
  · rw [framed]
    cases padding <;> simp [frame_zeros, frameIpv4Options]
  · intro item member
    rw [framed] at member
    simp only [List.mem_append] at member
    rcases member with actual | zero
    · exact chunkItems_clear 20 chunks valid item actual
    · cases padding with
      | zero => simp [frameIpv4Options] at zero
      | succ count =>
        have same : item = (20 + chunks.flatten.length, RawOption.single 0) := by
          simpa [frame_zeros] using zero
        subst item
        rfl
  · rw [framed]
    cases padding with
    | zero => simpa [frameIpv4Options] using chunkItems_apart 20 chunks apart
    | succ count =>
      simp only [frame_zeros, List.pairwise_append]
      refine ⟨chunkItems_apart 20 chunks apart, by simp, ?_⟩
      intro item member zero zeroMember
      have same : zero = (20 + chunks.flatten.length, RawOption.single 0) := by simpa using zeroMember
      subst zero
      exact senderApart_end _
  · intro index inside
    rw [framed]
    cases padding with
    | zero => simp [frameIpv4Options, byteAt]
    | succ count =>
      simp only [frame_zeros]
      simp only [byteAt, List.getElem?_replicate]
      split <;> rfl

#print axioms chunks_sender_valid

end IpSpec.Interface
