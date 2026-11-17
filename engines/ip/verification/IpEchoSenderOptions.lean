import IpStampRoutes
import IpReassembly6
import IpEchoOptions

namespace IpSpec.Interface

open FictionetSpec.Ip

def TimestampSenderFields (length pointer flags : Nat) : Prop :=
  4 ≤ length ∧ 5 ≤ pointer ∧ (flags % 16 = 0 ∨ flags % 16 = 1 ∨ flags % 16 = 3) ∧
    (pointer ≤ length → (pointer - 5) % (if flags % 16 = 0 then 4 else 8) = 0)

theorem received_option_sender_valid (position : Nat) (raw : RawOption)
    (valid : ipv4OptionErrors position raw false = []) :
    ipv4OptionErrors position raw true = [] := by
  cases raw with
  | single kind => rfl
  | tlv kind length data =>
    by_cases timestamp : kind = 68
    · unfold ipv4OptionErrors at valid ⊢
      simp only [timestamp, ite_true] at valid ⊢
      split at valid
      · cases valid
      · rename_i long
        simp only [long, ite_false, Bool.true_eq_false, false_and, ite_false,
          List.append_nil]
        simp only [List.append_eq_nil_iff] at valid ⊢
        exact valid.1.1
    · simpa only [ipv4OptionErrors, timestamp, ite_false] using valid

theorem timestamp_sender_iff (position length : Nat) (data : List UInt8) :
    ipv4OptionErrors position (.tlv 68 length data) true = [] ↔
      TimestampSenderFields length (byteAt data 0) (byteAt data 1) := by
  by_cases short : length < 4 <;>
    by_cases pointer : byteAt data 0 < 5 <;>
    by_cases flag : byteAt data 1 % 16 = 0 ∨ byteAt data 1 % 16 = 1 ∨ byteAt data 1 % 16 = 3 <;>
    by_cases inside : byteAt data 0 ≤ length <;>
    by_cases aligned : (byteAt data 0 - 5) % (if byteAt data 1 % 16 = 0 then 4 else 8) = 0
  all_goals simp_all [ipv4OptionErrors, TimestampSenderFields]
  all_goals split_ifs
  all_goals try simp_all
  all_goals omega

theorem timestamp_bytes_sender_iff (position : Nat) (bytes : List UInt8)
    (kind : byteAt bytes 0 = 68) (length : byteAt bytes 1 = bytes.length) :
    ipv4OptionErrors position (.tlv (byteAt bytes 0) (byteAt bytes 1) (bytes.drop 2)) true = [] ↔
      TimestampSenderFields bytes.length (byteAt bytes 2) (byteAt bytes 3) := by
  rw [kind, length, timestamp_sender_iff]
  simp [byteAt, List.getElem?_drop]

theorem overwrite_before_byte (bytes value : List UInt8) (off index : Nat)
    (before : index < off) (inside : index < bytes.length) :
    byteAt (overwrite bytes off value) index = byteAt bytes index := by
  have same := congrArg (fun xs => byteAt xs index)
    (overwrite_take_before bytes value off (index + 1) (by omega) (by omega))
  rw [Reassembly4.byteAt_take _ _ _ (by omega), Reassembly4.byteAt_take _ _ _ (by omega)] at same
  exact same

theorem stamp_pointer_fields (bytes value : List UInt8) (off pointer : Nat)
    (start : 4 ≤ off) (room : off + value.length ≤ bytes.length)
    (long : 4 ≤ bytes.length) (fits : pointer < 256) :
    let out := overwrite (overwrite bytes off value) 2 [UInt8.ofNat pointer]
    byteAt out 2 = pointer ∧ byteAt out 3 = byteAt bytes 3 := by
  dsimp only
  have size := overwrite_length bytes value off room
  rw [Reassembly6.overwrite_one _ 2 _ (by omega)]
  have pointerInside : 2 < bytes.length := by omega
  simpa [Reassembly4.byteAt_set, size, pointerInside, UInt8.toNat_ofNat,
    Nat.mod_eq_of_lt fits] using overwrite_before_byte bytes value off 3 (by omega) (by omega)

theorem timestamp_write_sender (bytes value : List UInt8) (off step : Nat)
    (fields : TimestampSenderFields bytes.length (byteAt bytes 2) (byteAt bytes 3))
    (small : bytes.length ≤ 40) (start : 4 ≤ off) (room : off + value.length ≤ bytes.length)
    (stepSize : step = if byteAt bytes 3 % 16 = 0 then 4 else 8)
    (fits : byteAt bytes 2 + step - 1 ≤ bytes.length) :
    let out := overwrite (overwrite bytes off value) 2 [UInt8.ofNat (byteAt bytes 2 + step)]
    out.length = bytes.length ∧
      TimestampSenderFields out.length (byteAt out 2) (byteAt out 3) := by
  dsimp only
  have long := fields.1
  have pointerMinimum := fields.2.1
  have stepBounds : 4 ≤ step ∧ step ≤ 8 := by split at stepSize <;> omega
  obtain ⟨len, prefixEq⟩ := stamp_write_shape bytes value off (byteAt bytes 2 + step)
    (by omega) room fields.1
  obtain ⟨pointer, flags⟩ := stamp_pointer_fields bytes value off (byteAt bytes 2 + step)
    start room fields.1 (by omega)
  refine ⟨len, ?_⟩
  rw [len, pointer, flags]
  refine ⟨fields.1, by omega, fields.2.2.1, ?_⟩
  intro inside
  have oldInside : byteAt bytes 2 ≤ bytes.length := by omega
  have aligned := fields.2.2.2 oldInside
  by_cases zero : byteAt bytes 3 % 16 = 0
  · simp only [zero, ite_true] at stepSize aligned ⊢
    omega
  · simp only [zero, ite_false] at stepSize aligned ⊢
    omega

/-- The sending profile admits a stamp that fills the last complete slot or
increments the overflow count to fifteen. Those are receiver-side errors at
the next processing node, and cannot prevent encoding the current reply. -/
theorem reflect_timestamp_sender (now : Nat) (source bytes : List UInt8)
    (sourceLength : source.length = 4) (kind : byteAt bytes 0 = 68)
    (length : byteAt bytes 1 = bytes.length) (small : bytes.length ≤ 40)
    (fields : TimestampSenderFields bytes.length (byteAt bytes 2) (byteAt bytes 3)) :
    let out := reflectOption4 now source bytes
    out.length = bytes.length ∧ out.take 2 = bytes.take 2 ∧
      TimestampSenderFields out.length (byteAt out 2) (byteAt out 3) := by
  have shape := reflect_timestamp_shape now source bytes sourceLength kind length fields.1 fields.2.1
  have long := fields.1
  have pointerMinimum := fields.2.1
  have stampLength : (natBytes 4 (2 ^ 31 + now % 2 ^ 31)).length = 4 := by simp [natBytes]
  refine ⟨shape.1, shape.2, ?_⟩
  unfold reflectOption4
  simp only [kind, Nat.reduceEqDiff, ite_false, ite_true, length]
  split
  · rename_i full
    split
    · rename_i notOverflow
      have size := overwrite_length bytes [UInt8.ofNat ((byteAt bytes 3 / 16 + 1) * 16 +
        byteAt bytes 3 % 16)] 3 (by simp; omega)
      rw [Reassembly6.overwrite_one _ 3 _ (by omega)]
      have inside : 3 < bytes.length := by omega
      simp only [List.length_set]
      have oldPointer : byteAt (bytes.set 3 (UInt8.ofNat ((byteAt bytes 3 / 16 + 1) * 16 +
          byteAt bytes 3 % 16))) 2 = byteAt bytes 2 := by simp [Reassembly4.byteAt_set]
      have newFlags : byteAt (bytes.set 3 (UInt8.ofNat ((byteAt bytes 3 / 16 + 1) * 16 +
          byteAt bytes 3 % 16))) 3 =
          ((byteAt bytes 3 / 16 + 1) * 16 + byteAt bytes 3 % 16) % 256 := by
        simp [Reassembly4.byteAt_set, inside, UInt8.toNat_ofNat]
      rw [oldPointer, newFlags]
      refine ⟨fields.1, fields.2.1, ?_, ?_⟩
      · have same : ((byteAt bytes 3 / 16 + 1) * 16 + byteAt bytes 3 % 16) % 256 % 16 =
            byteAt bytes 3 % 16 := by omega
        rw [same]
        exact fields.2.2.1
      · intro inside
        omega
    · exact fields
  · split
    · rename_i room
      exact (timestamp_write_sender bytes _ (byteAt bytes 2 - 1) 4 fields small (by omega)
        (by rw [stampLength]; omega) (by simp [room.1]) (by omega)).2
    · rename_i notZero
      split
      · rename_i room
        exact (timestamp_write_sender bytes _ (byteAt bytes 2 - 1) 8 fields small (by omega)
          (by rw [List.length_append, sourceLength, stampLength]; omega)
          (by simp only [room.1, Nat.reduceEqDiff, ite_false]) (by omega)).2
      · split
        · rename_i room
          exact (timestamp_write_sender bytes _ (byteAt bytes 2 + 3) 8 fields small (by omega)
            (by rw [stampLength]; omega) (by simp only [room.1, Nat.reduceEqDiff, ite_false])
            (by omega)).2
        · exact fields

theorem option_framing_bytes {a b : List UInt8} (same : a.take 2 = b.take 2) :
    byteAt a 0 = byteAt b 0 ∧ byteAt a 1 = byteAt b 1 := by
  have pointwise : ∀ i, i < 2 → byteAt a i = byteAt b i := by
    intro i inside
    have atByte := congrArg (fun xs => byteAt xs i) same
    rw [Reassembly4.byteAt_take _ _ _ inside, Reassembly4.byteAt_take _ _ _ inside] at atByte
    exact atByte
  exact ⟨pointwise 0 (by omega), pointwise 1 (by omega)⟩

theorem reflect_timestamp_sender_valid (now : Nat) (source bytes : List UInt8) (position : Nat)
    (sourceLength : source.length = 4) (kind : byteAt bytes 0 = 68)
    (length : byteAt bytes 1 = bytes.length) (small : bytes.length ≤ 40)
    (valid : ipv4OptionErrors position (.tlv (byteAt bytes 0) (byteAt bytes 1) (bytes.drop 2)) true = []) :
    let out := reflectOption4 now source bytes
    out.length = bytes.length ∧ out.take 2 = bytes.take 2 ∧
      ipv4OptionErrors position (.tlv (byteAt out 0) (byteAt out 1) (out.drop 2)) true = [] := by
  have fields := (timestamp_bytes_sender_iff position bytes kind length).mp valid
  obtain ⟨size, prefixEq, outgoing⟩ := reflect_timestamp_sender now source bytes sourceLength kind length small fields
  obtain ⟨kindEq, lengthEq⟩ := option_framing_bytes prefixEq
  exact ⟨size, prefixEq, (timestamp_bytes_sender_iff position _ (kindEq.trans kind)
    (lengthEq.trans (length.trans size.symm))).mpr outgoing⟩

#print axioms reflect_timestamp_sender
#print axioms reflect_timestamp_sender_valid

def RouteSenderFields (length pointer : Nat) : Prop :=
  3 ≤ length ∧ (length - 3) % 4 = 0 ∧ 4 ≤ pointer ∧
    (pointer ≤ length → pointer % 4 = 0 ∧ pointer + 3 ≤ length)

theorem route_sender_iff (position length kind : Nat) (data : List UInt8)
    (route : kind = 131 ∨ kind = 137 ∨ kind = 7) (sending : Bool) :
    ipv4OptionErrors position (.tlv kind length data) sending = [] ↔
      RouteSenderFields length (byteAt data 0) := by
  have notTimestamp : kind ≠ 68 := by omega
  by_cases short : length < 3 <;>
    by_cases lengthAligned : (length - 3) % 4 = 0 <;>
    by_cases pointer : byteAt data 0 < 4 <;>
    by_cases inside : byteAt data 0 ≤ length <;>
    by_cases pointerAligned : byteAt data 0 % 4 = 0 <;>
    by_cases room : byteAt data 0 + 3 ≤ length
  all_goals simp_all [ipv4OptionErrors, RouteSenderFields]
  all_goals split_ifs
  all_goals try simp_all
  all_goals omega

theorem route_bytes_sender_iff (position : Nat) (bytes : List UInt8) (sending : Bool)
    (route : byteAt bytes 0 = 131 ∨ byteAt bytes 0 = 137 ∨ byteAt bytes 0 = 7)
    (length : byteAt bytes 1 = bytes.length) :
    ipv4OptionErrors position (.tlv (byteAt bytes 0) (byteAt bytes 1) (bytes.drop 2)) sending = [] ↔
      RouteSenderFields bytes.length (byteAt bytes 2) := by
  rw [route_sender_iff _ _ _ _ route, length]
  simp [byteAt, List.getElem?_drop]

theorem reflect_record_route_sender (now : Nat) (source bytes : List UInt8)
    (sourceLength : source.length = 4) (kind : byteAt bytes 0 = 7)
    (length : byteAt bytes 1 = bytes.length) (small : bytes.length ≤ 40)
    (fields : RouteSenderFields bytes.length (byteAt bytes 2)) :
    let out := reflectOption4 now source bytes
    out.length = bytes.length ∧ out.take 2 = bytes.take 2 ∧
      RouteSenderFields out.length (byteAt out 2) := by
  have long := fields.1
  have lengthAligned := fields.2.1
  have pointerMinimum := fields.2.2.1
  dsimp only
  unfold reflectOption4
  simp only [kind, ite_true, length]
  split
  · rename_i room
    have size := stamp_write_shape bytes source (byteAt bytes 2 - 1) (byteAt bytes 2 + 4)
      (by omega) (by rw [sourceLength]; omega) (by omega)
    refine ⟨size.1, size.2, ?_⟩
    have innerLength : (overwrite bytes (byteAt bytes 2 - 1) source).length = bytes.length :=
      overwrite_length bytes source _ (by rw [sourceLength]; omega)
    rw [Reassembly6.overwrite_one _ 2 _ (by omega)]
    have pointerFits : byteAt bytes 2 + 4 < 256 := by omega
    have inside : 2 < bytes.length := by omega
    simp only [List.length_set, innerLength]
    have updated : byteAt ((overwrite bytes (byteAt bytes 2 - 1) source).set 2
          (UInt8.ofNat (byteAt bytes 2 + 4))) 2 = byteAt bytes 2 + 4 := by
      simp [Reassembly4.byteAt_set, innerLength, inside, UInt8.toNat_ofNat,
        Nat.mod_eq_of_lt pointerFits]
    rw [updated]
    refine ⟨fields.1, fields.2.1, by omega, ?_⟩
    intro nextInside
    have oldInside : byteAt bytes 2 ≤ bytes.length := by omega
    have facts := fields.2.2.2 oldInside
    constructor
    · omega
    · omega
  · exact ⟨rfl, rfl, fields⟩

theorem reflect_record_route_sender_valid (now : Nat) (source bytes : List UInt8) (position : Nat)
    (sourceLength : source.length = 4) (kind : byteAt bytes 0 = 7)
    (length : byteAt bytes 1 = bytes.length) (small : bytes.length ≤ 40)
    (valid : ipv4OptionErrors position (.tlv (byteAt bytes 0) (byteAt bytes 1) (bytes.drop 2)) true = []) :
    let out := reflectOption4 now source bytes
    out.length = bytes.length ∧ out.take 2 = bytes.take 2 ∧
      ipv4OptionErrors position (.tlv (byteAt out 0) (byteAt out 1) (out.drop 2)) true = [] := by
  have fields := (route_bytes_sender_iff position bytes true (Or.inr (Or.inr kind)) length).mp valid
  obtain ⟨size, prefixEq, outgoing⟩ := reflect_record_route_sender now source bytes sourceLength kind length small fields
  obtain ⟨kindEq, lengthEq⟩ := option_framing_bytes prefixEq
  exact ⟨size, prefixEq, (route_bytes_sender_iff position _ true
    (Or.inr (Or.inr (kindEq.trans kind))) (lengthEq.trans (length.trans size.symm))).mpr outgoing⟩

def optionOctets (options : List (List UInt8)) : Nat := (options.map List.length).sum

theorem optionList_octets (fuel : Nat) (area : List UInt8) :
    optionOctets (optionList fuel area) ≤ area.length := by
  induction fuel generalizing area with
  | zero => cases area <;> simp [optionList, optionOctets]
  | succ fuel ih =>
    cases area with
    | nil => simp [optionList, optionOctets]
    | cons kind rest =>
      change optionOctets (if kind.toNat = 0 then [] else if kind.toNat = 1 then optionList fuel rest
        else match rest with
          | [] => []
          | length :: data => (kind :: length :: data.take (length.toNat - 2)) ::
              optionList fuel (data.drop (length.toNat - 2))) ≤ (kind :: rest).length
      split
      · simp [optionOctets]
      · split
        · have bound := ih rest
          simp only [List.length_cons]
          omega
        · cases rest with
          | nil => simp [optionOctets]
          | cons length data =>
            have bound := ih (data.drop (length.toNat - 2))
            simp only [optionOctets, List.map_cons, List.sum_cons, List.length_cons,
              List.length_take, List.length_drop] at bound ⊢
            omega

theorem options4_octets (header : List UInt8) (exactHeader : header.length = v4Ihl header * 4) :
    optionOctets (options4 header) ≤ 40 := by
  have whole : header4 header = header := by
    simp only [header4, ← exactHeader, List.take_length]
  have bound := optionList_octets (v4Ihl header * 4) ((header4 header).drop 20)
  have ihl : v4Ihl header < 16 := by unfold v4Ihl; omega
  rw [whole] at bound
  simp only [List.length_drop] at bound
  unfold options4
  rw [whole]
  exact Nat.le_trans bound (by omega)

def foundSize {α : Type} (size : α → Nat) (predicate : α → Bool) (xs : List α) : Nat :=
  ((xs.find? predicate).map size).getD 0

theorem foundSize_cons {α : Type} (size : α → Nat) (predicate : α → Bool) (x : α) (xs : List α) :
    foundSize size predicate (x :: xs) =
      if predicate x then size x else foundSize size predicate xs := by
  by_cases yes : predicate x <;> simp [foundSize, yes]

theorem foundSize_le {α : Type} (size : α → Nat) (predicate : α → Bool) (xs : List α) :
    foundSize size predicate xs ≤ (xs.map size).sum := by
  induction xs with
  | nil => simp [foundSize]
  | cons x xs ih =>
    rw [foundSize_cons]
    simp only [List.map_cons, List.sum_cons]
    split <;> omega

theorem foundSize_pair {α : Type} (size : α → Nat) (p q : α → Bool)
    (different : ∀ x, p x → q x → False) (xs : List α) :
    foundSize size p xs + foundSize size q xs ≤ (xs.map size).sum := by
  induction xs with
  | nil => simp [foundSize]
  | cons x xs ih =>
    rw [foundSize_cons, foundSize_cons]
    simp only [List.map_cons, List.sum_cons]
    by_cases px : p x
    · have notQ : ¬ q x := different x px
      simp only [px, notQ, Bool.false_eq_true, ite_true, ite_false]
      have bound := foundSize_le size q xs
      omega
    · by_cases qx : q x
      · simp only [px, qx, Bool.false_eq_true, ite_true, ite_false]
        have bound := foundSize_le size p xs
        omega
      · simp only [px, qx, Bool.false_eq_true, ite_false]
        omega

theorem foundSize_three {α : Type} (size : α → Nat) (p q r : α → Bool)
    (pq : ∀ x, p x → q x → False) (pr : ∀ x, p x → r x → False)
    (qr : ∀ x, q x → r x → False) (xs : List α) :
    foundSize size p xs + foundSize size q xs + foundSize size r xs ≤ (xs.map size).sum := by
  induction xs with
  | nil => simp [foundSize]
  | cons x xs ih =>
    rw [foundSize_cons, foundSize_cons, foundSize_cons]
    simp only [List.map_cons, List.sum_cons]
    by_cases px : p x
    · have notQ : ¬ q x := pq x px
      have notR : ¬ r x := pr x px
      simp only [px, notQ, notR, Bool.false_eq_true, ite_true, ite_false]
      have bound := foundSize_pair size q r qr xs
      omega
    · by_cases qx : q x
      · have notR : ¬ r x := qr x qx
        simp only [px, qx, notR, Bool.false_eq_true, ite_true, ite_false]
        have bound := foundSize_pair size p r pr xs
        omega
      · by_cases rx : r x
        · simp only [px, qx, rx, Bool.false_eq_true, ite_true, ite_false]
          have bound := foundSize_pair size p q pq xs
          omega
        · simp only [px, qx, rx, Bool.false_eq_true, ite_false]
          omega

theorem selected_option_budget (options : List (List UInt8)) :
    foundSize List.length sourceRoute options +
      foundSize List.length (fun o => byteAt o 0 == 7) options +
      foundSize List.length (fun o => byteAt o 0 == 68) options ≤ optionOctets options := by
  apply foundSize_three
  · intro o sr rr
    simp only [sourceRoute, Bool.or_eq_true, beq_iff_eq] at sr
    simp only [beq_iff_eq] at rr
    omega
  · intro o sr ts
    simp only [sourceRoute, Bool.or_eq_true, beq_iff_eq] at sr
    simp only [beq_iff_eq] at ts
    omega
  · intro o rr ts
    simp only [beq_iff_eq] at rr ts
    omega

theorem mapped_found_length (options : List (List UInt8)) (predicate : List UInt8 → Bool)
    (update : List UInt8 → List UInt8)
    (preserves : ∀ option, options.find? predicate = some option →
      (update option).length = option.length) :
    ((options.find? predicate).toList.map update).flatten.length =
      foundSize List.length predicate options := by
  cases found : options.find? predicate with
  | none => simp [foundSize, found]
  | some option => simp [foundSize, found, preserves option found]

theorem echoOptions4_budget (s : Machine) (c : Control) (source : List UInt8)
    (header : c.header.length = v4Ihl c.header * 4)
    (sourceLong : ∀ option, (options4 c.header).find? sourceRoute = some option → 3 ≤ option.length)
    (recordLength : ∀ option, (options4 c.header).find? (fun o => byteAt o 0 == 7) = some option →
      (reflectOption4 s.now source option).length = option.length) :
    (echoOptions4 s c source).length ≤ 40 := by
  let options := options4 c.header
  let update := fun o : List UInt8 => if byteAt o 0 = 7 then reflectOption4 s.now source o else o
  have rr : (((options.find? (fun o => byteAt o 0 == 7)).toList).map update).flatten.length =
      foundSize List.length (fun o => byteAt o 0 == 7) options := by
    apply mapped_found_length
    intro option found
    have kind : byteAt option 0 = 7 := by simpa using List.find?_some found
    simpa [update, kind] using recordLength option found
  have ts : (((options.find? (fun o => byteAt o 0 == 68)).toList).map update).flatten.length =
      foundSize List.length (fun o => byteAt o 0 == 68) options := by
    apply mapped_found_length
    intro option found
    have kind : byteAt option 0 = 68 := by simpa using List.find?_some found
    simp [update, kind]
  have sr : (returnRoute4 c).2.flatten.length ≤ foundSize List.length sourceRoute options := by
    cases found : options.find? sourceRoute with
    | none => simp [returnRoute4, options, foundSize, found]
    | some option =>
      simpa [foundSize, found] using returnRoute4_length c option found (sourceLong option found)
  have chosen := selected_option_budget options
  have bound : optionOctets options ≤ 40 := options4_octets c.header header
  unfold echoOptions4
  change ((returnRoute4 c).2 ++
    ((options.find? (fun o => byteAt o 0 == 7)).toList ++
      (options.find? (fun o => byteAt o 0 == 68)).toList).map update).flatten.length ≤ 40
  simp only [List.map_append, List.flatten_append, List.length_append]
  rw [rr, ts]
  omega

def rawOptionSize : RawOption → Nat
  | .single _ => 1
  | .tlv _ length _ => length

theorem framed_option_size_aux (fuel position : Nat) (area : List UInt8) (enough : area.length ≤ fuel) :
    ∀ item ∈ (frameIpv4Options position area).items, rawOptionSize item.2 ≤ area.length := by
  cases fuel with
  | zero =>
    have empty : area = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst area
    simp [frameIpv4Options]
  | succ fuel =>
    intro item member
    cases area with
    | nil => simp only [frameIpv4Options.eq_def, List.not_mem_nil] at member
    | cons kind rest =>
      rw [frameIpv4Options.eq_def] at member
      by_cases ending : kind.toNat = 0
      · simp only [ending, ite_true, List.mem_singleton] at member
        subst item
        simp [rawOptionSize]
      · by_cases nop : kind.toNat = 1
        · simp only [nop, Nat.reduceEqDiff, ite_true, ite_false] at member
          rcases List.mem_cons.mp member with same | later
          · cases same; simp [rawOptionSize]
          · have bound := framed_option_size_aux fuel (position + 1) rest (by
                simp only [List.length_cons] at enough; omega) item later
            simp only [List.length_cons]
            omega
        · simp only [ending, nop, ite_false] at member
          cases rest with
          | nil => cases member
          | cons length data =>
            dsimp only at member
            split at member
            · cases member
            · rename_i fits
              rcases List.mem_cons.mp member with same | later
              · cases same
                simp only [rawOptionSize, List.length_cons]
                omega
              · have bound := framed_option_size_aux fuel (position + length.toNat)
                  (data.drop (length.toNat - 2)) (by
                    simp only [List.length_drop]
                    simp only [List.length_cons] at enough
                    omega) item later
                simp only [List.length_drop] at bound
                simp only [List.length_cons]
                omega
termination_by fuel
decreasing_by
  all_goals omega

theorem framed_option_size (position : Nat) (area : List UInt8) :
    ∀ item ∈ (frameIpv4Options position area).items, rawOptionSize item.2 ≤ area.length :=
  framed_option_size_aux area.length position area (Nat.le_refl _)

theorem option_error_position (fromPosition toPosition : Nat) (raw : RawOption) (sending : Bool)
    (valid : ipv4OptionErrors fromPosition raw sending = []) :
    ipv4OptionErrors toPosition raw sending = [] := by
  have sizes : (ipv4OptionErrors fromPosition raw sending).length =
      (ipv4OptionErrors toPosition raw sending).length := by
    cases raw with
    | single kind => rfl
    | tlv kind length data =>
      unfold ipv4OptionErrors
      dsimp only
      split_ifs <;> simp
  have zero := congrArg List.length valid
  rw [sizes] at zero
  exact List.eq_nil_of_length_eq_zero zero

theorem substantive_roundtrip (item : Nat × RawOption) (shape : FramedRaw item.2)
    (bytes : List UInt8) (found : substantiveOption item = some bytes) :
    RawOption.tlv (byteAt bytes 0) (byteAt bytes 1) (bytes.drop 2) = item.2 ∧
      byteAt bytes 1 = bytes.length := by
  obtain ⟨position, raw⟩ := item
  cases raw with
  | single kind => cases found
  | tlv kind length data =>
    obtain ⟨kindBound, _, _, lengthBound, size⟩ := shape
    simp only [substantiveOption, Option.some.injEq] at found
    subst bytes
    have kindField : byteAt ([UInt8.ofNat kind, UInt8.ofNat length] ++ data) 0 = kind := by
      simp [byteAt, Nat.mod_eq_of_lt kindBound]
    have lengthField : byteAt ([UInt8.ofNat kind, UInt8.ofNat length] ++ data) 1 = length := by
      simp [byteAt, Nat.mod_eq_of_lt lengthBound]
    rw [kindField, lengthField]
    constructor
    · simp
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega

theorem reflected_raw_sender_valid (now : Nat) (source : List UInt8) (sourceLength : source.length = 4)
    (position : Nat) (raw : RawOption) (shape : FramedRaw raw) (small : rawOptionSize raw ≤ 40)
    (valid : ipv4OptionErrors position raw true = []) :
    ipv4OptionErrors position (reflectedRawOption now source raw) true = [] := by
  cases raw with
  | single kind => exact valid
  | tlv kind length data =>
    obtain ⟨kindBound, notEnd, notNop, lengthBound, size⟩ := shape
    let bytes := [UInt8.ofNat kind, UInt8.ofNat length] ++ data
    have bytesLength : bytes.length = length := by simp [bytes, size]
    have kindByte : byteAt bytes 0 = kind := by simp [bytes, byteAt, Nat.mod_eq_of_lt kindBound]
    have lengthByte : byteAt bytes 1 = bytes.length := by
      calc
        byteAt bytes 1 = length := by simp [bytes, byteAt, Nat.mod_eq_of_lt lengthBound]
        _ = bytes.length := bytesLength.symm
    have payload : bytes.drop 2 = data := by simp [bytes]
    have bytesValid : ipv4OptionErrors position
        (.tlv (byteAt bytes 0) (byteAt bytes 1) (bytes.drop 2)) true = [] := by
      rw [kindByte, lengthByte, bytesLength, payload]
      exact valid
    by_cases timestamp : kind = 68
    · obtain ⟨outLength, outPrefix, outValid⟩ := reflect_timestamp_sender_valid now source bytes position
        sourceLength (kindByte.trans timestamp) lengthByte (by change length ≤ 40 at small; omega) bytesValid
      obtain ⟨outKind, outLen⟩ := option_framing_bytes outPrefix
      simp only [kindByte] at outKind
      have lenField : byteAt (reflectOption4 now source bytes) 1 = length :=
        outLen.trans (lengthByte.trans bytesLength)
      rw [outKind, lenField] at outValid
      exact outValid
    · by_cases record : kind = 7
      · obtain ⟨outLength, outPrefix, outValid⟩ := reflect_record_route_sender_valid now source bytes position
          sourceLength (kindByte.trans record) lengthByte (by change length ≤ 40 at small; omega) bytesValid
        obtain ⟨outKind, outLen⟩ := option_framing_bytes outPrefix
        simp only [kindByte] at outKind
        have lenField : byteAt (reflectOption4 now source bytes) 1 = length :=
          outLen.trans (lengthByte.trans bytesLength)
        rw [outKind, lenField] at outValid
        exact outValid
      · have unchanged : reflectOption4 now source bytes = bytes := by
          simp [reflectOption4, kindByte, timestamp, record]
        simpa only [reflectedRawOption, ← show bytes = [UInt8.ofNat kind, UInt8.ofNat length] ++ data from rfl,
          unchanged, payload] using valid

theorem stampArea_sender_valid (now : Nat) (source : List UInt8) (sourceLength : source.length = 4)
    (area : List UInt8) (position fuel : Nat) (fresh sending : Bool)
    (enough : area.length ≤ fuel) (small : area.length ≤ 40)
    (framed : (frameIpv4Options position area).error = none)
    (clear : ∀ item ∈ (frameIpv4Options position area).items,
      ipv4OptionErrors item.1 item.2 sending = []) :
    (stampArea now (some source) fresh fuel area).length = area.length ∧
    (frameIpv4Options position (stampArea now (some source) fresh fuel area)).error = none ∧
    ∀ item ∈ (frameIpv4Options position (stampArea now (some source) fresh fuel area)).items,
      ipv4OptionErrors item.1 item.2 true = [] := by
  obtain ⟨length, sound, _, provenance⟩ := stampArea_routes_provenance now source sourceLength area
    position fuel fresh sending enough framed clear
  refine ⟨length, sound, fun item member => ?_⟩
  obtain ⟨original, originalMember, samePosition, related⟩ := provenance item member
  have originalValid : ipv4OptionErrors original.1 original.2 true = [] := by
    cases sending with
    | true => exact clear original originalMember
    | false => exact received_option_sender_valid _ _ (clear original originalMember)
  rcases related with unchanged | reflected
  · rw [← samePosition, unchanged]
    exact originalValid
  · rw [← samePosition, reflected]
    exact reflected_raw_sender_valid now source sourceLength original.1 original.2
      (frame_raw_shape position area original originalMember)
      (Nat.le_trans (framed_option_size position area original originalMember) small) originalValid

theorem options4_sender_valid (header : List UInt8) (whole : header4 header = header)
    (small : (header.drop 20).length ≤ 40)
    (framed : (frameIpv4Options 20 (header.drop 20)).error = none)
    (clear : ∀ item ∈ (frameIpv4Options 20 (header.drop 20)).items,
      ipv4OptionErrors item.1 item.2 true = []) :
    ∀ option ∈ options4 header, byteAt option 1 = option.length ∧ option.length ≤ 40 ∧
      ∀ position, ipv4OptionErrors position
        (.tlv (byteAt option 0) (byteAt option 1) (option.drop 2)) true = [] := by
  have cap : header.length ≤ v4Ihl header * 4 := by
    have lengths := congrArg List.length whole
    simp only [header4, List.length_take] at lengths
    omega
  have parsed : options4 header = (frameIpv4Options 20 (header.drop 20)).items.filterMap substantiveOption := by
    unfold options4
    rw [whole]
    exact optionList_frame _ 20 _ (by simp only [List.length_drop]; omega) framed
  intro option member
  rw [parsed] at member
  obtain ⟨item, itemMember, chosen⟩ := List.mem_filterMap.mp member
  obtain ⟨same, length⟩ := substantive_roundtrip item (frame_raw_shape 20 _ item itemMember) option chosen
  have size := congrArg rawOptionSize same
  change byteAt option 1 = rawOptionSize item.2 at size
  rw [length] at size
  refine ⟨length, ?_, fun position => ?_⟩
  · rw [size]
    exact Nat.le_trans (framed_option_size 20 _ item itemMember) small
  · rw [same]
    exact option_error_position item.1 position item.2 true (clear item itemMember)

theorem stamped_options_sender (now : Nat) (source header : List UInt8)
    (sourceLength : source.length = 4) (long : 20 ≤ header.length)
    (exactHeader : header.length = v4Ihl header * 4)
    (accepted : optionFault header.length (header.drop 20) 20 = none) :
    ∀ option ∈ options4 (stampHeader4 now (some source) header),
      byteAt option 1 = option.length ∧ option.length ≤ 40 ∧
      ∀ position, ipv4OptionErrors position
        (.tlv (byteAt option 0) (byteAt option 1) (option.drop 2)) true = [] := by
  obtain ⟨framed, opts, interpreted⟩ := (optionFault_none_iff header.length 20 _).mp accepted
  have clear := Reassembly4.interpretAll_ok _ _ interpreted
  have ihl : v4Ihl header < 16 := by unfold v4Ihl; omega
  have small : (header.drop 20).length ≤ 40 := by simp only [List.length_drop]; omega
  obtain ⟨size, sound, sender⟩ := stampArea_sender_valid now source sourceLength (header.drop 20)
    20 header.length false false (by simp only [List.length_drop]; omega) small framed
    (fun item member => clear item.1 item.2 member)
  obtain ⟨length, fixed, whole, _, _⟩ := stampHeader4_routes now source header sourceLength long exactHeader accepted
  have prefixLength : (header.take 20).length = 20 := by simp only [List.length_take]; omega
  have area : (stampHeader4 now (some source) header).drop 20 =
      stampArea now (some source) false header.length (header.drop 20) := by
    unfold stampHeader4
    exact List.drop_left' prefixLength
  apply options4_sender_valid _ whole
  · simp only [List.length_drop, length]
    omega
  · rw [area]
    exact sound
  · rw [area]
    exact sender

theorem echoOptions4_received_budget (s : Machine) (c : Control) (source header : List UInt8) (receivedAt : Nat)
    (sourceLength : source.length = 4) (long : 20 ≤ header.length)
    (exactHeader : header.length = v4Ihl header * 4)
    (accepted : optionFault header.length (header.drop 20) 20 = none)
    (context : c.header = stampHeader4 receivedAt (some source) header) :
    (echoOptions4 s c source).length ≤ 40 := by
  have good := stamped_options_sender receivedAt source header sourceLength long exactHeader accepted
  have goodControl : ∀ option ∈ options4 c.header, byteAt option 1 = option.length ∧
      option.length ≤ 40 ∧ ∀ position, ipv4OptionErrors position
        (.tlv (byteAt option 0) (byteAt option 1) (option.drop 2)) true = [] := by
    rw [context]
    exact good
  obtain ⟨length, fixed, _, _, _⟩ := stampHeader4_routes receivedAt source header sourceLength long exactHeader accepted
  have first := congrArg (fun xs => byteAt xs 0) fixed
  rw [Reassembly4.byteAt_take _ _ _ (by omega), Reassembly4.byteAt_take _ _ _ (by omega)] at first
  have ihl : v4Ihl (stampHeader4 receivedAt (some source) header) = v4Ihl header :=
    congrArg (fun n => n % 16) first
  apply echoOptions4_budget s c source
  · rw [context, length, ihl]
    exact exactHeader
  · intro option found
    obtain ⟨lengthField, _, valid⟩ := goodControl option (List.mem_of_find?_eq_some found)
    have kind := List.find?_some found
    simp only [sourceRoute, Bool.or_eq_true, beq_iff_eq] at kind
    have route : byteAt option 0 = 131 ∨ byteAt option 0 = 137 ∨ byteAt option 0 = 7 := by
      rcases kind with loose | strict
      · exact Or.inl loose
      · exact Or.inr (Or.inl strict)
    exact ((route_bytes_sender_iff 0 option true route lengthField).mp (valid 0)).1
  · intro option found
    obtain ⟨lengthField, small, valid⟩ := goodControl option (List.mem_of_find?_eq_some found)
    have kind : byteAt option 0 = 7 := by simpa using List.find?_some found
    exact (reflect_record_route_sender_valid s.now source option 0 sourceLength kind lengthField small (valid 0)).1

theorem stamped_echo_option_sender (receivedAt reflectedAt : Nat) (source header option : List UInt8)
    (sourceLength : source.length = 4) (long : 20 ≤ header.length)
    (exactHeader : header.length = v4Ihl header * 4)
    (accepted : optionFault header.length (header.drop 20) 20 = none)
    (member : option ∈ options4 (stampHeader4 receivedAt (some source) header))
    (kind : byteAt option 0 = 7 ∨ byteAt option 0 = 68) :
    let out := if byteAt option 0 = 7 then reflectOption4 reflectedAt source option else option
    2 ≤ out.length ∧ byteAt out 0 = byteAt option 0 ∧ byteAt out 1 = out.length ∧
      ∀ position, ipv4OptionErrors position
        (.tlv (byteAt out 0) (byteAt out 1) (out.drop 2)) true = [] := by
  obtain ⟨lengthField, small, valid⟩ := stamped_options_sender receivedAt source header sourceLength
    long exactHeader accepted option member
  rcases kind with record | timestamp
  · simp only [record, ite_true]
    have minimum := ((route_bytes_sender_iff 0 option true (Or.inr (Or.inr record)) lengthField).mp
      (valid 0)).1
    obtain ⟨outLength, outPrefix, outValid⟩ := reflect_record_route_sender_valid reflectedAt source option 0
      sourceLength record lengthField small (valid 0)
    obtain ⟨outKind, outField⟩ := option_framing_bytes outPrefix
    refine ⟨by omega, outKind.trans record, outField.trans (lengthField.trans outLength.symm), ?_⟩
    intro position
    exact option_error_position 0 position _ true outValid
  · have notRecord : byteAt option 0 ≠ 7 := by omega
    simp only [notRecord, ite_false]
    have minimum := ((timestamp_bytes_sender_iff 0 option timestamp lengthField).mp (valid 0)).1
    exact ⟨by omega, trivial, lengthField, valid⟩

theorem raw_tlv_metadata (kind length : Nat) (left right : List UInt8) :
    (decodeIpv4Option (.tlv kind length left)).onceKind = (decodeIpv4Option (.tlv kind length right)).onceKind ∧
    (decodeIpv4Option (.tlv kind length left)).isSourceRoute = (decodeIpv4Option (.tlv kind length right)).isSourceRoute := by
  unfold decodeIpv4Option
  dsimp only
  by_cases security : kind = 130 ∧ length = 11 <;>
    by_cases stream : kind = 136 ∧ length = 4 <;>
    by_cases alert : kind = 148 <;>
    by_cases timestamp : kind = 68 <;>
    by_cases loose : kind = 131 <;>
    by_cases strict : kind = 137 <;>
    by_cases record : kind = 7 <;>
    simp_all only [ite_true, ite_false, Ipv4Option.onceKind, Ipv4Option.isSourceRoute, and_self]

theorem reflected_raw_metadata (now : Nat) (source : List UInt8) (raw : RawOption) :
    (decodeIpv4Option (reflectedRawOption now source raw)).onceKind = (decodeIpv4Option raw).onceKind ∧
    (decodeIpv4Option (reflectedRawOption now source raw)).isSourceRoute = (decodeIpv4Option raw).isSourceRoute := by
  cases raw with
  | single kind => exact ⟨rfl, rfl⟩
  | tlv kind length data => exact raw_tlv_metadata kind length _ data

theorem frame_positions_ge (position : Nat) (area : List UInt8) :
    ∀ item ∈ (frameIpv4Options position area).items, position ≤ item.1 := by
  fun_induction frameIpv4Options position area <;>
    simp_all +zetaDelta [List.mem_cons]
  case case3 pos t rest nop framed ih =>
    intro a b member
    exact Nat.le_of_lt (ih a b member)
  case case6 pos t notEnd notNop len data framed fits ih =>
    intro a b member
    have bound := ih a b member
    omega

theorem frame_positions_ordered (position : Nat) (area : List UInt8) :
    (frameIpv4Options position area).items.Pairwise (fun a b => a.1 < b.1) := by
  fun_induction frameIpv4Options position area <;>
    simp_all +zetaDelta [List.pairwise_cons]
  all_goals
    intro first second member
    have bound := frame_positions_ge _ _ (first, second) member
    omega

theorem sender_apart_members (items : List (Nat × RawOption))
    (apart : items.Pairwise (fun a b => SenderApart (decodeIpv4Option a.2) (decodeIpv4Option b.2)))
    (a b : Nat × RawOption) (first : a ∈ items) (second : b ∈ items) (different : a ≠ b) :
    SenderApart (decodeIpv4Option a.2) (decodeIpv4Option b.2) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp first
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp second
  by_cases before : i < j
  · exact List.pairwise_iff_getElem.mp apart i j hi hj before
  · have unequal : i ≠ j := by intro same; subst j; exact different rfl
    exact (List.pairwise_iff_getElem.mp apart j i hj hi (by omega)).symm

theorem stamped_item_metadata (now : Nat) (source : List UInt8) (before after : Nat × RawOption)
    (related : StampedItem now source before after) :
    (decodeIpv4Option after.2).onceKind = (decodeIpv4Option before.2).onceKind ∧
    (decodeIpv4Option after.2).isSourceRoute = (decodeIpv4Option before.2).isSourceRoute := by
  rcases related.2 with same | reflected
  · rw [same]; exact ⟨rfl, rfl⟩
  · rw [reflected]; exact reflected_raw_metadata now source before.2

theorem stampArea_sender_policy (now : Nat) (source area : List UInt8)
    (sourceLength : source.length = 4) (fuel : Nat) (fresh : Bool)
    (enough : area.length ≤ fuel) (small : area.length ≤ 40)
    (framed : (frameIpv4Options 20 area).error = none)
    (clear : ∀ item ∈ (frameIpv4Options 20 area).items, ipv4OptionErrors item.1 item.2 true = [])
    (apart : (frameIpv4Options 20 area).items.Pairwise
      (fun a b => SenderApart (decodeIpv4Option a.2) (decodeIpv4Option b.2)))
    (padding : ∀ index, index < (frameIpv4Options 20 area).padding.length →
      byteAt (frameIpv4Options 20 area).padding index = 0) :
    (stampArea now (some source) fresh fuel area).length = area.length ∧
    ∀ error, ¬ Ipv4OptionsError (stampArea now (some source) fresh fuel area) error true := by
  obtain ⟨length, framedOut, _, provenance, paddingEq⟩ := stampArea_details now source sourceLength area
    20 fuel fresh true enough framed clear
  obtain ⟨_, _, clearOut⟩ := stampArea_sender_valid now source sourceLength area 20 fuel fresh true
    enough small framed clear
  refine ⟨length, sender_options_no_errors _ framedOut clearOut ?_ ?_⟩
  · apply List.Pairwise.imp_of_mem ?_ (frame_positions_ordered 20 _)
    intro a b first second ordered
    obtain ⟨oldA, oldAMember, relatedA⟩ := provenance a first
    obtain ⟨oldB, oldBMember, relatedB⟩ := provenance b second
    have different : oldA ≠ oldB := by
      intro same
      have positionA := relatedA.1
      have positionB := relatedB.1
      rw [same] at positionA
      omega
    have original := sender_apart_members _ apart oldA oldB oldAMember oldBMember different
    obtain ⟨kindA, sourceA⟩ := stamped_item_metadata now source oldA a relatedA
    obtain ⟨kindB, sourceB⟩ := stamped_item_metadata now source oldB b relatedB
    simpa only [SenderApart, kindA, kindB, sourceA, sourceB] using original
  · rw [paddingEq]
    exact padding

theorem stampArea_zeros (now : Nat) (source : Option (List UInt8)) (fresh : Bool) (fuel count : Nat) :
    stampArea now source fresh fuel (List.replicate count 0) = List.replicate count 0 := by
  cases fuel <;> cases count <;> rfl

theorem stampArea_append_zeros (now : Nat) (source : Option (List UInt8)) (fresh : Bool)
    (fuel : Nat) (area : List UInt8) (position count : Nat) (enough : area.length ≤ fuel)
    (framed : (frameIpv4Options position area).error = none) :
    stampArea now source fresh (fuel + count) (area ++ List.replicate count 0) =
      stampArea now source fresh fuel area ++ List.replicate count 0 := by
  cases area with
  | nil => simp [stampArea, stampArea_zeros]
  | cons kind rest =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have plus : fuel + 1 + count = (fuel + count) + 1 := by omega
      rw [plus]
      by_cases ending : kind.toNat = 0
      · simp only [List.cons_append]
        conv_lhs => rw [stampArea.eq_def]; simp only [ending, ite_true]
        conv_rhs => rw [stampArea.eq_def]; simp only [ending, ite_true]
        rfl
      · by_cases nop : kind.toNat = 1
        · have tailFrame : (frameIpv4Options (position + 1) rest).error = none := by
            rw [frameIpv4Options.eq_def] at framed
            simpa only [ending, nop, Nat.reduceEqDiff, ite_true, ite_false] using framed
          have ih := stampArea_append_zeros now source fresh fuel rest (position + 1) count
            (by simp only [List.length_cons] at enough; omega) tailFrame
          simp only [List.cons_append]
          conv_lhs => rw [stampArea.eq_def]; simp only [ending, nop, ite_false, ite_true]
          conv_rhs => rw [stampArea.eq_def]; simp only [ending, nop, ite_false, ite_true]
          exact congrArg (List.cons kind) ih
        · cases rest with
          | nil =>
            rw [frameIpv4Options.eq_def] at framed
            simp only [ending, nop, ite_false] at framed
            cases framed
          | cons length data =>
            have fits : ¬ (length.toNat < 2 ∨ length.toNat - 2 > data.length) := by
              by_contra bad
              rw [frameIpv4Options.eq_def] at framed
              simp only [ending, nop, ite_false, bad, ite_true] at framed
              cases framed
            have tailFrame : (frameIpv4Options (position + length.toNat)
                (data.drop (length.toNat - 2))).error = none := by
              rw [frameIpv4Options.eq_def] at framed
              simpa only [ending, nop, ite_false, fits] using framed
            have ih := stampArea_append_zeros now source fresh fuel (data.drop (length.toNat - 2))
              (position + length.toNat) count (by
                simp only [List.length_drop]
                simp only [List.length_cons] at enough
                omega) tailFrame
            simp only [List.cons_append]
            conv_lhs => rw [stampArea.eq_def]; simp only [ending, nop, ite_false]
            conv_rhs => rw [stampArea.eq_def]; simp only [ending, nop, ite_false]
            simp only [List.take_append_of_le_length (by omega : length.toNat - 2 ≤ data.length),
              List.drop_append_of_le_length (by omega : length.toNat - 2 ≤ data.length)]
            rw [ih, List.append_assoc]
termination_by fuel

theorem stampArea_sender_policy_padded (now : Nat) (source area : List UInt8)
    (sourceLength : source.length = 4) (fresh : Bool) (count : Nat)
    (small : area.length + count ≤ 40)
    (framedArea : (frameIpv4Options 20 area).error = none)
    (framed : (frameIpv4Options 20 (area ++ List.replicate count 0)).error = none)
    (clear : ∀ item ∈ (frameIpv4Options 20 (area ++ List.replicate count 0)).items,
      ipv4OptionErrors item.1 item.2 true = [])
    (apart : (frameIpv4Options 20 (area ++ List.replicate count 0)).items.Pairwise
      (fun a b => SenderApart (decodeIpv4Option a.2) (decodeIpv4Option b.2)))
    (padding : ∀ index, index < (frameIpv4Options 20 (area ++ List.replicate count 0)).padding.length →
      byteAt (frameIpv4Options 20 (area ++ List.replicate count 0)).padding index = 0) :
    ∀ error, ¬ Ipv4OptionsError
      (stampArea now (some source) fresh area.length area ++ List.replicate count 0) error true := by
  have result := (stampArea_sender_policy now source (area ++ List.replicate count 0) sourceLength
    (area.length + count) fresh (by simp) (by simpa using small) framed clear apart padding).2
  rw [stampArea_append_zeros now (some source) fresh area.length area 20 count (Nat.le_refl _) framedArea] at result
  exact result

theorem stampArea_sender_policy_of_valid (now : Nat) (source area : List UInt8)
    (sourceLength : source.length = 4) (fuel : Nat) (fresh : Bool)
    (enough : area.length ≤ fuel) (small : area.length ≤ 40)
    (valid : ∀ error, ¬ Ipv4OptionsError area error true) :
    (stampArea now (some source) fresh fuel area).length = area.length ∧
    ∀ error, ¬ Ipv4OptionsError (stampArea now (some source) fresh fuel area) error true := by
  obtain ⟨framed, clear, apart, padding⟩ := sender_options_facts area valid
  exact stampArea_sender_policy now source area sourceLength fuel fresh enough small framed clear apart padding

theorem stampArea_sender_padded_of_valid (now : Nat) (source area : List UInt8)
    (sourceLength : source.length = 4) (fresh : Bool) (count : Nat)
    (small : area.length + count ≤ 40)
    (validArea : ∀ error, ¬ Ipv4OptionsError area error true)
    (validPadded : ∀ error, ¬ Ipv4OptionsError (area ++ List.replicate count 0) error true) :
    ∀ error, ¬ Ipv4OptionsError
      (stampArea now (some source) fresh area.length area ++ List.replicate count 0) error true := by
  obtain ⟨framedArea, _, _, _⟩ := sender_options_facts area validArea
  obtain ⟨framed, clear, apart, padding⟩ := sender_options_facts _ validPadded
  exact stampArea_sender_policy_padded now source area sourceLength fresh count small framedArea framed clear apart padding

#print axioms reflect_record_route_sender
#print axioms reflect_record_route_sender_valid
#print axioms options4_octets
#print axioms selected_option_budget
#print axioms echoOptions4_budget
#print axioms stamped_echo_option_sender
#print axioms stampArea_sender_policy_of_valid
#print axioms stampArea_sender_padded_of_valid
#print axioms stampArea_sender_policy
#print axioms stampArea_append_zeros
#print axioms stampArea_sender_policy_padded
#print axioms stampArea_sender_valid
#print axioms echoOptions4_received_budget

end IpSpec.Interface
