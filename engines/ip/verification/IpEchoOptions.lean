import IpEngineSpec
import IpSatisfiable

namespace IpSpec.Interface

open FictionetSpec.Ip

/-- The substantive octets of a framed option. Single-octet padding and
No Operation have no role in a reflected source route or timestamp. -/
def substantiveOption : Nat × RawOption → Option (List UInt8)
  | (_, .single _) => none
  | (_, .tlv kind length data) =>
    some ([UInt8.ofNat kind, UInt8.ofNat length] ++ data)

/-- The raw option view used by the engine is the substantive part of the
protocol framing, whenever framing succeeds. There is one header parser. -/
theorem optionList_frame (area : List UInt8) (position fuel : Nat)
    (enough : area.length ≤ fuel) (sound : (frameIpv4Options position area).error = none) :
    optionList fuel area = (frameIpv4Options position area).items.filterMap substantiveOption := by
  induction fuel generalizing area position with
  | zero =>
    have empty : area = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst area
    simp [optionList, frameIpv4Options]
  | succ fuel ih =>
    cases area with
    | nil => simp [optionList, frameIpv4Options]
    | cons kind rest =>
      rw [optionList.eq_def]
      rw [frameIpv4Options.eq_def] at sound ⊢
      by_cases zero : kind.toNat = 0
      · simp only [zero, ite_true, List.filterMap_cons, substantiveOption,
          List.filterMap_nil]
      · by_cases one : kind.toNat = 1
        · simp only [one, ite_true] at sound ⊢
          have child := ih rest (position + 1) (by simpa using enough) sound
          simpa [List.filterMap_cons, substantiveOption] using child
        · simp only [zero, one, ite_false] at sound ⊢
          cases rest with
          | nil => cases sound
          | cons length data =>
            by_cases malformed : length.toNat < 2 ∨ length.toNat - 2 > data.length
            · simp only [malformed, ite_true] at sound
              cases sound
            · simp only [malformed, ite_false] at sound ⊢
              have room : (data.drop (length.toNat - 2)).length ≤ fuel := by
                simp only [List.length_cons] at enough
                simp only [List.length_drop]
                omega
              have child := ih (data.drop (length.toNat - 2))
                (position + length.toNat) room sound
              rw [child]
              simp [substantiveOption]

/-- Every successful option interpretation is exactly the shared decoder
applied to the framed items. The check can report errors, not alter meanings. -/
theorem interpreted_options (items : List (Nat × RawOption)) (sending : Bool)
    (options : List (Nat × Ipv4Option)) (h : interpretAll items sending = .ok options) :
    options = items.map (fun item => (item.1, decodeIpv4Option item.2)) := by
  induction items generalizing options with
  | nil => simpa [interpretAll] using h.symm
  | cons item rest ih =>
    obtain ⟨position, raw⟩ := item
    simp only [interpretAll] at h
    cases first : interpretIpv4Option position raw sending with
    | error e => rw [first] at h; cases h
    | ok option =>
      rw [first] at h
      cases later : interpretAll rest sending with
      | error e => rw [later] at h; cases h
      | ok tail =>
        have meaning : option = decodeIpv4Option raw := by
          unfold interpretIpv4Option at first
          split at first
          · exact (Except.ok.inj first).symm
          · cases first
        rw [later] at h
        cases h
        simp [meaning, ih _ later]

theorem interpret_clear_options (items : List (Nat × RawOption)) (sending : Bool)
    (clear : ∀ item ∈ items, ipv4OptionErrors item.1 item.2 sending = []) :
    interpretAll items sending = .ok (items.map (fun item => (item.1, decodeIpv4Option item.2))) := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨position, raw⟩ := item
    have head : interpretIpv4Option position raw sending = .ok (decodeIpv4Option raw) := by
      simp [interpretIpv4Option, clear (position, raw) (by simp)]
    have tail := ih (fun item member => clear item (by simp [member]))
    simp only [interpretAll]
    rw [head, tail]
    rfl

/-- Sender option validity guarantees both complete framing and a semantic
interpretation; it cannot certify an area that the shared decoder refuses. -/
theorem sender_options_interpreted (area : List UInt8)
    (valid : ∀ error, ¬ Ipv4OptionsError area error true) :
    (frameIpv4Options 20 area).error = none ∧
      interpretAll (frameIpv4Options 20 area).items true =
        .ok ((frameIpv4Options 20 area).items.map
          (fun item => (item.1, decodeIpv4Option item.2))) := by
  have framed : (frameIpv4Options 20 area).error = none := by
    cases failed : (frameIpv4Options 20 area).error with
    | none => rfl
    | some error => exact False.elim (valid error (Or.inl failed))
  refine ⟨framed, interpret_clear_options _ true ?_⟩
  intro item member
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro error among
  exact valid error (Or.inr (Or.inl ⟨item.1, item.2, member, among⟩))

def SenderApart (a b : Ipv4Option) : Prop :=
  (∀ kind, a.onceKind = some kind → b.onceKind ≠ some kind) ∧
    ¬ (a.isSourceRoute = true ∧ b.isSourceRoute = true)

theorem SenderApart.symm {a b : Ipv4Option} (h : SenderApart a b) : SenderApart b a := by
  exact ⟨fun kind second first => h.1 kind first second,
    fun both => h.2 ⟨both.2, both.1⟩⟩

/-- Complete framing, local option validity, sender multiplicity and zero
padding discharge every clause of the protocol's sender option validator. -/
theorem sender_options_no_errors (area : List UInt8)
    (framed : (frameIpv4Options 20 area).error = none)
    (clear : ∀ item ∈ (frameIpv4Options 20 area).items,
      ipv4OptionErrors item.1 item.2 true = [])
    (apart : (frameIpv4Options 20 area).items.Pairwise
      (fun a b => SenderApart (decodeIpv4Option a.2) (decodeIpv4Option b.2)))
    (padding : ∀ index, index < (frameIpv4Options 20 area).padding.length →
      byteAt (frameIpv4Options 20 area).padding index = 0) :
    ∀ error, ¬ Ipv4OptionsError area error true := by
  have pair : ∀ (i j : Nat) (a b : Nat × RawOption), i < j → (frameIpv4Options 20 area).items[i]? = some a →
      (frameIpv4Options 20 area).items[j]? = some b →
      SenderApart (decodeIpv4Option a.2) (decodeIpv4Option b.2) := by
    intro i j a b ordered first second
    obtain ⟨iBound, rfl⟩ := List.getElem?_eq_some_iff.mp first
    obtain ⟨jBound, rfl⟩ := List.getElem?_eq_some_iff.mp second
    exact List.pairwise_iff_getElem.mp apart i j iBound jBound ordered
  intro error problem
  rcases problem with badFrame | ⟨position, raw, member, among⟩ |
      ⟨i, j, pi, pj, ri, rj, kind, ordered, first, second, kindFirst, kindSecond, _⟩ |
      ⟨i, j, pi, pj, ri, rj, ordered, first, second, sourceFirst, sourceSecond, _, _⟩ |
      ⟨index, inside, nonzero, _⟩
  · rw [framed] at badFrame
    cases badFrame
  · rw [clear (position, raw) member] at among
    cases among
  · exact (pair i j (pi, ri) (pj, rj) ordered first second).1 kind kindFirst kindSecond
  · exact (pair i j (pi, ri) (pj, rj) ordered first second).2 ⟨sourceFirst, sourceSecond⟩
  · exact nonzero (padding index inside)

theorem source_route_has_kind (option : Ipv4Option) (source : option.isSourceRoute = true) :
    ∃ kind, option.onceKind = some kind := by
  cases option <;> simp_all [Ipv4Option.isSourceRoute, Ipv4Option.onceKind]

/-- The complete validator also yields the separate facts needed when a
timestamp-stamping pass changes option data while retaining sender kinds. -/
theorem sender_options_facts (area : List UInt8)
    (valid : ∀ error, ¬ Ipv4OptionsError area error true) :
    (frameIpv4Options 20 area).error = none ∧
      (∀ item ∈ (frameIpv4Options 20 area).items,
        ipv4OptionErrors item.1 item.2 true = []) ∧
      (frameIpv4Options 20 area).items.Pairwise
        (fun a b => SenderApart (decodeIpv4Option a.2) (decodeIpv4Option b.2)) ∧
      (∀ index, index < (frameIpv4Options 20 area).padding.length →
        byteAt (frameIpv4Options 20 area).padding index = 0) := by
  refine ⟨(sender_options_interpreted area valid).1, ?_, ?_, ?_⟩
  · intro item member
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro error among
    exact valid error (Or.inr (Or.inl ⟨item.1, item.2, member, among⟩))
  · rw [List.pairwise_iff_getElem]
    intro i j iBound jBound ordered
    let first := (frameIpv4Options 20 area).items[i]
    let second := (frameIpv4Options 20 area).items[j]
    have firstAt : (frameIpv4Options 20 area).items[i]? = some first := List.getElem?_eq_getElem iBound
    have secondAt : (frameIpv4Options 20 area).items[j]? = some second := List.getElem?_eq_getElem jBound
    have different : ∀ kind, (decodeIpv4Option first.2).onceKind = some kind →
        (decodeIpv4Option second.2).onceKind ≠ some kind := by
      intro kind firstKind secondKind
      exact valid (.optionDuplicate second.1) (Or.inr (Or.inr (Or.inl
        ⟨i, j, first.1, second.1, first.2, second.2, kind, ordered, firstAt,
          secondAt, firstKind, secondKind, rfl⟩)))
    refine ⟨different, ?_⟩
    rintro ⟨firstSource, secondSource⟩
    by_cases same : (decodeIpv4Option first.2).onceKind = (decodeIpv4Option second.2).onceKind
    · obtain ⟨kind, firstKind⟩ := source_route_has_kind _ firstSource
      exact different kind firstKind (same.symm.trans firstKind)
    · exact valid (.twoSourceRoutes second.1) (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, j, first.1, second.1, first.2, second.2, ordered, firstAt, secondAt,
          firstSource, secondSource, same, rfl⟩))))
  · intro index inside
    by_contra nonzero
    exact valid (.nonzeroPadding ((frameIpv4Options 20 area).padStart + index))
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨index, inside, nonzero, rfl⟩))))

def FramedRaw : RawOption → Prop
  | .single kind => kind = 0 ∨ kind = 1
  | .tlv kind length data =>
    kind < 256 ∧ kind ≠ 0 ∧ kind ≠ 1 ∧ length < 256 ∧ length = data.length + 2

/-- Framing retains complete substantive options whose type and length
really are single wire octets. -/
theorem frame_raw_shape (position : Nat) (area : List UInt8) :
    ∀ item ∈ (frameIpv4Options position area).items, FramedRaw item.2 := by
  fun_induction frameIpv4Options position area <;>
    simp_all +zetaDelta [FramedRaw, List.mem_cons, List.length_take]
  all_goals
    repeat' apply And.intro
    all_goals first | exact UInt8.toNat_lt_size _ | omega

/-- Interpreting a substantive option's retained octets recovers the shared
framed-option meaning, without a second interpretation of its addresses. -/
theorem substantive_decodes (item : Nat × RawOption) (valid : FramedRaw item.2)
    (bytes : List UInt8) (kept : substantiveOption item = some bytes) :
    decodeIpv4Option (.tlv (byteAt bytes 0) (byteAt bytes 1) (bytes.drop 2)) =
      decodeIpv4Option item.2 := by
  obtain ⟨position, raw⟩ := item
  cases raw with
  | single kind => cases kept
  | tlv kind length data =>
    obtain ⟨kindBound, _, _, lengthBound, _⟩ := valid
    simp only [substantiveOption, Option.some.injEq] at kept
    subst bytes
    simp [byteAt, Nat.mod_eq_of_lt kindBound, Nat.mod_eq_of_lt lengthBound]

theorem substantive_source (item : Nat × RawOption) (valid : FramedRaw item.2) :
    match substantiveOption item with
    | none => (decodeIpv4Option item.2).isSourceRoute = false
    | some bytes => sourceRoute bytes = (decodeIpv4Option item.2).isSourceRoute := by
  obtain ⟨position, raw⟩ := item
  cases raw with
  | single kind =>
    simp only [substantiveOption]
    cases kind <;> simp [decodeIpv4Option, Ipv4Option.isSourceRoute]
  | tlv kind length data =>
    obtain ⟨bound, _, _, _, _⟩ := valid
    simp only [substantiveOption]
    by_cases loose : kind = 131
    · subst kind
      simp [sourceRoute, byteAt, decodeIpv4Option, Ipv4Option.isSourceRoute]
    by_cases strict : kind = 137
    · subst kind
      simp [sourceRoute, byteAt, decodeIpv4Option, Ipv4Option.isSourceRoute]
    have rawType : byteAt ([UInt8.ofNat kind, UInt8.ofNat length] ++ data) 0 = kind := by
      simp [byteAt, Nat.mod_eq_of_lt bound]
    change ((byteAt _ 0 == 131) || (byteAt _ 0 == 137)) = _
    rw [rawType]
    have notSource : (kind == 131 || kind == 137) = false := by simp [loose, strict]
    rw [notSource]
    simp only [decodeIpv4Option, loose, strict, ite_false]
    repeat' split
    all_goals rfl

/-- Selecting a source route from retained raw option octets is exactly
selecting it from the protocol's interpreted option list. -/
theorem find_source_options (items : List (Nat × RawOption))
    (valid : ∀ item ∈ items, FramedRaw item.2) :
    ((items.filterMap substantiveOption).find? sourceRoute).map
        (fun bytes => decodeIpv4Option (.tlv (byteAt bytes 0) (byteAt bytes 1) (bytes.drop 2))) =
      (items.map (fun item => decodeIpv4Option item.2)).find? Ipv4Option.isSourceRoute := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    have head := valid item (by simp)
    have tail : ∀ item ∈ rest, FramedRaw item.2 := fun item member => valid item (by simp [member])
    have predicate := substantive_source item head
    cases kept : substantiveOption item with
    | none =>
      rw [kept] at predicate
      change (decodeIpv4Option item.2).isSourceRoute = false at predicate
      simpa only [List.filterMap_cons, kept, List.map_cons, List.find?_cons, predicate,
        Bool.false_eq_true, ite_false] using ih tail
    | some bytes =>
      rw [kept] at predicate
      change sourceRoute bytes = (decodeIpv4Option item.2).isSourceRoute at predicate
      have meaning := substantive_decodes item head bytes kept
      by_cases chosen : sourceRoute bytes = true
      · simp only [List.filterMap_cons, kept, List.map_cons, List.find?_cons, ← predicate,
          chosen, Option.map_some, meaning]
      · simpa only [List.filterMap_cons, kept, List.map_cons, List.find?_cons, ← predicate,
          chosen, ite_false] using ih tail

theorem header_source_options (header : List UInt8)
    (framed : (frameIpv4Options 20 ((header4 header).drop 20)).error = none) :
    ((options4 header).find? sourceRoute).map
        (fun bytes => decodeIpv4Option (.tlv (byteAt bytes 0) (byteAt bytes 1) (bytes.drop 2))) =
      ((frameIpv4Options 20 ((header4 header).drop 20)).items.map
        (fun item => decodeIpv4Option item.2)).find? Ipv4Option.isSourceRoute := by
  have enough : ((header4 header).drop 20).length ≤ v4Ihl header * 4 := by
    simp only [header4, List.length_drop, List.length_take]
    omega
  rw [options4, optionList_frame _ 20 _ enough framed]
  exact find_source_options _ (frame_raw_shape _ _)

/-- The route builder consumes precisely the first source route in the
shared interpreted header. -/
theorem returnRoute4_interpreted (c : Control)
    (framed : (frameIpv4Options 20 ((header4 c.header).drop 20)).error = none) :
    returnRoute4 c =
      match ((frameIpv4Options 20 ((header4 c.header).drop 20)).items.map
          (fun item => decodeIpv4Option item.2)).find? Ipv4Option.isSourceRoute with
      | some (.looseSourceRoute _ route) => returnRouteBytes4 c.source 131 route
      | some (.strictSourceRoute _ route) => returnRouteBytes4 c.source 137 route
      | _ => (c.source, []) := by
  rw [← header_source_options c.header framed]
  unfold returnRoute4
  cases (options4 c.header).find? sourceRoute with
  | none => rfl
  | some bytes =>
    simp only [Option.map_some]
    cases decodeIpv4Option (.tlv (byteAt bytes 0) (byteAt bytes 1) (bytes.drop 2)) <;> rfl

/-- Reversal uses the first gateway as the IP destination and adds the peer
as the final option entry, so it never expands the recorded address area. -/
theorem returnRouteBytes4_length (source : List UInt8) (kind : UInt8)
    (recorded : List (BitVec 32)) :
    (returnRouteBytes4 source kind recorded).2.flatten.length ≤ 3 + 4 * recorded.length := by
  let address := BitVec.ofNat 32 (be32 source 0)
  let gateways := if recorded.head? = some address then recorded.drop 1 else recorded
  have fewer : gateways.length ≤ recorded.length := by
    unfold gateways
    split <;> simp
  unfold returnRouteBytes4
  change (match gateways.reverse with
    | [] => (source, [[kind, 3, 4]])
    | first :: rest =>
      let data := (rest ++ [address]).flatMap (fun a : BitVec 32 => natBytes 4 a.toNat)
      (natBytes 4 first.toNat, [[kind, UInt8.ofNat (3 + data.length), 4] ++ data])).2.flatten.length ≤ _
  cases reverse : gateways.reverse with
  | nil => simp
  | cons first rest =>
    have lengths := congrArg List.length reverse
    simp only [List.length_reverse, List.length_cons] at lengths
    simp [natBytes, List.length_flatMap, Nat.mul_comm]
    omega

theorem returnRoute4_length (c : Control) (option : List UInt8)
    (found : (options4 c.header).find? sourceRoute = some option) (long : 3 ≤ option.length) :
    (returnRoute4 c).2.flatten.length ≤ option.length := by
  have kind := List.find?_some found
  simp only [sourceRoute, Bool.or_eq_true, beq_iff_eq] at kind
  rcases kind with which | which <;>
    simp [returnRoute4, found, decodeIpv4Option, which]
  all_goals
    have bound := returnRouteBytes4_length c.source (UInt8.ofNat (byteAt option 0))
      (addrList (option.drop 3))
    rw [which] at bound
    have routeLength : (addrList (option.drop 3)).length = (option.length - 3) / 4 := by
      simp [addrList, List.length_drop]
    simp only [List.length_flatten] at bound
    rw [routeLength] at bound
    have room : 3 + 4 * ((option.length - 3) / 4) ≤ option.length := by omega
    exact Nat.le_trans bound room

theorem addrList_natBytes_cons (address : BitVec 32) (tail : List UInt8) :
    addrList (natBytes 4 address.toNat ++ tail) = address :: addrList tail := by
  have size : (natBytes 4 address.toNat).length = 4 := by simp [natBytes]
  have shifted (k : Nat) : be32 (natBytes 4 address.toNat ++ tail) (4 + 4 * k) =
      be32 tail (4 * k) := by
    have byte (i : Nat) : byteAt (natBytes 4 address.toNat ++ tail) (4 + i) = byteAt tail i := by
      rw [← size]
      exact IpSatisfiable.byteAt_append_length _ _ i
    simp only [be32_eq, Nat.add_assoc, byte]
  have shifted' (k : Nat) : be32 (natBytes 4 address.toNat ++ tail) (4 * (k + 1)) =
      be32 tail (4 * k) := by
    rw [show 4 * (k + 1) = 4 + 4 * k by omega]
    exact shifted k
  simp only [addrList, List.length_append, size]
  rw [show (4 + tail.length) / 4 = tail.length / 4 + 1 by omega,
    List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.mul_zero]
  rw [IpSatisfiable.be32_natBytes]
  simp only [Nat.mod_eq_of_lt address.isLt, BitVec.ofNat_toNat]
  congr 1

/-- The serializer used by return source routes is inverse to the shared
option decoder's list of IPv4 addresses. -/
theorem addrList_natBytes (route : List (BitVec 32)) :
    addrList (route.flatMap (fun address => natBytes 4 address.toNat)) = route := by
  induction route with
  | nil => simp [addrList]
  | cons address rest ih => simpa only [List.flatMap_cons, addrList_natBytes_cons] using congrArg (address :: ·) ih

theorem addr4_natBytes (address : BitVec 32) : addr4 (natBytes 4 address.toNat) = address := by
  have decoded : be32 (natBytes 4 address.toNat) 0 = address.toNat := by
    simpa only [List.append_nil, Nat.mod_eq_of_lt address.isLt] using
      IpSatisfiable.be32_natBytes [] address.toNat
  change BitVec.ofNat 32 (be32 (natBytes 4 address.toNat) 0) = address
  rw [decoded]
  simp

theorem decode_source_route (kind : Nat) (route : List (BitVec 32))
    (recognized : kind = 131 ∨ kind = 137) :
    decodeIpv4Option (.tlv kind (3 + 4 * route.length)
      ([4] ++ route.flatMap (fun address => natBytes 4 address.toNat))) =
      if kind = 131 then .looseSourceRoute 4 route else .strictSourceRoute 4 route := by
  rcases recognized with rfl | rfl <;>
    simp [decodeIpv4Option, byteAt, addrList_natBytes]

/-- Framing a serialized complete option consumes exactly its allocated
area and continues at the following option, without interpreting padding as
addresses or silently shortening its data. -/
theorem frame_tlv_append (position : Nat) (kind : UInt8) (length : Nat)
    (data tail : List UInt8) (notEnd : kind.toNat ≠ 0) (notNop : kind.toNat ≠ 1)
    (size : length = data.length + 2) (bound : length < 256) :
    frameIpv4Options position ([kind, UInt8.ofNat length] ++ data ++ tail) =
      { frameIpv4Options (position + length) tail with
        items := (position, .tlv kind.toNat length data) ::
          (frameIpv4Options (position + length) tail).items } := by
  have field : (UInt8.ofNat length).toNat = length := by simp [Nat.mod_eq_of_lt bound]
  have amount : length - 2 = data.length := by omega
  have full : ¬ (length < 2 ∨ length - 2 > (data ++ tail).length) := by
    simp only [List.length_append]
    omega
  rw [frameIpv4Options.eq_def]
  simp only [List.cons_append, List.nil_append, notEnd, notNop, ite_false, field]
  rw [ite_eq_right full]
  simp only [amount, List.take_left, List.drop_left]

#print axioms optionList_frame
#print axioms interpreted_options
#print axioms sender_options_interpreted
#print axioms sender_options_no_errors
#print axioms sender_options_facts
#print axioms frame_raw_shape
#print axioms substantive_decodes
#print axioms substantive_source
#print axioms find_source_options
#print axioms header_source_options
#print axioms returnRoute4_interpreted
#print axioms returnRoute4_length
#print axioms addrList_natBytes
#print axioms addr4_natBytes
#print axioms decode_source_route
#print axioms frame_tlv_append

end IpSpec.Interface
