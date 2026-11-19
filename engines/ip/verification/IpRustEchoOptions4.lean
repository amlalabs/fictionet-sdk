import IpRustHeld4
import IpRustSendOptions
import IpEchoOrigin4

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)
open FictionetSpec.Ip (byteAt natBytes overwrite frameIpv4Options)

namespace IpRust

set_option maxRecDepth 8192

/-- The first matching option on the translated walk, retaining its offset
and its length field. -/
def findOption4From (p : List UInt8) (L kind o : Nat) : Option (Nat × Nat) :=
  if more : o < L then
    if byteAt p o = kind then some (o, byteAt p (o + 1))
    else findOption4From p L kind (endNat p L o)
  else none
termination_by L - o
decreasing_by have := endNat_gt p L o more; omega

theorem find_option4_loop_spec (h : Slice U8) (L : Usize) (small : L.val ≤ 60) :
    ∀ n (o : Usize) (found : Option (Usize × Usize)), L.val - o.val = n →
      options.find_option4_loop h L kind o found ⦃ out =>
        out.map (fun x => (x.1.val, x.2.val)) =
          (found.map (fun x => (x.1.val, x.2.val))).or
            (findOption4From (octets h.val) L.val kind.val o.val) ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro o found hn
    unfold options.find_option4_loop
    rw [findOption4From]
    by_cases more : o.val < L.val
    · have go : o < L := (UScalar.lt_equiv _ _).mpr more
      simp only [go, more, ↓reduceIte, ↓reduceDIte]
      obtain ⟨b, hb, hbv⟩ := byte_at_spec h o
      obtain ⟨next, hnext, nextv⟩ := ok_of_spec (option_end_step h L o (by omega))
      have progress := endNat_gt (octets h.val) L.val o.val more
      simp only [hb, bind_ok]
      cases found with
      | some pair =>
        simp only [core.option.Option.is_none, Option.isNone, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, bind_ok]
        simp only [hnext, bind_ok]
        obtain ⟨out, run, value⟩ := ok_of_spec (ih _ (by omega) next (some pair) rfl)
        rw [run]
        simpa using value
      | none =>
        simp only [core.option.Option.is_none, Option.isNone, Bool.true_and, decide_eq_true_eq]
        by_cases same : b = kind
        · simp only [same, ↓reduceIte]
          have matched : byteAt (octets h.val) o.val = kind.val := by
            rw [← hbv, same]
          simp only [matched, ↓reduceIte]
          step
          step
          step
          rename_i b1 b1v
          simp only [hnext, bind_ok]
          obtain ⟨out, run, value⟩ := ok_of_spec (ih _ (by omega) next (some (o, x)) rfl)
          rw [run]
          simpa [WP.spec_ok, x_post, U8.cast_Usize_val_eq, b1v, found1_post] using value
        · have different : byteAt (octets h.val) o.val ≠ kind.val := by
            intro equal
            apply same
            exact UScalar.eq_of_val_eq (hbv.trans equal)
          simp only [same, different, ↓reduceIte, hnext, bind_ok]
          obtain ⟨out, run, value⟩ := ok_of_spec (ih _ (by omega) next none rfl)
          rw [run]
          simpa only [Option.map_none, Option.none_or, nextv, WP.spec_ok] using value
    · have stop : ¬ o < L := fun lt => more ((UScalar.lt_equiv _ _).mp lt)
      simp [stop, more]

theorem find_option4_value (h : Slice U8) (L : Usize) (kind : U8)
    (small : L.val ≤ 60) :
    options.find_option4 h L kind ⦃ out =>
      out.map (fun x => (x.1.val, x.2.val)) =
        findOption4From (octets h.val) L.val kind.val 20 ⦄ := by
  simpa [options.find_option4]
    using find_option4_loop_spec h L small (kind := kind) _ 20#usize none rfl

def reflectedBytes (out : options.Reflected) : List UInt8 :=
  octets (out.bytes.val.take out.len.val)

def rawKind4 : FictionetSpec.Ip.RawOption → Nat
  | .single kind => kind
  | .tlv kind _ _ => kind

def rawLength4 : FictionetSpec.Ip.RawOption → Nat
  | .single _ => 1
  | .tlv _ len _ => len

theorem area_take_option (p : List UInt8) (L o len : Nat)
    (inside : L ≤ p.length) (two : 2 ≤ len) (fit : o + len ≤ L) :
    (area p L o).take len = [UInt8.ofNat (byteAt p o), UInt8.ofNat (byteAt p (o + 1))] ++
      (area p L (o + 2)).take (len - 2) := by
  rw [area_cons p L o (by omega) inside,
    area_cons p L (o + 1) (by omega) inside]
  have first : p[o] = UInt8.ofNat (byteAt p o) := by
    simp [byteAt, List.getElem?_eq_getElem (show o < p.length by omega)]
  have second : p[o + 1] = UInt8.ofNat (byteAt p (o + 1)) := by
    simp [byteAt, List.getElem?_eq_getElem (show o + 1 < p.length by omega)]
  obtain ⟨n, rfl⟩ : ∃ n, len = n + 2 := ⟨len - 2, by omega⟩
  simp [first, second, Nat.add_assoc]

theorem frame_tlv_span (p : List UInt8) (L : Nat) (inside : L ≤ p.length) :
    ∀ n o, L - o = n → 0 < o →
      (frameIpv4Options o (area p L o)).error = none →
      ∀ q kind len data,
        (q, FictionetSpec.Ip.RawOption.tlv kind len data) ∈
          (frameIpv4Options o (area p L o)).items →
        o ≤ q ∧ q + len ≤ L ∧ 2 ≤ len ∧
          ((p.drop q).take len) = [UInt8.ofNat kind, UInt8.ofNat len] ++ data := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro o hn positive framed q kind len data member
    by_cases more : o < L
    · by_cases zero : byteAt p o = 0
      · rw [frame_zero p L o more inside zero] at member
        simp at member
      by_cases one : byteAt p o = 1
      · rw [frame_one p L o more inside one] at framed member
        simp at member
        obtain ⟨lower, rest⟩ := ih _ (by omega) (o + 1) rfl (by omega) framed q kind len data member
        exact ⟨by omega, rest⟩
      · have t01 : ¬ (byteAt p o = 0 ∨ byteAt p o = 1) := by tauto
        have nofault : faultNat p L o = 0 := by
          by_contra bad
          exact frame_fault p L o more inside t01 bad framed
        obtain ⟨_, two, fit, _, shape⟩ := frame_tlv p L o more inside positive t01 nofault
        rw [shape] at framed member
        simp only at framed
        rcases List.mem_cons.mp member with head | tail
        · cases head
          refine ⟨Nat.le_refl _, fit, two, ?_⟩
          have result := area_take_option p L o (byteAt p (o + 1)) inside two fit
          rw [area, List.drop_take] at result
          have clip : min (byteAt p (o + 1)) (L - o) = byteAt p (o + 1) := by omega
          simpa only [List.take_take, clip] using result
        · obtain ⟨lower, rest⟩ := ih _ (by omega) _ rfl (by omega) framed q kind len data tail
          exact ⟨by omega, rest⟩
    · rw [area_nil p L o (by omega)] at member
      simp [frameIpv4Options] at member

theorem findOption4From_frame (p : List UInt8) (L kind : Nat)
    (inside : L ≤ p.length) (notEnd : kind ≠ 0) (notNop : kind ≠ 1) :
    ∀ n o, L - o = n → 0 < o →
      (frameIpv4Options o (area p L o)).error = none →
      findOption4From p L kind o =
        (((frameIpv4Options o (area p L o)).items).find?
          (fun item => rawKind4 item.2 == kind)).map
            (fun item => (item.1, rawLength4 item.2)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro o hn positive framed
    rw [findOption4From]
    by_cases more : o < L
    · simp only [more, ↓reduceDIte]
      by_cases zero : byteAt p o = 0
      · rw [frame_zero p L o more inside zero]
        have next : endNat p L o = L := by simp [endNat, zero]
        simp [zero, Ne.symm notEnd, next, findOption4From, rawKind4]
      by_cases one : byteAt p o = 1
      · rw [frame_one p L o more inside one] at framed ⊢
        have next : endNat p L o = o + 1 := by simp [endNat, one]
        simp only [one, Ne.symm notNop, ↓reduceIte, List.find?_cons, rawKind4,
          show (1 == kind) = false by simp [Ne.symm notNop]]
        rw [next]
        exact ih _ (by omega) (o + 1) rfl (by omega) framed
      · have t01 : ¬ (byteAt p o = 0 ∨ byteAt p o = 1) := by tauto
        have nofault : faultNat p L o = 0 := by
          by_contra bad
          exact frame_fault p L o more inside t01 bad framed
        obtain ⟨_, two, fit, next, shape⟩ := frame_tlv p L o more inside positive t01 nofault
        rw [shape] at framed ⊢
        simp only at framed
        simp only [List.find?_cons, rawKind4, rawLength4]
        by_cases same : byteAt p o = kind
        · simp [same]
        · simp only [same, beq_eq_false_iff_ne.mpr same, ↓reduceIte]
          rw [next]
          exact ih _ (by omega) _ rfl (by omega) framed
    · rw [area_nil p L o (by omega)]
      simp [more, frameIpv4Options]

theorem find_substantive4 (items : List (Nat × FictionetSpec.Ip.RawOption)) (kind : Nat)
    (notEnd : kind ≠ 0) (notNop : kind ≠ 1)
    (shape : ∀ item ∈ items, IpSpec.Interface.FramedRaw item.2) :
    ((items.filterMap IpSpec.Interface.substantiveOption).find?
      (fun bytes => byteAt bytes 0 == kind)) =
        (items.find? (fun item => rawKind4 item.2 == kind)).bind
          IpSpec.Interface.substantiveOption := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    have head := shape item (by simp)
    have tail := ih (fun item member => shape item (by simp [member]))
    obtain ⟨position, raw⟩ := item
    cases raw with
    | single tag =>
      rcases head with rfl | rfl <;>
        simpa [IpSpec.Interface.substantiveOption, rawKind4, Ne.symm notEnd,
          Ne.symm notNop] using tail
    | tlv tag len data =>
      have bound := head.1
      have first : byteAt ([UInt8.ofNat tag, UInt8.ofNat len] ++ data) 0 = tag := by
        simp [byteAt, Nat.mod_eq_of_lt bound]
      simp only [List.filterMap_cons, IpSpec.Interface.substantiveOption]
      rw [List.find?_cons, List.find?_cons]
      simp only [first, rawKind4]
      cases same : (tag == kind) with
      | false => simpa only [rawKind4] using tail
      | true => simp only [Option.bind_some, IpSpec.Interface.substantiveOption]

theorem find_option4_framed_spec (h : Slice U8) (kind : U8)
    (long : 20 ≤ h.val.length)
    (exactHeader : h.val.length = FictionetSpec.Ip.v4Ihl (octets h.val) * 4)
    (framing : (frameIpv4Options 20 ((octets h.val).drop 20)).error = none)
    (notEnd : kind.val ≠ 0) (notNop : kind.val ≠ 1) :
    options.find_option4 h (Slice.len h) kind ⦃ result =>
      result.map (fun x => ((octets h.val).drop x.1.val).take x.2.val) =
        (IpSpec.options4 (octets h.val)).find? (fun bytes => byteAt bytes 0 == kind.val) ∧
      ∀ o len, result = some (o, len) →
        20 ≤ o.val ∧ o.val + len.val ≤ h.val.length ∧ 2 ≤ len.val ∧
          byteAt (octets h.val) o.val = kind.val ∧
          byteAt (octets h.val) (o.val + 1) = len.val ⦄ := by
  let p := octets h.val
  change h.val.length = FictionetSpec.Ip.v4Ihl p * 4 at exactHeader
  have plen : p.length = h.val.length := octets_length _
  have small : h.val.length ≤ 60 := by
    have := Nat.mod_lt (byteAt p 0) (by decide : 0 < 16)
    simp only [FictionetSpec.Ip.v4Ihl] at exactHeader
    dsimp only [p] at this
    omega
  have whole : IpSpec.header4 p = p := by
    unfold IpSpec.header4
    rw [← exactHeader, ← plen, List.take_length]
  have framed : (frameIpv4Options 20 (area p h.val.length 20)).error = none := by
    simpa only [area, ← plen, List.take_length] using framing
  have view : IpSpec.options4 p =
      (frameIpv4Options 20 (area p h.val.length 20)).items.filterMap
        IpSpec.Interface.substantiveOption := by
    unfold IpSpec.options4
    rw [whole]
    simpa only [area, ← plen, List.take_length] using
      IpSpec.Interface.optionList_frame (p.drop 20) 20
        (FictionetSpec.Ip.v4Ihl p * 4) (by simp [plen]; omega)
        (by simpa only [area, ← plen, List.take_length] using framed)
  have select := find_substantive4
    (frameIpv4Options 20 (area p h.val.length 20)).items kind.val notEnd notNop
      (IpSpec.Interface.frame_raw_shape _ _)
  obtain ⟨result, run, value⟩ := ok_of_spec (find_option4_value h (Slice.len h) kind small)
  rw [run, WP.spec_ok]
  change result.map (fun x => (x.1.val, x.2.val)) = findOption4From p h.val.length kind.val 20 at value
  rw [findOption4From_frame p _ _ (by omega) notEnd notNop _ 20 rfl (by decide) framed] at value
  change result.map (fun x => (p.drop x.1.val).take x.2.val) = _ ∧ _
  rw [view, select]
  cases selected : (frameIpv4Options 20 (area p h.val.length 20)).items.find?
      (fun item => rawKind4 item.2 == kind.val) with
  | none =>
    rw [selected] at value
    cases result <;> simp_all
  | some item =>
    have member := List.mem_of_find?_eq_some selected
    have tag := List.find?_some selected
    have shape := IpSpec.Interface.frame_raw_shape _ _ item member
    obtain ⟨q, raw⟩ := item
    cases raw with
    | single tag' =>
      rcases shape with rfl | rfl <;> simp_all [rawKind4]
    | tlv tag' length data =>
      obtain ⟨lower, fit, two, bytes⟩ := frame_tlv_span p _ (by omega) _ 20 rfl
        (by decide) framed q tag' length data member
      rw [selected] at value
      cases result with
      | none => simp at value
      | some pair =>
        obtain ⟨o, len⟩ := pair
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, rawLength4] at value
        obtain ⟨offset, lengthEq⟩ := value
        have kEq : tag' = kind.val := by simpa [rawKind4] using tag
        have first : byteAt p q = tag' := by
          have := congrArg (fun xs => byteAt xs 0) bytes
          simpa [byteAt, List.getElem?_take, List.getElem?_drop,
            Nat.mod_eq_of_lt shape.1, show 0 < length by omega] using this
        have second : byteAt p (q + 1) = length := by
          have := congrArg (fun xs => byteAt xs 1) bytes
          simpa [byteAt, List.getElem?_take, List.getElem?_drop,
            Nat.mod_eq_of_lt shape.2.2.2.1, show 1 < length by omega] using this
        refine ⟨?_, ?_⟩
        · simpa only [Option.map_some, Option.bind_some, IpSpec.Interface.substantiveOption,
            offset, lengthEq] using congrArg some bytes
        · intro o' len' same
          cases same
          exact ⟨by omega, by omega, by omega, by simpa [offset, kEq] using first,
            by simpa [offset, lengthEq] using second⟩

theorem find_option4_spec (h : Slice U8) (kind : U8)
    (long : 20 ≤ h.val.length)
    (exactHeader : h.val.length = FictionetSpec.Ip.v4Ihl (octets h.val) * 4)
    (clean : IpSpec.optionsFault4 (octets h.val) = none)
    (notEnd : kind.val ≠ 0) (notNop : kind.val ≠ 1) :
    options.find_option4 h (Slice.len h) kind ⦃ result =>
      result.map (fun x => ((octets h.val).drop x.1.val).take x.2.val) =
        (IpSpec.options4 (octets h.val)).find? (fun bytes => byteAt bytes 0 == kind.val) ∧
      ∀ o len, result = some (o, len) →
        20 ≤ o.val ∧ o.val + len.val ≤ h.val.length ∧ 2 ≤ len.val ∧
          byteAt (octets h.val) o.val = kind.val ∧
          byteAt (octets h.val) (o.val + 1) = len.val ⦄ := by
  have whole : IpSpec.header4 (octets h.val) = octets h.val := by
    simp only [IpSpec.header4, ← exactHeader, ← octets_length h.val, List.take_length]
  have framed := ((IpSpec.optionFault_none_iff _ _ _).mp clean).1
  change (frameIpv4Options 20 ((IpSpec.header4 (octets h.val)).drop 20)).error = none at framed
  rw [whole] at framed
  exact find_option4_framed_spec h kind long exactHeader framed notEnd notNop

theorem take_set_next (xs : List α) (n : Nat) (x : α) (inside : n < xs.length) :
    (xs.set n x).take (n + 1) = xs.take n ++ [x] := by
  induction xs generalizing n with
  | nil => simp at inside
  | cons a xs ih =>
    cases n with
    | zero => rfl
    | succ n => simpa using congrArg (a :: ·) (ih n (by simpa using inside))

def earlierOption4 (left right : Option (Nat × Nat)) : Option (Nat × Nat) :=
  match left, right with
  | none, _ => right
  | _, none => left
  | some l, some r => if l.1 < r.1 then left else right

theorem frame_positions4 (p : List UInt8) (L : Nat) (inside : L ≤ p.length) :
    ∀ n o, L - o = n → 0 < o →
      (frameIpv4Options o (area p L o)).error = none →
      (∀ item ∈ (frameIpv4Options o (area p L o)).items, o ≤ item.1) ∧
      (frameIpv4Options o (area p L o)).items.Pairwise (fun a b => a.1 < b.1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro o hn positive framed
    by_cases more : o < L
    · by_cases zero : byteAt p o = 0
      · rw [frame_zero p L o more inside zero]
        simp
      by_cases one : byteAt p o = 1
      · rw [frame_one p L o more inside one] at framed ⊢
        obtain ⟨lower, ordered⟩ := ih _ (by omega) (o + 1) rfl (by omega) framed
        constructor
        · intro item member
          rcases List.mem_cons.mp member with rfl | later
          · exact Nat.le_refl _
          · have := lower item later
            omega
        · exact List.pairwise_cons.mpr ⟨fun item member => by
            have := lower item member
            omega, ordered⟩
      · have t01 : ¬ (byteAt p o = 0 ∨ byteAt p o = 1) := by tauto
        have nofault : faultNat p L o = 0 := by
          by_contra bad
          exact frame_fault p L o more inside t01 bad framed
        obtain ⟨_, two, _, _, shape⟩ := frame_tlv p L o more inside positive t01 nofault
        rw [shape] at framed ⊢
        obtain ⟨lower, ordered⟩ := ih _ (by omega) _ rfl (by omega) framed
        constructor
        · intro item member
          rcases List.mem_cons.mp member with rfl | later
          · exact Nat.le_refl _
          · have := lower item later
            omega
        · exact List.pairwise_cons.mpr ⟨fun item member => by
            have := lower item member
            omega, ordered⟩
    · rw [area_nil p L o (by omega)]
      simp [frameIpv4Options]

theorem earlier_find4 (items : List (Nat × FictionetSpec.Ip.RawOption))
    (p q : (Nat × FictionetSpec.Ip.RawOption) → Bool)
    (ordered : items.Pairwise (fun a b => a.1 < b.1)) :
    earlierOption4 ((items.find? p).map (fun i => (i.1, rawLength4 i.2)))
      ((items.find? q).map (fun i => (i.1, rawLength4 i.2))) =
      (items.find? (fun i => p i || q i)).map (fun i => (i.1, rawLength4 i.2)) := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨before, tail⟩ := List.pairwise_cons.mp ordered
    have next := ih tail
    by_cases hp : p item = true <;> by_cases hq : q item = true
    · simp [hp, hq, earlierOption4]
    · simp only [List.find?_cons, hp, hq, Bool.true_or,
        Option.map_some]
      cases found : rest.find? q with
      | none => rfl
      | some other =>
        have lt := before other (List.mem_of_find?_eq_some found)
        simp [earlierOption4, lt]
    · simp only [List.find?_cons, hp, hq, Bool.or_true,
        Option.map_some]
      cases found : rest.find? p with
      | none => rfl
      | some other =>
        have lt := before other (List.mem_of_find?_eq_some found)
        simp [earlierOption4, show ¬ other.1 < item.1 by omega]
    · simpa [List.find?_cons, hp, hq] using next

theorem find_substantive_pred4 (items : List (Nat × FictionetSpec.Ip.RawOption))
    (predicate : Nat → Bool) (notEnd : predicate 0 = false) (notNop : predicate 1 = false)
    (shape : ∀ item ∈ items, IpSpec.Interface.FramedRaw item.2) :
    ((items.filterMap IpSpec.Interface.substantiveOption).find?
      (fun bytes => predicate (byteAt bytes 0))) =
        (items.find? (fun item => predicate (rawKind4 item.2))).bind
          IpSpec.Interface.substantiveOption := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    have head := shape item (by simp)
    have tail := ih (fun item member => shape item (by simp [member]))
    obtain ⟨position, raw⟩ := item
    cases raw with
    | single tag =>
      rcases head with rfl | rfl <;>
        simpa [IpSpec.Interface.substantiveOption, rawKind4, notEnd, notNop] using tail
    | tlv tag len data =>
      have first : byteAt ([UInt8.ofNat tag, UInt8.ofNat len] ++ data) 0 = tag := by
        simp [byteAt, Nat.mod_eq_of_lt head.1]
      simp only [List.filterMap_cons, IpSpec.Interface.substantiveOption]
      rw [List.find?_cons, List.find?_cons]
      simp only [first, rawKind4]
      cases same : predicate tag with
      | false => simpa only [rawKind4] using tail
      | true => simp only [Option.bind_some, IpSpec.Interface.substantiveOption]

theorem first_route4_value (h : Slice U8) (L : Usize) (small : L.val ≤ 60) :
    options.first_route4 h L ⦃ out =>
      out.map (fun x => (x.1.val, x.2.val)) =
        earlierOption4 (findOption4From (octets h.val) L.val 131 20)
          (findOption4From (octets h.val) L.val 137 20) ⦄ := by
  obtain ⟨loose, hl, lv⟩ := ok_of_spec (find_option4_value h L 131#u8 small)
  obtain ⟨strict, hs, sv⟩ := ok_of_spec (find_option4_value h L 137#u8 small)
  unfold options.first_route4
  simp only [hl, hs, bind_ok]
  change loose.map (fun x => (x.1.val, x.2.val)) =
    findOption4From (octets h.val) L.val 131 20 at lv
  change strict.map (fun x => (x.1.val, x.2.val)) =
    findOption4From (octets h.val) L.val 137 20 at sv
  rw [← lv, ← sv]
  cases loose with
  | none => simp [earlierOption4]
  | some l =>
    rcases l with ⟨lo, ll⟩
    cases strict with
    | none => simp only [Option.map_some, Option.map_none, earlierOption4, WP.spec_ok]
    | some r =>
      rcases r with ⟨ro, rl⟩
      simp only [Option.map_some, earlierOption4]
      change (if lo < ro then ok (some (lo, ll)) else ok (some (ro, rl))) ⦃ out =>
        out.map (fun x => (x.1.val, x.2.val)) =
          if lo.val < ro.val then some (lo.val, ll.val) else some (ro.val, rl.val) ⦄
      by_cases lt : lo < ro
      · simp only [lt, (UScalar.lt_equiv _ _).mp lt, ↓reduceIte, WP.spec_ok]
        rfl
      · have nlt : ¬ lo.val < ro.val := fun h => lt ((UScalar.lt_equiv _ _).mpr h)
        simp only [lt, nlt, ↓reduceIte, WP.spec_ok]
        rfl

theorem first_route4_spec (h : Slice U8)
    (long : 20 ≤ h.val.length)
    (exactHeader : h.val.length = FictionetSpec.Ip.v4Ihl (octets h.val) * 4)
    (framing : (frameIpv4Options 20 ((octets h.val).drop 20)).error = none) :
    options.first_route4 h (Slice.len h) ⦃ result =>
      result.map (fun x => ((octets h.val).drop x.1.val).take x.2.val) =
        (IpSpec.options4 (octets h.val)).find? IpSpec.sourceRoute ∧
      ∀ o len, result = some (o, len) →
        20 ≤ o.val ∧ o.val + len.val ≤ h.val.length ∧ 2 ≤ len.val ∧
          (byteAt (octets h.val) o.val = 131 ∨ byteAt (octets h.val) o.val = 137) ∧
          byteAt (octets h.val) (o.val + 1) = len.val ⦄ := by
  let p := octets h.val
  have plen : p.length = h.val.length := octets_length _
  change h.val.length = FictionetSpec.Ip.v4Ihl p * 4 at exactHeader
  have small : h.val.length ≤ 60 := by
    have := Nat.mod_lt (byteAt p 0) (by decide : 0 < 16)
    simp only [FictionetSpec.Ip.v4Ihl] at exactHeader
    omega
  have whole : IpSpec.header4 p = p := by
    unfold IpSpec.header4
    rw [← exactHeader, ← plen, List.take_length]
  have framed : (frameIpv4Options 20 (area p h.val.length 20)).error = none := by
    simpa only [area, ← plen, List.take_length] using framing
  have view : IpSpec.options4 p =
      (frameIpv4Options 20 (area p h.val.length 20)).items.filterMap
        IpSpec.Interface.substantiveOption := by
    unfold IpSpec.options4
    rw [whole]
    simpa only [area, ← plen, List.take_length] using
      IpSpec.Interface.optionList_frame (p.drop 20) 20
        (FictionetSpec.Ip.v4Ihl p * 4) (by simp [plen]; omega)
        (by simpa only [area, ← plen, List.take_length] using framed)
  obtain ⟨result, run, value⟩ := ok_of_spec (first_route4_value h (Slice.len h) small)
  rw [run, WP.spec_ok]
  change result.map (fun x => (x.1.val, x.2.val)) =
    earlierOption4 (findOption4From p h.val.length 131 20)
      (findOption4From p h.val.length 137 20) at value
  rw [findOption4From_frame p _ _ (by omega) (by decide) (by decide) _ 20 rfl (by decide) framed,
    findOption4From_frame p _ _ (by omega) (by decide) (by decide) _ 20 rfl (by decide) framed,
    earlier_find4 _ _ _ (frame_positions4 p _ (by omega) _ 20 rfl (by decide) framed).2] at value
  have select := find_substantive_pred4
    (frameIpv4Options 20 (area p h.val.length 20)).items
      (fun tag => tag == 131 || tag == 137) (by decide) (by decide)
      (IpSpec.Interface.frame_raw_shape _ _)
  change result.map (fun x => (p.drop x.1.val).take x.2.val) = _ ∧ _
  rw [view]
  change result.map (fun x => (p.drop x.1.val).take x.2.val) =
    ((frameIpv4Options 20 (area p h.val.length 20)).items.filterMap
      IpSpec.Interface.substantiveOption).find? (fun bytes => byteAt bytes 0 == 131 || byteAt bytes 0 == 137) ∧ _
  rw [select]
  cases selected : (frameIpv4Options 20 (area p h.val.length 20)).items.find?
      (fun item => rawKind4 item.2 == 131 || rawKind4 item.2 == 137) with
  | none =>
    rw [selected] at value
    cases result <;> simp_all
  | some item =>
    have member := List.mem_of_find?_eq_some selected
    have tag := List.find?_some selected
    have shape := IpSpec.Interface.frame_raw_shape _ _ item member
    obtain ⟨q, raw⟩ := item
    cases raw with
    | single tag' => rcases shape with rfl | rfl <;> simp_all [rawKind4]
    | tlv tag' length data =>
      obtain ⟨lower, fit, two, bytes⟩ := frame_tlv_span p _ (by omega) _ 20 rfl
        (by decide) framed q tag' length data member
      rw [selected] at value
      cases result with
      | none => simp at value
      | some pair =>
        obtain ⟨o, len⟩ := pair
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, rawLength4] at value
        obtain ⟨offset, lengthEq⟩ := value
        have kEq : tag' = 131 ∨ tag' = 137 := by simpa [rawKind4] using tag
        have first : byteAt p q = tag' := by
          have := congrArg (fun xs => byteAt xs 0) bytes
          simpa [byteAt, List.getElem?_take, List.getElem?_drop,
            Nat.mod_eq_of_lt shape.1, show 0 < length by omega] using this
        have second : byteAt p (q + 1) = length := by
          have := congrArg (fun xs => byteAt xs 1) bytes
          simpa [byteAt, List.getElem?_take, List.getElem?_drop,
            Nat.mod_eq_of_lt shape.2.2.2.1, show 1 < length by omega] using this
        refine ⟨?_, ?_⟩
        · simpa only [Option.map_some, Option.bind_some, IpSpec.Interface.substantiveOption,
            offset, lengthEq] using congrArg some bytes
        · intro o' len' same
          cases same
          exact ⟨by omega, by omega, by omega, by change byteAt p o.val = 131 ∨ byteAt p o.val = 137; rw [offset, first]; exact kEq,
            by simpa [offset, lengthEq] using second⟩

theorem reflected_push_spec (out : options.Reflected) (v : U8)
    (room : out.len.val < 40) :
    options.Reflected.push out v ⦃ out' =>
      out'.len.val = out.len.val + 1 ∧
        reflectedBytes out' = reflectedBytes out ++ [octet v] ⦄ := by
  unfold options.Reflected.push
  step*
  refine ⟨i_post, ?_⟩
  simp only [reflectedBytes, a_post, Array.set_val_eq, i_post]
  rw [take_set_next _ _ _ (by simpa using room)]
  simp [octets]

theorem reflected_copy_loop_spec (h : Slice U8) (o len : Usize)
    (_small : o.val + len.val ≤ 60) (inside : o.val + len.val ≤ h.val.length) :
    ∀ n (out : options.Reflected) (k : Usize), len.val - k.val = n → k.val ≤ len.val →
      out.len.val + (len.val - k.val) ≤ 40 →
      options.Reflected.copy_loop out h o len k ⦃ out' =>
        out'.len.val = out.len.val + (len.val - k.val) ∧
          reflectedBytes out' = reflectedBytes out ++
            ((octets h.val).drop (o.val + k.val)).take (len.val - k.val) ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro out k hn bounded room
    unfold options.Reflected.copy_loop
    by_cases more : k.val < len.val
    · have go : k < len := (UScalar.lt_equiv _ _).mpr more
      simp only [go, ↓reduceIte]
      obtain ⟨i, hi, iv⟩ := ok_of_spec (Usize.add_spec (x := o) (y := k) (by scalar_tac))
      obtain ⟨b, hb, bv⟩ := byte_at_spec h i
      obtain ⟨out1, run1, len1, bytes1⟩ := ok_of_spec (reflected_push_spec out b (by omega))
      obtain ⟨k1, hk1, k1v⟩ := ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      simp at k1v
      simp only [hi, hb, run1, hk1, bind_ok]
      obtain ⟨out', run, len', bytes'⟩ := ok_of_spec
        (ih _ (by omega) out1 k1 rfl (by omega) (by omega))
      rw [run, WP.spec_ok]
      refine ⟨by omega, ?_⟩
      have offset : o.val + k.val < (octets h.val).length := by rw [octets_length]; omega
      have byte : octet b = (octets h.val)[o.val + k.val] := by
        apply UInt8.toNat_inj.mp
        simpa only [octet_toNat, iv, byteAt, List.getElem?_eq_getElem offset,
          Option.map_some, Option.getD_some] using bv
      rw [bytes', bytes1, List.append_assoc, List.singleton_append, byte,
        List.drop_eq_getElem_cons offset]
      obtain ⟨rest, restv⟩ : ∃ rest, len.val - k.val = rest + 1 := ⟨len.val - k.val - 1, by omega⟩
      rw [restv, List.take_succ_cons]
      rw [show o.val + k1.val = o.val + k.val + 1 by omega,
        show len.val - k1.val = rest by omega]
    · have stop : ¬ k < len := fun lt => more ((UScalar.lt_equiv _ _).mp lt)
      have done : len.val - k.val = 0 := by omega
      simp [stop, done]

theorem reflected_copy_spec (out : options.Reflected) (h : Slice U8) (o len : Usize)
    (small : o.val + len.val ≤ 60) (inside : o.val + len.val ≤ h.val.length)
    (room : out.len.val + len.val ≤ 40) :
    options.Reflected.copy out h o len ⦃ out' =>
      out'.len.val = out.len.val + len.val ∧
        reflectedBytes out' = reflectedBytes out ++
          ((octets h.val).drop o.val).take len.val ⦄ := by
  simpa [options.Reflected.copy] using
    reflected_copy_loop_spec h o len small inside _ out 0#usize rfl (by simp) (by simpa using room)

attribute [local step] reflected_push_spec

theorem reflected_push32_spec (out : options.Reflected) (v : U32)
    (room : out.len.val + 4 ≤ 40) :
    options.Reflected.push32 out v ⦃ out' =>
      out'.len.val = out.len.val + 4 ∧ reflectedBytes out' = reflectedBytes out ++ a4 v ⦄ := by
  unfold options.Reflected.push32
  step*
  refine ⟨by omega, ?_⟩
  have size := o.property
  obtain ⟨a, b, c, d, shape⟩ : ∃ a b c d, o.val = [a, b, c, d] := by
    match hs : o.val with
    | [a, b, c, d] => exact ⟨a, b, c, d, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [hs] at size
  rw [out'_post1, self3_post1, self2_post1, self1_post1,
    i_post, i1_post, i2_post, i3_post, a4, ← o_post]
  simp [shape, octets, List.append_assoc]

theorem be32_read4 (h : Slice U8) (i : Usize) (small : i.val ≤ 64) :
    wire.be32 h i ⦃ v => v.val = FictionetSpec.Ip.be32 (octets h.val) i.val ⦄ := by
  obtain ⟨v, run, value⟩ := ok_of_spec (be32_val h i small)
  rw [run, WP.spec_ok, IpSpec.Interface.be32_eq]
  omega

def routeWord4 (p : List UInt8) (off k : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (FictionetSpec.Ip.be32 p (off + 3 + 4 * k))

def routeWords4 (p : List UInt8) (off count : Nat) : List (BitVec 32) :=
  (List.range count).map (routeWord4 p off)

theorem routeWords4_succ (p : List UInt8) (off k : Nat) :
    routeWords4 p off (k + 1) = routeWords4 p off k ++ [routeWord4 p off k] := by
  simp [routeWords4, List.range_succ]

theorem routeFlat4_length (route : List (BitVec 32)) :
    (route.flatMap (fun address => natBytes 4 address.toNat)).length = 4 * route.length := by
  induction route with
  | nil => rfl
  | cons address rest ih => simp [ih, natBytes_len]; omega

theorem return_route4_loop_spec (h : Slice U8) (off skip : Usize) :
    ∀ n (out : options.Reflected) (k : Usize), k.val = n → skip.val ≤ k.val →
      off.val + 3 + 4 * k.val ≤ 60 → out.len.val + 4 * (k.val - skip.val) ≤ 40 →
      options.return_route4_loop h off out skip k ⦃ out' =>
        out'.len.val = out.len.val + 4 * (k.val - skip.val) ∧
        reflectedBytes out' = reflectedBytes out ++
          ((routeWords4 (octets h.val) off.val k.val).drop skip.val).reverse.flatMap
            (fun address => natBytes 4 address.toNat) ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro out k hn bounded small room
    unfold options.return_route4_loop
    by_cases more : skip.val < k.val
    · have go : skip < k := (UScalar.lt_equiv _ _).mpr more
      simp only [go, ↓reduceIte]
      obtain ⟨i, hi, iv⟩ := ok_of_spec
        (Usize.add_spec (x := off) (y := 3#usize) (by scalar_tac))
      obtain ⟨k1, hk, kv⟩ := ok_of_spec
        (Usize.sub_spec (x := k) (y := 1#usize) (by scalar_tac))
      obtain ⟨four, hf, fv⟩ := ok_of_spec
        (Usize.mul_spec (x := 4#usize) (y := k1) (by scalar_tac))
      obtain ⟨pos, hp, pv⟩ := ok_of_spec
        (Usize.add_spec (x := i) (y := four) (by scalar_tac))
      simp only [hi, hk, hf, hp, bind_ok]
      simp at iv kv fv
      obtain ⟨v, hv, vv⟩ := ok_of_spec (be32_read4 h pos (by omega))
      obtain ⟨out1, ho, olen, obytes⟩ := ok_of_spec (reflected_push32_spec out v (by omega))
      simp only [hv, ho, bind_ok]
      obtain ⟨out', run, len', bytes'⟩ := ok_of_spec
        (ih _ (by omega) out1 k1 rfl (by omega) (by omega) (by omega))
      rw [run, WP.spec_ok]
      refine ⟨by omega, ?_⟩
      have word : natBytes 4 (routeWord4 (octets h.val) off.val k1.val).toNat = a4 v := by
        have bound : v.val < 2 ^ 32 := by scalar_tac
        simp only [routeWord4, BitVec.toNat_ofNat]
        rw [show off.val + 3 + 4 * k1.val = pos.val by omega, ← vv,
          Nat.mod_eq_of_lt bound]
        rfl
      rw [show k.val = k1.val + 1 by omega, routeWords4_succ,
        List.drop_append_of_le_length (by simp [routeWords4]; omega), List.reverse_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        List.flatMap_cons, word]
      rw [bytes', obytes, List.append_assoc]
    · have stop : ¬ skip < k := fun lt => more ((UScalar.lt_equiv _ _).mp lt)
      have eq : k.val = skip.val := by omega
      have empty : (routeWords4 (octets h.val) off.val k.val).drop skip.val = [] := by
        apply List.drop_eq_nil_of_le
        simp [routeWords4, eq]
      simp only [stop, ↓reduceIte, WP.spec_ok, empty, List.reverse_nil, List.flatMap_nil,
        List.append_nil]
      exact ⟨by omega, trivial⟩

theorem routeWords4_head (p : List UInt8) (off count : Nat) :
    (routeWords4 p off count).head? =
      if count = 0 then none else some (routeWord4 p off 0) := by
  cases count <;> simp [routeWords4, List.range_succ_eq_map]

theorem routeWords4_reverse_drop (p : List UInt8) (off count skip : Nat)
    (more : skip < count) :
    ((routeWords4 p off count).drop skip).reverse =
      routeWord4 p off (count - 1) ::
        ((routeWords4 p off (count - 1)).drop skip).reverse := by
  have countEq : count = count - 1 + 1 := by omega
  conv_lhs => rw [countEq, routeWords4_succ]
  rw [List.drop_append_of_le_length (by simp [routeWords4]; omega), List.reverse_append]
  simp

theorem return_route4_shape (h : Slice U8) (off : Usize) (sender first : U32)
    (count : Nat) (kind : UInt8)
    (firstValue : first.val = FictionetSpec.Ip.be32 (octets h.val) (off.val + 3)) :
    let skip := if 0 < count ∧ first = sender then 1 else 0
    let rest := ((routeWords4 (octets h.val) off.val (count - 1)).drop skip).reverse
    IpSpec.returnRouteBytes4 (a4 sender) kind (routeWords4 (octets h.val) off.val count) =
      if count = skip then (a4 sender, [[kind, 3, 4]]) else
        (natBytes 4 (routeWord4 (octets h.val) off.val (count - 1)).toNat,
          [[kind, UInt8.ofNat (3 + 4 * (count - skip)), 4] ++
            (rest ++ [BitVec.ofNat 32 sender.val]).flatMap
              (fun address => natBytes 4 address.toNat)]) := by
  dsimp only
  let skip := if 0 < count ∧ first = sender then 1 else 0
  have skipBound : skip ≤ count := by dsimp [skip]; split <;> omega
  have firstBound : first.val < 2 ^ 32 := by scalar_tac
  have senderBound : sender.val < 2 ^ 32 := by scalar_tac
  have sameWord : routeWord4 (octets h.val) off.val 0 = BitVec.ofNat 32 sender.val ↔
      first = sender := by
    simp only [routeWord4, Nat.mul_zero, Nat.add_zero, ← firstValue]
    constructor
    · intro same
      apply UScalar.eq_of_val_eq
      have := congrArg BitVec.toNat same
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt firstBound,
        Nat.mod_eq_of_lt senderBound] using this
    · rintro rfl
      rfl
  have gateways :
      (if (routeWords4 (octets h.val) off.val count).head? =
          some (BitVec.ofNat 32 sender.val)
        then (routeWords4 (octets h.val) off.val count).drop 1
        else routeWords4 (octets h.val) off.val count) =
      (routeWords4 (octets h.val) off.val count).drop skip := by
    rw [routeWords4_head]
    by_cases zero : count = 0
    · simp [zero, skip]
    · simp only [zero, ite_false, Option.some.injEq, sameWord]
      by_cases same : first = sender <;> simp [same, skip, show 0 < count by omega]
  unfold IpSpec.returnRouteBytes4
  rw [be32_a4]
  dsimp only
  rw [gateways]
  change (match ((routeWords4 (octets h.val) off.val count).drop skip).reverse with
    | [] => (a4 sender, [[kind, 3, 4]])
    | address :: tail =>
      (natBytes 4 address.toNat,
        [[kind, UInt8.ofNat (3 + ((tail ++ [BitVec.ofNat 32 sender.val]).flatMap
          (fun a : BitVec 32 => natBytes 4 a.toNat)).length), 4] ++
          (tail ++ [BitVec.ofNat 32 sender.val]).flatMap (fun a : BitVec 32 => natBytes 4 a.toNat)])) =
    if count = skip then (a4 sender, [[kind, 3, 4]]) else
      (natBytes 4 (routeWord4 (octets h.val) off.val (count - 1)).toNat,
        [[kind, UInt8.ofNat (3 + 4 * (count - skip)), 4] ++
          (((routeWords4 (octets h.val) off.val (count - 1)).drop skip).reverse ++
            [BitVec.ofNat 32 sender.val]).flatMap (fun a => natBytes 4 a.toNat)])
  by_cases empty : count = skip
  · have nil : (routeWords4 (octets h.val) off.val count).drop skip = [] := by
      apply List.drop_eq_nil_of_le
      simp [routeWords4, empty]
    rw [ite_eq_left empty, nil]
    rfl
  · have more : skip < count := by omega
    rw [ite_eq_right empty, routeWords4_reverse_drop _ _ _ _ more]
    dsimp only
    rw [routeFlat4_length]
    have size :
        (((routeWords4 (octets h.val) off.val (count - 1)).drop skip).reverse ++
          [BitVec.ofNat 32 sender.val]).length = count - skip := by
      simp only [List.length_append, List.length_reverse, List.length_drop,
        routeWords4, List.length_map, List.length_range, List.length_cons, List.length_nil]
      omega
    rw [size]

theorem return_route4_spec (h : Slice U8) (off len : Usize) (sender : U32)
    (out : options.Reflected) (minimum : 3 ≤ len.val) (small : off.val + len.val ≤ 60)
    (room : out.len.val +
      (IpSpec.returnRouteBytes4 (a4 sender) (UInt8.ofNat (byteAt (octets h.val) off.val))
        (routeWords4 (octets h.val) off.val ((len.val - 3) / 4))).2.flatten.length ≤ 40) :
    options.return_route4 h off len sender out ⦃ result =>
      let route := IpSpec.returnRouteBytes4 (a4 sender)
        (UInt8.ofNat (byteAt (octets h.val) off.val))
        (routeWords4 (octets h.val) off.val ((len.val - 3) / 4))
      a4 result.1 = route.1 ∧
      result.2.len.val = out.len.val + route.2.flatten.length ∧
      reflectedBytes result.2 = reflectedBytes out ++ route.2.flatten ⦄ := by
  have ge : 3#usize ≤ len := (UScalar.le_equiv _ _).mpr minimum
  obtain ⟨minus, hm, mv⟩ := ok_of_spec
    (Usize.sub_spec (x := len) (y := 3#usize) (by scalar_tac))
  obtain ⟨count, hc, cv⟩ := ok_of_spec
    (Usize.div_spec (x := minus) (y := 4#usize) (by simp))
  obtain ⟨pos, hp, pv⟩ := ok_of_spec
    (Usize.add_spec (x := off) (y := 3#usize) (by scalar_tac))
  simp at mv cv pv
  have countValue : count.val = (len.val - 3) / 4 := by omega
  obtain ⟨first, hf, fv⟩ := ok_of_spec (be32_read4 h pos (by omega))
  obtain ⟨kind, hk, kv⟩ := byte_at_spec h off
  let skip : Usize := if 0 < count.val ∧ first = sender then 1#usize else 0#usize
  have skipValue : skip.val = if 0 < count.val ∧ first = sender then 1 else 0 := by
    dsimp [skip]
    split <;> rfl
  have skipBound : skip.val ≤ count.val := by rw [skipValue]; split <;> omega
  have skipRun :
      (if (count > 0#usize) && (first = sender) then ok 1#usize else ok 0#usize) = ok skip := by
    by_cases positive : 0 < count.val <;> by_cases same : first = sender
    all_goals simp [skip, positive, same, UScalar.lt_equiv]
  have shape := return_route4_shape h off sender first count.val (octet kind) (by simpa [pv] using fv)
  rw [← skipValue] at shape
  have kindByte : octet kind = UInt8.ofNat (byteAt (octets h.val) off.val) := by
    rw [octet_eq, kv]
  rw [← countValue, ← kindByte, shape] at room ⊢
  unfold options.return_route4
  simp only [ge, ↓reduceIte, hm, hc, hp, hf, skipRun, hk, bind_ok]
  by_cases empty : count = skip
  · have eqv : count.val = skip.val := congrArg UScalar.val empty
    simp only [eqv, ite_true, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_cons, List.length_nil] at room ⊢
    simp only [empty, ↓reduceIte]
    obtain ⟨out1, h1, l1, b1⟩ := ok_of_spec (reflected_push_spec out kind (by omega))
    obtain ⟨out2, h2, l2, b2⟩ := ok_of_spec (reflected_push_spec out1 3#u8 (by omega))
    obtain ⟨out3, h3, l3, b3⟩ := ok_of_spec (reflected_push_spec out2 4#u8 (by omega))
    simp only [h1, h2, h3, bind_ok, WP.spec_ok]
    exact ⟨trivial, by omega, by simp [b3, b2, b1, octet_eq, List.append_assoc]⟩
  · have nev : count.val ≠ skip.val := fun eqv => empty (UScalar.eq_of_val_eq eqv)
    have positive : skip.val < count.val := by omega
    simp only [nev, ite_false] at room ⊢
    simp only [empty, ↓reduceIte]
    have routeLength :
        ([[octet kind, UInt8.ofNat (3 + 4 * (count.val - skip.val)), 4] ++
          (((routeWords4 (octets h.val) off.val (count.val - 1)).drop skip.val).reverse ++
            [BitVec.ofNat 32 sender.val]).flatMap
              (fun address => natBytes 4 address.toNat)] : List (List UInt8)).flatten.length =
        3 + 4 * (count.val - skip.val) := by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
        List.length_cons, List.length_nil, routeFlat4_length, List.length_reverse,
        List.length_drop, routeWords4, List.length_map, List.length_range]
      omega
    rw [routeLength] at room
    obtain ⟨gateways, hg, gv⟩ := ok_of_spec
      (Usize.sub_spec (x := count) (y := skip) (by scalar_tac))
    obtain ⟨out1, h1, l1, b1⟩ := ok_of_spec (reflected_push_spec out kind (by omega))
    obtain ⟨four, hfour, fourv⟩ := ok_of_spec
      (Usize.mul_spec (x := 4#usize) (y := gateways) (by scalar_tac))
    obtain ⟨length, hlength, lengthv⟩ := ok_of_spec
      (Usize.add_spec (x := 3#usize) (y := four) (by scalar_tac))
    obtain ⟨out2, h2, l2, b2⟩ := ok_of_spec
      (reflected_push_spec out1 (UScalar.cast .U8 length) (by omega))
    obtain ⟨out3, h3, l3, b3⟩ := ok_of_spec (reflected_push_spec out2 4#u8 (by omega))
    obtain ⟨k, hkm, kmv⟩ := ok_of_spec
      (Usize.sub_spec (x := count) (y := 1#usize) (by scalar_tac))
    simp at gv fourv lengthv kmv
    obtain ⟨out4, h4, l4, b4⟩ := ok_of_spec
      (return_route4_loop_spec h off skip _ out3 k rfl (by omega) (by omega) (by omega))
    obtain ⟨out5, h5, l5, b5⟩ := ok_of_spec (reflected_push32_spec out4 sender (by omega))
    obtain ⟨last4, hlast4, last4v⟩ := ok_of_spec
      (Usize.mul_spec (x := 4#usize) (y := k) (by scalar_tac))
    obtain ⟨lastPos, hlastPos, lastPosv⟩ := ok_of_spec
      (Usize.add_spec (x := pos) (y := last4) (by scalar_tac))
    simp at last4v
    obtain ⟨destination, hd, dv⟩ := ok_of_spec (be32_read4 h lastPos (by omega))
    simp only [hg, h1, hfour, hlength, lift, h2, h3, hkm, h4, h5,
      hlast4, hlastPos, hd, bind_ok, WP.spec_ok]
    refine ⟨?_, ?_, ?_⟩
    · have bound : destination.val < 2 ^ 32 := by scalar_tac
      simp only [routeWord4, BitVec.toNat_ofNat, a4]
      rw [show off.val + 3 + 4 * (count.val - 1) = lastPos.val by omega, ← dv,
        Nat.mod_eq_of_lt bound]
    · rw [routeLength]
      omega
    · have castByte : octet (UScalar.cast .U8 length) = UInt8.ofNat (3 + 4 * (count.val - skip.val)) := by
        rw [octet_eq, UScalar.cast_val_eq]
        have lv : length.val = 3 + 4 * (count.val - skip.val) := by omega
        simp only [lv]
        apply UInt8.toNat_inj.mp
        simp
      have senderBound : sender.val < 2 ^ 32 := by scalar_tac
      simp only [b5, b4, b3, b2, b1, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt senderBound, a4,
        show k.val = count.val - 1 by omega, castByte]
      simp [List.append_assoc, octet_eq]

theorem reflectedBytes_length (out : options.Reflected) (bounded : out.len.val ≤ 40) :
    (reflectedBytes out).length = out.len.val := by
  simp only [reflectedBytes, octets_length, List.length_take]
  have size := out.bytes.property
  simp only [UScalar.ofNatCore_val_eq] at size
  omega

theorem reflected_set_bytes (out : options.Reflected) (i : Usize) (v : U8)
    (inside : i.val < out.len.val) (bounded : out.len.val ≤ 40) :
    Array.update out.bytes i v ⦃ bytes =>
      reflectedBytes { out with bytes } = (reflectedBytes out).set i.val (octet v) ⦄ := by
  obtain ⟨bytes, run, value⟩ := ok_of_spec (Array.update_spec out.bytes i v (by scalar_tac))
  rw [run, WP.spec_ok, value]
  simp only [reflectedBytes, Array.set_val_eq, List.take_set, octets_set]

theorem echo_options4_loop_spec (start pointer : Usize) (o : Array U8 4#usize) :
    ∀ n (out : options.Reflected) (k : Usize), 4 - k.val = n → k.val ≤ 4 →
      1 ≤ pointer.val → start.val + pointer.val - 1 + 4 ≤ out.len.val →
      out.len.val ≤ 40 →
      options.echo_options4_loop out start pointer o k ⦃ out' =>
        out'.len = out.len ∧
        reflectedBytes out' = overwrite (reflectedBytes out)
          (start.val + pointer.val - 1 + k.val) ((octets o.val).drop k.val) ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro out k hn bounded positive room small
    unfold options.echo_options4_loop
    by_cases more : k.val < 4
    · have go : k < 4#usize := (UScalar.lt_equiv _ _).mpr more
      simp only [go, ↓reduceIte]
      obtain ⟨pos, hp, pv⟩ := ok_of_spec
        (Usize.add_spec (x := start) (y := pointer) (by scalar_tac))
      obtain ⟨pos1, hp1, pv1⟩ := ok_of_spec
        (Usize.sub_spec (x := pos) (y := 1#usize) (by scalar_tac))
      obtain ⟨pos2, hp2, pv2⟩ := ok_of_spec
        (Usize.add_spec (x := pos1) (y := k) (by scalar_tac))
      simp at pv1
      have inside : pos2.val < out.len.val := by omega
      have takeBranch : pos2 < 40#usize := (UScalar.lt_equiv _ _).mpr
        (show pos2.val < 40 from by omega)
      have pos2Value : pos2.val = start.val + pointer.val - 1 + k.val := by omega
      obtain ⟨v, hv, vv⟩ := ok_of_spec (Array.index_usize_spec o k (by scalar_tac))
      obtain ⟨bytes, hb, bv⟩ := ok_of_spec (reflected_set_bytes out pos2 v inside small)
      obtain ⟨next, hnext, nextv⟩ := ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      simp at nextv
      simp only [hp, hp1, hp2, takeBranch, ↓reduceIte, hv, hb, hnext, bind_ok]
      obtain ⟨out', run, len', bytes'⟩ := ok_of_spec
        (ih _ (by omega) { out with bytes } next rfl (by omega) positive room small)
      rw [run, WP.spec_ok]
      refine ⟨len', ?_⟩
      have olen : (octets o.val).length = 4 := by simp [octets_length]
      have byte : (octets o.val)[k.val] = octet v := by
        simpa only [octets, List.getElem_map] using congrArg octet vv.symm
      rw [bytes', bv, pos2Value, List.drop_eq_getElem_cons (show k.val < (octets o.val).length by omega),
        byte, overwrite_cons _ _ _ _ (by rw [reflectedBytes_length out small]; simp only [List.length_drop, olen]; omega)]
      rw [show start.val + pointer.val - 1 + next.val =
        start.val + pointer.val - 1 + k.val + 1 by omega,
        show next.val = k.val + 1 by omega]
    · have stop : ¬ k < 4#usize := fun lt => more ((UScalar.lt_equiv _ _).mp lt)
      have olen : (octets o.val).length = 4 := by simp [octets_length]
      have empty : (octets o.val).drop k.val = [] := List.drop_eq_nil_of_le (by omega)
      simp only [stop, ↓reduceIte, WP.spec_ok, empty]
      exact ⟨trivial, by simp [overwrite]⟩

theorem be32_span4 (p : List UInt8) (off len k : Nat) (inside : 3 + 4 * k + 4 ≤ len) :
    FictionetSpec.Ip.be32 (((p.drop off).take len).drop 3) (4 * k) =
      FictionetSpec.Ip.be32 p (off + 3 + 4 * k) := by
  have byte (j : Nat) (small : j < 4) :
      byteAt (((p.drop off).take len).drop 3) (4 * k + j) =
        byteAt p (off + 3 + 4 * k + j) := by
    simp only [byteAt, List.getElem?_drop, List.getElem?_take,
      show 3 + (4 * k + j) < len by omega, ite_true]
    simp only [Nat.add_assoc]
  simp only [IpSpec.Interface.be32_eq]
  rw [show 4 * k = 4 * k + 0 by omega, byte 0 (by omega),
    byte 1 (by omega), byte 2 (by omega), byte 3 (by omega)]
  simp

theorem routeWords4_span (p : List UInt8) (off len : Nat) :
    FictionetSpec.Ip.addrList (((p.drop off).take len).drop 3) =
      routeWords4 p off ((((p.drop off).take len).length - 3) / 4) := by
  unfold FictionetSpec.Ip.addrList routeWords4
  simp only [List.length_drop]
  apply List.map_congr_left
  intro k member
  have bound := List.mem_range.mp member
  have length : ((p.drop off).take len).length ≤ len := List.length_take_le _ _
  rw [be32_span4 p off len k (by omega)]
  rfl

def reflectRecord4 (h : Slice U8) (off len : Usize) (me : U32)
    (out : options.Reflected) : Result options.Reflected := do
  let out1 ← options.Reflected.copy out h off len
  let i ← off + 2#usize
  let b ← wire.byte_at h i
  let pointer ← lift (UScalar.cast .Usize b)
  let limit ← pointer + 3#usize
  if limit <= len then
    let o ← options.octets me
    let out2 ← options.echo_options4_loop out1 out.len pointer o 0#usize
    let i ← out.len + 2#usize
    if i < 40#usize then
      let p ← pointer + 4#usize
      let b ← lift (UScalar.cast .U8 p)
      let bytes ← Array.update out2.bytes i b
      ok { out2 with bytes }
    else ok out2
  else ok out1

theorem reflectRecord4_spec (h : Slice U8) (off len : Usize) (me : U32)
    (out : options.Reflected) (now : Nat)
    (small : off.val + len.val ≤ 60) (inside : off.val + len.val ≤ h.val.length)
    (kind : byteAt (((octets h.val).drop off.val).take len.val) 0 = 7)
    (field : byteAt (((octets h.val).drop off.val).take len.val) 1 = len.val)
    (pointerMinimum : 4 ≤ byteAt (((octets h.val).drop off.val).take len.val) 2)
    (minimum : 3 ≤ len.val) (room : out.len.val + len.val ≤ 40) :
    reflectRecord4 h off len me out ⦃ out' =>
      out'.len.val = out.len.val + len.val ∧
        reflectedBytes out' = reflectedBytes out ++
          IpSpec.reflectOption4 now (a4 me) (((octets h.val).drop off.val).take len.val) ⦄ := by
  let bytes := ((octets h.val).drop off.val).take len.val
  change byteAt bytes 0 = 7 at kind
  change byteAt bytes 1 = len.val at field
  change 4 ≤ byteAt bytes 2 at pointerMinimum
  change reflectRecord4 h off len me out ⦃ out' =>
    out'.len.val = out.len.val + len.val ∧ reflectedBytes out' =
      reflectedBytes out ++ IpSpec.reflectOption4 now (a4 me) bytes ⦄
  have byte2 : byteAt bytes 2 = byteAt (octets h.val) (off.val + 2) := by
    simp [bytes, byteAt, List.getElem?_drop, show 2 < len.val by omega,
      Nat.add_comm]
  obtain ⟨out1, hc, len1, bytes1⟩ := ok_of_spec (reflected_copy_spec out h off len small inside room)
  obtain ⟨pos, hp, pv⟩ := ok_of_spec
    (Usize.add_spec (x := off) (y := 2#usize) (by scalar_tac))
  obtain ⟨b, hb, bv⟩ := byte_at_spec h pos
  let pointer := UScalar.cast .Usize b
  have pointerValue : pointer.val = byteAt bytes 2 := by
    simp only [pointer, U8.cast_Usize_val_eq]
    rw [byte2, bv, pv]
    rfl
  have pointerSmall : pointer.val < 256 := by rw [pointerValue]; exact byteAt_lt _ _
  obtain ⟨limit, hl, lv⟩ := ok_of_spec
    (Usize.add_spec (x := pointer) (y := 3#usize) (by scalar_tac))
  simp at pv lv
  dsimp only [pointer] at hl
  unfold reflectRecord4
  simp only [hc, hp, hb, lift, hl, bind_ok]
  by_cases fits : pointer.val + 3 ≤ len.val
  · have go : limit ≤ len := (UScalar.le_equiv _ _).mpr (by omega)
    simp only [go, ↓reduceIte]
    obtain ⟨o, ho, ov⟩ := ok_of_spec (octets_step me)
    obtain ⟨out2, hloop, len2, bytes2⟩ := ok_of_spec
      (echo_options4_loop_spec out.len pointer o _ out1 0#usize rfl (by simp)
        (by omega) (by omega) (by omega))
    obtain ⟨index, hi, iv⟩ := ok_of_spec
      (Usize.add_spec (x := out.len) (y := 2#usize) (by scalar_tac))
    simp at iv
    have takeBranch : index < 40#usize := (UScalar.lt_equiv _ _).mpr
      (show index.val < 40 from by omega)
    obtain ⟨next, hn, nv⟩ := ok_of_spec
      (Usize.add_spec (x := pointer) (y := 4#usize) (by scalar_tac))
    simp at nv
    obtain ⟨updated, hu, uv⟩ := ok_of_spec
      (reflected_set_bytes out2 index (UScalar.cast .U8 next) (by rw [len2]; omega)
        (by rw [len2]; omega))
    dsimp only [pointer] at hloop hn
    simp only [ho, hloop, hi, takeBranch, ↓reduceIte, hn, hu, bind_ok, WP.spec_ok]
    refine ⟨by rw [len2]; exact len1, ?_⟩
    have prefixLength := reflectedBytes_length out (by omega)
    have nextByte : octet (UScalar.cast .U8 next) = UInt8.ofNat (byteAt bytes 2 + 4) := by
      rw [octet_eq, UScalar.cast_val_eq]
      apply UInt8.toNat_inj.mp
      change (next.val % 256) % 256 = (byteAt bytes 2 + 4) % 256
      rw [nv, pointerValue]
      omega
    change reflectedBytes { out2 with bytes := updated } = _
    have out2Bound : out2.len.val ≤ 40 := by rw [len2]; omega
    have indexInside : index.val < (reflectedBytes out2).length := by
      rw [reflectedBytes_length out2 out2Bound, len2]
      omega
    rw [uv, nextByte, ← overwrite_single _ _ _ indexInside, bytes2]
    rw [ov]
    rw [bytes1]
    change overwrite (overwrite (reflectedBytes out ++ bytes)
      (out.len.val + pointer.val - 1) (a4 me)) index.val [UInt8.ofNat (byteAt bytes 2 + 4)] = _
    rw [show out.len.val + pointer.val - 1 = (reflectedBytes out).length + (byteAt bytes 2 - 1) by omega,
      IpSpec.Interface.overwrite_append_right,
      show index.val = (reflectedBytes out).length + 2 by omega,
      IpSpec.Interface.overwrite_append_right]
    simp only [IpSpec.reflectOption4, kind, ite_true, field,
      show byteAt bytes 2 + 3 ≤ len.val by omega]
  · have stop : ¬ limit ≤ len := fun le => fits (by have := (UScalar.le_equiv _ _).mp le; omega)
    simp only [stop, ↓reduceIte, WP.spec_ok]
    refine ⟨len1, ?_⟩
    rw [bytes1]
    simp only [IpSpec.reflectOption4, kind, ite_true, field,
      show ¬ byteAt bytes 2 + 3 ≤ len.val by omega, ite_false]
    rfl

def echoRoute4 (h : Slice U8) (sender : U32) : Result (options.Reflected × U32) := do
  let out : options.Reflected := { bytes := Array.repeat 40#usize 0#u8, len := 0#usize }
  let route ← options.first_route4 h (Slice.len h)
  match route with
  | none => ok (out, sender)
  | some (off, len) =>
    let (destination, out) ← options.return_route4 h off len sender out
    ok (out, destination)

def echoRecord4 (h : Slice U8) (me : U32) (out : options.Reflected) : Result options.Reflected := do
  let record ← options.find_option4 h (Slice.len h) 7#u8
  match record with
  | none => ok out
  | some (off, len) => reflectRecord4 h off len me out

def echoTimestamp4 (h : Slice U8) (out : options.Reflected) : Result options.Reflected := do
  let timestamp ← options.find_option4 h (Slice.len h) 68#u8
  match timestamp with
  | none => ok out
  | some (off, len) => options.Reflected.copy out h off len

theorem echoTimestamp4_result (h : Slice U8) (out : options.Reflected)
    (destination : U32) (choice : Option (Usize × Usize)) :
    Std.bind (match choice with
        | none => ok out
        | some (off, len) => options.Reflected.copy out h off len)
      (fun next => ok (next, destination)) =
      (match choice with
      | none => ok (out, destination)
      | some (off, len) => Std.bind (options.Reflected.copy out h off len)
          (fun next => ok (next, destination))) := by
  cases choice with
  | none =>
    change Std.bind (ok out) (fun next => ok (next, destination)) = ok (out, destination)
    rw [bind_ok]
  | some pair => rcases pair with ⟨off, len⟩; rfl

theorem echo_options4_parts (h : Slice U8) (sender me : U32) :
    options.echo_options4 h sender me = (do
      let (out, destination) ← echoRoute4 h sender
      let out ← echoRecord4 h me out
      let out ← echoTimestamp4 h out
      ok (out, destination)) := by
  unfold options.echo_options4 echoRoute4 echoRecord4 echoTimestamp4 reflectRecord4
  simp only [Std.bind_assoc]
  congr 1
  funext route
  cases route with
  | none =>
    dsimp only [Prod.casesOn, Prod.rec]
    simp only [bind_ok]
    apply congrArg (Std.bind (options.find_option4 h (Slice.len h) 7#u8))
    funext record
    cases record with
    | none =>
      simp only [bind_ok, echoTimestamp4_result]
      congr 1
      funext choice
      cases choice with
      | none => rfl
      | some pair => rcases pair with ⟨off, len⟩; rfl
    | some pair =>
      rcases pair with ⟨off, len⟩
      change Std.bind (options.Reflected.copy
        { bytes := Array.repeat 40#usize 0#u8, len := 0#usize } h off len) _ = _
      simp only [Std.bind_assoc]
      apply congrArg (Std.bind (options.Reflected.copy
        { bytes := Array.repeat 40#usize 0#u8, len := 0#usize } h off len))
      funext copied
      congr 1
      funext position
      congr 1
      funext pointerByte
      simp only [lift, bind_ok]
      congr 1
      funext limit
      split
      · simp only [Std.bind_assoc]
        congr 1
        funext octetArray
        congr 1
        funext written
        congr 1
        funext index
        split
        · simp only [Std.bind_assoc, bind_ok, echoTimestamp4_result]
          congr 1
          funext nextPointer
          congr 1
          funext updatedBytes
          congr 1
          funext choice
          cases choice with
          | none => rfl
          | some pair => rcases pair with ⟨off, len⟩; rfl
        · simp only [bind_ok, echoTimestamp4_result]
          congr 1
          funext choice
          cases choice with
          | none => rfl
          | some pair => rcases pair with ⟨off, len⟩; rfl
      · simp only [bind_ok, echoTimestamp4_result]
        congr 1
        funext choice
        cases choice with
        | none => rfl
        | some pair => rcases pair with ⟨off, len⟩; rfl
  | some pair =>
    rcases pair with ⟨off, len⟩
    change Std.bind (Std.bind (options.return_route4 h off len sender
      { bytes := Array.repeat 40#usize 0#u8, len := 0#usize })
      (fun p => ok (p.2, p.1))) _ =
      Std.bind (Std.bind (options.return_route4 h off len sender
        { bytes := Array.repeat 40#usize 0#u8, len := 0#usize })
        (fun p => ok (p.2, p.1))) _
    simp only [Std.bind_assoc]
    apply congrArg (Std.bind (options.return_route4 h off len sender
      { bytes := Array.repeat 40#usize 0#u8, len := 0#usize }))
    funext returned
    rcases returned with ⟨destination, out⟩
    dsimp only [Prod.casesOn, Prod.rec]
    simp only [bind_ok]
    change Std.bind (options.find_option4 h (Slice.len h) 7#u8) _ = _
    apply congrArg (Std.bind (options.find_option4 h (Slice.len h) 7#u8))
    funext record
    cases record with
    | none =>
      simp only [bind_ok, echoTimestamp4_result]
      congr 1
      funext choice
      cases choice with
      | none => rfl
      | some pair => rcases pair with ⟨off, len⟩; rfl
    | some pair =>
      rcases pair with ⟨recordOff, recordLen⟩
      change Std.bind (options.Reflected.copy out h recordOff recordLen) _ = _
      simp only [Std.bind_assoc]
      apply congrArg (Std.bind (options.Reflected.copy out h recordOff recordLen))
      funext copied
      congr 1
      funext position
      congr 1
      funext pointerByte
      simp only [lift, bind_ok]
      congr 1
      funext limit
      split
      · simp only [Std.bind_assoc]
        congr 1
        funext octetArray
        congr 1
        funext written
        congr 1
        funext index
        split
        · simp only [Std.bind_assoc, bind_ok, echoTimestamp4_result]
          congr 1
          funext nextPointer
          congr 1
          funext updatedBytes
          congr 1
          funext choice
          cases choice with
          | none => rfl
          | some pair => rcases pair with ⟨off, len⟩; rfl
        · simp only [bind_ok, echoTimestamp4_result]
          congr 1
          funext choice
          cases choice with
          | none => rfl
          | some pair => rcases pair with ⟨off, len⟩; rfl
      · simp only [bind_ok, echoTimestamp4_result]
        congr 1
        funext choice
        cases choice with
        | none => rfl
        | some pair => rcases pair with ⟨off, len⟩; rfl

theorem echoRoute4_spec (h : Slice U8) (sender : U32) (c : IpSpec.Control)
    (hdr : c.header = octets h.val) (src : c.source = a4 sender)
    (long : 20 ≤ h.val.length)
    (exactHeader : h.val.length = FictionetSpec.Ip.v4Ihl (octets h.val) * 4)
    (framed : (frameIpv4Options 20 ((octets h.val).drop 20)).error = none)
    (valid : ∀ option ∈ IpSpec.options4 c.header,
      byteAt option 1 = option.length ∧ option.length ≤ 40 ∧
      ∀ position, FictionetSpec.Ip.ipv4OptionErrors position
        (.tlv (byteAt option 0) (byteAt option 1) (option.drop 2)) true = [])
    (room : (IpSpec.returnRoute4 c).2.flatten.length ≤ 40) :
    echoRoute4 h sender ⦃ result =>
      result.1.len.val = (IpSpec.returnRoute4 c).2.flatten.length ∧
      reflectedBytes result.1 = (IpSpec.returnRoute4 c).2.flatten ∧
      a4 result.2 = (IpSpec.returnRoute4 c).1 ⦄ := by
  have small : h.val.length ≤ 60 := by
    have := Nat.mod_lt (byteAt (octets h.val) 0) (by decide : 0 < 16)
    simp only [FictionetSpec.Ip.v4Ihl] at exactHeader
    omega
  obtain ⟨found, hf, selected, span⟩ := ok_of_spec (first_route4_spec h long exactHeader framed)
  rw [← hdr] at selected
  unfold echoRoute4
  simp only [hf, bind_ok]
  cases found with
  | none =>
    have absent : (IpSpec.options4 c.header).find? IpSpec.sourceRoute = none := selected.symm
    simp [IpSpec.returnRoute4, absent, src, reflectedBytes, octets]
  | some pair =>
    rcases pair with ⟨off, len⟩
    obtain ⟨lower, fit, two, kind, field⟩ := span off len rfl
    let bytes := ((octets h.val).drop off.val).take len.val
    have chosen : (IpSpec.options4 c.header).find? IpSpec.sourceRoute = some bytes := by
      simpa only [hdr, Option.map_some] using selected.symm
    have byteLength : bytes.length = len.val := by
      simp only [bytes, List.length_take, List.length_drop, octets_length]
      omega
    obtain ⟨lengthField, _, clear⟩ := valid bytes (List.mem_of_find?_eq_some chosen)
    have routeKind : byteAt bytes 0 = 131 ∨ byteAt bytes 0 = 137 := by
      simpa [IpSpec.sourceRoute] using List.find?_some chosen
    have fields := (IpSpec.Interface.route_bytes_sender_iff 0 bytes true
      (by tauto) lengthField).mp (clear 0)
    have minimum : 3 ≤ len.val := by rw [byteLength] at fields; exact fields.1
    have kindsAgree : byteAt bytes 0 = byteAt (octets h.val) off.val := by
      simp [bytes, byteAt, List.getElem?_drop, show 0 < len.val by omega]
    have words := routeWords4_span (octets h.val) off.val len.val
    change FictionetSpec.Ip.addrList (bytes.drop 3) =
      routeWords4 (octets h.val) off.val ((bytes.length - 3) / 4) at words
    rw [byteLength] at words
    have route : IpSpec.returnRoute4 c =
        IpSpec.returnRouteBytes4 (a4 sender) (UInt8.ofNat (byteAt (octets h.val) off.val))
          (routeWords4 (octets h.val) off.val ((len.val - 3) / 4)) := by
      rcases routeKind with loose | strict
      · have absolute : byteAt (octets h.val) off.val = 131 := kindsAgree.symm.trans loose
        simp [IpSpec.returnRoute4, chosen, FictionetSpec.Ip.decodeIpv4Option,
          loose, src, List.drop_drop, words, absolute]
      · have absolute : byteAt (octets h.val) off.val = 137 := kindsAgree.symm.trans strict
        simp [IpSpec.returnRoute4, chosen, FictionetSpec.Ip.decodeIpv4Option,
          strict, src, List.drop_drop, words, absolute]
    let empty : options.Reflected := { bytes := Array.repeat 40#usize 0#u8, len := 0#usize }
    obtain ⟨result, run, destination, length, contents⟩ := ok_of_spec
      (return_route4_spec h off len sender empty minimum (by omega)
        (by simpa only [← route, empty, UScalar.ofNatCore_val_eq, Nat.zero_add] using room))
    change (do
      let (d, out) ← options.return_route4 h off len sender empty
      ok (out, d)) ⦃ result =>
        result.1.len.val = (IpSpec.returnRoute4 c).2.flatten.length ∧
        reflectedBytes result.1 = (IpSpec.returnRoute4 c).2.flatten ∧
        a4 result.2 = (IpSpec.returnRoute4 c).1 ⦄
    rw [run, bind_ok]
    rcases result with ⟨d, out⟩
    change ok (out, d) ⦃ result =>
      result.1.len.val = (IpSpec.returnRoute4 c).2.flatten.length ∧
      reflectedBytes result.1 = (IpSpec.returnRoute4 c).2.flatten ∧
      a4 result.2 = (IpSpec.returnRoute4 c).1 ⦄
    rw [WP.spec_ok]
    rw [← route] at destination length contents
    refine ⟨?_, ?_, destination⟩
    · simpa [empty] using length
    · simpa [empty, reflectedBytes, octets] using contents

theorem echoRecord4_spec (h : Slice U8) (me : U32) (out : options.Reflected)
    (s : IpSpec.Machine) (c : IpSpec.Control) (hdr : c.header = octets h.val)
    (long : 20 ≤ h.val.length)
    (exactHeader : h.val.length = FictionetSpec.Ip.v4Ihl (octets h.val) * 4)
    (framed : (frameIpv4Options 20 ((octets h.val).drop 20)).error = none)
    (valid : ∀ option ∈ IpSpec.options4 c.header,
      byteAt option 1 = option.length ∧ option.length ≤ 40 ∧
      ∀ position, FictionetSpec.Ip.ipv4OptionErrors position
        (.tlv (byteAt option 0) (byteAt option 1) (option.drop 2)) true = [])
    (room : out.len.val + (IpSpec.Interface.echoRecordChunks s c (a4 me)).flatten.length ≤ 40) :
    echoRecord4 h me out ⦃ out' =>
      out'.len.val = out.len.val + (IpSpec.Interface.echoRecordChunks s c (a4 me)).flatten.length ∧
      reflectedBytes out' = reflectedBytes out ++ (IpSpec.Interface.echoRecordChunks s c (a4 me)).flatten ⦄ := by
  have small : h.val.length ≤ 60 := by
    have := Nat.mod_lt (byteAt (octets h.val) 0) (by decide : 0 < 16)
    simp only [FictionetSpec.Ip.v4Ihl] at exactHeader
    omega
  obtain ⟨found, hf, selected, span⟩ := ok_of_spec
    (find_option4_framed_spec h 7#u8 long exactHeader framed (by decide) (by decide))
  change found.map (fun x => ((octets h.val).drop x.1.val).take x.2.val) =
    (IpSpec.options4 (octets h.val)).find? (fun bytes => byteAt bytes 0 == 7) at selected
  rw [← hdr] at selected
  unfold echoRecord4
  simp only [hf, bind_ok]
  cases found with
  | none =>
    have absent : (IpSpec.options4 c.header).find? (fun bytes => byteAt bytes 0 == 7) = none := selected.symm
    simp [IpSpec.Interface.echoRecordChunks, absent]
  | some pair =>
    rcases pair with ⟨off, len⟩
    obtain ⟨_, fit, two, _, _⟩ := span off len rfl
    let bytes := ((octets h.val).drop off.val).take len.val
    have chosen : (IpSpec.options4 c.header).find? (fun bytes => byteAt bytes 0 == 7) = some bytes := by
      simpa only [hdr, Option.map_some] using selected.symm
    have kind : byteAt bytes 0 = 7 := by simpa using List.find?_some chosen
    have size : bytes.length = len.val := by
      simp only [bytes, List.length_take, List.length_drop, octets_length]
      omega
    obtain ⟨field, cap, clear⟩ := valid bytes (List.mem_of_find?_eq_some chosen)
    have fields := (IpSpec.Interface.route_bytes_sender_iff 0 bytes true
      (Or.inr (Or.inr kind)) field).mp (clear 0)
    have reflectedLength := (IpSpec.Interface.reflect_record_route_sender_valid s.now
      (a4 me) bytes 0 (length_a4 me) kind field cap (clear 0)).1
    have chunk : (IpSpec.Interface.echoRecordChunks s c (a4 me)).flatten =
        IpSpec.reflectOption4 s.now (a4 me) bytes := by
      simp [IpSpec.Interface.echoRecordChunks, chosen, kind]
    rw [chunk, reflectedLength, size] at room
    simpa only [chunk, reflectedLength, size] using reflectRecord4_spec h off len me out s.now (by omega) fit
      kind (field.trans size) fields.2.2.1 (by rw [← size]; exact fields.1) room

theorem echoTimestamp4_spec (h : Slice U8) (out : options.Reflected)
    (s : IpSpec.Machine) (c : IpSpec.Control) (source : List UInt8)
    (hdr : c.header = octets h.val) (long : 20 ≤ h.val.length)
    (exactHeader : h.val.length = FictionetSpec.Ip.v4Ihl (octets h.val) * 4)
    (framed : (frameIpv4Options 20 ((octets h.val).drop 20)).error = none)
    (room : out.len.val + (IpSpec.Interface.echoTimestampChunks s c source).flatten.length ≤ 40) :
    echoTimestamp4 h out ⦃ out' =>
      out'.len.val = out.len.val + (IpSpec.Interface.echoTimestampChunks s c source).flatten.length ∧
      reflectedBytes out' = reflectedBytes out ++ (IpSpec.Interface.echoTimestampChunks s c source).flatten ⦄ := by
  have small : h.val.length ≤ 60 := by
    have := Nat.mod_lt (byteAt (octets h.val) 0) (by decide : 0 < 16)
    simp only [FictionetSpec.Ip.v4Ihl] at exactHeader
    omega
  obtain ⟨found, hf, selected, span⟩ := ok_of_spec
    (find_option4_framed_spec h 68#u8 long exactHeader framed (by decide) (by decide))
  change found.map (fun x => ((octets h.val).drop x.1.val).take x.2.val) =
    (IpSpec.options4 (octets h.val)).find? (fun bytes => byteAt bytes 0 == 68) at selected
  rw [← hdr] at selected
  unfold echoTimestamp4
  simp only [hf, bind_ok]
  cases found with
  | none =>
    have absent : (IpSpec.options4 c.header).find? (fun bytes => byteAt bytes 0 == 68) = none := selected.symm
    simp [IpSpec.Interface.echoTimestampChunks, absent]
  | some pair =>
    rcases pair with ⟨off, len⟩
    obtain ⟨_, fit, _, _, _⟩ := span off len rfl
    let bytes := ((octets h.val).drop off.val).take len.val
    have chosen : (IpSpec.options4 c.header).find? (fun bytes => byteAt bytes 0 == 68) = some bytes := by
      simpa only [hdr, Option.map_some] using selected.symm
    have kind : byteAt bytes 0 = 68 := by simpa using List.find?_some chosen
    have size : bytes.length = len.val := by
      simp only [bytes, List.length_take, List.length_drop, octets_length]
      omega
    have chunk : (IpSpec.Interface.echoTimestampChunks s c source).flatten = bytes := by
      simp [IpSpec.Interface.echoTimestampChunks, chosen, show byteAt bytes 0 ≠ 7 by omega]
    rw [chunk, size] at room
    simpa only [chunk, size] using reflected_copy_spec out h off len (by omega) fit room

theorem echo_options4_spec (h : Slice U8) (sender me : U32) (s : IpSpec.Machine)
    (c : IpSpec.Control) (header : List UInt8) (now : Nat)
    (hdr : c.header = octets h.val) (src : c.source = a4 sender)
    (stamped : octets h.val = IpSpec.stampHeader4 now (some (a4 me)) header)
    (long : 20 ≤ header.length)
    (exact : header.length = FictionetSpec.Ip.v4Ihl header * 4)
    (clean : IpSpec.optionsFault4 header = none) :
    ∃ r d, options.echo_options4 h sender me = ok (r, d) ∧ r.len.val ≤ 40 ∧
      octets (r.bytes.val.take r.len.val) = IpSpec.echoOptions4 s c (a4 me) ∧
      a4 d = (IpSpec.returnRoute4 c).1 := by
  have whole : IpSpec.header4 header = header := by
    simp only [IpSpec.header4, ← exact, List.take_length]
  have accepted : IpSpec.optionFault header.length (header.drop 20) 20 = none := by
    simpa only [IpSpec.optionsFault4, whole, ← exact] using clean
  have context : c.header = IpSpec.stampHeader4 now (some (a4 me)) header := hdr.trans stamped
  obtain ⟨length, fixed, wholeStamped, framing, _⟩ :=
    IpSpec.Interface.stampHeader4_routes now (a4 me) header (length_a4 me) long exact accepted
  have receivedLength : h.val.length = header.length := by
    rw [← octets_length h.val, stamped, length]
  have first : byteAt (IpSpec.stampHeader4 now (some (a4 me)) header) 0 = byteAt header 0 := by
    have same := congrArg (fun bytes => byteAt bytes 0) fixed
    simpa only [byteAt, List.getElem?_take, Nat.zero_lt_succ, ite_true] using same
  have receivedExact : h.val.length = FictionetSpec.Ip.v4Ihl (octets h.val) * 4 := by
    rw [receivedLength, stamped]
    simpa only [FictionetSpec.Ip.v4Ihl, first] using exact
  have receivedLong : 20 ≤ h.val.length := by omega
  rw [← stamped] at framing
  have valid := IpSpec.Interface.stamped_options_sender now (a4 me) header
    (length_a4 me) long exact accepted
  rw [← context] at valid
  have budget := IpSpec.Interface.echoOptions4_received_budget s c (a4 me) header now
    (length_a4 me) long exact accepted context
  have chunks := IpSpec.Interface.echoOptions4_chunks s c (a4 me)
  have total :
      (IpSpec.returnRoute4 c).2.flatten.length +
        (IpSpec.Interface.echoRecordChunks s c (a4 me)).flatten.length +
        (IpSpec.Interface.echoTimestampChunks s c (a4 me)).flatten.length ≤ 40 := by
    rw [chunks] at budget
    simpa only [List.flatten_append, List.length_append] using budget
  obtain ⟨route, hr, routeLength, routeBytes, destination⟩ := ok_of_spec
    (echoRoute4_spec h sender c hdr src receivedLong receivedExact framing valid (by omega))
  obtain ⟨record, hrecord, recordLength, recordBytes⟩ := ok_of_spec
    (echoRecord4_spec h me route.1 s c hdr receivedLong receivedExact framing valid (by omega))
  obtain ⟨timestamp, ht, timestampLength, timestampBytes⟩ := ok_of_spec
    (echoTimestamp4_spec h record s c (a4 me) hdr receivedLong receivedExact framing (by omega))
  refine ⟨timestamp, route.2, ?_, by omega, ?_, destination⟩
  · rw [echo_options4_parts, hr, bind_ok]
    rcases route with ⟨out, d⟩
    change (do
      let out ← echoRecord4 h me out
      let out ← echoTimestamp4 h out
      ok (out, d)) = ok (timestamp, d)
    simp only [hrecord, ht, bind_ok]
  · change reflectedBytes timestamp = _
    rw [timestampBytes, recordBytes, routeBytes, chunks]
    simp only [List.flatten_append, List.append_assoc]

#print axioms find_option4_loop_spec
#print axioms find_option4_value
#print axioms area_take_option
#print axioms frame_tlv_span
#print axioms findOption4From_frame
#print axioms find_substantive4
#print axioms find_option4_framed_spec
#print axioms find_option4_spec
#print axioms take_set_next
#print axioms frame_positions4
#print axioms earlier_find4
#print axioms find_substantive_pred4
#print axioms first_route4_value
#print axioms first_route4_spec
#print axioms reflected_push_spec
#print axioms reflected_copy_loop_spec
#print axioms reflected_copy_spec
#print axioms reflected_push32_spec
#print axioms be32_read4
#print axioms routeWords4_succ
#print axioms routeFlat4_length
#print axioms return_route4_loop_spec
#print axioms routeWords4_head
#print axioms routeWords4_reverse_drop
#print axioms return_route4_shape
#print axioms return_route4_spec
#print axioms reflectedBytes_length
#print axioms reflected_set_bytes
#print axioms echo_options4_loop_spec
#print axioms be32_span4
#print axioms routeWords4_span
#print axioms reflectRecord4_spec
#print axioms echoTimestamp4_result
#print axioms echo_options4_parts
#print axioms echoRoute4_spec
#print axioms echoRecord4_spec
#print axioms echoTimestamp4_spec
#print axioms echo_options4_spec

end IpRust
