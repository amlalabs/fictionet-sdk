import Ipv4Options

/-! # One option in an area of IPv4 options

An option of several octets that an area frames stands there whole. With other data as long as its own, the area frames
the same but for this option, and passes the sender's check (`Ipv4Options.walkOk`) as before. -/

open FictionetSpec.Ip Ipv4Options

set_option autoImplicit false

namespace IpLayerOptions

theorem frame_split {p t len : Nat} {data : Bytes} {after : List (Nat × RawOption)} (before : List (Nat × RawOption))
    (pos : Nat) (area : Bytes) (items : (frameIpv4Options pos area).items = before ++ (p, .tlv t len data) :: after) :
    ∃ front tb lb back, area = front ++ tb :: lb :: (data ++ back) ∧ pos + front.length = p ∧ tb.toNat = t ∧
      lb.toNat = len ∧ data.length + 2 = len ∧
      ∀ other : Bytes, other.length = data.length → frameIpv4Options pos (front ++ tb :: lb :: (other ++ back)) =
        { frameIpv4Options pos area with items := before ++ (p, .tlv t len other) :: after } := by
  match area with
  | [] => simp [frameIpv4Options] at items
  | x :: rest =>
    by_cases x0 : x.toNat = 0
    · rw [frame0 _ _ _ x0] at items
      cases before <;> simp at items
    by_cases x1 : x.toNat = 1
    · rw [frame1 _ _ _ x1] at items ⊢
      cases before with
      | nil => simp at items
      | cons first before =>
        obtain ⟨rfl, more⟩ := List.cons.inj items
        obtain ⟨front, tb, lb, back, rfl, at_, ht, hl, hd, other⟩ := frame_split before (pos + 1) rest more
        refine ⟨x :: front, tb, lb, back, rfl, by simp; omega, ht, hl, hd, fun o same => ?_⟩
        rw [List.cons_append, frame1 _ _ _ x1, other o same]
        rfl
    match rest with
    | [] => rw [frameIpv4Options] at items; simp [x0, x1] at items
    | l :: rest =>
      by_cases bad : l.toNat < 2 ∨ l.toNat - 2 > rest.length
      · rw [frameIpv4Options] at items; simp only [x0, x1, bad, ↓reduceIte] at items; simp at items
      have whole : (rest.take (l.toNat - 2)).length = l.toNat - 2 := by rw [List.length_take]; omega
      rw [frame_tlv _ _ _ _ x0 x1 bad] at items ⊢
      cases before with
      | nil =>
        obtain ⟨one, rfl⟩ := List.cons.inj items
        cases one
        refine ⟨[], x, l, rest.drop (l.toNat - 2), by simp, rfl, rfl, rfl, by omega, fun o same => ?_⟩
        rw [List.nil_append, frame_tlv _ _ _ _ x0 x1 (by simp; omega), List.take_left' (by omega),
          List.drop_left' (by omega)]
        rfl
      | cons first before =>
        obtain ⟨rfl, more⟩ := List.cons.inj items
        obtain ⟨front, tb, lb, back, area, at_, ht, hl, hd, other⟩ := frame_split before _ (rest.drop (l.toNat - 2)) more
        refine ⟨x :: l :: (rest.take (l.toNat - 2) ++ front), tb, lb, back, ?_, by simp; omega, ht, hl, hd,
          fun o same => ?_⟩
        · simp only [List.cons_append, List.append_assoc, ← area, List.take_append_drop]
        · simp only [List.cons_append, List.append_assoc]
          rw [frame_tlv _ _ _ _ x0 x1 (by simp; omega), List.take_left' whole, List.drop_left' whole, other o same]
termination_by area.length
decreasing_by all_goals grind

/-- The check passes with another option in place of one of the same kind, if that breaks no rule either. -/
theorem walk_with {p : Nat} {one other : RawOption} {after : List (Nat × RawOption)} (kind : bitOf other = bitOf one)
    (good : optErr true p other = false) (before : List (Nat × RawOption)) (seen : Nat)
    (ok : walkOk true false seen (before ++ (p, one) :: after) = true) :
    walkOk true false seen (before ++ (p, other) :: after) = true := by
  induction before generalizing seen with
  | nil => simp_all [walkOk]
  | cons first before ih =>
    simp only [List.cons_append, walkOk] at ok ⊢
    split_ifs at ok ⊢
    exact ih _ ok

/-- Behind a Timestamp option there is no second one. -/
theorem no_more_timestamps {items : List (Nat × RawOption)} {seen : Nat} (one : seen.testBit 5 = true)
    (ok : walkOk true false seen items = true) : ∀ x ∈ items, bitOf x.2 ≠ 32 := by
  induction items generalizing seen with
  | nil => simp
  | cons first items ih =>
    simp only [walkOk] at ok
    split_ifs at ok with twice
    rintro x (_ | ⟨_, more⟩)
    · intro bit
      have none : seen &&& 32 = 0 := by simp [onceBad, bit] at twice; exact twice.1
      have both := Nat.testBit_and seen 32 5
      rw [none, one] at both
      revert both; decide
    · exact ih (by simp [one]) ok x more

end IpLayerOptions
