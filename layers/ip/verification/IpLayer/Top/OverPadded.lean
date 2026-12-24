import Ip.Facts.HeaderWalk
import Ip.Spec.Ipv6OptionLimits
import IpLayer.Lemmas.V6.Base.WalkOptions
import LayerIpAcceptance.Runs.Arrive6

/-! # The limits on the options of an IPv6 packet, read twice

The native decoder keeps the limits of `ipv6OptionLimitAt`; the rules for a packet dropped in silence name
those of `OverPadded6`. A packet that breaks the first breaks the second (`overPadded6_of_limit`), and one
that breaks the second is read neither to an upper layer nor to a fragment (`OverPadded6.not_read`).

`OverPadded6` holds of more: of a packet to a group with an unknown option of action 11 ahead of the option
that breaks a limit. That option is all that is wrong before the limit (`OverPadded6.error`), and the RFC lets
the host send no message about it. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerAcceptance.Runs

set_option autoImplicit false

namespace IpLayerTop

private theorem overPadded_walk {cfg : HostConfig} {p : List UInt8} :
    ∀ (fuel other nh position field : Nat) (first : Bool), overPadded cfg p fuel nh position first = true →
      (∃ code at_ exempt, walk cfg p (limit6 p) (multicast6 (destination6 p)) other nh position field first = .problem code at_ exempt) ∨
        walk cfg p (limit6 p) (multicast6 (destination6 p)) other nh position field first = .discard := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ over; cases over
  | succ fuel ih =>
    intro other nh position field first over
    cases other with
    | zero => exact .inr rfl
    | succ other =>
      have next (nh at_ : Nat) := ih other nh at_ position false
      rw [overPadded] at over
      rw [walk]
      dsimp only at over ⊢
      generalize (if (first && nh == 0 && v6PayloadLength p == 0 && (validJumbo6 p).isNone) = true then p.length else limit6 p) =
        bound at over ⊢
      by_cases options_ : nh = 0 ∧ first = true ∨ nh = 60
      · rw [ite_eq_left options_] at over
        rw [ite_eq_right (by omega), ite_eq_right (by rcases options_ with ⟨_, rfl⟩ | rfl <;> simp), ite_eq_right (by omega),
          ite_eq_left (by omega)]
        split at over
        · cases over
        rename_i room
        rw [ite_eq_right room, ite_eq_right (by omega)]
        cases read : options cfg p (multicast6 (destination6 p)) (nh == 0) (8 + 8 * byteAt p (position + 1) - 2) (position + 2)
            (position + (8 + 8 * byteAt p (position + 1))) with
        | ok =>
          rw [read] at over
          dsimp only at over ⊢
          split
          · exact .inl ⟨_, _, _, rfl⟩
          · exact next _ _ over
        | discard => exact .inr rfl
        | problem | malformed => rw [read] at over; cases over
      rw [ite_eq_right options_] at over
      by_cases routing : nh = 43
      · subst routing
        simp only [Nat.reduceEqDiff, false_and, false_or, ↓reduceIte] at over ⊢
        split at over
        · cases over
        rename_i fine
        rw [not_or, not_not] at fine
        rw [ite_eq_right fine.1, ite_eq_left fine.2]
        exact next _ _ over
      rw [ite_eq_right routing] at over
      split at over
      · rename_i fragment
        subst fragment
        simp only [Nat.reduceEqDiff, false_and, ↓reduceIte]
        split at over
        · cases over
        rename_i fine
        split_ifs <;> first | exact .inl ⟨_, _, _, rfl⟩ | exact next _ _ over | omega
      · cases over

/-- A packet whose options break a limit is not read to an upper layer, to a fragment, or to No Next Header. -/
theorem OverPadded6.not_read {cfg : HostConfig} {p : List UInt8} (over : OverPadded6 cfg p) :
    (∃ code at_ exempt, walked cfg p = .problem code at_ exempt) ∨ walked cfg p = .discard :=
  overPadded_walk _ _ _ _ _ _ over

private theorem overPadded_of_chain {cfg : HostConfig} {p : List UInt8} (inside : limit6 p ≤ p.length)
    (jumbo : ¬ (v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ v6ValidJumboField p = none)) :
    ∀ (fuel nh position field at_ : Nat) (first : Bool) (l : List UInt8), Reads p position l → limit6 p = position + l.length →
      l.length < fuel → (first = true → nh = v6NextHeader p) →
      walkChainOptionLimit (protocolConfig6 cfg) 8 (payloadLength6 p) nh field first position l (v6PayloadLength p) = some at_ →
      overPadded cfg p fuel nh position first = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ less; omega
  | succ fuel ih =>
    intro nh position field at_ first l reads whole enough start limit
    have b0 : 0 < l.length → byteAt l 0 = byteAt p position := reads 0
    have b1 : 1 < l.length → byteAt l 1 = byteAt p (position + 1) := reads 1
    have offset : 4 ≤ l.length → be16 l 2 = be16 p (position + 2) := reads.number 2 2
    have next (nh n : Nat) (some_ : 0 < n) (fits : n ≤ l.length) := ih nh (position + n) position at_ false (l.drop n)
      (reads.drop n) (by simp; omega) (by simp; omega) nofun
    have plain : (first && nh == 0 && v6PayloadLength p == 0 && (validJumbo6 p).isNone) = false := by
      by_contra missing
      simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, validJumbo6, Option.isNone_map] at missing
      exact jumbo ⟨missing.1.2, (start missing.1.1.1).symm.trans missing.1.1.2, Option.isNone_iff_eq_none.mp missing.2⟩
    rw [walkChainOptionLimit] at limit
    rw [overPadded]
    simp only [plain, Bool.false_eq_true, ↓reduceIte]
    by_cases none_ : nh = nhNoNext
    · rw [ite_eq_left none_] at limit; cases limit
    rw [ite_eq_right none_] at limit
    by_cases late : nh = nhHopByHop ∧ ¬ first = true
    · rw [ite_eq_left late] at limit; cases limit
    rw [ite_eq_right late] at limit
    by_cases fragment : nh = nhFragment
    · subst fragment
      rw [ite_eq_right (by decide), ite_eq_left rfl] at limit
      simp only [nhFragment, Nat.reduceEqDiff, false_and, or_self, ↓reduceIte]
      dsimp only at limit
      split_ifs at limit with long short misplaced atomic
      rw [offset (by omega)] at atomic
      rw [b0 (by omega)] at limit
      rw [ite_eq_right (by omega)]
      exact next _ 8 (by omega) (by omega) limit
    by_cases extension : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
    swap
    · rw [ite_eq_right extension, ite_eq_right fragment] at limit; cases limit
    rw [ite_eq_left extension] at limit
    dsimp only at limit
    split_ifs at limit with less fits routing segments
    · rw [b1 (by omega)] at fits
      rw [b1 (by omega), b0 (by omega)] at limit
      have inner := (reads.drop 2).take (8 + 8 * byteAt p (position + 1) - 2)
      have left : byteAt (slice l 2 (8 + 8 * byteAt p (position + 1) - 2)) 1 = byteAt p (position + 3) := inner 1 (by simp; omega)
      rw [b1 (by omega), left] at segments
      subst routing
      simp only [nhRouting, Nat.reduceEqDiff, false_and, or_self, ↓reduceIte]
      rw [ite_eq_right (by omega)]
      exact next _ _ (by omega) fits limit
    · rw [b1 (by omega)] at fits
      rw [b1 (by omega), b0 (by omega)] at limit
      have inner := (reads.drop 2).take (8 + 8 * byteAt p (position + 1) - 2)
      have size : ((l.drop 2).take (8 + 8 * byteAt p (position + 1) - 2)).length = 8 + 8 * byteAt p (position + 1) - 2 := by
        simp; omega
      have finish : position + 2 + ((l.drop 2).take (8 + 8 * byteAt p (position + 1) - 2)).length =
          position + (8 + 8 * byteAt p (position + 1)) := by omega
      have hop : decide (nh = nhHopByHop) = (nh == 0) := by
        unfold nhHopByHop; cases h : (nh == 0) <;> simp_all
      have same := inner.eq_slice (by omega)
      rw [size] at same
      rw [ite_eq_left (by simp only [nhHopByHop, nhDestination, nhRouting] at late extension routing; grind), ite_eq_right (by omega)]
      dsimp only [slice] at limit same ⊢
      rw [hop] at limit
      cases over : optionLimitStop 8 (position + 2) 0 0 ((l.drop 2).take (8 + 8 * byteAt p (position + 1) - 2)) with
      | some rejected =>
        rw [over] at limit
        dsimp only at limit
        have before := (Option.ite_none_left_eq_some.mp limit).1
        have gone := options_over (cfg := cfg) (group := multicast6 (destination6 p)) (hop := (nh == 0)) (start := position) inner
          (by omega) (Nat.le_of_eq size) over (Bool.eq_false_iff.mpr before)
        rw [finish] at gone
        rw [gone, ← same, over]
        rfl
      | none =>
        rw [over] at limit
        dsimp only at limit
        split at limit
        · cases limit
        rename_i stop
        have fine : options cfg p (multicast6 (destination6 p)) (nh == 0) (8 + 8 * byteAt p (position + 1) - 2) (position + 2)
            (position + (8 + 8 * byteAt p (position + 1))) = .ok := by
          rw [← finish]
          exact options_within inner (by omega) (Nat.le_of_eq size) over stop
        rw [fine]
        exact next _ _ (by omega) fits limit

/-- Past the end of the packet no header breaks a limit. -/
private theorem overPadded_past {cfg : HostConfig} {p : List UInt8} {nh position : Nat} (fuel : Nat)
    (past : limit6 p < position + 8) : overPadded cfg p fuel nh position false = false := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [overPadded]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, and_false, false_or]
    split_ifs <;> first | rfl | omega

/-- The error of a packet whose options break a limit after it: an unknown option the host is silent about. -/
private def SilentOption (group : Bool) (chain : ChainWalk) : Prop :=
  (∃ at_ action, chain.result = .error [.optionUnrecognized at_ action] ∧ (action = 1 ∨ action = 3 ∧ group = true)) ∧
    ∀ e ∈ chain.soft, (∃ k, e = .padNonzero k) ∨ ∃ k, e = .optionFormat k

private theorem silentOption_of_chain {cfg : HostConfig} {p : List UInt8} (inside : limit6 p ≤ p.length)
    (jumbo : ¬ (v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ v6ValidJumboField p = none)) :
    ∀ (fuel nh position field : Nat) (first : Bool) (l : List UInt8), Reads p position l → limit6 p = position + l.length →
      (first = true → nh = v6NextHeader p) → overPadded cfg p fuel nh position first = true →
      walkChainOptionLimit (protocolConfig6 cfg) 8 (payloadLength6 p) nh field first position l (v6PayloadLength p) = none →
      SilentOption (multicast6 (destination6 p))
        (walkChain (protocolConfig6 cfg) (payloadLength6 p) nh field first position l (v6PayloadLength p)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ over; cases over
  | succ fuel ih =>
    intro nh position field first l reads whole start over limit
    have b0 : 0 < l.length → byteAt l 0 = byteAt p position := reads 0
    have b1 : 1 < l.length → byteAt l 1 = byteAt p (position + 1) := reads 1
    have offset : 4 ≤ l.length → be16 l 2 = be16 p (position + 2) := reads.number 2 2
    have next (nh n : Nat) (fits : n ≤ l.length) := ih nh (position + n) position false (l.drop n)
      (reads.drop n) (by simp; omega) nofun
    have plain : (first && nh == 0 && v6PayloadLength p == 0 && (validJumbo6 p).isNone) = false := by
      by_contra missing
      simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, validJumbo6, Option.isNone_map] at missing
      exact jumbo ⟨missing.1.2, (start missing.1.1.1).symm.trans missing.1.1.2, Option.isNone_iff_eq_none.mp missing.2⟩
    rw [overPadded] at over
    rw [walkChainOptionLimit] at limit
    rw [walkChain]
    simp only [plain, Bool.false_eq_true, ↓reduceIte] at over
    by_cases options_ : nh = 0 ∧ first = true ∨ nh = 60
    · rw [ite_eq_left options_] at over
      have none_ : nh ≠ nhNoNext := by simp only [nhNoNext]; omega
      have early : ¬ (nh = nhHopByHop ∧ ¬ first = true) := by simp only [nhHopByHop]; grind
      have extension : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting := by
        simp only [nhHopByHop, nhDestination, nhRouting]; omega
      have other : nh ≠ nhRouting := by simp only [nhRouting]; omega
      rw [ite_eq_right none_, ite_eq_right early, ite_eq_left extension] at limit
      rw [ite_eq_right none_, ite_eq_right early, ite_eq_left extension]
      split at over
      · cases over
      rename_i room
      have fits : 8 + 8 * byteAt p (position + 1) ≤ l.length := by omega
      rw [ite_eq_right (by omega)] at limit
      rw [ite_eq_right (by omega)]
      dsimp only at limit ⊢
      rw [b1 (by omega), dite_eq_left fits, ite_eq_right other, b0 (by omega)] at limit
      rw [b1 (by omega), dite_eq_left fits, ite_eq_right other, b0 (by omega)]
      have inner := (reads.drop 2).take (8 + 8 * byteAt p (position + 1) - 2)
      have size : ((l.drop 2).take (8 + 8 * byteAt p (position + 1) - 2)).length = 8 + 8 * byteAt p (position + 1) - 2 := by
        simp; omega
      have finish : position + 2 + ((l.drop 2).take (8 + 8 * byteAt p (position + 1) - 2)).length =
          position + (8 + 8 * byteAt p (position + 1)) := by omega
      have hop : decide (nh = nhHopByHop) = (nh == 0) := by
        unfold nhHopByHop; cases h : (nh == 0) <;> simp_all
      have same := inner.eq_slice (by omega)
      rw [size] at same
      dsimp only [slice] at limit over same ⊢
      rw [hop] at limit ⊢
      rw [← same] at over
      have soft := IpLayerV6.walkOptions_soft_only (protocolConfig6 cfg) (nh == 0) position (v6PayloadLength p) _ (position + 2)
        ((l.drop 2).take (8 + 8 * byteAt p (position + 1) - 2)) (Nat.le_refl _)
      cases read : options cfg p (multicast6 (destination6 p)) (nh == 0) (8 + 8 * byteAt p (position + 1) - 2) (position + 2)
          (position + (8 + 8 * byteAt p (position + 1))) with
      | malformed | problem => rw [read] at over; cases over
      | discard =>
        rw [read] at over
        obtain ⟨lim, broken⟩ := Option.isSome_iff_exists.mp over
        rw [broken] at limit
        have before := by_contra fun no => nomatch (ite_eq_right no).symm.trans limit
        obtain ⟨at_, action, stop, silent⟩ := options_stop (start := position) inner (by omega) (Nat.le_of_eq size)
          (by rw [finish]; exact read) broken before
        rw [stop]
        exact ⟨⟨at_, action, rfl, silent⟩, soft⟩
      | ok =>
        rw [read] at over
        have fine := options_pass (start := position) inner (Nat.le_of_eq size) (by rw [finish]; exact read)
        rw [fine]
        have rest : walkChainOptionLimit (protocolConfig6 cfg) 8 (payloadLength6 p) (byteAt p position) position false
            (position + (8 + 8 * byteAt p (position + 1))) (l.drop (8 + 8 * byteAt p (position + 1))) (v6PayloadLength p) = none := by
          cases broken : optionLimitStop 8 (position + 2) 0 0 ((l.drop 2).take (8 + 8 * byteAt p (position + 1) - 2)) with
          | none => rw [broken] at limit; dsimp only at limit; rwa [fine] at limit
          | some lim => simp [broken, fine, optionErrorBefore] at limit
        obtain ⟨⟨at_, action, ends, silent⟩, others⟩ := next _ _ fits over rest
        refine ⟨⟨at_, action, ends, silent⟩, fun e member => ?_⟩
        rcases List.mem_append.mp member with here | later
        · exact soft e here
        · exact others e later
    rw [ite_eq_right options_] at over
    by_cases routing : nh = 43
    · subst routing
      rw [ite_eq_left rfl] at over
      split at over
      · cases over
      rename_i fine
      rw [not_or, not_not] at fine
      have fits : 8 + 8 * byteAt p (position + 1) ≤ l.length := by omega
      have inner := (reads.drop 2).take (8 + 8 * byteAt p (position + 1) - 2)
      have left : byteAt (slice l 2 (8 + 8 * byteAt p (position + 1) - 2)) 1 = byteAt p (position + 3) := inner 1 (by simp; omega)
      rw [ite_eq_right (by decide), ite_eq_right (by simp [nhHopByHop]), ite_eq_left (by decide), ite_eq_right (by omega)] at limit
      rw [ite_eq_right (by decide), ite_eq_right (by simp [nhHopByHop]), ite_eq_left (by decide), ite_eq_right (by omega)]
      dsimp only at limit ⊢
      rw [b1 (by omega), dite_eq_left fits, ite_eq_left (show 43 = nhRouting from rfl), left, ite_eq_right (by simp [fine.2]), b0 (by omega)] at limit
      rw [b1 (by omega), dite_eq_left fits, ite_eq_left (show 43 = nhRouting from rfl), left, ite_eq_right (by simp [fine.2]), b0 (by omega)]
      exact next _ _ fits over limit
    rw [ite_eq_right routing] at over
    split at over
    swap
    · cases over
    rename_i fragment
    subst fragment
    split at over
    · cases over
    rename_i fine
    rw [not_or, not_or, not_or, not_not, not_not] at fine
    rw [ite_eq_right (by decide), ite_eq_right (by simp [nhHopByHop]), ite_eq_right (by decide),
      ite_eq_left (show 44 = nhFragment from rfl), ite_eq_right (by omega),
      dite_eq_right (by omega)] at limit
    rw [ite_eq_right (by decide), ite_eq_right (by simp [nhHopByHop]), ite_eq_right (by decide),
      ite_eq_left (show 44 = nhFragment from rfl), ite_eq_right (by omega),
      dite_eq_right (by omega)]
    dsimp only at limit ⊢
    rw [offset (by omega), b0 (by omega)] at limit ⊢
    by_cases hop : byteAt p position = 0
    · rw [hop] at over
      cases fuel with
      | zero => cases over
      | succ fuel => simp [overPadded] at over
    rw [ite_eq_right (fun both => hop both.2), ite_eq_left ⟨fine.2.2.1, by omega⟩] at limit ⊢
    exact next _ 8 (by omega) over limit

/-- A Hop-by-Hop header that is all there breaks a limit, in a packet that names no length or a jumbogram. -/
private theorem overPadded6_first {cfg : HostConfig} {p : List UInt8} {at_ : Nat} (zero : v6PayloadLength p = 0)
    (hop : byteAt p 6 = 0) (fits : 48 + 8 * byteAt p 41 ≤ p.length)
    (limit : (match optionLimitStop 8 42 0 0 (slice p 42 (6 + 8 * byteAt p 41)) with
      | some at_ => if optionErrorBefore at_ (walkOptions (protocolConfig6 cfg) true 40 0 42 (slice p 42 (6 + 8 * byteAt p 41))).stop
          then none else some at_
      | none => none) = some at_) : OverPadded6 cfg p := by
  have small : byteAt p 41 < 256 := by
    unfold byteAt; cases p[41]? with | none => decide | some x => exact x.toNat_lt
  have reads : Reads p 42 (slice p 42 (6 + 8 * byteAt p 41)) :=
    (Reads.drop (position := 0) (fun k _ => by rw [Nat.zero_add]) 42).take _
  have size : (slice p 42 (6 + 8 * byteAt p 41)).length = 6 + 8 * byteAt p 41 := by simp [slice]; omega
  have room : ¬ (if (true && (0 : Nat) == 0 && v6PayloadLength p == 0 && (validJumbo6 p).isNone) = true then p.length else limit6 p) <
      40 + (8 + 8 * byteAt p 41) := by
    split
    · omega
    · rename_i has
      cases jumbo : v6ValidJumboField p with
      | none => simp [zero, validJumbo6, jumbo] at has
      | some field =>
        have large : 65535 < field.2 := by
          unfold v6ValidJumboField at jumbo
          exact of_decide_eq_true (Option.filter_eq_some_iff.mp jumbo).2
        unfold limit6 payloadLength6 v6PacketPayloadLength
        simp only [zero, jumbo]
        simp
        omega
  cases over : optionLimitStop 8 42 0 0 (slice p 42 (6 + 8 * byteAt p 41)) with
  | none => rw [over] at limit; cases limit
  | some rejected =>
    rw [over] at limit
    dsimp only at limit
    split at limit
    · cases limit
    rename_i before
    have gone := options_over (cfg := cfg) (group := multicast6 (destination6 p)) (start := 40) reads (by omega)
      (Nat.le_of_eq size) over (by rw [zero]; exact Bool.eq_false_iff.mpr before)
    rw [size, show 42 + (6 + 8 * byteAt p 41) = 40 + (8 + 8 * byteAt p 41) by omega,
      show 6 + 8 * byteAt p 41 = 8 + 8 * byteAt p 41 - 2 by omega] at gone
    rw [show 6 + 8 * byteAt p 41 = 8 + 8 * byteAt p 41 - 2 by omega] at over
    unfold OverPadded6
    rw [overPadded, hop]
    rw [ite_eq_left (.inl ⟨rfl, rfl⟩), ite_eq_right room]
    simp only [beq_self_eq_true, Nat.reduceAdd]
    rw [gone]
    simp only [over, Option.isSome_some]

/-- **A packet the native decoder refuses for a limit on its options breaks one as the rules count them.** -/
theorem overPadded6_of_limit {cfg : HostConfig} {p : List UInt8} {at_ : Nat}
    (limit : ipv6OptionLimitAt (protocolConfig6 cfg) 8 p = some at_) : OverPadded6 cfg p := by
  unfold ipv6OptionLimitAt at limit
  split at limit
  · cases limit
  split at limit
  · rename_i early
    unfold v6EarlyHbhLimit at early
    split at early
    · rename_i first
      exact overPadded6_first first.1 first.2.1 first.2.2 early
    · cases early
  split at limit
  · cases limit
  rename_i none_ whole
  have whole : limit6 p ≤ p.length := Nat.le_of_not_lt fun less => whole (.inr less)
  split at limit
  · rename_i jumbo
    split at limit
    · cases limit
    · exact overPadded6_first jumbo.1 jumbo.2.1 (by omega) limit
  rename_i jumbo
  have size : (v6Payload p).length = payloadLength6 p := by
    unfold limit6 at whole
    simp [v6Payload, slice, payloadLength6] at whole ⊢
    omega
  exact overPadded_of_chain whole jumbo _ _ _ _ _ _ (v6Payload p)
    ((Reads.drop (position := 0) (fun k _ => by rw [Nat.zero_add]) 40).take _) (by rw [size]; rfl)
    (by unfold limit6 at whole; omega) (fun _ => rfl) limit

/-- An error of a packet that is long enough to have one: it is in the first header, or the packet is whole and the reading of
its headers finds it. -/
theorem wrong6_met {cfg : Ipv6Config} {p : List UInt8} {e : Ipv6Error} (wrong : Ipv6HasError cfg p e)
    (whole : e ≠ .truncated) (version : e ≠ .badVersion) :
    40 ≤ p.length ∧ v6Version p = 6 ∧
      (v6EarlyHbhError cfg p = some e ∨
        (40 + v6PacketPayloadLength p ≤ p.length ∧
          (e ∈ (ipv6Walk cfg p).soft ∨ ∃ es, (ipv6Walk cfg p).result = .error es ∧ e ∈ es))) := by
  cases e with
  | truncated => exact absurd rfl whole
  | badVersion => exact absurd rfl version
  | _ => exact wrong

/-- The error is in the first header, and the options of the packet break a limit: the limit is broken behind the
error, in the same header. -/
private theorem error_first {cfg : HostConfig} {p : List UInt8} {e : Ipv6Error} (over : OverPadded6 cfg p)
    (early : v6EarlyHbhError (protocolConfig6 cfg) p = some e) (first : v6EarlyHbhLimit (protocolConfig6 cfg) 8 p = none) :
    ∃ at_ action, e = .optionUnrecognized at_ action ∧ (action = 1 ∨ action = 3 ∧ multicast6 (destination6 p) = true) := by
  unfold v6EarlyHbhError at early
  obtain ⟨⟨zero, hop, inside⟩, stop⟩ := Option.ite_none_right_eq_some.mp early
  have hop : byteAt p 6 = 0 := hop
  have read : (match options cfg p (multicast6 (destination6 p)) true (8 + 8 * byteAt p 41 - 2) 42 (40 + (8 + 8 * byteAt p 41)) with
      | .discard => (optionLimitStop 8 42 0 0 (slice p 42 (8 + 8 * byteAt p 41 - 2))).isSome
      | .ok => overPadded cfg p p.length (byteAt p 40) (40 + (8 + 8 * byteAt p 41)) false
      | _ => false) = true := by
    unfold OverPadded6 at over
    rw [overPadded, hop] at over
    cases missing : (validJumbo6 p).isNone <;>
      simp only [zero, missing, beq_self_eq_true, Bool.and_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte, and_self,
        true_or, Nat.reduceAdd] at over <;> split at over <;> first | cases over | exact over
  have reads : Reads p 42 (slice p 42 (6 + 8 * byteAt p 41)) :=
    (Reads.drop (position := 0) (fun k _ => by rw [Nat.zero_add]) 42).take _
  have size : (slice p 42 (6 + 8 * byteAt p 41)).length = 6 + 8 * byteAt p 41 := by simp [slice]; omega
  rw [show 8 + 8 * byteAt p 41 - 2 = 6 + 8 * byteAt p 41 by omega] at read
  split at read
  · rename_i gone
    obtain ⟨lim, broken⟩ := Option.isSome_iff_exists.mp read
    unfold v6EarlyHbhLimit at first
    rw [ite_eq_left ⟨zero, hop, inside⟩] at first
    dsimp only at first
    rw [broken] at first
    dsimp only at first
    split at first
    swap
    · cases first
    rename_i before
    obtain ⟨at_, action, found, why⟩ := options_stop (start := 40) reads (by omega) (Nat.le_of_eq size)
      (by rw [size, show 42 + (6 + 8 * byteAt p 41) = 40 + (8 + 8 * byteAt p 41) by omega]; exact gone) broken
      (by rw [zero]; exact before)
    rw [zero] at found
    exact ⟨at_, action, Option.some.inj (stop.symm.trans found), why⟩
  · rename_i passed
    have fine := options_pass (start := 40) reads (Nat.le_of_eq size)
      (by rw [size, show 42 + (6 + 8 * byteAt p 41) = 40 + (8 + 8 * byteAt p 41) by omega]; exact passed)
    rw [zero] at fine
    cases stop.symm.trans fine
  · cases read

/-- With an error in the first header, and no limit broken before it, the reading of the headers breaks none. -/
private theorem no_limit_behind {cfg : Ipv6Config} {p : List UInt8} {e : Ipv6Error} {length : Nat}
    (early : v6EarlyHbhError cfg p = some e) (first : v6EarlyHbhLimit cfg 8 p = none) :
    walkChainOptionLimit cfg 8 length (v6NextHeader p) 6 true 40 (v6Payload p) (v6PayloadLength p) = none := by
  unfold v6EarlyHbhError at early
  obtain ⟨⟨zero, hop, inside⟩, stop⟩ := Option.ite_none_right_eq_some.mp early
  unfold v6EarlyHbhLimit at first
  rw [ite_eq_left ⟨zero, hop, inside⟩] at first
  dsimp only at first
  have reads : Reads p 40 (v6Payload p) := (Reads.drop (position := 0) (fun k _ => by rw [Nat.zero_add]) 40).take _
  rw [walkChainOptionLimit, hop, zero, ite_eq_right (by decide), ite_eq_right (by simp), ite_eq_left (.inl rfl)]
  split
  · rfl
  rename_i long
  have length_ : byteAt (v6Payload p) 1 = byteAt p 41 := reads 1 (by omega)
  dsimp only
  rw [length_]
  split
  swap
  · rfl
  rename_i fits
  have size : (((v6Payload p).drop 2).take (6 + 8 * byteAt p 41)).length = 6 + 8 * byteAt p 41 := by simp; omega
  have content : slice (v6Payload p) 2 (6 + 8 * byteAt p 41) = slice p 42 (6 + 8 * byteAt p 41) := by
    have same := ((reads.drop 2).take (6 + 8 * byteAt p 41)).eq_slice (by omega)
    rwa [size] at same
  rw [ite_eq_right (by decide), show 8 + 8 * byteAt p 41 - 2 = 6 + 8 * byteAt p 41 by omega, content]
  simp only [Nat.reduceAdd, decide_true]
  cases broken : optionLimitStop 8 42 0 0 (slice p 42 (6 + 8 * byteAt p 41)) with
  | some lim => rw [broken] at first; exact first
  | none => simp only [stop]

/-- **A packet that the rules count as over the limits on options and the decoder does not has one error to report: an
unknown option of action 01, or of action 11 when it is for a group.** -/
theorem OverPadded6.error {cfg : HostConfig} {p : List UInt8} {e : Ipv6Error} (over : OverPadded6 cfg p)
    (within : ipv6OptionLimitAt (protocolConfig6 cfg) 8 p = none) (stops : Stops6 cfg p e) :
    ∃ at_ action, e = .optionUnrecognized at_ action ∧ (action = 1 ∨ action = 3 ∧ multicast6 (destination6 p) = true) := by
  obtain ⟨long, version, met⟩ := wrong6_met stops.1 stops.2.2.1 stops.2.2.2.1
  have finish {chain : ChainWalk} (silent : SilentOption (multicast6 (destination6 p)) chain)
      (has : e ∈ chain.soft ∨ ∃ es, chain.result = .error es ∧ e ∈ es) :
      ∃ at_ action, e = .optionUnrecognized at_ action ∧ (action = 1 ∨ action = 3 ∧ multicast6 (destination6 p) = true) := by
    obtain ⟨⟨at_, action, ends, why⟩, soft⟩ := silent
    rcases has with passed | ⟨es, result, member⟩
    · rcases soft e passed with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases stops.2.1 with must | must <;> cases must
    · obtain rfl := Except.error.inj (result.symm.trans ends)
      exact ⟨at_, action, List.mem_singleton.mp member, why⟩
  unfold ipv6OptionLimitAt at within
  rw [ite_eq_right (by omega)] at within
  split at within
  · cases within
  rename_i first
  rcases met with early | ⟨whole, has⟩
  · exact error_first over early first
  by_cases jumbo : v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ v6ValidJumboField p = none
  swap
  · have chain : walkChainOptionLimit (protocolConfig6 cfg) 8 (payloadLength6 p) (v6NextHeader p) 6 true 40 (v6Payload p)
        (v6PayloadLength p) = none := by
      cases early : v6EarlyHbhError (protocolConfig6 cfg) p with
      | some _ => exact no_limit_behind early first
      | none =>
        rw [ite_eq_right (by rw [early]; simp; omega), ite_eq_right jumbo] at within
        exact within
    unfold ipv6Walk at has
    rw [ite_eq_right jumbo] at has
    have whole : limit6 p ≤ p.length := whole
    have size : (v6Payload p).length = payloadLength6 p := by
      unfold limit6 at whole
      simp [v6Payload, slice, payloadLength6] at whole ⊢
      omega
    exact finish (silentOption_of_chain whole jumbo _ _ _ 6 _ (v6Payload p)
      ((Reads.drop (position := 0) (fun k _ => by rw [Nat.zero_add]) 40).take _) (by rw [size]; rfl) (fun _ => rfl) over chain) has
  obtain ⟨zero, hop, none_⟩ := jumbo
  have hop : byteAt p 6 = 0 := hop
  have missing : (validJumbo6 p).isNone = true := by simp [validJumbo6, none_]
  have ends : limit6 p = 40 := by unfold limit6 payloadLength6 v6PacketPayloadLength; simp [zero, none_]
  unfold OverPadded6 at over
  rw [overPadded, hop] at over
  simp only [zero, missing, beq_self_eq_true, Bool.and_self, ↓reduceIte, and_self, true_or, Nat.reduceAdd] at over
  split at over
  · cases over
  rename_i fits
  have reads : Reads p 42 (slice p 42 (6 + 8 * byteAt p 41)) :=
    (Reads.drop (position := 0) (fun k _ => by rw [Nat.zero_add]) 42).take _
  have size : (slice p 42 (6 + 8 * byteAt p 41)).length = 6 + 8 * byteAt p 41 := by simp [slice]; omega
  rw [show 8 + 8 * byteAt p 41 - 2 = 6 + 8 * byteAt p 41 by omega] at over
  split at over
  · rename_i read
    obtain ⟨lim, broken⟩ := Option.isSome_iff_exists.mp over
    unfold v6EarlyHbhLimit at first
    rw [ite_eq_left ⟨zero, hop, by omega⟩] at first
    dsimp only at first
    rw [broken] at first
    dsimp only at first
    split at first
    swap
    · cases first
    rename_i before
    obtain ⟨at_, action, stop, why⟩ := options_stop (start := 40) reads (by omega) (Nat.le_of_eq size)
      (by rw [size, show 42 + (6 + 8 * byteAt p 41) = 40 + (8 + 8 * byteAt p 41) by omega]; exact read) broken
      (by rw [zero]; exact before)
    rw [zero] at stop
    refine finish ⟨⟨at_, action, ?_, why⟩, ?_⟩ has <;> unfold ipv6Walk <;>
      rw [ite_eq_left ⟨zero, hop, none_⟩, ite_eq_right (by omega), ite_eq_right (by omega)] <;> dsimp only <;> rw [stop]
    exact IpLayerV6.walkOptions_soft_only _ _ _ _ _ _ _ (Nat.le_refl _)
  · rw [overPadded_past _ (by omega)] at over
    cases over
  · cases over

#print axioms OverPadded6.not_read
#print axioms OverPadded6.error
#print axioms overPadded6_of_limit

end IpLayerTop
