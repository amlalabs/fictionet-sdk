import Ip.Facts.Receive6
import Ip.Spec.Transport

/-! # What the end of a packet's headers says of its errors

The rules read the headers twice: `walkFrom` for what the host does next, `ipv6Walk` for the errors of the
packet. Where the first ends at an upper layer, the second has no error but an AH or ESP header that is
malformed (`upper_error`). Where it ends at a Fragment header, the packet is short (`fragment_short`).

Both read the options of a header alike (`options_agree`), but the host also has limits on them
(`options_over`). -/

section

namespace FictionetSpec.Ip.Host

/-- `l` is what `p` holds from `position` on, as far as `l` goes. -/
def Reads (p : List UInt8) (position : Nat) (l : List UInt8) : Prop :=
  ∀ k, k < l.length → FictionetSpec.Ip.byteAt l k = FictionetSpec.Ip.byteAt p (position + k)

theorem Reads.drop {p l : List UInt8} {position : Nat} (reads : Reads p position l) (n : Nat) :
    Reads p (position + n) (l.drop n) := by
  intro k inside
  rw [List.length_drop] at inside
  have same := reads (n + k) (by omega)
  simpa [FictionetSpec.Ip.byteAt, Nat.add_assoc] using same

theorem Reads.take {p l : List UInt8} {position : Nat} (reads : Reads p position l) (n : Nat) :
    Reads p position (l.take n) := by
  intro k inside
  rw [List.length_take] at inside
  have same := reads k (by omega)
  simpa [FictionetSpec.Ip.byteAt, show k < n by omega] using same

theorem Reads.number {p l : List UInt8} {position : Nat} (reads : Reads p position l) (k : Nat) :
    ∀ n, k + n ≤ l.length → FictionetSpec.Ip.beNat l k n = FictionetSpec.Ip.beNat p (position + k) n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro inside
    have same := ih (by omega)
    unfold FictionetSpec.Ip.beNat at same ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_append, same]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [reads (k + n) (by omega), Nat.add_assoc]

theorem Reads.eq_slice {p l : List UInt8} {position : Nat} (reads : Reads p position l) (inside : position + l.length ≤ p.length) :
    l = slice p position l.length := by
  refine List.ext_getElem (by simp [slice]; omega) fun k here there => ?_
  have same := reads k here
  simp only [FictionetSpec.Ip.byteAt, List.getElem?_eq_getElem here, List.getElem?_eq_getElem (show position + k < p.length by omega)] at same
  simpa [slice] using UInt8.toNat_inj.mp same

/-- What the host rules make of options, the limits on their number aside, against the error the protocol reading of them stops at.
`group`: the packet is for a group. -/
def OptionsAgree (group : Bool) : OptionWalk → Option Ipv6Error → Prop
  | .ok, stop => stop = none
  | .malformed at_, stop => stop = some (.optionOverrun at_) ∨ stop = some (.jumboMalformed at_)
  | .problem at_ _, stop => ∃ action, stop = some (.optionUnrecognized at_ action)
  | .discard, stop => ∃ at_ action, stop = some (.optionUnrecognized at_ action) ∧ (action = 1 ∨ action = 3 ∧ group = true)

/-- The host rules and the protocol rules read options alike. -/
theorem options_agree {cfg : HostConfig} {p : List UInt8} {group hop : Bool} {start : Nat} :
    ∀ (fuel position : Nat) (l : List UInt8), Reads p position l → l.length ≤ fuel →
      OptionsAgree group (optionsRaw cfg p group hop fuel position (position + l.length))
        (walkOptions (protocolConfig6 cfg) hop start (v6PayloadLength p) position l).stop := by
  intro fuel
  induction fuel with
  | zero =>
    intro position l reads enough
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp enough)
    simp [walkOptions, optionsRaw, OptionsAgree]
  | succ fuel ih =>
    intro position l reads enough
    rcases l with _ | ⟨kind, rest⟩
    · simp [walkOptions, optionsRaw, OptionsAgree]
    have first : kind.toNat = FictionetSpec.Ip.byteAt p position := reads 0 (by simp)
    have next (n : Nat) (some_ : 0 < n) (inside : n ≤ (kind :: rest).length) :
        OptionsAgree group (optionsRaw cfg p group hop fuel (position + n) (position + (kind :: rest).length))
          (walkOptions (protocolConfig6 cfg) hop start (v6PayloadLength p) (position + n) ((kind :: rest).drop n)).stop := by
      have := ih (position + n) ((kind :: rest).drop n) (reads.drop n) (by rw [List.length_drop]; omega)
      rwa [List.length_drop, show position + n + ((kind :: rest).length - n) = position + (kind :: rest).length by omega] at this
    have small := kind.toNat_lt
    rw [optionsRaw, ite_eq_right (by simp)]
    rcases rest with _ | ⟨size, data⟩
    · rw [walkOptions, ← first]
      by_cases pad : kind.toNat = 0
      · rw [ite_eq_left pad, ite_eq_left pad]
        exact next 1 (by omega) (by simp)
      · rw [ite_eq_right pad, ite_eq_right pad, ite_eq_left (by simp; omega), ite_eq_left (by simp)]
        exact .inl rfl
    · have second : size.toNat = FictionetSpec.Ip.byteAt p (position + 1) := reads 1 (by simp)
      have number (h : size.toNat = 4) (inside : ¬ size.toNat > data.length) :
          FictionetSpec.Ip.be32 (data.take size.toNat) 0 = FictionetSpec.Ip.be32 p (position + 2) := by
        have := ((reads.drop 2).take size.toNat).number 0 4 (by simp; omega)
        simpa [FictionetSpec.Ip.be32] using this
      have one := next 1 (by omega) (by simp)
      have skip (inside : size.toNat ≤ data.length) :
          OptionsAgree group (optionsRaw cfg p group hop fuel (position + 2 + size.toNat) (position + (kind :: size :: data).length))
            (walkOptions (protocolConfig6 cfg) hop start (v6PayloadLength p) (position + 2 + size.toNat) (data.drop size.toNat)).stop := by
        have rest := next (2 + size.toNat) (by omega) (by simp; omega)
        rwa [← Nat.add_assoc, ← List.drop_drop] at rest
      rw [walkOptions]
      simp only [← first, ← second]
      simp only [List.length_cons] at one skip ⊢
      have known : (protocolConfig6 cfg).recognizesOption = cfg.knownOption6 := rfl
      simp only [known, optionAction]
      clear next ih reads
      by_cases pad : kind.toNat = 0
      · rw [ite_eq_left pad, ite_eq_left pad]
        exact one
      rw [ite_eq_right pad, ite_eq_right pad]
      by_cases over : size.toNat > data.length
      · rw [ite_eq_left (by omega), ite_eq_left over, ite_eq_right (by omega)]
        exact .inl rfl
      rw [ite_eq_right (by omega), ite_eq_right over]
      have skip := skip (by omega)
      revert skip
      generalize walkOptions (protocolConfig6 cfg) hop start (v6PayloadLength p) (position + 2 + size.toNat) (data.drop size.toNat) = read
      generalize optionsRaw cfg p group hop fuel (position + 2 + size.toNat) (position + (data.length + 1 + 1)) = raw
      intro skip
      split_ifs <;> first | exact skip | grind [OptionsAgree]

/-- Options that the host rules pass hold no error that stops the protocol reading of them. -/
theorem options_pass {cfg : HostConfig} {p : List UInt8} {group hop : Bool} {start position fuel : Nat} {l : List UInt8}
    (reads : Reads p position l) (enough : l.length ≤ fuel)
    (passed : options cfg p group hop fuel position (position + l.length) = .ok) :
    (walkOptions (protocolConfig6 cfg) hop start (v6PayloadLength p) position l).stop = none := by
  have agree := options_agree (cfg := cfg) (group := group) (hop := hop) (start := start) fuel position l reads enough
  unfold options at passed
  cases raw : optionsRaw cfg p group hop fuel position (position + l.length) <;> rw [raw] at agree passed
  · exact agree
  all_goals exfalso; revert passed; dsimp only; repeat' split
  all_goals simp_all

/-- Options that break a limit before an error in them are discarded. -/
theorem options_over {cfg : HostConfig} {p : List UInt8} {group hop : Bool} {start position fuel limit : Nat} {l : List UInt8}
    (reads : Reads p position l) (inside : position + l.length ≤ p.length) (enough : l.length ≤ fuel)
    (over : optionLimitStop 8 position 0 0 l = some limit)
    (before : optionErrorBefore limit (walkOptions (protocolConfig6 cfg) hop start (v6PayloadLength p) position l).stop = false) :
    options cfg p group hop fuel position (position + l.length) = .discard := by
  have agree := options_agree (cfg := cfg) (group := group) (hop := hop) (start := start) fuel position l reads enough
  unfold options
  rw [show position + l.length - position = l.length by omega, ← reads.eq_slice inside, over]
  cases raw : optionsRaw cfg p group hop fuel position (position + l.length) with
  | ok | discard => rfl
  | malformed at_ =>
    rw [raw] at agree
    rcases agree with stop | stop <;> rw [stop] at before <;> exact ite_eq_right (of_decide_eq_false before)
  | problem at_ exempt =>
    rw [raw] at agree
    obtain ⟨action, stop⟩ := agree
    rw [stop] at before
    exact ite_eq_right (of_decide_eq_false before)

/-- Options that are discarded, and that break a limit only after an error in them, are discarded for that error: an
unknown option of action 01, or of action 11 in a packet to a group. -/
theorem options_stop {cfg : HostConfig} {p : List UInt8} {group hop : Bool} {start position fuel limit : Nat} {l : List UInt8}
    (reads : Reads p position l) (inside : position + l.length ≤ p.length) (enough : l.length ≤ fuel)
    (gone : options cfg p group hop fuel position (position + l.length) = .discard)
    (over : optionLimitStop 8 position 0 0 l = some limit)
    (before : optionErrorBefore limit (walkOptions (protocolConfig6 cfg) hop start (v6PayloadLength p) position l).stop = true) :
    ∃ at_ action, (walkOptions (protocolConfig6 cfg) hop start (v6PayloadLength p) position l).stop =
      some (.optionUnrecognized at_ action) ∧ (action = 1 ∨ action = 3 ∧ group = true) := by
  have agree := options_agree (cfg := cfg) (group := group) (hop := hop) (start := start) fuel position l reads enough
  unfold options at gone
  rw [show position + l.length - position = l.length by omega, ← reads.eq_slice inside, over] at gone
  cases raw : optionsRaw cfg p group hop fuel position (position + l.length) with
  | ok =>
    rw [raw] at agree
    rw [show (walkOptions _ _ _ _ _ _).stop = none from agree] at before
    cases before
  | discard => rw [raw] at agree; exact agree
  | malformed at_ =>
    rw [raw] at agree gone
    rcases agree with stop | stop <;> rw [stop] at before <;> dsimp only at gone <;>
      rw [ite_eq_left (of_decide_eq_true before)] at gone <;> cases gone
  | problem at_ exempt =>
    rw [raw] at agree gone
    obtain ⟨action, stop⟩ := agree
    rw [stop] at before
    dsimp only at gone
    rw [ite_eq_left (of_decide_eq_true before)] at gone
    cases gone

/-- Options without an error that keep the limits pass. -/
theorem options_within {cfg : HostConfig} {p : List UInt8} {group hop : Bool} {start position fuel : Nat} {l : List UInt8}
    (reads : Reads p position l) (inside : position + l.length ≤ p.length) (enough : l.length ≤ fuel)
    (within : optionLimitStop 8 position 0 0 l = none)
    (fine : (walkOptions (protocolConfig6 cfg) hop start (v6PayloadLength p) position l).stop = none) :
    options cfg p group hop fuel position (position + l.length) = .ok := by
  have agree := options_agree (cfg := cfg) (group := group) (hop := hop) (start := start) fuel position l reads enough
  unfold options
  rw [show position + l.length - position = l.length by omega, ← reads.eq_slice inside, within]
  rw [fine] at agree
  cases raw : optionsRaw cfg p group hop fuel position (position + l.length) <;> rw [raw] at agree <;> simp_all [OptionsAgree]

/-- The errors of a packet whose headers the host walks to an upper layer: one, of an AH or ESP header, which the host does not read. -/
private theorem chain_error {cfg : HostConfig} {p : List UInt8} {limit : Nat} {group : Bool} {protocol at_ : Nat} :
    ∀ (fuel nh position field : Nat) (first : Bool) (l : List UInt8), Reads p position l → limit = position + l.length →
      walk cfg p limit group fuel nh position field first = .upper protocol at_ →
      ∀ es, (walkChain (protocolConfig6 cfg) (payloadLength6 p) nh field first position l (v6PayloadLength p)).result = .error es →
        ∃ q, es = [.ipsecMalformed q] := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ ends; cases ends
  | succ fuel ih =>
    intro nh position field first l reads whole ends es error
    have b0 : 0 < l.length → FictionetSpec.Ip.byteAt l 0 = FictionetSpec.Ip.byteAt p position := reads 0
    have b1 := reads 1
    have offset : 4 ≤ l.length → FictionetSpec.Ip.be16 l 2 = FictionetSpec.Ip.be16 p (position + 2) := reads.number 2 2
    have next (nh n : Nat) (inside : n ≤ l.length) := ih nh (position + n) position false (l.drop n) (reads.drop n) (by simp; omega)
    rw [walk] at ends
    rw [walkChain] at error
    have known : (protocolConfig6 cfg).recognizesUpper = cfg.upper6 := rfl
    simp only [known, nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth, FictionetSpec.Ip.nhIcmpv6] at error
    by_cases none_ : nh = 59
    · simp [none_] at ends
    by_cases late : nh = 0 ∧ first = false
    · simp [late] at ends
    by_cases fragment : nh = 44
    · subst fragment
      simp only [Nat.reduceEqDiff, false_and, or_self, ↓reduceIte] at ends error
      split_ifs at ends with long short misplaced atomic
      rw [ite_eq_right long, dite_eq_right (by omega), offset (by omega), b0 (by omega), ite_eq_right misplaced,
        ite_eq_left (by omega)] at error
      exact next _ 8 (by omega) ends es error
    by_cases extension : nh = 0 ∨ nh = 60 ∨ nh = 43
    · rw [ite_eq_right none_, ite_eq_right late, ite_eq_right fragment, ite_eq_left extension] at ends
      rw [ite_eq_right none_, ite_eq_right (by simpa using late), ite_eq_left (by omega)] at error
      dsimp only at ends
      cases jumbo : (first && nh == 0 && v6PayloadLength p == 0 && (validJumbo6 p).isNone) with
      | true =>
        have zero : nh = 0 := by simp_all
        simp only [zero] at ends
        grind
      | false =>
        simp only [jumbo, Bool.false_eq_true, ↓reduceIte] at ends
        split at ends
        · grind
        rename_i fits
        have fits : 2 ≤ l.length ∧ position + (8 + 8 * FictionetSpec.Ip.byteAt p (position + 1)) ≤ limit := by omega
        rw [ite_eq_right (by omega), dite_eq_left (by rw [b1 (by omega)]; omega), b1 (by omega), b0 (by omega)] at error
        have step := next (FictionetSpec.Ip.byteAt p position) (8 + 8 * FictionetSpec.Ip.byteAt p (position + 1)) (by omega)
        have inner := (reads.drop 2).take (8 + 8 * FictionetSpec.Ip.byteAt p (position + 1) - 2)
        by_cases routing : nh = 43
        · rw [ite_eq_left routing] at ends
          simp only [routing, ↓reduceIte] at error
          have left : FictionetSpec.Ip.byteAt (slice l 2 (8 + 8 * FictionetSpec.Ip.byteAt p (position + 1) - 2)) 1 =
              FictionetSpec.Ip.byteAt p (position + 3) := inner 1 (by simp; omega)
          rw [left] at error
          split at ends
          · rename_i last
            simp only [last, ne_eq, not_true_eq_false, ↓reduceIte] at error
            exact step ends es error
          · cases ends
        · rw [ite_eq_right routing] at ends
          simp only [routing, ↓reduceIte] at error
          have size : position + 2 + ((l.drop 2).take (8 + 8 * FictionetSpec.Ip.byteAt p (position + 1) - 2)).length =
              position + (8 + 8 * FictionetSpec.Ip.byteAt p (position + 1)) := by simp; omega
          split at ends
          · rename_i passed
            have read : ∀ hop : Bool, (hop = true ↔ nh = 0) → (walkOptions (protocolConfig6 cfg) hop position (v6PayloadLength p)
                (position + 2) (slice l 2 (8 + 8 * FictionetSpec.Ip.byteAt p (position + 1) - 2))).stop = none := by
              intro hop is
              rw [show hop = (nh == 0) by rw [Bool.eq_iff_iff, is]; simp]
              exact options_pass inner (List.length_take_le _ _) (size ▸ passed)
            split at error
            · rename_i _ stops
              cases (read _ decide_eq_true_iff).symm.trans stops
            · exact step ends es error
          all_goals cases ends
    · grind

/-- **A packet whose headers the host walks to an upper layer has no error but an AH or ESP header that is malformed.** -/
theorem upper_error {cfg : HostConfig} {p : List UInt8} {protocol position : Nat} (whole : limit6 p ≤ p.length)
    (ends : walkFrom cfg p (limit6 p) (FictionetSpec.Ip.byteAt p 6) 40 6 true = .upper protocol position)
    {es : List Ipv6Error} (error : (ipv6Walk (protocolConfig6 cfg) p).result = .error es) : ∃ q, es = [.ipsecMalformed q] := by
  unfold walkFrom at ends
  by_cases jumbo : v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ v6ValidJumboField p = none
  · obtain ⟨zero, hop, none_⟩ := jumbo
    have hop : FictionetSpec.Ip.byteAt p 6 = 0 := hop
    have missing : (validJumbo6 p).isNone = true := by simp [validJumbo6, none_]
    rw [walk] at ends
    simp only [hop, zero, missing] at ends
    grind
  · unfold ipv6Walk at error
    rw [ite_eq_right jumbo] at error
    have size : (v6Payload p).length = payloadLength6 p := by
      unfold limit6 at whole
      simp [v6Payload, slice, payloadLength6] at whole ⊢
      omega
    refine chain_error _ _ _ _ _ (v6Payload p) ?_ (by rw [size]; rfl) ends es error
    exact (Reads.drop (position := 0) (fun k _ => by rw [Nat.zero_add]) 40 |>.take _)

private theorem walk_fragment {cfg : HostConfig} {p : List UInt8} {limit : Nat} {group : Bool} {at_ field_ : Nat} :
    ∀ (fuel nh position field : Nat) (first : Bool), walk cfg p limit group fuel nh position field first = .fragment at_ field_ →
      payloadLength6 p ≤ 65535 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ ends; cases ends
  | succ fuel ih =>
    intro nh position field first ends
    rw [walk] at ends
    grind

/-- A packet whose headers the host walks to a Fragment header has at most 65,535 octets after its IPv6 header: a jumbogram has none
(RFC 2675 3). -/
theorem fragment_short {cfg : HostConfig} {p : List UInt8} {limit nh start named position field : Nat} {first : Bool}
    (ends : walkFrom cfg p limit nh start named first = .fragment position field) : limit6 p ≤ 65575 := by
  have := walk_fragment _ _ _ _ _ ends
  unfold limit6
  omega

end FictionetSpec.Ip.Host

end
