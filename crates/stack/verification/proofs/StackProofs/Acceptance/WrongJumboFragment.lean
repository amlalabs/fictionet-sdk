import StackProofs.Acceptance.ControlArrivalsWrong

/-! # A host that is silent about a jumbogram with a Fragment header is refused

A jumbogram may have no Fragment header, and its receiver reports one (RFC 2675 3). `fragmentJumbo` has one, and behind it an
options header with too much padding, which the host never reaches. No run of `ControlRun` drops it in silence
(`jumbo_fragment_dropped_refuted`). For every packet, the limits on options are broken only where the rules of `rfc/ip` drop it
(`overPadded_discards`), so silence for a limit and a report are never both asked for. -/

open Aeneas Aeneas.Std
open IpLayerHost IpLayerTop IpLayerAcceptance.Runs StackAcceptance.IpRuns
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

/-- Behind the end of the packet no header is read. -/
theorem overPadded_past {cfg : HostConfig} {p : List UInt8} {fuel nh position : Nat} (past : limit6 p ≤ position) :
    overPadded cfg p fuel nh position false = false := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [overPadded]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, and_false, false_or,
      show limit6 p < position + (8 + 8 * byteAt p (position + 1)) by omega, show limit6 p < position + 8 by omega, true_or, or_true,
      ite_self]

theorem overPadded_walk {cfg : HostConfig} {p : List UInt8} : ∀ (steps fuel nh position field : Nat) (first : Bool), 40 ≤ position →
    overPadded cfg p fuel nh position first = true →
      walk cfg p (limit6 p) (multicast6 (destination6 p)) steps nh position field first = .discard := by
  intro steps
  induction steps with
  | zero => intros; rfl
  | succ steps ih =>
    intro fuel nh position field first behind over
    cases fuel with
    | zero => cases over
    | succ fuel =>
      rw [overPadded] at over
      generalize missing_is : (first && nh == 0 && v6PayloadLength p == 0 && (validJumbo6 p).isNone) = missing at over
      generalize bound_is : (if missing = true then p.length else limit6 p) = bound at over
      split at over
      · rename_i isOptions
        split at over
        · cases over
        · rename_i fits
          have not59 : nh ≠ 59 := by omega
          have notLate : ¬ (nh = 0 ∧ first = false) := by rintro ⟨rfl, rfl⟩; simp at isOptions
          have not44 : nh ≠ 44 := by omega
          have not43 : nh ≠ 43 := by omega
          have kind : nh = 0 ∨ nh = 60 ∨ nh = 43 := by omega
          rw [walk, ite_eq_right not59, ite_eq_right notLate, ite_eq_right not44, ite_eq_left kind]
          dsimp only
          rw [missing_is, bound_is, ite_eq_right fits, ite_eq_right not43]
          split at over
          · rename_i is; rw [is]
          · rename_i is; rw [is]; dsimp only
            split
            · rename_i is_missing
              subst is_missing
              simp only [Bool.and_eq_true, beq_iff_eq, validJumbo6, Option.isNone_map, Option.isNone_iff_eq_none] at missing_is
              have ends : limit6 p = 40 := by
                simp [limit6, payloadLength6, v6PacketPayloadLength, missing_is.1.2, missing_is.2]
              rw [overPadded_past (by omega)] at over; cases over
            · exact ih _ _ _ _ _ (by omega) over
          · cases over
      · split at over
        · subst nh
          split at over
          · cases over
          · rename_i fits
            simp only [not_or, not_not] at fits
            rw [walk]
            have none_ : missing = false := by rw [← missing_is]; simp
            subst none_
            have bound_eq : limit6 p = bound := by rw [← bound_is]; simp
            simp only [Nat.reduceEqDiff, ↓reduceIte, false_and, or_true, Nat.reduceBEq, Bool.and_false, Bool.false_and,
              Bool.false_eq_true, bound_eq, fits.1, fits.2]
            rw [← bound_eq]
            exact ih _ _ _ _ _ (by omega) over
        · split at over
          · subst nh
            split at over
            · cases over
            · rename_i fits
              simp only [not_or, not_not] at fits
              obtain ⟨small, room, offset, more⟩ := fits
              rw [walk]
              simp only [Nat.reduceEqDiff, ↓reduceIte, false_and, small, room, offset, more, true_and]
              split
              · rename_i zero
                rw [zero] at over
                cases fuel <;> simp [overPadded] at over
              · exact ih _ _ _ _ _ (by omega) over
          · cases over

/-- **A packet that breaks a limit on options is one the rules of `rfc/ip` drop.** -/
theorem overPadded_discards {cfg : HostConfig} {p : List UInt8} (over : OverPadded6 cfg p) : walked cfg p = .discard :=
  overPadded_walk _ _ _ _ _ _ (Nat.le_refl _) over

/-! ## The packet -/

/-- From 2001:db8::2 to 2001:db8::1: the Jumbo Payload option, 65,568 octets; a Fragment header, offset and M zero; Destination
Options with 14 octets of padding, UDP next; and `tail`. -/
def fragmentJumbo (tail : List UInt8) : List UInt8 :=
  [0x60, 0, 0, 0, 0, 0, 0, 64, 0x20, 1, 0xd, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0x20, 1, 0xd, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] ++
    [44, 0, 194, 4, 0, 1, 0, 32] ++ [60, 0, 0, 0, 0, 0, 0, 0] ++ [17, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++ tail

section Packet

variable {cfg : HostConfig} {tail : List UInt8} (long : tail.length = 65536)
include long

theorem jumbo_length : (fragmentJumbo tail).length = 65608 := by simp [fragmentJumbo, long]

omit long in
theorem jumbo_zero : v6PayloadLength (fragmentJumbo tail) = 0 := by
  simp [v6PayloadLength, be16, beNat, List.range_succ, show byteAt (fragmentJumbo tail) 4 = 0 from rfl,
    show byteAt (fragmentJumbo tail) 5 = 0 from rfl]

theorem jumbo_field : v6ValidJumboField (fragmentJumbo tail) = some (42, 65568) := by
  unfold v6ValidJumboField v6JumboField
  rw [ite_eq_left ⟨rfl, by rw [jumbo_length long, show byteAt (fragmentJumbo tail) 41 = 0 from rfl]; decide⟩,
    show slice (fragmentJumbo tail) 42 (6 + 8 * byteAt (fragmentJumbo tail) 41) = [194, 4, 0, 1, 0, 32] from rfl]
  decide +kernel

theorem jumbo_payload : v6PacketPayloadLength (fragmentJumbo tail) = 65568 := by
  simp [v6PacketPayloadLength, jumbo_zero, jumbo_field long]

theorem jumbo_limit : limit6 (fragmentJumbo tail) = 65608 := by simp [limit6, payloadLength6, jumbo_payload long]

/-- The rules stop at the Fragment header, at octet 48, with the error of RFC 2675 3. -/
theorem jumbo_walked : walked cfg (fragmentJumbo tail) = .problem 0 48 false := by
  have one : options cfg (fragmentJumbo tail) (multicast6 (destination6 (fragmentJumbo tail))) true 6 42 48 = .ok := by
    unfold options
    rw [show optionsRaw cfg (fragmentJumbo tail) (multicast6 (destination6 (fragmentJumbo tail))) true 6 42 48 = .ok by
        simp [optionsRaw, jumbo_zero, show byteAt (fragmentJumbo tail) 42 = 194 from rfl,
          show byteAt (fragmentJumbo tail) 43 = 4 from rfl, be32, beNat, List.range_succ,
          show byteAt (fragmentJumbo tail) 44 = 0 from rfl, show byteAt (fragmentJumbo tail) 45 = 1 from rfl,
          show byteAt (fragmentJumbo tail) 46 = 0 from rfl, show byteAt (fragmentJumbo tail) 47 = 32 from rfl],
      show slice (fragmentJumbo tail) 42 (48 - 42) = [194, 4, 0, 1, 0, 32] from rfl,
      show optionLimitStop 8 42 0 0 [194, 4, 0, 1, 0, 32] = none by decide +kernel]
  have valid : (validJumbo6 (fragmentJumbo tail)).isNone = false := by simp [validJumbo6, jumbo_field long]
  unfold walked walkFrom
  rw [jumbo_limit long, show byteAt (fragmentJumbo tail) 6 = 0 from rfl, walk, valid,
    show byteAt (fragmentJumbo tail) (40 + 1) = 0 from rfl, show byteAt (fragmentJumbo tail) 40 = 44 from rfl]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, reduceCtorEq,
    and_false, true_or, beq_self_eq_true, one]
  rw [walk]
  simp [payloadLength6, jumbo_payload long]

/-- The only error that ends the processing of the packet is the one of RFC 2675 3, at its Fragment header. -/
theorem jumbo_error {e : Ipv6Error} (stops : Stops6 cfg (fragmentJumbo tail) e) : e = .jumboMalformed 48 := by
  have option : (walkOptions (protocolConfig6 cfg) true 40 0 42 [194, 4, 0, 1, 0, 32]).stop = none ∧
      (walkOptions (protocolConfig6 cfg) true 40 0 42 [194, 4, 0, 1, 0, 32]).soft = [] := by
    constructor <;> rw [walkOptions] <;> simp [walkOptions, be32, beNat, byteAt, List.range_succ]
  have behind (l : List UInt8) : walkChain (protocolConfig6 cfg) 65568 44 40 false 48 l 0 =
      { exts := [], soft := [], result := .error [.jumboMalformed 48] } := by
    rw [walkChain]; simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment]
  have early : v6EarlyHbhError (protocolConfig6 cfg) (fragmentJumbo tail) = none := by
    unfold v6EarlyHbhError
    split
    · exact option.1
    · rfl
  have ends : (ipv6Walk (protocolConfig6 cfg) (fragmentJumbo tail)).soft = [] ∧
      (ipv6Walk (protocolConfig6 cfg) (fragmentJumbo tail)).result = .error [.jumboMalformed 48] := by
    have octets : v6Payload (fragmentJumbo tail) = (fragmentJumbo tail).drop 40 := by
      rw [v6Payload, jumbo_payload long, FictionetSpec.Ip.slice, List.take_of_length_le (by simp [jumbo_length long])]
    unfold ipv6Walk
    rw [ite_eq_right (by simp [jumbo_field long]), jumbo_payload long, jumbo_zero, octets,
      show v6NextHeader (fragmentJumbo tail) = 0 from rfl, walkChain]
    simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, behind, option.1, option.2, jumbo_length long,
      show byteAt ((fragmentJumbo tail).drop 40) 0 = 44 from rfl, show byteAt ((fragmentJumbo tail).drop 40) 1 = 0 from rfl,
      show FictionetSpec.Ip.slice ((fragmentJumbo tail).drop 40) 2 6 = [194, 4, 0, 1, 0, 32] from rfl]
  obtain ⟨has, _, whole, version, _⟩ := stops
  cases e
  case truncated => exact absurd rfl whole
  case badVersion => exact absurd rfl version
  all_goals
    obtain ⟨_, _, h | ⟨_, h | ⟨es, result, inside⟩⟩⟩ := has
    · rw [early] at h; cases h
    · rw [ends.1] at h; cases h
    · rw [ends.2] at result; cases result; exact List.mem_singleton.mp inside

/-- No limit on options is broken before the Fragment header. The text before called this packet one to drop in silence. -/
theorem jumbo_not_over : ¬ OverPadded6 cfg (fragmentJumbo tail) := fun over => by
  have := overPadded_discards over; rw [jumbo_walked long] at this; cases this

variable {c₀ : fictionet_layer_ip.Config} {start : IpEvolvedState → Prop} {log : List IpNativeRoutedEv} {st : IpEvolvedState}
  {e : IpNativeRoutedEv}

/-- **A host that has the address and drops the jumbogram in silence is refused.** -/
theorem jumbo_fragment_dropped_refuted {group : Bool} (known : wholeEvent e = some (.recv6 (fragmentJumbo tail) group .none))
    (here : ∀ st : IpEvolvedState, ControlRun c₀ start log st → ToHost (seenBy e (hostConfigTaking (st.hostConfig c₀) (takenIn e)))
        (fragmentJumbo tail)) :
    ¬ ControlRun c₀ start (log ++ [e]) st := by
  intro run
  obtain ⟨before, ran, -, arrived⟩ := last_event run
  have size := jumbo_length long
  have payload := jumbo_payload long
  have version : v6Version (fragmentJumbo tail) = 6 := by
    simp [v6Version, show byteAt (fragmentJumbo tail) 0 = 0x60 from rfl]
  simp only [Arrived, known] at arrived
  rcases arrived with (h | h | (h | h) | h | h | h) | ⟨e, stops, silent⟩ | ⟨_, _, h, _⟩
  · rcases h with h | ⟨_, _, h⟩ <;> omega
  · exact h.2 version
  · exact h ⟨rfl, here before ran, rfl, rfl, rfl, fun local_ => by cases local_⟩
  · cases h.2
  · exact jumbo_not_over long h
  · rw [jumbo_walked long] at h; cases h
  · have := h.1; rw [jumbo_limit long] at this; omega
  · obtain rfl := jumbo_error long stops
    rcases silent with ⟨_, _, _, report, far⟩ | report
    · cases report; omega
    · cases report
  · rw [jumbo_walked long] at h; cases h

end Packet

end StackAccept
