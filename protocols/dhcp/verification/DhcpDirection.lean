import DhcpSpecFacts

/-! RFC 2131 section 3: direction is the only source of an op mismatch.
These facts concern the wire specification and import no translation. -/

namespace DhcpDirection

open Dhcp
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

syntax "direction_simp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| direction_simp [$hs,*]) =>
    `(tactic| simp only [$hs,*, ↓reduceIte, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw, Except.error.injEq, reduceCtorEq, ne_eq, not_false_eq_true,
      not_true_eq_false] at h)

theorem scan_direction {a : Area} {reject : Reject} {bytes : Bytes} {s : AreaScan}
    (h : scanOverloaded a reject bytes = .ok s) : .opMismatch ∉ s.devs := by
  cases hs : (scan bytes).stop with
  | overrun => simp [scanOverloaded, hs] at h
  | unterminated =>
    simp only [scanOverloaded, hs, Except.ok.injEq] at h
    cases h
    simp
  | ended rest =>
    simp only [scanOverloaded, hs, Except.ok.injEq] at h
    cases h
    split <;> simp

theorem text_direction (a : Area) (bytes : Bytes) :
    .opMismatch ∉ (textField a bytes).2 := by
  simp only [textField]
  split <;> simp

theorem options_direction (insts : List (UInt8 × Bytes)) :
    .opMismatch ∉ optionDeviations insts := by
  simp only [optionDeviations, List.mem_filterMap]
  rintro ⟨c, _, h⟩
  split at h <;> simp_all

theorem cross_direction (insts : List (UInt8 × Bytes)) :
    .opMismatch ∉ crossDeviations insts := by
  unfold crossDeviations
  dsimp only
  split <;> simp_all

/-- The direction check is computed from the decoded message alone. -/
def directionOk (m : Message) : Bool :=
  match m.msgType with
  | none => false
  | some t => (m.op == .bootRequest) == t.fromClient

theorem decode_direction {b : Bytes} {rd : Reading} (h : decode b = .ok rd) :
    .opMismatch ∉ rd.deviations ↔ directionOk rd.msg = true := by
  unfold decode at h
  by_cases short : b.length < optionsOffset + 4
  · direction_simp [short]
  by_cases long : 65507 < b.length
  · direction_simp [short, long]
  by_cases op : (byteAt b 0).toNat = 1 ∨ (byteAt b 0).toNat = 2
  swap
  · have first : (byteAt b 0).toNat ≠ 1 := fun e => op (.inl e)
    have second : (byteAt b 0).toNat ≠ 2 := fun e => op (.inr e)
    direction_simp [short, long, first, second]
  rcases op with op | op <;> simp only [short, long, op, ↓reduceIte, pure_bind] at h
  all_goals
    by_cases hlen : 16 < (byteAt b 2).toNat
    · direction_simp [hlen]
    by_cases cookie : slice b optionsOffset 4 ≠ Dhcp.cookie
    · direction_simp [hlen, cookie]
    simp only [hlen, cookie, ↓reduceIte, pure_bind] at h
    cases stop : (scan (b.drop (optionsOffset + 4))).stop <;>
      simp only [stop, pure_bind, bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at h
    all_goals
      cases overload : overloadOf (scan (b.drop (optionsOffset + 4))).insts <;>
        simp only [overload, pure_bind, DhcpSpecFacts.ok_bind, bind, Except.bind,
          throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at h
      all_goals
        repeat' (split at h; simp only [pure_bind,
          DhcpSpecFacts.ok_bind, bind, Except.bind, pure, Except.pure,
          throw, throwThe, MonadExceptOf.throw, reduceCtorEq, ↓reduceIte] at h)
        all_goals
          split at h
          all_goals try contradiction
          all_goals cases h
          all_goals
            simp_all [directionOk, Message.msgType, Message.value, scan_direction, text_direction,
              options_direction, cross_direction, kindOf]
  all_goals grind only [scan_direction]

#print axioms decode_direction

end DhcpDirection
