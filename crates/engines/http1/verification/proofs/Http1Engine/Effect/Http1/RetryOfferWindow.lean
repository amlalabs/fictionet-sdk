import Http1Engine.Effect.Http1.RetryOfferRows

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1EngineLengthBody (Ok bind_eq_ok ok_eq_ok)
open Http1Bridge http1.lines

set_option autoImplicit false

namespace Http1EnginePorts.Offer

variable {H L : Usize} {bd : Bounds} {s t : Scanner} {rs rt : Array Row L} {f : Found}

/-- Reading words in the start line leaves the scanner's row positions alone. -/
theorem words {bytes upto} (run : s.words bytes upto = ok t) :
    t = { s with words_at := t.words_at, spaces := t.spaces, first_sp := t.first_sp,
                 second_sp := t.second_sp } := by
  unfold Scanner.words at run
  obtain ⟨line, _, run⟩ := bind_eq_ok.mp run
  let kept := fun (a : Scanner)
      (out : Usize × Usize × Phase × Bool × Bool × Usize × Usize × Bool × Usize × Bool ×
        Usize × Usize × Usize × Usize × Row × Usize) =>
      ∃ w n p q, out = (a.at, a.line, a.phase, a.dirty, a.bare, a.first_cr, a.empties,
        a.started, a.section, a.proper, w, n, p, q, a.start, a.count)
  have loop : ∀ a : Scanner, Ok (a.words_loop upto line) (kept a) := by
    apply Scanner.words_loop.fixpoint_induct upto line (motive := fun f => ∀ a, Ok (f a) (kept a))
    · exact Ok.admissible1 _
    · intro fn ih a out call
      dsimp only at call
      split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok.mp call
        simp only [lift, bind_ok] at call
        split at call
        · obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok.mp call
          have ok := ih _ _ call; exact ok
        · have ok := ih _ _ call; exact ok
      · rw [← ok_eq_ok.mp call]
        simp [kept]
  obtain ⟨out, ran, done⟩ := bind_eq_ok.mp run
  refine (loop s out ran).elim fun _ rest => ?_
  obtain ⟨_, _, _, rfl⟩ := rest
  rw [← ok_eq_ok.mp done]

theorem window {bytes e} (lim : Limits H bd) (scan : Scan H bd s rs)
    (run : s.window bytes bd = ok e) :
    e.val < H.val ∧ (s.started = false → e.val ≤ bd.max_method.val + bd.max_target.val + 15) := by
  unfold Scanner.window at run
  obtain ⟨n, stop, run⟩ := bind_eq_ok.mp run
  have fits := lim.fits
  have cap : n.val + 1 < H.val ∧
      (s.started = false → n.val ≤ bd.max_method.val + bd.max_target.val + 14) := by
    cases hs : s.started
    · obtain ⟨pos, skip⟩ := scan.first hs
      simp only [hs, lim.whole, Bool.or_self, Bool.false_eq_true, ↓reduceIte, lift, bind_ok,
        ok.injEq] at stop
      subst n
      simp [Http1BridgeLines.sat_val]
      omega
    · have base := scan.base hs
      simp only [hs, Bool.true_or, ↓reduceIte, lift, bind_ok, ok.injEq] at stop
      subst n
      simp [Http1BridgeLines.sat_val]
      omega
  obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok.mp run
  obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
  obtain ⟨m, endAt, run⟩ := bind_eq_ok.mp run
  have le : m.val ≤ n.val + 1 := by
    split at endAt <;> rw [← ok_eq_ok.mp endAt] <;> simp [Http1BridgeLines.sat_val]
  have result : e.val ≤ m.val := by
    dsimp only at run
    split at run <;> rw [← ok_eq_ok.mp run]
    scalar_tac
  exact ⟨by omega, fun h => by have := cap.2 h; omega⟩

end Http1EnginePorts.Offer
