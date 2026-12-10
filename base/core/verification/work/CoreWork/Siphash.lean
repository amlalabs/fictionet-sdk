import FictionetCoreCounted.siphash_siphash24_loop0_body
import CoreProofs.Lemmas.CountedBound

/-! # The work of SipHash-2-4

`siphash24` compresses the message's whole words (loop 0, eight octets a
round) and then gathers the last octets (loop 1, one a round): at most the
message's length and one rounds each. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace CoreWork

/-- What a counted run answers, from the `pure` that ends it. -/
macro "sip_close" : tactic => `(tactic| first
  | (obtain ⟨hy, -⟩ := Counted.run_pure_ok ‹_›; cases hy; done)
  | (obtain ⟨hy, -⟩ := Counted.run_pure_ok ‹_›; cases hy; bound_prep; scalar_tac))

theorem siphash24_loop0_dec (message : Slice U8) (full : Usize) :
    ∀ (x y : fictionet_core.siphash.State × Usize) (c : Nat),
      ((fun (p : fictionet_core.siphash.State × Usize) =>
        match p with
        | (state1, at1) => fictionet_core.Counted.siphash.siphash24_loop0.body message full state1
            at1) x).run =
        ok (ControlFlow.cont y, c) → full.val - y.2.val < full.val - x.2.val := by
  intro x y c h
  obtain ⟨st, i⟩ := x
  dsimp only at h
  unfold fictionet_core.Counted.siphash.siphash24_loop0.body at h
  run_walk h
  all_goals sip_close

theorem siphash24_loop1_dec (message : Slice U8) (len «at» : Usize) :
    ∀ (x y : U64 × Usize) (c : Nat),
      ((fun (p : U64 × Usize) =>
        match p with
        | (last1, rem1) => fictionet_core.Counted.siphash.siphash24_loop1.body message len «at»
            last1 rem1) x).run =
        ok (ControlFlow.cont y, c) →
          len.val - («at».val + y.2.val) < len.val - («at».val + x.2.val) := by
  intro x y c h
  obtain ⟨last, rem⟩ := x
  dsimp only at h
  unfold fictionet_core.Counted.siphash.siphash24_loop1.body at h
  run_walk h
  all_goals sip_close

end CoreWork

namespace fictionet_core.Counted

theorem siphash.siphash24_loop0_rounds_le (message : Slice U8)
    (state : fictionet_core.siphash.State)
    (full «at» : Usize) :
    Bounded (siphash.siphash24_loop0 message state full «at»)
      ((full.val - «at».val + 1) * siphash.siphash24_loop0.body.cost) := by
  unfold siphash.siphash24_loop0
  exact Bounded.loop (fun p => full.val - p.2.val)
    (fun ⟨a, b⟩ => siphash.siphash24_loop0.body.bounded message full a b)
    (CoreWork.siphash24_loop0_dec message full) (state, «at»)

theorem siphash.siphash24_loop1_rounds_le (message : Slice U8) (len «at» : Usize) (last : U64)
    (rem : Usize) :
    Bounded (siphash.siphash24_loop1 message len «at» last rem)
      ((len.val - («at».val + rem.val) + 1) * siphash.siphash24_loop1.body.cost) := by
  unfold siphash.siphash24_loop1
  exact Bounded.loop (fun p => len.val - («at».val + p.2.val))
    (fun ⟨a, b⟩ => siphash.siphash24_loop1.body.bounded message len «at» a b)
    (CoreWork.siphash24_loop1_dec message len «at») (last, rem)

/-- SipHash-2-4 of `message`: a step a word and a step an octet, at most. -/
theorem siphash.siphash24.work (k0 k1 : U64) (message : Slice U8) :
    Bounded (siphash.siphash24 k0 k1 message)
      ((message.length + 1) * (siphash.siphash24_loop0.body.cost +
        siphash.siphash24_loop1.body.cost) + siphash.init.cost + siphash.compress.cost +
        siphash.finalize.cost + 1) := by
  unfold siphash.siphash24
  bound_done

end fictionet_core.Counted
