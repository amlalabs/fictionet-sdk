import FictionetCore.Groups.queue_Queue
import DhcpEngine.Effect.Result

/-! # `Queue::pop`, the one place DHCP proofs read it

`pop` hands back nothing from an empty queue, or from one whose head lies
outside its slots, and changes nothing; otherwise it takes the head slot,
moves the head one on (wrapping at the end, `wrapped`) and counts one item
less. `pop_effect` states a run as `PopRun`. It is the only DHCP proof that
unfolds `fictionet_core.queue.Queue.pop`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace DhcpEffect

/-- The head after a pop: one on from the old head, or `0` past the end. -/
def wrapped (N i : Usize) : Usize := if i ≥ N then 0#usize else i

/-- A run of `Queue::pop`: one constructor per outcome. -/
inductive PopRun {T : Type _} {N : Usize} (q : queue.Queue T N) :
    Option T × queue.Queue T N → Prop
  | empty (len : q.len = 0#usize) : PopRun q (none, q)
  | outside (len : ¬ q.len = 0#usize) (head : q.head ≥ N) : PopRun q (none, q)
  | taken {o : Option T} {back : Option T → Array (Option T) N} {i i₂ : Usize}
      (len : ¬ q.len = 0#usize) (head : ¬ q.head ≥ N)
      (slot : Array.index_mut_usize q.slots q.head = ok (o, back))
      (next : q.head + 1#usize = ok i) (less : q.len - 1#usize = ok i₂) :
      PopRun q (o, { q with slots := back none, head := wrapped N i, len := i₂ })

/-- The effect lemma of `Queue::pop`. -/
theorem pop_effect {T : Type _} {N : Usize} (q : queue.Queue T N)
    (r : Option T × queue.Queue T N) :
    queue.Queue.pop q = ok r ↔ PopRun q r := by
  unfold queue.Queue.pop
  constructor
  · intro h
    by_cases hl : q.len = 0#usize
    · simp only [hl, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .empty hl
    · simp only [hl, ↓reduceIte] at h
      by_cases hh : q.head ≥ N
      · simp only [hh, ↓reduceIte] at h
        rw [← ok_inj h]
        exact .outside hl hh
      · simp only [hh, ↓reduceIte] at h
        obtain ⟨⟨o, back⟩, hs, h⟩ := bind_eq_ok.mp h
        simp only [core.option.Option.take] at h
        obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
        obtain ⟨i₁, hw, h⟩ := bind_eq_ok.mp h
        obtain ⟨i₂, hd, h⟩ := bind_eq_ok.mp h
        have hw' : i₁ = wrapped N i := by
          unfold wrapped
          by_cases hc : i ≥ N <;> simp only [hc, ↓reduceIte] at hw ⊢ <;> exact (ok_inj hw).symm
        subst hw'
        rw [← ok_inj h]
        exact .taken hl hh hs hi hd
  · intro run
    cases run with
    | empty hl => simp only [hl, ↓reduceIte]
    | outside hl hh => simp only [hl, hh, ↓reduceIte]
    | @taken o back i i₂ hl hh hs hi hd =>
      simp only [hl, hh, ↓reduceIte]
      refine bind_eq_ok.mpr ⟨_, hs, ?_⟩
      simp only [core.option.Option.take]
      refine bind_eq_ok.mpr ⟨_, hi, ?_⟩
      refine bind_eq_ok.mpr ⟨_, ?_, bind_eq_ok.mpr ⟨_, hd, rfl⟩⟩
      unfold wrapped
      by_cases hc : i ≥ N <;> simp only [hc, ↓reduceIte]

end DhcpEffect
