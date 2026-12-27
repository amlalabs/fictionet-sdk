import FictionetEngineHttp1
import Http1Engine.Lemmas.LengthBody.Basics
import Http1Engine.Effect.Rules.New
import Http1Engine.Effect.Rules.Pending
import Http1Engine.Effect.Rules.First
import Http1Engine.Effect.Rules.Full
import Http1Engine.Effect.Rules.StopRequests
import Http1Engine.Effect.Rules.MayClose
import Http1Engine.Effect.Rules.EndRequests
import Http1Engine.Effect.Rules.HalfClose
import Http1Engine.Effect.Rules.Close
import Http1Engine.Effect.Rules.InterimReceived
import Http1Engine.Effect.Rules.FinalReceived
import Http1Engine.Effect.Rules.Switched
import Http1Engine.Effect.Rules.RequestAllowed
import Http1Engine.Effect.Rules.SendRequest
import Http1Engine.Effect.Rules.RequestSent
import Http1Engine.Effect.Rules.AfterRequest
import Http1Engine.Effect.Rules.EmptyBody
import Http1Engine.Effect.Rules.ResponseError
import Http1Engine.Effect.Rules.Content
import Http1Engine.Effect.Rules.ContentEnd
import Http1Engine.Effect.Rules.ContentFailed
import Http1Engine.Effect.Rules.Process
import Http1Engine.Effect.Rules.Processed
import Http1Engine.Effect.Rules.InterimSent
import Http1Engine.Effect.Rules.FinalAllowed
import Http1Engine.Effect.Rules.FinalSent
import Http1Engine.Effect.Rules.UpgradeAllowed
import Http1Engine.Effect.Rules.TunnelAllowed

/-! # Arithmetic and row-counting helpers for `connection::Rules`

Re-exports the `connection.Rules` ring and server-operation effect lemmas from
`Http1Engine.Effect.Rules.Ring` and `Http1Engine.Effect.Rules.ServerOps`, and
provides log-number modular arithmetic and row-counting lemmas. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRules

set_option autoImplicit false

/-! ## Log numbers modulo 2^64 -/

/-- The offset of a `u64` number from the oldest is the log offset. -/
theorem off_of_num (F k n first : Nat) (hf : first = F % 2 ^ 64) (hn : n = (F + k) % 2 ^ 64)
    (hk : k < 2 ^ 64) : (n + (2 ^ 64 - first)) % 2 ^ 64 = k := by
  omega

/-- The log number a `u64` number names. -/
theorem num_of_off (F n first : Nat) (hf : first = F % 2 ^ 64) (hn : n < 2 ^ 64) :
    (F + (n + (2 ^ 64 - first)) % 2 ^ 64) % 2 ^ 64 = n := by
  omega

/-! ## Counting rows -/

/-- The offsets below `n` that `f` holds of. -/
def cnt (n : Nat) (f : Nat → Bool) : Nat := ((List.range n).filter f).length

theorem cnt_zero (f : Nat → Bool) : cnt 0 f = 0 := rfl

theorem cnt_succ_last (n : Nat) (f : Nat → Bool) :
    cnt (n + 1) f = cnt n f + (if f n then 1 else 0) := by
  unfold cnt
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : f n <;> simp [List.filter, h]

theorem cnt_succ_first (n : Nat) (f : Nat → Bool) :
    cnt (n + 1) f = (if f 0 then 1 else 0) + cnt n (fun k => f (k + 1)) := by
  unfold cnt
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
  cases h : f 0 <;> simp [Function.comp_def, Nat.add_comm]

theorem cnt_congr (n : Nat) (f g : Nat → Bool) (h : ∀ k < n, f k = g k) : cnt n f = cnt n g := by
  unfold cnt
  congr 1
  apply List.filter_congr
  intro k hk
  exact h k (List.mem_range.mp hk)

theorem cnt_update (n : Nat) (f g : Nat → Bool) (off : Nat) (hoff : off < n)
    (h : ∀ k < n, k ≠ off → f k = g k) :
    cnt n g + (if f off then 1 else 0) = cnt n f + (if g off then 1 else 0) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cnt_succ_last, cnt_succ_last]
    by_cases e : off = n
    · subst e
      rw [cnt_congr off f g (fun k hk => h k (by omega) (by omega))]
      omega
    · have := ih (by omega) (fun k hk hne => h k (by omega) hne)
      rw [h n (by omega) (Ne.symm e)]
      omega

theorem cnt_pos (n : Nat) (f : Nat → Bool) (off : Nat) (hoff : off < n) (h : f off = true) :
    1 ≤ cnt n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cnt_succ_last]
    by_cases e : off = n
    · subst e; simp [h]
    · have := ih (by omega); omega

end Http1EngineRules
