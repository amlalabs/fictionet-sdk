import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `reply::server_at`, the one place proofs read it

`server_at` is the index among lookup `p`'s servers of the first server the
same as `remote` (`Endpoint::same`), or the server count
(`lookup::server_count`) when none is. `server_at_effect` states a run as
`ServerAtRun`: the server found, every earlier one not the same
(`ServerAtMiss`), or the count with every server not the same. It is the
only proof that unfolds `reply.server_at` or names its loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Reply

variable {S A : Usize}

/-- Server `j` of lookup `l` is not the same as `remote`. -/
inductive ServerAtMiss (l : Lookup S) (remote : Endpoint) (j : Usize) : Prop
  | miss {e : Endpoint} (read : Array.index_usize l.servers j = ok e)
      (other : Endpoint.same e remote = ok false) :
      ServerAtMiss l remote j

/-- What a run of `server_at` answered. -/
inductive ServerAtRun (p : Pending S A) (remote : Endpoint) : Usize → Prop
  | found {n k : Usize} {e : Endpoint} (count : lookup.server_count p.request = ok n)
      (lt : k < n) (inS : k < S) (read : Array.index_usize p.request.servers k = ok e)
      (same : Endpoint.same e remote = ok true)
      (before : ∀ j : Usize, j < k → ServerAtMiss p.request remote j) :
      ServerAtRun p remote k
  | none {n : Usize} (count : lookup.server_count p.request = ok n)
      (all : ∀ j : Usize, j < n → j < S → ServerAtMiss p.request remote j) :
      ServerAtRun p remote n

private theorem server_at_next (pos count : Usize) (lt : pos < count) :
    ∃ pos1 : Usize, pos + 1#usize = ok pos1 ∧ pos1.val = pos.val + 1 := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

/-- Once a server is found the loop keeps it. -/
private theorem server_at_loop_kept (l : Lookup S) (remote : Endpoint) (count found : Usize)
    (ne : found ≠ count) :
    ∀ (n : Nat) (pos : Usize), count.val - pos.val = n →
      reply.server_at_loop l remote count found pos = ok found := by
  intro n
  induction n with
  | zero =>
    intro pos hn
    have hge : ¬ pos < count := by scalar_tac
    unfold reply.server_at_loop
    simp only [hge, ↓reduceIte]
  | succ n ih =>
    intro pos hn
    have hlt : pos < count := by scalar_tac
    obtain ⟨pos1, next, hv⟩ := server_at_next pos count hlt
    unfold reply.server_at_loop
    simp [hlt, ne, next, ih pos1 (by scalar_tac)]

/-- A server not the same as `remote` (or out of the array): the loop goes
on at the next one. -/
private theorem server_at_loop_skip (l : Lookup S) (remote : Endpoint) (count pos pos1 : Usize)
    (lt : pos < count) (next : pos + 1#usize = ok pos1)
    (miss : pos < S → ServerAtMiss l remote pos) (r : Usize)
    (rest : reply.server_at_loop l remote count count pos1 = ok r) :
    reply.server_at_loop l remote count count pos = ok r := by
  by_cases inS : pos < S
  · cases miss inS with
    | miss read other =>
      unfold reply.server_at_loop
      simp [lt, inS, read, other, next, rest]
  · unfold reply.server_at_loop
    simp [lt, inS, next, rest]

private theorem server_at_loop_of_found (l : Lookup S) (remote : Endpoint) (count k : Usize)
    (e : Endpoint) (lt : k < count) (inS : k < S) (read : Array.index_usize l.servers k = ok e)
    (same : Endpoint.same e remote = ok true) :
    ∀ (n : Nat) (pos : Usize), k.val - pos.val = n → pos ≤ k →
      (∀ j : Usize, pos ≤ j → j < k → ServerAtMiss l remote j) →
      reply.server_at_loop l remote count count pos = ok k := by
  intro n
  induction n with
  | zero =>
    intro pos hn hle _
    have hpos : pos = k := UScalar.eq_of_val_eq (by scalar_tac)
    subst hpos
    obtain ⟨pos1, next, hv⟩ := server_at_next pos count lt
    have ne : pos ≠ count := fun h => by rw [h] at lt; scalar_tac
    unfold reply.server_at_loop
    simp [lt, inS, read, same, next,
      server_at_loop_kept l remote count pos ne _ pos1 rfl]
  | succ n ih =>
    intro pos hn hle misses
    have hlt : pos < k := by scalar_tac
    have hpc : pos < count := by scalar_tac
    obtain ⟨pos1, next, hv⟩ := server_at_next pos count hpc
    exact server_at_loop_skip l remote count pos pos1 hpc next
      (fun _ => misses pos (le_refl _) hlt) k
      (ih pos1 (by scalar_tac) (by scalar_tac) (fun j h1 h2 => misses j (by scalar_tac) h2))

private theorem server_at_loop_of_none (l : Lookup S) (remote : Endpoint) (count : Usize) :
    ∀ (n : Nat) (pos : Usize), count.val - pos.val = n →
      (∀ j : Usize, pos ≤ j → j < count → j < S → ServerAtMiss l remote j) →
      reply.server_at_loop l remote count count pos = ok count := by
  intro n
  induction n with
  | zero =>
    intro pos hn _
    have hge : ¬ pos < count := by scalar_tac
    unfold reply.server_at_loop
    simp only [hge, ↓reduceIte]
  | succ n ih =>
    intro pos hn misses
    have hpc : pos < count := by scalar_tac
    obtain ⟨pos1, next, hv⟩ := server_at_next pos count hpc
    exact server_at_loop_skip l remote count pos pos1 hpc next
      (fun hS => misses pos (le_refl _) hpc hS) count
      (ih pos1 (by scalar_tac) (fun j h1 h2 h3 => misses j (by scalar_tac) h2 h3))

private theorem server_at_below (j pos pos1 : Usize) (h1 : pos1.val = pos.val + 1)
    (hj : j < pos1) (hne : j ≠ pos) : j < pos := by
  have : j.val ≠ pos.val := fun h => hne (UScalar.eq_of_val_eq h)
  scalar_tac

private theorem run_of_server_at_loop (p : Pending S A) (remote : Endpoint) (count r : Usize)
    (cnt : lookup.server_count p.request = ok count) :
    ∀ (n : Nat) (pos : Usize), count.val - pos.val = n →
      (∀ j : Usize, j < pos → j < S → ServerAtMiss p.request remote j) →
      reply.server_at_loop p.request remote count count pos = ok r →
      ServerAtRun p remote r := by
  intro n
  induction n with
  | zero =>
    intro pos hn misses h
    have hge : ¬ pos < count := by scalar_tac
    unfold reply.server_at_loop at h
    simp only [hge, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .none cnt (fun j hj => misses j (by scalar_tac))
  | succ n ih =>
    intro pos hn misses h
    have hpc : pos < count := by scalar_tac
    obtain ⟨pos1, next, hv⟩ := server_at_next pos count hpc
    have more : ∀ j : Usize, j < pos1 → (pos < S → ServerAtMiss p.request remote pos) →
        j < S → ServerAtMiss p.request remote j := by
      intro j hj here hjS
      by_cases hjp : j = pos
      · rw [hjp] at hjS ⊢; exact here hjS
      · exact misses j (server_at_below j pos pos1 hv hj hjp) hjS
    by_cases inS : pos < S
    · unfold reply.server_at_loop at h
      simp only [hpc, inS, decide_true, Bool.true_and, ↓reduceIte] at h
      obtain ⟨⟨l1, found1⟩, hm, h⟩ := bind_ok_inv h
      obtain ⟨e, read, hm⟩ := bind_ok_inv hm
      obtain ⟨b, same, hm⟩ := bind_ok_inv hm
      cases b with
      | true =>
        simp only [↓reduceIte, bind_ok, bind_tc_ok] at hm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hm)
        simp only [uncurry_apply_pair, next, bind_ok, bind_tc_ok] at h
        have ne : pos ≠ count := fun he => by rw [he] at hpc; scalar_tac
        rw [server_at_loop_kept p.request remote count pos ne _ pos1 rfl] at h
        rw [← ok_inj h]
        exact .found cnt hpc inS read same (fun j hj => misses j hj (by scalar_tac))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, bind_tc_ok] at hm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hm)
        simp only [uncurry_apply_pair, next, bind_ok, bind_tc_ok] at h
        exact ih pos1 (by scalar_tac) (fun j hj => more j hj (fun _ => .miss read same)) h
    · unfold reply.server_at_loop at h
      simp only [hpc, inS, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        bind_ok, bind_tc_ok, uncurry_apply_pair, next] at h
      exact ih pos1 (by scalar_tac) (fun j hj => more j hj (fun h' => absurd h' inS)) h

private theorem server_at_of_run {p : Pending S A} {remote : Endpoint} {k : Usize}
    (run : ServerAtRun p remote k) : reply.server_at p remote = ok k := by
  cases run with
  | found count lt inS read same before =>
    unfold reply.server_at
    simp only [count, bind_ok, bind_tc_ok]
    exact server_at_loop_of_found p.request remote _ _ _ lt inS read same _ 0#usize rfl
      (by scalar_tac) (fun j _ h2 => before j h2)
  | none count all =>
    unfold reply.server_at
    simp only [count, bind_ok, bind_tc_ok]
    exact server_at_loop_of_none p.request remote _ _ 0#usize rfl (fun j _ h2 h3 => all j h2 h3)

private theorem run_of_server_at {p : Pending S A} {remote : Endpoint} {k : Usize}
    (h : reply.server_at p remote = ok k) : ServerAtRun p remote k := by
  unfold reply.server_at at h
  obtain ⟨n, cnt, h⟩ := bind_ok_inv h
  exact run_of_server_at_loop p remote n k cnt _ 0#usize rfl
    (fun j hj => absurd hj (by scalar_tac)) h

/-- The effect lemma of `reply::server_at`. -/
theorem server_at_effect (p : Pending S A) (remote : Endpoint) (k : Usize) :
    reply.server_at p remote = ok k ↔ ServerAtRun p remote k :=
  ⟨run_of_server_at, server_at_of_run⟩

end DnsEffect.Reply
