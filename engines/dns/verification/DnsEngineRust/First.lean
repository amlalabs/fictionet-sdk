import DnsEngineRust.Service

/-! # The first next server

`first_next_spec`: `lookup::first_next` returns the first server index
below the request's count that is next (`isNextAt`), or the count when
there is none. `first_next_view`: with the spec's `all` test, the result is
below the count exactly when the spec's lookup has a next server
(`NextServer`, RFC 1035 sections 4.2.1 and 7.2), and then it names one. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

namespace DnsEngineRust

variable {S A P X : Usize}

theorem first_next_loop_spec (p : Pending S A) (retry : U32) (allIn : Bool)
    (hc : p.round_count.val ≤ S.val) (count : Usize) :
    ∀ (n : Nat) (k : Usize), count.val - k.val = n → k.val ≤ count.val →
      ∃ r : Usize, lookup.first_next_loop p.request p.current p.attempts p.attempt_count
          p.removed p.round p.round_count p.sent p.sent_count p.udp_sends p.tcp_sends p.next
          p.remaining p.tcp p.edns p.udp_size p.middle_size_tried p.preferred retry allIn count k =
          ok r ∧
        k.val ≤ r.val ∧ r.val ≤ count.val ∧
        (r.val < count.val → isNextAt retry.val p allIn r.val = true) ∧
        (∀ j, k.val ≤ j → j < r.val → isNextAt retry.val p allIn j = false) := by
  intro n
  induction n with
  | zero =>
    intro k hn hle
    have he : k.val = count.val := by omega
    have hnot : ¬ k < count := by scalar_tac
    refine ⟨count, ?_, by omega, le_refl _, fun h => absurd h (lt_irrefl _), fun j h1 h2 => by omega⟩
    rw [lookup.first_next_loop]
    simp only [hnot, ↓reduceIte]
  | succ n ih =>
    intro k hn hle
    have hlt : k < count := by scalar_tac
    obtain ⟨k1, hadd, hv⟩ := add_one_ok k (by scalar_tac)
    rw [lookup.first_next_loop]
    simp only [hlt, ↓reduceIte]
    rw [is_next_spec p k retry allIn hc]
    simp only [bind_ok]
    cases hk : isNextAt retry.val p allIn k.val with
    | true =>
      refine ⟨k, by simp, le_refl _, by scalar_tac, fun _ => hk, fun j h1 h2 => by omega⟩
    | false =>
      obtain ⟨r, hr, hkr, hrc, hnext, hfirst⟩ := ih k1 (by omega) (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte, hadd, bind_ok, hr]
      refine ⟨r, rfl, by omega, hrc, hnext, ?_⟩
      intro j h1 h2
      by_cases hj : j = k.val
      · rw [hj]; exact hk
      · exact hfirst j (by omega) h2

/-- `first_next`: the first next index, or the server count. -/
theorem first_next_spec (p : Pending S A) (retry : U32) (allIn : Bool)
    (hc : p.round_count.val ≤ S.val) :
    ∃ r : Usize, lookup.first_next p retry allIn = ok r ∧ r.val ≤ serverCount p ∧
      (r.val < serverCount p → isNextAt retry.val p allIn r.val = true) ∧
      (∀ j < r.val, isNextAt retry.val p allIn j = false) := by
  obtain ⟨n, hn, hnv⟩ := server_count_spec p.request
  unfold lookup.first_next
  rw [hn, bind_ok]
  obtain ⟨r, hr, _, hrc, hnext, hfirst⟩ :=
    first_next_loop_spec p retry allIn hc n _ 0#usize rfl (by simp)
  refine ⟨r, hr, ?_, ?_, fun j hj => hfirst j (by simp) hj⟩
  · simp only [serverCount]; omega
  · intro h; exact hnext (by simp only [serverCount] at h; omega)

/-- With the spec's `all` test, `first_next` is below the server count
exactly when the spec's lookup has a next server, and then names one. -/
theorem first_next_view {cfg : DnsEngine.Config} {c : Config P X} (hag : Agrees c cfg)
    {p : Pending S A} (h : RowOk cfg p) (hS : S.val ≤ 64) :
    ∃ r : Usize, lookup.first_next p c.retry_limit (allInSpec cfg p) = ok r ∧
      r.val ≤ serverCount p ∧
      (r.val < serverCount p ↔ ∃ e, DnsEngine.NextServer cfg (pendView p) e) ∧
      (r.val < serverCount p →
        DnsEngine.NextServer cfg (pendView p) (epView (serverRow p r.val))) := by
  obtain ⟨r, hr, hle, hnext, hfirst⟩ := first_next_spec p c.retry_limit (allInSpec cfg p)
    h.roundCount
  rw [hag.retry] at hnext hfirst
  refine ⟨r, hr, hle, ⟨fun hlt => ⟨_, (isNextAt_iff h hS r.val hlt).mp (hnext hlt)⟩, ?_⟩,
    fun hlt => (isNextAt_iff h hS r.val hlt).mp (hnext hlt)⟩
  rintro ⟨e, he⟩
  obtain ⟨i, hi, rfl⟩ := eligible_index he.1
  have hi' := (isNextAt_iff h hS i hi).mpr he
  by_contra hlt
  have := hfirst i (by omega)
  rw [this] at hi'
  cases hi'

#print axioms first_next_spec
#print axioms first_next_view

end DnsEngineRust
