import FictionetEngineDns
import DnsEngine.Effect.Table.Any

/-! # `lookup::servers_valid`, the one place proofs read it

The first `count` servers (at most `S`) are valid and distinct: each is valid
(`Endpoint::valid`) and is the same endpoint (`Endpoint::same`) as none
before it. For `Endpoint::valid` and `Endpoint::same` answering `valid` and
`same` on those servers, the call answers `serversOk`. `servers_valid_eq` is
the only proof that reads the loop `lookup.servers_valid_loop`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lookup

open DnsEffect.Table

variable {S : Usize}

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem usize_succ (a b : Usize) (h : a.val < b.val) :
    ∃ c : Usize, a + 1#usize = ok c ∧ c.val = a.val + 1 := by
  obtain ⟨c, hc, hv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  exact ⟨c, hc, by simpa using hv⟩

private theorem range_cons (a n : Nat) (h : a < n) :
    List.range' a (n - a) = a :: List.range' (a + 1) (n - (a + 1)) := by
  rw [show n - a = (n - (a + 1)) + 1 by omega]; rfl

private theorem range_nil (a n : Nat) (h : n ≤ a) : List.range' a (n - a) = [] := by
  rw [show n - a = 0 by omega]; rfl

/-- Server `i` is valid and the same as none before it. -/
def serverOk (servers : Array Endpoint S) (valid : Endpoint → Bool)
    (same : Endpoint → Endpoint → Bool) (i : Nat) : Bool :=
  valid (servers.val.getD i Endpoint.ZERO) &&
    !(servers.val.take i).any (same · (servers.val.getD i Endpoint.ZERO))

/-- The first `count` servers (at most `S`) are valid and distinct. -/
def serversOk (servers : Array Endpoint S) (count : Usize) (valid : Endpoint → Bool)
    (same : Endpoint → Endpoint → Bool) : Bool :=
  (List.range (min count.val S.val)).all (serverOk servers valid same)

private theorem loop_eq (servers : Array Endpoint S) (count : Usize) (valid : Endpoint → Bool)
    (same : Endpoint → Endpoint → Bool)
    (hvalid : ∀ e ∈ live servers count, Endpoint.valid e = ok (valid e))
    (hsame : ∀ a ∈ live servers count, ∀ b ∈ live servers count,
      Endpoint.same a b = ok (same a b)) (at_ : Usize) :
    lookup.servers_valid_loop servers count at_ =
      ok ((List.range' at_.val (min count.val S.val - at_.val)).all
        (serverOk servers valid same)) := by
  unfold lookup.servers_valid_loop
  have hsl : servers.val.length = S.val := servers.property
  by_cases hc : at_ < count
  · have hcv : at_.val < count.val := hc
    obtain ⟨at1, hat1, hv⟩ := usize_succ at_ count hcv
    have ih := loop_eq servers count valid same hvalid hsame at1
    rw [hv] at ih
    simp only [hc, ↓reduceIte]
    by_cases hs : at_ < S
    · have hsv : at_.val < S.val := hs
      have hl : at_.val < servers.val.length := by omega
      have hidx : Array.index_usize servers at_ = ok (servers.val[at_.val]'hl) :=
        index_live servers at_ hsv
      have hget : servers.val.getD at_.val Endpoint.ZERO = servers.val[at_.val]'hl := by
        simp [List.getD, List.getElem?_eq_getElem hl]
      have hmem : servers.val[at_.val]'hl ∈ live servers count := by
        unfold live
        exact List.mem_iff_getElem.mpr ⟨at_.val, by rw [List.length_take]; omega,
          by rw [List.getElem_take]⟩
      have hany : table.any table.SameEndpoint.Insts.Fictionet_engine_dnsTableTestEndpoint servers
          at_ (servers.val[at_.val]'hl) =
          ok ((servers.val.take at_.val).any (same · (servers.val[at_.val]'hl))) := by
        rw [any_eq _ _ _ _ (same · (servers.val[at_.val]'hl))]
        · rfl
        · intro x hx
          have hx' : x ∈ live servers count := by
            unfold live at hx ⊢
            have ht : servers.val.take at_.val = (servers.val.take count.val).take at_.val := by
              rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [ht] at hx
            exact List.mem_of_mem_take hx
          exact hsame x hx' _ hmem
      rw [range_cons _ _ (by omega), List.all_cons]
      unfold serverOk
      rw [hget]
      simp only [hs, ↓reduceIte, hidx, bind_ok, hvalid _ hmem]
      cases valid (servers.val[at_.val]'hl)
      · rfl
      · simp only [↓reduceIte, hany, bind_ok, Bool.true_and]
        cases (servers.val.take at_.val).any (same · (servers.val[at_.val]'hl))
        · simp only [Bool.false_eq_true, ↓reduceIte, hat1, bind_ok, ih, Bool.not_false,
            Bool.true_and]
          rfl
        · rfl
    · have hsv : S.val ≤ at_.val := by scalar_tac
      simp only [hs, ↓reduceIte, hat1, bind_ok, ih]
      rw [range_nil _ _ (by omega), range_nil _ _ (by omega)]
  · have hcv : count.val ≤ at_.val := by scalar_tac
    rw [range_nil _ _ (by omega)]
    simp [hc]
termination_by count.val - at_.val
decreasing_by all_goals omega

/-- The effect of `lookup::servers_valid`. -/
theorem servers_valid_eq (servers : Array Endpoint S) (count : Usize) (valid : Endpoint → Bool)
    (same : Endpoint → Endpoint → Bool)
    (hvalid : ∀ e ∈ live servers count, Endpoint.valid e = ok (valid e))
    (hsame : ∀ a ∈ live servers count, ∀ b ∈ live servers count,
      Endpoint.same a b = ok (same a b)) :
    lookup.servers_valid servers count = ok (serversOk servers count valid same) := by
  unfold lookup.servers_valid serversOk
  rw [loop_eq servers count valid same hvalid hsame 0#usize]
  simp [List.range_eq_range']

end DnsEffect.Lookup
