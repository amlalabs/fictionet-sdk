import NetProofs.Lemmas.Configured.Add4
import StackProofs.Effect.Stack.ConfigureLoops

/-! # `Stack::configure`'s IPv4 loop, on the IP side

The loop hands each IPv4 address in turn to `Host::add4` (and the link, and
the list of directed broadcasts); IP's host goes through `Host::add4` on
each address, so the addresses it took are `Took`'s. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace NetConfigured

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- What the loop does to IP's host, from place `i` on. -/
theorem configure_loop1_took {R MB : Usize} (addrs4 : Std.Array Cidr4 8#usize) (len4 : Usize) (len8 : len4.val ≤ 8) :
    ∀ (n : Nat) (i : Usize) (host host' : StackHost R MB) (link link' : LinkLayerState.ArrayLink)
      (bc bc' : Std.Array U32 4#usize) (count count' : Usize),
      len4.val - i.val = n → i.val ≤ len4.val →
      Stack.configure_loop1 addrs4 len4 host link bc count i = ok (host', link', bc', count') →
      ∃ taken, Took host ((addrs4.val.take len4.val).drop i.val) host' taken := by
  intro n
  induction n with
  | zero =>
    intro i host host' link link' bc bc' count count' hn hi run
    rw [StackEffect.configure_loop1_eq] at run
    have hge : ¬ (i < len4) := by scalar_tac
    simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, -, -, -⟩ := run
    have hend : (addrs4.val.take len4.val).drop i.val = [] :=
      List.drop_eq_nil_iff.mpr (by simp only [List.length_take]; omega)
    rw [hend]
    exact ⟨[], .nil⟩
  | succ n ih =>
    intro i host host' link link' bc bc' count count' hn hi run
    rw [StackEffect.configure_loop1_eq] at run
    have hlt : i < len4 := by scalar_tac
    have hlti : i.val < len4.val := hlt
    simp only [hlt, ↓reduceIte] at run
    obtain ⟨cidr, hcidr, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨added, host1⟩, hadd, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨host2, bc1, count1, cidr1⟩, hinner, run⟩ := Library.bind_ok_inv run
    obtain ⟨link1, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨i1, hi1, run⟩ := Library.bind_ok_inv run
    have same : host2 = host1 := by
      cases added with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hinner
        exact hinner.1.symm
      | true =>
        simp only [↓reduceIte] at hinner
        obtain ⟨⟨h, a, j⟩, hh, hret⟩ := Library.bind_ok_inv hinner
        have hh2 : host2 = h := (Prod.mk.inj (Result.ok_injective hret)).1.symm
        rw [hh2]
        split at hh
        · obtain ⟨_, -, hh⟩ := Library.bind_ok_inv hh
          obtain ⟨⟨_, _⟩, -, hh⟩ := Library.bind_ok_inv hh
          exact (Prod.mk.inj (Result.ok_injective hh)).1.symm
        · exact (Prod.mk.inj (Result.ok_injective hh)).1.symm
    subst same
    have hlen8 : addrs4.val.length = 8 := by simp [addrs4.property]
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (Std.Array.index_usize_spec addrs4 i (by show i.val < addrs4.val.length; omega))
    rw [hc, ok.injEq] at hcidr
    subst hcidr
    obtain ⟨i1', hi1', hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hi1', ok.injEq] at hi1
    subst hi1
    have one : (1#usize : Usize).val = 1 := rfl
    obtain ⟨taken, rest⟩ := ih i1' host2 host' link1 link' bc1 bc' count1 count' (by omega) (by omega) run
    have hdrop : (addrs4.val.take len4.val).drop i.val =
        c :: (addrs4.val.take len4.val).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp only [List.length_take]; omega)]
      simp [hcv]
    rw [hdrop]
    rw [show i1'.val = i.val + 1 by omega] at rest
    cases added with
    | true => exact ⟨c :: taken, .took hadd rest⟩
    | false => exact ⟨taken, .refused hadd rest⟩

/-- The loop from the start: IP's host goes through `Host::add4` on the
first `len4` addresses. -/
theorem configure_loop1_took0 {R MB : Usize} {addrs4 : Std.Array Cidr4 8#usize} {len4 : Usize} (len8 : len4.val ≤ 8)
    {host host' : StackHost R MB} {link link' : LinkLayerState.ArrayLink} {bc bc' : Std.Array U32 4#usize}
    {count' : Usize}
    (run : Stack.configure_loop1 addrs4 len4 host link bc 0#usize 0#usize = ok (host', link', bc', count')) :
    ∃ taken, Took host (addrs4.val.take len4.val) host' taken := by
  obtain ⟨taken, took⟩ := configure_loop1_took addrs4 len4 len8 _ 0#usize host host' link link' bc bc'
    0#usize count' rfl (by simp) run
  exact ⟨taken, by simpa using took⟩

end NetConfigured
