import FictionetLayerIpCounted.routes_common_prefix_len6_loop
import FictionetLayerIpCounted.routes_listed6_loop
import FictionetLayerIpCounted.routes_prefer6_avoiding
import FictionetLayerIpCounted.routes_select_source6_avoiding_loop
import FictionetLayerIpCounted.Host_source_for6_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work of the choice of an IPv6 source address (`Host::source_for6`) -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem routes.common_prefix_len6_loop_rounds_le (limit : U8) (diff : U128) (n : U8) :
    Bounded (routes.common_prefix_len6_loop limit diff n) (limit.val - n.val) := by
  generalize hk : limit.val - n.val = k
  induction k using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    subst hk
    rw [routes.common_prefix_len6_loop]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ :=
        Library.ok_of_spec (UScalar.add_spec (x := n) (y := 1#u8) (by scalar_tac))
      have IH : Bounded (routes.common_prefix_len6_loop limit diff nxt) (limit.val - nxt.val) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

theorem routes.common_prefix_len6_work (source : U128) (prefix_len : U8) (destination : U128) :
    Bounded (routes.common_prefix_len6 source prefix_len destination) 129 := by
  unfold routes.common_prefix_len6
  change Bounded _ (1 + 128)
  apply Bounded.bind_tick
  by_cases h : prefix_len > 128#u8
  · rw [ite_eq_left h, Counted.c_pure_bind_value]
    have loop := (routes.common_prefix_len6_loop_rounds_le 128#u8 (source ^^^ destination) 0#u8).mono
      (show (128#u8).val - (0#u8).val ≤ 128 by scalar_tac)
    bound_done
  · rw [ite_eq_right h, Counted.c_pure_bind_value]
    have loop := (routes.common_prefix_len6_loop_rounds_le prefix_len (source ^^^ destination) 0#u8).mono
      (show prefix_len.val - (0#u8).val ≤ 128 by scalar_tac)
    bound_done

theorem routes.listed6_loop_rounds_le (list : Slice U128) (address : U128) (at_ : Usize) :
    Bounded (routes.listed6_loop list address at_) ((Slice.len list).val - at_.val) := by
  generalize hk : (Slice.len list).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [routes.listed6_loop]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len list) (by scalar_tac)
      have IH : Bounded (routes.listed6_loop list address nxt) ((Slice.len list).val - nxt.val) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

theorem routes.listed6_work (list : Slice U128) (address : U128) :
    Bounded (routes.listed6 list address) (1 + (Slice.len list).val) := by
  unfold routes.listed6
  have loop := (routes.listed6_loop_rounds_le list address 0#usize).mono
    (show (Slice.len list).val - (0#usize).val ≤ (Slice.len list).val by scalar_tac)
  bound_done

theorem routes.prefer6_avoiding_work (sa : Cidr6) (deprecated_a : Bool)
    (sb : Cidr6) (deprecated_b : Bool) (destination : U128) :
    Bounded (routes.prefer6_avoiding sa deprecated_a sb deprecated_b destination) 265 := by
  unfold routes.prefer6_avoiding
  have h1 := routes.common_prefix_len6_work sa.address sa.«prefix» destination
  have h2 := routes.common_prefix_len6_work sb.address sb.«prefix» destination
  bound_done

theorem routes.select_source6_avoiding_loop_rounds_le (addresses : Slice Cidr6)
    (deprecated : Slice U128) (destination : U128) (limit : Usize)
    (found : Bool) (best_addr : U128) (best_prefix : U8) (best_deprecated : Bool)
    (at_ : Usize) :
    Bounded (routes.select_source6_avoiding_loop addresses deprecated destination limit
        found best_addr best_prefix best_deprecated at_)
      ((limit.val - at_.val) * (267 + (Slice.len deprecated).val)) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on
      generalizing found best_addr best_prefix best_deprecated at_ with
  | _ k ih =>
    subst hk
    rw [routes.select_source6_avoiding_loop]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ limit (by scalar_tac)
      have hstep := Counted.mul_step (267 + (Slice.len deprecated).val) hnxtv
        (by scalar_tac : at_.val < limit.val)
      have hlisted := routes.listed6_work deprecated
      have hpref := routes.prefer6_avoiding_work
      have IH : ∀ f ba bp bd,
          Bounded (routes.select_source6_avoiding_loop addresses deprecated destination limit
              f ba bp bd nxt)
            ((limit.val - nxt.val) * (267 + (Slice.len deprecated).val)) :=
        fun f ba bp bd => ih _ (by scalar_tac) f ba bp bd nxt rfl
      clear ih
      bound_done
    · bound_done

theorem routes.select_source6_avoiding_work (addresses : Slice Cidr6) (len : Usize)
    (deprecated : Slice U128) (destination : U128) :
    Bounded (routes.select_source6_avoiding addresses len deprecated destination)
      (1 + Nat.min len.val (Slice.len addresses).val * (267 + (Slice.len deprecated).val)) := by
  unfold routes.select_source6_avoiding
  apply Bounded.bind_tick
  dsimp only
  by_cases h : len < Slice.len addresses
  · rw [ite_eq_left h, Counted.c_pure_bind_value]
    apply Bounded.bind_le (K₁ := Nat.min len.val (Slice.len addresses).val * (267 + (Slice.len deprecated).val))
      (K₂ := 0) ?_ (fun cv => by split <;> exact Bounded.pure _) (by omega)
    exact (routes.select_source6_avoiding_loop_rounds_le addresses deprecated destination
        len false 0#u128 0#u8 false 0#usize).mono
      (show (len.val - (0#usize).val) * (267 + (Slice.len deprecated).val) ≤
          Nat.min len.val (Slice.len addresses).val * (267 + (Slice.len deprecated).val) by
        have hlt : len.val < (Slice.len addresses).val := by scalar_tac
        exact Nat.mul_le_mul_right _ (by
          change len.val - 0 ≤ Nat.min len.val (Slice.len addresses).val
          simp only [Nat.min_def]; split <;> omega))
  · rw [ite_eq_right h, Counted.c_pure_bind_value]
    apply Bounded.bind_le (K₁ := Nat.min len.val (Slice.len addresses).val * (267 + (Slice.len deprecated).val))
      (K₂ := 0) ?_ (fun cv => by split <;> exact Bounded.pure _) (by omega)
    exact (routes.select_source6_avoiding_loop_rounds_le addresses deprecated destination
        (Slice.len addresses) false 0#u128 0#u8 false 0#usize).mono
      (show ((Slice.len addresses).val - (0#usize).val) * (267 + (Slice.len deprecated).val) ≤
          Nat.min len.val (Slice.len addresses).val * (267 + (Slice.len deprecated).val) by
        have hle : (Slice.len addresses).val ≤ len.val := by scalar_tac
        exact Nat.mul_le_mul_right _ (by
          change (Slice.len addresses).val - 0 ≤ Nat.min len.val (Slice.len addresses).val
          simp only [Nat.min_def]; split <;> omega))

theorem Host.source_for6_loop_rounds_le (six : Configured6)
    (deprecated : Array U128 8#usize) (at_ : Usize) :
    Bounded (Host.source_for6_loop six deprecated at_) (8 - at_.val) := by
  generalize hk : 8 - at_.val = k
  induction k using Nat.strong_induction_on generalizing deprecated at_ with
  | _ k ih =>
    subst hk
    rw [Host.source_for6_loop]
    bound_ite
    · rename_i hlt
      by_cases h8 : at_.val < 8
      · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ 8#usize (by scalar_tac)
        have IH : ∀ dep', Bounded (Host.source_for6_loop six dep' nxt) (8 - nxt.val) :=
          fun dep' => ih _ (by scalar_tac) dep' nxt rfl
        clear ih
        bound_done
      · unfold Bounded
        intro r c hrun
        simp only [Counted.C.run, Counted.C.bind, Counted.tick, Counted.lift, Std.bind_ok] at hrun
        obtain ⟨_, h1, _⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, h2, _⟩ := Library.bind_ok_inv h1
        obtain ⟨_, hb, _⟩ := Library.bind_ok_inv h2
        have hlen8 : six.deprecated.val.length = 8 := by simp [six.deprecated.property]
        have hnone : six.deprecated.val[at_.val]? = none := List.getElem?_eq_none (by omega)
        simp [Std.Array.index_usize, Std.Array.getElem?_Usize_eq, hnone] at hb
    · bound_done

theorem Host.source_for6_work
    {M A4 A6 R4 R6 SL RE MS MB P4 P6 : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 SL RE MS MB P4 P6)
    (self : Host M A4 A6 R4 R6 SL RE MS MB P4 P6) (destination : U128) (cap : Nat)
    (hcap : ∀ s, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref self.v6 = ok s →
      (Slice.len s).val ≤ cap) :
    Bounded (Host.source_for6 mem self destination)
      (11 + Nat.min self.v6_len.val cap * 275) := by
  unfold Host.source_for6
  apply Bounded.mono (K := 1 + (10 + Nat.min self.v6_len.val cap * 275)) _ (by omega)
  apply Bounded.bind_tick
  dsimp only
  have hloop : Bounded (Host.source_for6_loop self.six (Array.repeat 8#usize 0#u128) 0#usize) 8 := by
    have h := Host.source_for6_loop_rounds_le self.six (Array.repeat 8#usize 0#u128) 0#usize
    have cost : 8 - (0#usize).val = 8 := by scalar_tac
    rw [cost] at h
    exact h
  apply Bounded.bind_le hloop (K₂ := 2 + Nat.min self.v6_len.val cap * 275) _ (by omega)
  intro deprecated1
  apply Bounded.mono (K := 1 + (1 + Nat.min self.v6_len.val cap * 275)) _ (by omega)
  apply Bounded.bind_dep (Bounded.storage _) (K₂ := 1 + Nat.min self.v6_len.val cap * 275)
  intro s c hrun
  have hs : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref self.v6 = ok s := by
    simp only [Counted.C.run, Counted.storage, Counted.costed] at hrun
    obtain ⟨v, hv, heq⟩ := Library.bind_ok_inv hrun
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj heq
    exact hv
  have hlenS := hcap s hs
  apply Bounded.lift_known (v := Array.to_slice deprecated1) rfl
  have hlen8 : (Slice.len (Array.to_slice deprecated1)).val = 8 := by simp [Array.to_slice]
  apply (routes.select_source6_avoiding_work s self.v6_len (Array.to_slice deprecated1) destination).mono
  rw [hlen8]
  have hmin : Nat.min self.v6_len.val (Slice.len s).val ≤ Nat.min self.v6_len.val cap := by
    simp only [Nat.min_def]; split <;> split <;> omega
  have hmul : Nat.min self.v6_len.val (Slice.len s).val * 275 ≤ Nat.min self.v6_len.val cap * 275 :=
    Nat.mul_le_mul_right _ hmin
  omega

end fictionet_layer_ip.Counted
