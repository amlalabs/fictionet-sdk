import FictionetRouter.Groups.table_Table_route_for
import IpLayer.Lemmas.Host.IsDirect4Loop
import CoreProofs.Lemmas.Loop.For
import CidrFacts
import RouterProofs.Inv.Room

/-! # Effect of `Table::route_for`

This is the only file that unfolds `table.Table.route_for`, its IPv4/IPv6
lookup helpers, and its binary-search helpers for totality proofs. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Table

/-- Clearing the highest set bit of a nonzero `U64` strictly decreases its value. -/
theorem clear_top_bit_spec (lens : U64) (hne : lens ≠ 0#u64) :
    ∃ (i : U32) (bit : U8) (m : U64),
      63#u32 - core.num.U64.leading_zeros lens = ok i ∧
      bit = UScalar.cast .U8 i ∧
      1#u64 <<< bit = ok m ∧
      bit.val = Nat.log 2 lens.val ∧
      bit.val < 64 ∧
      (lens &&& ~~~m).val < lens.val ∧
      (∀ n < 64, (lens &&& ~~~m).bv.getLsbD n = (lens.bv.getLsbD n && decide (n ≠ bit.val))) ∧
      (∀ n < 64, bit.val < n → lens.bv.getLsbD n = false) ∧
      lens.bv.getLsbD bit.val = true := by
  have hpos : lens.val ≠ 0 := fun h => hne (UScalar.eq_of_val_eq (by simpa using h))
  have hlt64 : lens.val < 2 ^ 64 := by
    have := lens.hBounds; simpa [U64.size, U64.numBits] using this
  set k := Nat.log 2 lens.val with hk
  have hk64 : k < 64 := (Nat.log_lt_iff_lt_pow (by decide) hpos).mpr hlt64
  have hpow : 2 ^ k ≤ lens.val := Nat.pow_log_le_self 2 hpos
  have hlt_succ : lens.val < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) lens.val
  have hbv_ne : lens.bv ≠ 0 := fun h => hpos (by
    have h0 : lens.bv.toNat = 0 := by rw [h]; rfl
    exact h0)
  have hlz : BitVec.leadingZeros lens.bv = 63 - k := by
    simp only [BitVec.leadingZeros, hbv_ne, ↓reduceIte, UScalar.bv_toNat, ← hk]
    omega
  have hzv : (core.num.U64.leading_zeros lens).val = 63 - k := by
    simp only [core.num.U64.leading_zeros, hlz]
    simp [UScalar.val]; omega
  obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
    (U32.sub_spec (x := 63#u32) (y := core.num.U64.leading_zeros lens) (by scalar_tac))
  have hiv' : i.val = k := by scalar_tac
  set bit : U8 := UScalar.cast .U8 i
  have hbitv : bit.val = k := by
    simp only [bit, UScalar.cast_val_eq, UScalarTy.numBits, hiv']
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨m, hm, hmv, _⟩ := Library.ok_of_spec (U64.ShiftLeft_spec 1#u64 bit (by omega))
  have hm_val : m.val = 2 ^ k := by
    have hpow_lt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk64
    rw [hmv, hbitv, Nat.shiftLeft_eq, show (1#u64 : U64).val = 1 from rfl, Nat.one_mul]
    simp only [U64.size, U64.numBits, UScalarTy.numBits]
    exact Nat.mod_eq_of_lt hpow_lt
  have hbit_k : lens.bv.getLsbD k = true := by
    show lens.val.testBit k = true
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : lens.val / 2 ^ k = 1 := by
      have h1 : 1 ≤ lens.val / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by omega)
      have h2 : lens.val / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by
        rw [Nat.mul_comm, ← Nat.pow_succ]; exact hlt_succ)
      omega
    rw [hdiv]; decide
  have hhigh : ∀ n < 64, k < n → lens.bv.getLsbD n = false := by
    intro n _ hkn
    show lens.val.testBit n = false
    have hpow_le : 2 ^ (k + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.testBit_lt_two_pow (by omega)
  have hbits : ∀ n < 64, (lens &&& ~~~m).bv.getLsbD n = (lens.bv.getLsbD n && decide (n ≠ k)) := by
    intro n hn
    change ((lens &&& ~~~m).val).testBit n = (lens.val.testBit n && decide (n ≠ k))
    rw [UScalar.val_and, Nat.testBit_and]
    have hnb : (~~~m).val.testBit n = decide (n ≠ k) := by
      show (~~~m).bv.getLsbD n = decide (n ≠ k)
      have hnot_bv : (~~~m).bv = ~~~m.bv := rfl
      rw [hnot_bv, BitVec.getLsbD_not]
      have hmb : m.bv.getLsbD n = decide (n = k) := by
        show m.val.testBit n = decide (n = k)
        rw [hm_val, Nat.testBit_two_pow]; simp [eq_comm]
      rw [hmb]
      by_cases heq : n = k <;> simp [hn, heq]
    rw [hnb]
  have hlt_lens : (lens &&& ~~~m).val < lens.val := by
    have hdiv0 : (lens &&& ~~~m).val / 2 ^ k = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.zero_testBit]
      by_cases hlt64' : k + j < 64
      · show (lens &&& ~~~m).bv.getLsbD (k + j) = false
        rw [hbits (k + j) hlt64']
        by_cases hj0 : j = 0
        · subst hj0; simp
        · rw [hhigh (k + j) hlt64' (by omega), Bool.false_and]
      · have h2 : 2 ^ 64 ≤ 2 ^ (k + j) := Nat.pow_le_pow_right (by decide) (by omega)
        have hlt1 : (lens &&& ~~~m).val < 2 ^ 64 := by
          have := (lens &&& ~~~m).hBounds; simpa [U64.size, U64.numBits] using this
        exact Nat.testBit_lt_two_pow (by omega)
    have hlt_pow : (lens &&& ~~~m).val < 2 ^ k := by
      have hdm := Nat.div_add_mod (lens &&& ~~~m).val (2 ^ k)
      have hml := Nat.mod_lt (lens &&& ~~~m).val (Nat.pow_pos (n := k) (by decide : 0 < 2))
      rw [hdiv0, Nat.mul_zero, Nat.zero_add] at hdm
      omega
    omega
  exact ⟨i, bit, m, hi, rfl, hm, hbitv, by omega, hlt_lens,
    fun n hn => by simpa [hbitv] using hbits n hn,
    fun n hn hgt => hhigh n hn (by omega),
    by simpa [hbitv] using hbit_k⟩

theorem v4_key_lt_ok (cidr : fictionet_core.addresses.Cidr) (len : U8) (mask target : U32) :
    ∃ b : Bool, table.v4_key_lt cidr len mask target = ok b := by
  unfold table.v4_key_lt
  simp only [CidrFacts.length_eq, bind_ok]
  by_cases h : cidr.length = len
  · simp only [h, ↓reduceIte, CidrFacts.address_eq, bind_ok]
    cases cidr.address with
    | V4 a => simp only [lift, bind_ok]; exact ⟨_, rfl⟩
    | V6 _ => exact ⟨false, rfl⟩
  · simp only [h, ↓reduceIte]; exact ⟨_, rfl⟩

theorem v4_same_prefix_ok (cidr : fictionet_core.addresses.Cidr) (mask target : U32) :
    ∃ b : Bool, table.v4_same_prefix cidr mask target = ok b := by
  unfold table.v4_same_prefix
  simp only [CidrFacts.address_eq, bind_ok]
  cases cidr.address with
  | V4 a => simp only [lift, bind_ok]; exact ⟨_, rfl⟩
  | V6 _ => exact ⟨false, rfl⟩

theorem v6_key_lt_ok (cidr : fictionet_core.addresses.Cidr) (len : U8) (mask target : U128) :
    ∃ b : Bool, table.v6_key_lt cidr len mask target = ok b := by
  unfold table.v6_key_lt
  simp only [CidrFacts.length_eq, bind_ok]
  by_cases h : cidr.length = len
  · simp only [h, ↓reduceIte, CidrFacts.address_eq, bind_ok]
    cases cidr.address with
    | V4 _ => exact ⟨true, rfl⟩
    | V6 a => simp only [lift, bind_ok]; exact ⟨_, rfl⟩
  · simp only [h, ↓reduceIte]; exact ⟨_, rfl⟩

theorem v6_same_prefix_ok (cidr : fictionet_core.addresses.Cidr) (mask target : U128) :
    ∃ b : Bool, table.v6_same_prefix cidr mask target = ok b := by
  unfold table.v6_same_prefix
  simp only [CidrFacts.address_eq, bind_ok]
  cases cidr.address with
  | V4 _ => exact ⟨false, rfl⟩
  | V6 a => simp only [lift, bind_ok]; exact ⟨_, rfl⟩

theorem lower_bound_v4_loop_ok
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (len : U8) (mask target : U32) (lo hi : Usize)
    (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ routes.length) :
    ∃ out : Usize, table.Table.lower_bound_v4_loop routes len mask target lo hi = ok out ∧
      lo.val ≤ out.val ∧ out.val ≤ hi.val := by
  generalize hk : hi.val - lo.val = k
  induction k using Nat.strong_induction_on generalizing lo hi with
  | _ k ih =>
    by_cases hlt : lo.val < hi.val
    · have hlt_u : lo < hi := by scalar_tac
      obtain ⟨diff, hdiff, hdiffv⟩ := Library.ok_of_spec (Usize.sub_spec (x := hi) (y := lo) (by scalar_tac))
      obtain ⟨half, hhalf, hhalfv⟩ := Library.ok_of_spec (Usize.div_spec (x := diff) (y := 2#usize) (by decide))
      have hmid_le : lo.val + half.val ≤ Usize.max := by
        have : hi.val ≤ Usize.max := by have := hi.hBounds; scalar_tac
        scalar_tac
      obtain ⟨mid, hmid, hmidv⟩ := Library.ok_of_spec (Usize.add_spec (x := lo) (y := half) hmid_le)
      have hmid_eq : mid.val = lo.val + (hi.val - lo.val) / 2 := by scalar_tac
      obtain ⟨⟨_, r⟩, hidx, _⟩ := Library.ok_of_spec (Slice.index_usize_spec routes mid (by omega))
      obtain ⟨b, hb⟩ := v4_key_lt_ok r.cidr len mask target
      cases b with
      | true =>
        have hlo1_le : mid.val + 1 ≤ Usize.max := by
          have : hi.val ≤ Usize.max := by have := hi.hBounds; scalar_tac
          omega
        obtain ⟨lo1, hlo1, hlo1v⟩ := Library.ok_of_spec (Usize.add_spec (x := mid) (y := 1#usize) hlo1_le)
        have hlo1_eq : lo1.val = mid.val + 1 := by scalar_tac
        obtain ⟨out, hrec, h1, h2⟩ := ih (hi.val - lo1.val) (by omega) lo1 hi (by omega) hhi rfl
        refine ⟨out, ?_, by omega, h2⟩
        rw [table.Table.lower_bound_v4_loop]
        simp only [hlt_u, ↓reduceIte, hdiff, hhalf, hmid, hidx, bind_ok, uncurry_apply_pair, hb, hlo1]
        exact hrec
      | false =>
        obtain ⟨out, hrec, h1, h2⟩ := ih (mid.val - lo.val) (by omega) lo mid (by omega) (by omega) rfl
        refine ⟨out, ?_, h1, by omega⟩
        rw [table.Table.lower_bound_v4_loop]
        simp only [hlt_u, ↓reduceIte, hdiff, hhalf, hmid, hidx, bind_ok, uncurry_apply_pair, hb, Bool.false_eq_true]
        exact hrec
    · have hlt_u : ¬ (lo < hi) := by scalar_tac
      refine ⟨lo, ?_, Nat.le_refl _, hlo⟩
      rw [table.Table.lower_bound_v4_loop]; simp only [hlt_u, ↓reduceIte]

theorem lower_bound_v6_loop_ok
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (len : U8) (mask target : U128) (lo hi : Usize)
    (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ routes.length) :
    ∃ out : Usize, table.Table.lower_bound_v6_loop routes len mask target lo hi = ok out ∧
      lo.val ≤ out.val ∧ out.val ≤ hi.val := by
  generalize hk : hi.val - lo.val = k
  induction k using Nat.strong_induction_on generalizing lo hi with
  | _ k ih =>
    by_cases hlt : lo.val < hi.val
    · have hlt_u : lo < hi := by scalar_tac
      obtain ⟨diff, hdiff, hdiffv⟩ := Library.ok_of_spec (Usize.sub_spec (x := hi) (y := lo) (by scalar_tac))
      obtain ⟨half, hhalf, hhalfv⟩ := Library.ok_of_spec (Usize.div_spec (x := diff) (y := 2#usize) (by decide))
      have hmid_le : lo.val + half.val ≤ Usize.max := by
        have : hi.val ≤ Usize.max := by have := hi.hBounds; scalar_tac
        scalar_tac
      obtain ⟨mid, hmid, hmidv⟩ := Library.ok_of_spec (Usize.add_spec (x := lo) (y := half) hmid_le)
      have hmid_eq : mid.val = lo.val + (hi.val - lo.val) / 2 := by scalar_tac
      obtain ⟨⟨_, r⟩, hidx, _⟩ := Library.ok_of_spec (Slice.index_usize_spec routes mid (by omega))
      obtain ⟨b, hb⟩ := v6_key_lt_ok r.cidr len mask target
      cases b with
      | true =>
        have hlo1_le : mid.val + 1 ≤ Usize.max := by
          have : hi.val ≤ Usize.max := by have := hi.hBounds; scalar_tac
          omega
        obtain ⟨lo1, hlo1, hlo1v⟩ := Library.ok_of_spec (Usize.add_spec (x := mid) (y := 1#usize) hlo1_le)
        have hlo1_eq : lo1.val = mid.val + 1 := by scalar_tac
        obtain ⟨out, hrec, h1, h2⟩ := ih (hi.val - lo1.val) (by omega) lo1 hi (by omega) hhi rfl
        refine ⟨out, ?_, by omega, h2⟩
        rw [table.Table.lower_bound_v6_loop]
        simp only [hlt_u, ↓reduceIte, hdiff, hhalf, hmid, hidx, bind_ok, uncurry_apply_pair, hb, hlo1]
        exact hrec
      | false =>
        obtain ⟨out, hrec, h1, h2⟩ := ih (mid.val - lo.val) (by omega) lo mid (by omega) (by omega) rfl
        refine ⟨out, ?_, h1, by omega⟩
        rw [table.Table.lower_bound_v6_loop]
        simp only [hlt_u, ↓reduceIte, hdiff, hhalf, hmid, hidx, bind_ok, uncurry_apply_pair, hb, Bool.false_eq_true]
        exact hrec
    · have hlt_u : ¬ (lo < hi) := by scalar_tac
      refine ⟨lo, ?_, Nat.le_refl _, hlo⟩
      rw [table.Table.lower_bound_v6_loop]; simp only [hlt_u, ↓reduceIte]

theorem find_v4_at_loop_ok {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes)
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (end_ : Usize) (to_ : fictionet_core.addresses.Address)
    (len : U8) (mask target : U32) (at_ : Usize)
    (hend : end_.val ≤ routes.length)
    (hLeads : ∀ (port : Usize) (route : fictionet_net.iface.types.Route),
      ∃ b : Bool, table.Table.leads_match portRoom routeRoom t port route to_ = ok b) :
    ∃ out, table.Table.find_v4_at_loop portRoom routeRoom t routes end_ to_ len mask target at_ = ok out := by
  generalize hk : end_.val - at_.val = k
  induction k generalizing at_ with
  | zero =>
    have hge : ¬ (at_ < end_) := by scalar_tac
    exact ⟨none, by rw [table.Table.find_v4_at_loop]; simp only [hge, ↓reduceIte]⟩
  | succ k ih =>
    have hlt : at_.val < end_.val := by omega
    have hlt_u : at_ < end_ := by scalar_tac
    obtain ⟨⟨port, route⟩, hidx, _⟩ := Library.ok_of_spec (Slice.index_usize_spec routes at_ (by omega))
    by_cases hne : route.cidr.length ≠ len
    · have hbne : (route.cidr.length != len) = true := bne_iff_ne.mpr hne
      refine ⟨none, ?_⟩
      rw [table.Table.find_v4_at_loop]
      simp only [hlt_u, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, CidrFacts.length_eq, hbne]
    · have heq : (route.cidr.length != len) = false := by
        simp [bne, show route.cidr.length = len by exact Classical.byContradiction hne]
      obtain ⟨sp, hsp⟩ := v4_same_prefix_ok route.cidr mask target
      cases sp with
      | false =>
        refine ⟨none, ?_⟩
        rw [table.Table.find_v4_at_loop]
        simp only [hlt_u, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, CidrFacts.length_eq, heq, Bool.false_eq_true, hsp]
      | true =>
        obtain ⟨b1, hb1⟩ := hLeads port route
        cases b1 with
        | true =>
          refine ⟨some (port, route), ?_⟩
          rw [table.Table.find_v4_at_loop]
          simp only [hlt_u, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, CidrFacts.length_eq, heq, Bool.false_eq_true, hsp, hb1]
        | false =>
          obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next at_ end_ hlt
          obtain ⟨out, hrec⟩ := ih at1 (by omega)
          refine ⟨out, ?_⟩
          rw [table.Table.find_v4_at_loop]
          simp only [hlt_u, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, CidrFacts.length_eq, heq, Bool.false_eq_true, hsp, hb1, hat1]
          exact hrec

theorem find_v4_at_ok {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes)
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (end_ : Usize) (to_ : fictionet_core.addresses.Address)
    (addr : U32) (len : U8) (hend : end_.val ≤ routes.length)
    (hLeads : ∀ (port : Usize) (route : fictionet_net.iface.types.Route),
      ∃ b : Bool, table.Table.leads_match portRoom routeRoom t port route to_ = ok b) :
    ∃ out, table.Table.find_v4_at portRoom routeRoom t routes end_ to_ addr len = ok out := by
  unfold table.Table.find_v4_at
  obtain ⟨mask, hmask, _⟩ := Library.ok_of_spec (IpLayerHost.mask4_spec len)
  obtain ⟨at_, hat_, _, _⟩ :=
    lower_bound_v4_loop_ok routes len mask (addr &&& mask) 0#usize end_ (by scalar_tac) hend
  obtain ⟨out, hloop⟩ :=
    find_v4_at_loop_ok portRoom routeRoom t routes end_ to_ len mask (addr &&& mask) at_ hend hLeads
  exact ⟨out, by simp only [hmask, lift, table.Table.lower_bound_v4, hat_, hloop, bind_ok]⟩

theorem find_v6_at_loop_ok {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes)
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (to_ : fictionet_core.addresses.Address)
    (len : U8) (mask target : U128) (at_ : Usize)
    (hLeads : ∀ (port : Usize) (route : fictionet_net.iface.types.Route),
      ∃ b : Bool, table.Table.leads_match portRoom routeRoom t port route to_ = ok b) :
    ∃ out, table.Table.find_v6_at_loop portRoom routeRoom t routes to_ len mask target at_ = ok out := by
  generalize hk : routes.length - at_.val = k
  induction k generalizing at_ with
  | zero =>
    have hge : ¬ (at_ < Slice.len routes) := by
      show ¬ (at_.val < (Slice.len routes).val); rw [Slice.len_val]; omega
    exact ⟨none, by rw [table.Table.find_v6_at_loop]; simp only [hge, ↓reduceIte]⟩
  | succ k ih =>
    have hlt : at_.val < routes.length := by omega
    have hlt_u : at_ < Slice.len routes := by
      show at_.val < (Slice.len routes).val; rw [Slice.len_val]; exact hlt
    obtain ⟨⟨port, route⟩, hidx, _⟩ := Library.ok_of_spec (Slice.index_usize_spec routes at_ hlt)
    by_cases hne : route.cidr.length ≠ len
    · have hbne : (route.cidr.length != len) = true := bne_iff_ne.mpr hne
      refine ⟨none, ?_⟩
      rw [table.Table.find_v6_at_loop]
      simp only [hlt_u, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, CidrFacts.length_eq, hbne]
    · have heq : (route.cidr.length != len) = false := by
        simp [bne, show route.cidr.length = len by exact Classical.byContradiction hne]
      obtain ⟨sp, hsp⟩ := v6_same_prefix_ok route.cidr mask target
      cases sp with
      | false =>
        refine ⟨none, ?_⟩
        rw [table.Table.find_v6_at_loop]
        simp only [hlt_u, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, CidrFacts.length_eq, heq, Bool.false_eq_true, hsp]
      | true =>
        obtain ⟨b1, hb1⟩ := hLeads port route
        cases b1 with
        | true =>
          refine ⟨some (port, route), ?_⟩
          rw [table.Table.find_v6_at_loop]
          simp only [hlt_u, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, CidrFacts.length_eq, heq, Bool.false_eq_true, hsp, hb1]
        | false =>
          obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next at_ (Slice.len routes) (by rw [Slice.len_val]; exact hlt)
          obtain ⟨out, hrec⟩ := ih at1 (by omega)
          refine ⟨out, ?_⟩
          rw [table.Table.find_v6_at_loop]
          simp only [hlt_u, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, CidrFacts.length_eq, heq, Bool.false_eq_true, hsp, hb1, hat1]
          exact hrec

theorem find_v6_at_ok {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes)
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (start : Usize) (to_ : fictionet_core.addresses.Address)
    (addr : U128) (len : U8) (hstart : start.val ≤ routes.length)
    (hLeads : ∀ (port : Usize) (route : fictionet_net.iface.types.Route),
      ∃ b : Bool, table.Table.leads_match portRoom routeRoom t port route to_ = ok b) :
    ∃ out, table.Table.find_v6_at portRoom routeRoom t routes start to_ addr len = ok out := by
  unfold table.Table.find_v6_at
  obtain ⟨mask, hmask, _⟩ := Library.ok_of_spec (IpLayerHost.mask6_spec len)
  obtain ⟨at_, hat_, _, _⟩ :=
    lower_bound_v6_loop_ok routes len mask (addr &&& mask) start (Slice.len routes)
      (by rw [Slice.len_val]; exact hstart) (by rw [Slice.len_val])
  obtain ⟨out, hloop⟩ :=
    find_v6_at_loop_ok portRoom routeRoom t routes to_ len mask (addr &&& mask) at_ hLeads
  exact ⟨out, by simp only [hmask, lift, table.Table.lower_bound_v6, hat_, hloop, bind_ok]⟩

theorem route_for_v4_loop_ok {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes)
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (to_ : fictionet_core.addresses.Address) (addr : U32) (end_ : Usize) (lens : U64)
    (hend : end_.val ≤ routes.length)
    (hLeads : ∀ (port : Usize) (route : fictionet_net.iface.types.Route),
      ∃ b : Bool, table.Table.leads_match portRoom routeRoom t port route to_ = ok b) :
    ∃ out, table.Table.route_for_v4_loop portRoom routeRoom t.ports t.routes
      t.index.v4_end t.index.v4_lens t.index.v6_lens_lo t.index.v6_lens_hi t.index.v6_len_128
      t.now t.expiry t.has_net t.waiting t.limit t.identification
      routes to_ addr end_ lens = ok out := by
  generalize hk : lens.val = k
  induction k using Nat.strong_induction_on generalizing lens with
  | _ k ih =>
    by_cases h0 : lens = 0#u64
    · refine ⟨none, ?_⟩
      rw [table.Table.route_for_v4_loop]
      simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    · have hne : (lens != 0#u64) = true := bne_iff_ne.mpr h0
      obtain ⟨i, bit, m, hi, hbit, hm, _, _, hlt, _, _, _⟩ := clear_top_bit_spec lens h0
      obtain ⟨o, ho⟩ := find_v4_at_ok portRoom routeRoom t routes end_ to_ addr bit hend hLeads
      have ho' : table.Table.find_v4_at portRoom routeRoom
          ({ ports := t.ports, routes := t.routes,
             index := order.RouteIndex.mk t.index.v4_end t.index.v4_lens
               t.index.v6_lens_lo t.index.v6_lens_hi t.index.v6_len_128,
             now := t.now, expiry := t.expiry, has_net := t.has_net,
             waiting := t.waiting, limit := t.limit, identification := t.identification } : table.Table Ports Routes)
          routes end_ to_ addr bit = ok o := ho
      cases o with
      | some p =>
        refine ⟨some p, ?_⟩
        rw [table.Table.route_for_v4_loop]
        simp only [hne, ↓reduceIte, lift, hi, ← hbit, hm, ho', bind_ok]
      | none =>
        obtain ⟨out, hrec⟩ := ih (lens &&& ~~~m).val (by omega) (lens &&& ~~~m) rfl
        refine ⟨out, ?_⟩
        rw [table.Table.route_for_v4_loop]
        simp only [hne, ↓reduceIte, lift, hi, ← hbit, hm, ho', bind_ok]
        exact hrec

theorem route_for_v6_band_loop_ok {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes)
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (start : Usize) (to_ : fictionet_core.addresses.Address)
    (addr : U128) (lens : U64) (base : U8)
    (hstart : start.val ≤ routes.length) (hbase : base.val ≤ 64)
    (hLeads : ∀ (port : Usize) (route : fictionet_net.iface.types.Route),
      ∃ b : Bool, table.Table.leads_match portRoom routeRoom t port route to_ = ok b) :
    ∃ out, table.Table.route_for_v6_band_loop portRoom routeRoom t routes start to_ addr lens base =
      ok out := by
  generalize hk : lens.val = k
  induction k using Nat.strong_induction_on generalizing lens with
  | _ k ih =>
    by_cases h0 : lens = 0#u64
    · refine ⟨none, ?_⟩
      rw [table.Table.route_for_v6_band_loop]
      simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    · have hne : (lens != 0#u64) = true := bne_iff_ne.mpr h0
      obtain ⟨i, bit, m, hi, hbit, hm, _, hbit64, hlt, _, _, _⟩ := clear_top_bit_spec lens h0
      obtain ⟨len, hlen, _⟩ := Library.ok_of_spec
        (U8.add_spec (x := base) (y := bit) (by simp [U8.max, U8.numBits]; omega))
      obtain ⟨o, ho⟩ := find_v6_at_ok portRoom routeRoom t routes start to_ addr len hstart hLeads
      cases o with
      | some p =>
        refine ⟨some p, ?_⟩
        rw [table.Table.route_for_v6_band_loop]
        simp only [hne, ↓reduceIte, lift, hi, ← hbit, hm, hlen, ho, bind_ok]
      | none =>
        obtain ⟨out, hrec⟩ := ih (lens &&& ~~~m).val (by omega) (lens &&& ~~~m) rfl
        refine ⟨out, ?_⟩
        rw [table.Table.route_for_v6_band_loop]
        simp only [hne, ↓reduceIte, lift, hi, ← hbit, hm, hlen, ho, bind_ok]
        exact hrec

/-- `Table::route_for` always returns a route option whenever `Table::leads_match`
is total. -/
theorem route_for_ok {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    {routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route)}
    {routesIn : Routes → List (Usize × fictionet_net.iface.types.Route)}
    (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (to_ : fictionet_core.addresses.Address)
    (hLeads : ∀ (port : Usize) (route : fictionet_net.iface.types.Route),
      ∃ b : Bool, table.Table.leads_match portRoom routeRoom t port route to_ = ok b) :
    ∃ out : Option (Usize × fictionet_net.iface.types.Route),
      table.Table.route_for portRoom routeRoom t to_ = ok out := by
  obtain ⟨routes, hall, _, _, _⟩ := Room.all_spec hRoutes t.routes
  unfold table.Table.route_for
  rw [hall, bind_ok]
  cases to_ with
  | V4 bytes =>
    simp only [lift, bind_ok]
    unfold table.Table.route_for_v4
    by_cases hle : t.index.v4_end ≤ Slice.len routes
    · have hend : t.index.v4_end.val ≤ routes.length := by
        have : t.index.v4_end.val ≤ (Slice.len routes).val := by scalar_tac
        rwa [Slice.len_val] at this
      obtain ⟨out, hloop⟩ := route_for_v4_loop_ok portRoom routeRoom t routes (.V4 bytes)
        (core.num.U32.from_be_bytes bytes) t.index.v4_end (t.index.v4_lens &&& 8589934591#u64)
        hend hLeads
      exact ⟨out, by simp only [hle, ↓reduceIte, lift, bind_ok]; exact hloop⟩
    · have hend : (Slice.len routes).val ≤ routes.length := by rw [Slice.len_val]
      obtain ⟨out, hloop⟩ := route_for_v4_loop_ok portRoom routeRoom t routes (.V4 bytes)
        (core.num.U32.from_be_bytes bytes) (Slice.len routes) (t.index.v4_lens &&& 8589934591#u64)
        hend hLeads
      exact ⟨out, by simp only [hle, ↓reduceIte, lift, bind_ok]; exact hloop⟩
  | V6 bytes =>
    simp only [lift, bind_ok]
    unfold table.Table.route_for_v6
    set addr := core.num.U128.from_be_bytes bytes
    have hstart_spec : ∃ start : Usize,
        (if t.index.v4_end ≤ Slice.len routes then ok t.index.v4_end else ok (Slice.len routes)) = ok start ∧
        start.val ≤ routes.length := by
      by_cases hle : t.index.v4_end ≤ Slice.len routes
      · refine ⟨t.index.v4_end, by simp only [hle, ↓reduceIte], ?_⟩
        have : t.index.v4_end.val ≤ (Slice.len routes).val := by scalar_tac
        rwa [Slice.len_val] at this
      · exact ⟨Slice.len routes, by simp only [hle, ↓reduceIte], by rw [Slice.len_val]⟩
    obtain ⟨start, hstart_eq, hstart⟩ := hstart_spec
    dsimp only
    rw [hstart_eq, bind_ok]
    obtain ⟨ohi, hhi⟩ := route_for_v6_band_loop_ok portRoom routeRoom t routes start (.V6 bytes)
      addr t.index.v6_lens_hi 64#u8 hstart (by decide) hLeads
    obtain ⟨olo, hlo⟩ := route_for_v6_band_loop_ok portRoom routeRoom t routes start (.V6 bytes)
      addr t.index.v6_lens_lo 0#u8 hstart (by decide) hLeads
    cases t.index.v6_len_128 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, table.Table.route_for_v6_band, hhi, bind_ok]
      cases ohi with
      | some p => exact ⟨some p, rfl⟩
      | none => exact ⟨olo, hlo⟩
    | true =>
      obtain ⟨o128, h128⟩ := find_v6_at_ok portRoom routeRoom t routes start (.V6 bytes)
        addr 128#u8 hstart hLeads
      simp only [↓reduceIte, h128, bind_ok]
      cases o128 with
      | some p => exact ⟨some p, rfl⟩
      | none =>
        simp only [table.Table.route_for_v6_band, hhi, bind_ok]
        cases ohi with
        | some p => exact ⟨some p, rfl⟩
        | none => exact ⟨olo, hlo⟩

end RouterProofs.Table
