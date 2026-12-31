import DhcpEngine.Effect.Builder.Store
import DhcpEngine.Effect.Server.Setup.Layout
import DhcpEngine.Lemmas.Server.Answers

/-! # `Builder::layout` returns, with room for every octet

`layout_cases`: it refuses only when the sizes in all pass a `usize`, and else its table of octets is
as long as all lists together. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpEffect (octetsOf)

set_option autoImplicit false

namespace DhcpServerSetup

/-- The octets of the client that a row names. -/
def keyOctets : server.setup.ClientKey → List U8
  | .Id x => x.val
  | .Hardware h => octetsOf h

def paramBytes (p : server.setup.Param) : Nat := p.value.val.length
def subnetBytes (p : server.setup.SubnetParam) : Nat := p.value.val.length
def classBytes (p : server.setup.ClassParam) : Nat := p.class.val.length + p.value.val.length
def clientBytes (p : server.setup.ClientParam) : Nat :=
  (keyOctets p.client).length + p.value.val.length

/-- The octets of every list. -/
def valueBytes (s : server.setup.Settings) : Nat :=
  s.server_name.val.length + s.boot_file.val.length + (s.parameters.val.map paramBytes).sum +
    (s.client_parameters.val.map clientBytes).sum + (s.class_parameters.val.map classBytes).sum +
    (s.subnet_parameters.val.map subnetBytes).sum

/-- A count that halves its range answers the sum, or the largest count. -/
private theorem halves {T : Type} (rows : Slice T) (bytes : T → Nat)
    (count : Usize → Usize → Result Usize)
    (none_ : ∀ a b, b.val ≤ a.val → count a b = ok 0#usize)
    (one : ∀ a b (h : a.val < rows.val.length), b.val = a.val + 1 →
      ∃ x, count a b = ok x ∧ x.val = min (bytes rows.val[a.val]) Usize.max)
    (more : ∀ a b, a.val + 1 < b.val → ∃ middle : Usize, a.val < middle.val ∧ middle.val < b.val ∧
      count a b = do
        let x ← count a middle
        let y ← count middle b
        ok (core.num.Usize.saturating_add x y)) (n : Nat) :
    ∀ a b : Usize, b.val - a.val ≤ n → b.val ≤ rows.val.length →
      ∃ x, count a b = ok x ∧
        x.val = min (((rows.val.drop a.val).take (b.val - a.val)).map bytes).sum Usize.max := by
  induction n with
  | zero =>
    intro a b size inside
    exact ⟨_, none_ a b (by omega), by simp [show b.val - a.val = 0 by omega]⟩
  | succ n ih =>
    intro a b size inside
    rcases Nat.lt_trichotomy b.val (a.val + 1) with less | same | greater
    · exact ⟨_, none_ a b (by omega), by simp [show b.val - a.val = 0 by omega]⟩
    · obtain ⟨x, run, value⟩ := one a b (by omega) same
      refine ⟨x, run, ?_⟩
      rw [value, List.drop_eq_getElem_cons (by omega), show b.val - a.val = 1 by omega,
        List.take_succ_cons, List.take_zero, List.map_singleton, List.sum_singleton]
    · obtain ⟨m, low, high, both⟩ := more a b greater
      obtain ⟨x, left, x_⟩ := ih a m (by omega) (by omega)
      obtain ⟨y, right, y_⟩ := ih m b (by omega) inside
      refine ⟨_, by rw [both, left, bind_ok, right, bind_ok], ?_⟩
      have split_ : (rows.val.drop a.val).take (b.val - a.val) =
          (rows.val.drop a.val).take (m.val - a.val) ++
            (rows.val.drop m.val).take (b.val - m.val) := by
        rw [show b.val - a.val = (m.val - a.val) + (b.val - m.val) by omega, List.take_add,
          List.drop_drop, show a.val + (m.val - a.val) = m.val by omega]
      rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, x_, y_, split_,
        List.map_append, List.sum_append]
      omega

/-- The middle of a range of two or more. -/
private theorem middle {a b : Usize} (two : a.val + 1 < b.val) :
    ∃ i i1 m : Usize, b - a = ok i ∧ i ≠ 1#usize ∧ i / 2#usize = ok i1 ∧ a + i1 = ok m ∧
      a.val < m.val ∧ m.val < b.val := by
  obtain ⟨i, sub, iv, -⟩ := ok_of_spec (Usize.sub_spec (x := b) (y := a) (by omega))
  obtain ⟨i1, div, i1v⟩ := UScalar.div_spec i (y := 2#usize) (by simp)
  simp only [UScalar.ofNatCore_val_eq] at i1v
  obtain ⟨m, add, mv⟩ := ok_of_spec (Usize.add_spec (x := a) (y := i1) (by
    have := b.hBounds
    scalar_tac))
  refine ⟨i, i1, m, sub, ?_, div, add, by omega, by omega⟩
  rintro rfl
  simp at iv
  omega

/-- The range of one row. -/
private theorem one_row {a b : Usize} (one : b.val = a.val + 1) : b - a = ok 1#usize := by
  obtain ⟨i, sub, iv, -⟩ := ok_of_spec (Usize.sub_spec (x := b) (y := a) (by omega))
  rw [sub]
  exact congrArg ok (UScalar.eq_of_val_eq (by simp; omega))

local macro "counts" count:ident row:ident : tactic => `(tactic| (
  · intro a b none_
    rw [$count:ident, ite_eq_left (show a ≥ b from none_)]
  · intro a b inside one
    rw [$count:ident, ite_eq_right (show ¬ a ≥ b by change ¬ b.val ≤ a.val; omega), one_row one,
      bind_ok, ite_eq_left rfl, index_ok _ _ inside, bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [$row:ident, core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq,
      Slice.len_val, Slice.length]
    first
      | exact Nat.min_comm _ _
      | exact (Nat.min_eq_left (Slice.property _)).symm
  · intro a b two
    obtain ⟨i, i1, m, sub, other, div, add, low, high⟩ := middle two
    refine ⟨m, low, high, ?_⟩
    rw [$count:ident, ite_eq_right (show ¬ a ≥ b by change ¬ b.val ≤ a.val; omega), sub, bind_ok,
      ite_eq_right other, div, bind_ok, add, bind_ok]))

private theorem all {T : Type} {rows : Slice T} {bytes : T → Nat} {m : Result Usize}
    (h : ∃ x, m = ok x ∧ x.val = min (((rows.val.drop (0#usize).val).take
      (rows.len.val - (0#usize).val)).map bytes).sum Usize.max) :
    ∃ x, m = ok x ∧ x.val = min (rows.val.map bytes).sum Usize.max := by
  simpa [Slice.len_val, Slice.length] using h

private theorem param_count (rows : Slice server.setup.Param) :
    ∃ x, server.setup.param_octets rows 0#usize rows.len = ok x ∧
      x.val = min (rows.val.map paramBytes).sum Usize.max := by
  refine all (halves rows paramBytes (server.setup.param_octets rows) ?_ ?_ ?_ _ _ _
    (Nat.le_refl _) (by simp))
  counts server.setup.param_octets paramBytes

private theorem subnet_count (rows : Slice server.setup.SubnetParam) :
    ∃ x, server.setup.subnet_octets rows 0#usize rows.len = ok x ∧
      x.val = min (rows.val.map subnetBytes).sum Usize.max := by
  refine all (halves rows subnetBytes (server.setup.subnet_octets rows) ?_ ?_ ?_ _ _ _
    (Nat.le_refl _) (by simp))
  counts server.setup.subnet_octets subnetBytes

private theorem class_count (rows : Slice server.setup.ClassParam) :
    ∃ x, server.setup.class_octets rows 0#usize rows.len = ok x ∧
      x.val = min (rows.val.map classBytes).sum Usize.max := by
  refine all (halves rows classBytes (server.setup.class_octets rows) ?_ ?_ ?_ _ _ _
    (Nat.le_refl _) (by simp))
  counts server.setup.class_octets classBytes

private theorem key_length (k : server.setup.ClientKey) :
    ∃ x, server.setup.ClientKey.length k = ok x ∧ x.val = (keyOctets k).length := by
  rcases k with x | ⟨x⟩ | ⟨h, x⟩
  · exact ⟨_, rfl, Slice.len_val x⟩
  · exact ⟨x.to_slice.len, by simp only [server.setup.ClientKey.length, setup.Hardware.length,
      lift, bind_ok], by simp [keyOctets, octetsOf]⟩
  · exact ⟨_, rfl, Slice.len_val x⟩

private theorem client_count (rows : Slice server.setup.ClientParam) :
    ∃ x, server.setup.client_octets rows 0#usize rows.len = ok x ∧
      x.val = min (rows.val.map clientBytes).sum Usize.max := by
  refine all (halves rows clientBytes (server.setup.client_octets rows) ?_ ?_ ?_ _ _ _
    (Nat.le_refl _) (by simp))
  · intro a b none_
    rw [server.setup.client_octets, ite_eq_left (show a ≥ b from none_)]
  · intro a b inside one
    obtain ⟨k, key, size⟩ := key_length rows.val[a.val].client
    rw [server.setup.client_octets, ite_eq_right (show ¬ a ≥ b by change ¬ b.val ≤ a.val; omega),
      one_row one, bind_ok, ite_eq_left rfl, index_ok _ _ inside, bind_ok, key, bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [clientBytes, core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, size,
      Slice.len_val, Slice.length]
    exact Nat.min_comm _ _
  · intro a b two
    obtain ⟨i, i1, m, sub, other, div, add, low, high⟩ := middle two
    refine ⟨m, low, high, ?_⟩
    rw [server.setup.client_octets, ite_eq_right (show ¬ a ≥ b by change ¬ b.val ≤ a.val; omega),
      sub, bind_ok, ite_eq_right other, div, bind_ok, add, bind_ok]

/-- The effect lemma of `Settings::octets`. -/
theorem all_octets_eq (s : server.setup.Settings) :
    ∃ x, s.octets = ok x ∧ x.val = min (valueBytes s) Usize.max := by
  obtain ⟨a, first, a_⟩ := param_count s.parameters
  obtain ⟨b, second, b_⟩ := client_count s.client_parameters
  obtain ⟨c, third, c_⟩ := class_count s.class_parameters
  obtain ⟨d, fourth, d_⟩ := subnet_count s.subnet_parameters
  simp only [server.setup.Settings.octets, first, second, third, fourth, lift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, Slice.len_val,
    Slice.length, a_, b_, c_, d_, valueBytes]
  omega

private theorem pool_addresses_returns (pools : Slice server.setup.Pool) :
    ∃ n, server.setup.pool_addresses pools = ok n ∧ True := by
  refine loop_returns pools.property (fun _ (total : U64) => total.val < 2 ^ 32)
    (fun i total => server.setup.pool_addresses_loop pools total i) ?_ ?_ (Nat.zero_le _)
    (by simp)
  · intro i z total inside next_ few
    rw [server.setup.pool_addresses_loop]
    simp only [(len_lt pools i).2 inside, ↓reduceIte, index_ok pools i inside, bind_ok,
      DhcpAddress.to_bits_eq, next_]
    have add : ∃ t : U64, (if DhcpAddress.num pools.val[i.val].first ≤
          DhcpAddress.num pools.val[i.val].last then do
        let i2 ← DhcpAddress.num pools.val[i.val].last - DhcpAddress.num pools.val[i.val].first
        let i3 ← lift (UScalar.cast .U64 i2)
        let i4 ← i3 + 1#u64
        total + i4
      else ok total) = ok t := by
      split
      · next order =>
        obtain ⟨d, sub, dv, -⟩ := ok_of_spec (U32.sub_spec order)
        have small := d.hBounds
        simp only [sub, lift, bind_ok]
        obtain ⟨e, one, ev⟩ := ok_of_spec (U64.add_spec (x := UScalar.cast .U64 d) (y := 1#u64)
          (by rw [U32.cast_U64_val_eq]; scalar_tac))
        rw [U32.cast_U64_val_eq] at ev
        obtain ⟨t, sum, -⟩ := ok_of_spec (U64.add_spec (x := total) (y := e) (by scalar_tac))
        exact ⟨t, by rw [one, bind_ok, sum]⟩
      · exact ⟨_, rfl⟩
    obtain ⟨t, add⟩ := add
    rw [add, bind_ok]
    split
    · exact .inl ⟨_, rfl, trivial⟩
    · next left =>
      have left : ¬ server.setup.ADDRESSES.val ≤ t.val := left
      rw [ADDRESSES_val] at left
      exact .inr ⟨t, rfl, by omega⟩
  · intro i total done _
    rw [server.setup.pool_addresses_loop, ite_eq_right (by rw [len_lt]; omega)]
    exact ⟨_, rfl, trivial⟩

/-- `layout` refuses a server only when its tables together are too long to count; the table of
octets is as long as all lists together. -/
theorem layout_cases {A : Type} (b : server.builder.Builder A) :
    (b.layout = ok (.Err .TooLarge) ∧ Usize.max ≤ leasedCount b.settings.pools.val +
      b.limits.declined.val + 2 * b.settings.pools.val.length + valueBytes b.settings) ∨
    ∃ l, b.layout = ok (.Ok l) ∧ l.values.val = valueBytes b.settings := by
  obtain ⟨n, count, -⟩ := pool_addresses_returns b.settings.pools
  obtain ⟨x, octets, size⟩ := all_octets_eq b.settings
  rw [← pool_addresses_ok count]
  have len_ : b.settings.pools.len.val = b.settings.pools.val.length := Slice.len_val _
  simp only [server.builder.Builder.layout, count, lift, bind_ok]
  have max_ : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
  split
  · next large =>
    have more := usize_cast n
    rw [ite_eq_left large] at more
    exact .inl ⟨rfl, by omega⟩
  next small =>
  set addresses := UScalar.cast .Usize n
  have size_ : addresses.val = n.val := by
    have fits := usize_cast n
    rwa [ite_eq_right small] at fits
  have most : addresses.val ≤ Usize.max := by scalar_tac
  obtain ⟨left, sub, left_, -⟩ := ok_of_spec
    (Usize.sub_spec (x := core.num.Usize.MAX) (y := addresses) (by rw [max_]; scalar_tac))
  rw [sub, bind_ok]
  split
  · next declined =>
    have declined : left.val < b.limits.declined.val := declined
    exact .inl ⟨rfl, by omega⟩
  next declined =>
  have declined : ¬ left.val < b.limits.declined.val := declined
  obtain ⟨half, div, half_⟩ := UScalar.div_spec left (y := 2#usize) (by simp)
  replace half_ : half.val = left.val / 2 := half_
  rw [div, bind_ok]
  split
  · next pools =>
    have pools : half.val < b.settings.pools.len.val := pools
    exact .inl ⟨rfl, by omega⟩
  next pools =>
  have pools : ¬ half.val < b.settings.pools.len.val := pools
  rw [octets, bind_ok]
  split
  · next room =>
    have room : x.val = Usize.max := by rw [room, max_]
    exact .inl ⟨rfl, by omega⟩
  next room =>
  have room : x.val ≠ Usize.max := fun same => room (UScalar.eq_of_val_eq (by rw [same, max_]))
  obtain ⟨d, d_, -⟩ := ok_of_spec (Usize.add_spec (x := addresses) (y := b.limits.declined)
    (by omega))
  obtain ⟨h, h_, hv⟩ := ok_of_spec (Usize.mul_spec (x := 2#usize) (y := b.settings.pools.len)
    (by simp only [UScalar.ofNatCore_val_eq]; omega))
  replace hv : h.val = 2 * b.settings.pools.len.val := hv
  obtain ⟨p, p_, -⟩ := ok_of_spec (Usize.add_spec (x := addresses) (y := h) (by omega))
  simp only [d_, h_, p_, bind_ok]
  exact .inr ⟨_, rfl, by dsimp only; omega⟩

end DhcpServerSetup
