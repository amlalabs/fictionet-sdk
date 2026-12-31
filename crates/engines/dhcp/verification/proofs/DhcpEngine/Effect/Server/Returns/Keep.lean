import DhcpEngine.Effect.Returns.Copy
import DhcpEngine.Effect.Returns.Waits
import DhcpEngine.Effect.Server.Returns.Layout
import DhcpEngine.Effect.Server.Setup.Keep

/-! # `Settings::keep` returns on tables of the right lengths

The table of octets is as long as all lists together (`valueBytes`), so each write fits. A pool
whose prefix is one of an IPv4 address has a mask. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpReturns (Copies copies_ok write_returns carried_returns most_returns)

set_option autoImplicit false

namespace DhcpServerSetup

/-- `row` keeps a row in as many octets as `bytes` says. -/
def Takes {T K : Type} (row : server.setup.Row T K) (bytes : T → Nat) : Prop :=
  ∀ (t : T) (v : Slice U8) (at_ : Usize), at_.val + bytes t ≤ v.val.length →
    Copies v (at_.val + bytes t) (row.keep t v at_)

theorem param_takes : Takes
    server.setup.Param.Insts.Fictionet_engine_dhcpServerSetupRowParamRow paramBytes := by
  intro t v at_ room
  obtain ⟨one, run, next_, size⟩ := write_returns t.value v at_ room
  simp only [server.setup.Param.Insts.Fictionet_engine_dhcpServerSetupRowParamRow.keep, run,
    bind_ok, uncurry_apply_pair]
  exact copies_ok next_ size

theorem subnet_takes : Takes
    server.setup.SubnetParam.Insts.Fictionet_engine_dhcpServerSetupRowSubnetParamRow
    subnetBytes := by
  intro t v at_ room
  obtain ⟨one, run, next_, size⟩ := write_returns t.value v at_ room
  simp only [server.setup.SubnetParam.Insts.Fictionet_engine_dhcpServerSetupRowSubnetParamRow.keep,
    run, bind_ok, uncurry_apply_pair]
  exact copies_ok next_ size

/-- Two writes, one after the other. -/
private theorem both_return {R : Type} (x y v : Slice U8) (at_ : Usize)
    (row : server.config.Span → server.config.Span → R)
    (room : at_.val + (x.val.length + y.val.length) ≤ v.val.length) :
    Copies v (at_.val + (x.val.length + y.val.length)) (do
      let ((s, n), w) ← setup.write x v at_
      let ((t, m), z) ← setup.write y w n
      ok ((row s t, m), z)) := by
  obtain ⟨one, first, next1, size1⟩ := write_returns x v at_ (by omega)
  obtain ⟨two, second, next2, size2⟩ := write_returns y one.bytes one.next (by omega)
  simp only [first, second, bind_ok, uncurry_apply_pair]
  exact copies_ok (by omega) (size2.trans size1)

theorem class_takes : Takes
    server.setup.ClassParam.Insts.Fictionet_engine_dhcpServerSetupRowClassParamRow classBytes :=
  fun _ v at_ room => both_return _ _ v at_ _ room

theorem client_takes : Takes
    server.setup.ClientParam.Insts.Fictionet_engine_dhcpServerSetupRowClientParamRow
    clientBytes := by
  rintro ⟨pool, client, code, value⟩ v at_ room
  rcases client with x | ⟨address⟩ | ⟨kind, address⟩
  · exact both_return _ _ v at_ _ room
  · have := both_return address.to_slice value v at_ (fun s t =>
      (⟨pool, ⟨.Hardware, 1#u8, s⟩, code, t⟩ : server.config.ClientParamRow))
    simp only [Array.val_to_slice] at this
    simp only [
      server.setup.ClientParam.Insts.Fictionet_engine_dhcpServerSetupRowClientParamRow.keep,
      lift, bind_ok]
    exact this room
  · exact both_return _ _ v at_ _ room

/-- A list kept in a table of as many rows, with room for its octets. -/
theorem keep_each_returns {T K : Type} {row : server.setup.Row T K} {bytes : T → Nat}
    (takes : Takes row bytes) {list : Slice T} {rows : Slice K} {v : Slice U8} {at_ : Usize}
    (size : rows.val.length = list.val.length)
    (room : at_.val + (list.val.map bytes).sum ≤ v.val.length) :
    ∃ next out w, server.setup.keep_each row list rows v at_ = ok (next, out, w) ∧
      next.val = at_.val + (list.val.map bytes).sum ∧ w.val.length = v.val.length := by
  have loop := loop_returns list.property
    (fun i (s : Slice K × Slice U8 × Usize) => s.1.val.length = list.val.length ∧
      s.2.1.val.length = v.val.length ∧
      s.2.2.val + ((list.val.drop i).map bytes).sum = at_.val + (list.val.map bytes).sum)
    (P := fun (r : Usize × Slice K × Slice U8) =>
      r.1.val = at_.val + (list.val.map bytes).sum ∧ r.2.2.val.length = v.val.length)
    (fun i s => server.setup.keep_each_loop row list s.1 s.2.1 s.2.2 i) ?_ ?_
    (i := 0#usize) (s := (rows, v, at_)) (Nat.zero_le _) ⟨size, rfl, by simp⟩
  · obtain ⟨⟨next, out, w⟩, run, is_⟩ := loop
    exact ⟨next, out, w, run, is_⟩
  · rintro i z ⟨rows, v', at_'⟩ inside next_ ⟨size, size', left⟩
    dsimp only at size size' left
    rw [List.drop_eq_getElem_cons inside, List.map_cons, List.sum_cons] at left
    obtain ⟨one, keep, next1, size1⟩ := takes list.val[i.val] v' at_' (by omega)
    obtain ⟨old, read, -⟩ := ok_of_spec (Slice.index_usize_spec rows i (by scalar_tac))
    refine .inr ⟨(rows.set i one.value, one.bytes, one.next), ?_, by simpa using size,
      size1.trans size', ?_⟩
    · dsimp only
      rw [server.setup.keep_each_loop]
      have open_ : Slice.index_mut_usize rows i = ok (old, rows.set i) := by
        simp [Slice.index_mut_usize, read]
      have put : Slice.update (rows.set i old) i one.value = ok (rows.set i one.value) := by
        obtain ⟨w, put, same⟩ := ok_of_spec (Slice.update_spec (rows.set i old) i one.value
          (by scalar_tac))
        rw [put, same]
        exact congrArg ok ((Slice.eq_iff _ _).2 (by simp))
      simp only [(len_lt list i).2 inside, ↓reduceIte, index_ok list i inside, bind_ok, keep,
        uncurry_apply_pair, open_, put, next_]
    · dsimp only
      omega
  · rintro i ⟨rows, v', at_'⟩ done ⟨-, size', left⟩
    dsimp only at size' left ⊢
    rw [server.setup.keep_each_loop, ite_eq_right (by rw [len_lt]; omega)]
    refine ⟨_, rfl, ?_, size'⟩
    rw [List.drop_length] at left
    simpa using left

theorem mask_returns {length : U8} (few : length.val ≤ 32) :
    ∃ m, server.setup.mask length = ok m := by
  unfold server.setup.mask
  split
  · exact ⟨_, rfl⟩
  next some_ =>
  have some_ : length.val ≠ 0 := fun h => some_ (UScalar.eq_of_val_eq h)
  simp only [lift, bind_ok]
  have cast : (UScalar.cast .U32 length).val = length.val := U8.cast_U32_val_eq length
  obtain ⟨n, less, n_, -⟩ := ok_of_spec
    (U32.sub_spec (x := 32#u32) (y := UScalar.cast .U32 length) (by rw [cast]; exact few))
  replace n_ : n.val = 32 - length.val := by rw [n_, cast]; rfl
  obtain ⟨z, shifted, -⟩ := ok_of_spec
    (U32.ShiftLeft_spec core.num.U32.MAX n (by rw [n_]; omega))
  exact ⟨z, by rw [less, bind_ok, shifted]⟩

private theorem timer_returns (time : Option LeaseTime) :
    ∃ r, server.setup.timer time = ok r := by
  cases time with
  | none => exact ⟨_, rfl⟩
  | some time =>
    obtain ⟨r, carried⟩ := carried_returns time
    simp only [server.setup.timer, carried, bind_ok]
    split <;> exact ⟨_, rfl⟩

private theorem row_returns (p : server.setup.Pool)
    (few : ∀ octets, p.network.address = .V4 octets → p.network.length.val ≤ 32) :
    ∃ r, server.setup.Pool.row p = ok r := by
  simp only [server.setup.Pool.row, fictionet_core.addresses.Cidr.impl.address,
    fictionet_core.addresses.Cidr.impl.length, bind_ok]
  split
  · next network is_ =>
    obtain ⟨mask, mask_⟩ := mask_returns (few _ is_)
    obtain ⟨one, first⟩ := timer_returns p.renewal_time
    obtain ⟨two, second⟩ := timer_returns p.rebinding_time
    obtain ⟨most, longest⟩ := most_returns
    simp only [mask_, first, second, longest, bind_ok, lift, DhcpAddress.to_bits_eq]
    repeat' split
    all_goals exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem keep_pools_returns {pools : Slice server.setup.Pool}
    (few : ∀ p ∈ pools.val, ∀ octets, p.network.address = .V4 octets → p.network.length.val ≤ 32)
    {rows : Slice server.config.PoolRow} (size : rows.val.length = pools.val.length) :
    ∃ r, server.setup.keep_pools pools rows = ok r ∧ r.1 ≠ .Err .Allocation := by
  refine loop_returns pools.property (fun _ (s : Slice _) => s.val.length = pools.val.length)
    (fun i s => server.setup.keep_pools_loop pools s i) ?_ ?_ (Nat.zero_le _) size
  · intro i z s inside next_ size
    obtain ⟨r, row⟩ := row_returns pools.val[i.val] (few _ (List.getElem_mem inside))
    rw [server.setup.keep_pools_loop]
    simp only [(len_lt pools i).2 inside, ↓reduceIte, index_ok pools i inside, bind_ok, row]
    cases r with
    | Err e => exact .inl ⟨_, rfl, by simp⟩
    | Ok r =>
      obtain ⟨w, put, same⟩ := ok_of_spec (Slice.update_spec s i r (by scalar_tac))
      simp only [put, next_, bind_ok]
      exact .inr ⟨w, rfl, by rw [same]; simpa using size⟩
  · intro i s done _
    rw [server.setup.keep_pools_loop, ite_eq_right (by rw [len_lt]; omega)]
    exact ⟨_, rfl, by simp⟩

/-- `keep` returns on tables as long as the lists, and does not blame the allocator. -/
theorem keep_returns {s : server.setup.Settings}
    (few : ∀ p ∈ s.pools.val, ∀ octets, p.network.address = .V4 octets →
      p.network.length.val ≤ 32)
    {pools : Slice server.config.PoolRow} {values : Slice U8}
    {explicit : Slice server.config.ParamRow} {clients : Slice server.config.ClientParamRow}
    {classes : Slice server.config.ClassParamRow} {subnets : Slice server.config.SubnetParamRow}
    (pools_ : pools.val.length = s.pools.val.length) (values_ : values.val.length = valueBytes s)
    (explicit_ : explicit.val.length = s.parameters.val.length)
    (clients_ : clients.val.length = s.client_parameters.val.length)
    (classes_ : classes.val.length = s.class_parameters.val.length)
    (subnets_ : subnets.val.length = s.subnet_parameters.val.length) :
    ∃ r, server.setup.Settings.keep s pools values explicit clients classes subnets = ok r ∧
      r.1 ≠ .Err .Allocation := by
  obtain ⟨⟨r, p⟩, first, other⟩ := keep_pools_returns few pools_
  cases r with
  | Err e =>
    simp only [server.setup.Settings.keep, first, bind_ok, uncurry_apply_pair,
      Library.result_branch_err, Library.result_residual_same]
    exact ⟨_, rfl, by simpa using other⟩
  | Ok u =>
  unfold valueBytes at values_
  obtain ⟨one, w1, n1, l1⟩ := write_returns s.server_name values 0#usize (by simp; omega)
  replace n1 : one.next.val = s.server_name.val.length := by simpa using n1
  obtain ⟨two, w2, n2, l2⟩ := write_returns s.boot_file one.bytes one.next (by omega)
  obtain ⟨a3, _, v3, w3, n3, l3⟩ := keep_each_returns param_takes (list := s.parameters)
    (v := two.bytes) (at_ := two.next) explicit_ (by omega)
  obtain ⟨a4, _, v4, w4, n4, l4⟩ := keep_each_returns client_takes (list := s.client_parameters)
    (v := v3) (at_ := a3) clients_ (by omega)
  obtain ⟨a5, _, v5, w5, n5, l5⟩ := keep_each_returns class_takes (list := s.class_parameters)
    (v := v4) (at_ := a4) classes_ (by omega)
  obtain ⟨a6, _, v6, w6, -, -⟩ := keep_each_returns subnet_takes (list := s.subnet_parameters)
    (v := v5) (at_ := a5) subnets_ (by omega)
  simp only [server.setup.Settings.keep, first, bind_ok, uncurry_apply_pair,
    Library.result_branch_ok, w1, w2, w3, w4, w5, w6]
  exact ⟨_, rfl, by simp⟩

end DhcpServerSetup
