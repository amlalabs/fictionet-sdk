import FictionetEngineDhcp.Groups.server_builder_Builder_layout
import Library
import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Effect.Builder.Write
import DhcpEngine.Effect.Server.Request.JoinedBytes

/-! # `Builder::layout`, the one place proofs read it

`layout` answers how long each table of the server must be. `layout_ok` says so of the tables
whose length counts something other than the rows of a list: a declined row and a place for each
address that the pools lease (`leasedCount`), and more. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerSetup

/-- How many addresses the pools lease, pool by pool, at most 2^32. -/
def leasedCount (pools : List server.setup.Pool) : Nat :=
  min ((pools.map (fun p => (num p.last).val + 1 - (num p.first).val)).sum) (2 ^ 32)

theorem ADDRESSES_val : server.setup.ADDRESSES.val = 2 ^ 32 := by
  simp [server.setup.ADDRESSES]

/-- One pool's addresses added to `total`. -/
private theorem add_pool {first last : U32} {total total1 : U64}
    (run : (if first ≤ last then do
          let i2 ← last - first
          let i3 ← lift (UScalar.cast .U64 i2)
          let i4 ← i3 + 1#u64
          total + i4
        else ok total) = ok total1) :
    total1.val = total.val + (last.val + 1 - first.val) := by
  split at run
  · next order =>
    have order : first.val ≤ last.val := order
    obtain ⟨d, sub, run⟩ := bind_ok_iff.1 run
    simp only [lift, bind_ok] at run
    obtain ⟨e, one, run⟩ := bind_ok_iff.1 run
    have sub := DhcpEffect.sub_val sub
    have one := DhcpEffect.add_val one
    have run := DhcpEffect.add_val run
    rw [U32.cast_U64_val_eq] at one
    simp only [UScalar.ofNatCore_val_eq] at one
    omega
  · next order =>
    have order : ¬ first.val ≤ last.val := order
    rw [ok_inj run]
    omega

private theorem pool_addresses_loop_ok (pools : Slice server.setup.Pool) (n : Nat) :
    ∀ {total r : U64} {i : Usize}, pools.val.length - i.val = n → total.val < 2 ^ 32 →
      server.setup.pool_addresses_loop pools total i = ok r →
      r.val = min (total.val + ((pools.val.drop i.val).map
        (fun p => (num p.last).val + 1 - (num p.first).val)).sum) (2 ^ 32) := by
  induction n with
  | zero =>
    intro total r i size few run
    rw [server.setup.pool_addresses_loop, ite_eq_right (by rw [len_lt]; omega)] at run
    rw [← ok_inj run, List.drop_eq_nil_of_le (by omega)]
    simp
    omega
  | succ n ih =>
    intro total r i size few run
    have hi : i.val < pools.val.length := by omega
    rw [server.setup.pool_addresses_loop, ite_eq_left ((len_lt pools i).2 hi),
      index_ok pools i hi, bind_ok] at run
    simp only [DhcpAddress.to_bits_eq, bind_ok] at run
    obtain ⟨total1, add, run⟩ := bind_ok_iff.1 run
    have add := add_pool add
    rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons]
    split at run
    · next all =>
      have all : server.setup.ADDRESSES.val ≤ total1.val := all
      rw [← ok_inj run, ADDRESSES_val]
      rw [ADDRESSES_val] at all
      omega
    · next left =>
      have left : ¬ server.setup.ADDRESSES.val ≤ total1.val := left
      rw [ADDRESSES_val] at left
      obtain ⟨j, step, run⟩ := bind_ok_iff.1 run
      obtain ⟨_, step', next_⟩ := next i (by have := pools.property; omega)
      cases ok_inj (step.symm.trans step')
      rw [ih (by omega) (by omega) run, next_, add, Nat.add_assoc]

/-- The effect lemma of `setup::pool_addresses`. -/
theorem pool_addresses_ok {pools : Slice server.setup.Pool} {n : U64}
    (run : server.setup.pool_addresses pools = ok n) : n.val = leasedCount pools.val := by
  rw [pool_addresses_loop_ok pools _ rfl (by simp) run]
  simp [leasedCount]

/-- A count of addresses that fits in a `usize`, and one that doesn't. -/
theorem usize_cast (n : U64) : if (UScalar.cast .U64 core.num.Usize.MAX) < n then Usize.max < n.val
    else (UScalar.cast .Usize n).val = n.val := by
  have most : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
  have same : (UScalar.cast .U64 core.num.Usize.MAX).val = Usize.max := by
    rw [UScalar.cast_val_eq, most, Nat.mod_eq_of_lt]
    rcases System.Platform.numBits_eq with h | h <;>
      simp [UScalarTy.numBits, Usize.max, Usize.numBits, h]
  split
  · next large =>
    have large : (UScalar.cast .U64 core.num.Usize.MAX).val < n.val := large
    omega
  · next small =>
    have small : ¬ (UScalar.cast .U64 core.num.Usize.MAX).val < n.val := small
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    have := core.num.Usize.MAX.hBounds
    omega

/-- How long the tables are that `layout` answers with. -/
structure LayoutOf {A : Type} (b : server.builder.Builder A) (l : server.builder.Layout) :
    Prop where
  bindings : l.bindings = b.limits.leases
  offers : l.offers = b.limits.offers
  declined : l.declined.val = leasedCount b.settings.pools.val + b.limits.declined.val
  places : l.places.val =
    leasedCount b.settings.pools.val + 2 * b.settings.pools.val.length
  joined : l.joined.val = 196521
  pools : l.pools.val = b.settings.pools.val.length
  parameters : l.parameters.val = b.settings.parameters.val.length
  client_parameters : l.client_parameters.val = b.settings.client_parameters.val.length
  class_parameters : l.class_parameters.val = b.settings.class_parameters.val.length
  subnet_parameters : l.subnet_parameters.val = b.settings.subnet_parameters.val.length

/-- The effect lemma of `Builder::layout`. -/
theorem layout_ok {A : Type} {b : server.builder.Builder A} {l : server.builder.Layout}
    (run : server.builder.Builder.layout b = ok (.Ok l)) : LayoutOf b l := by
  unfold server.builder.Builder.layout at run
  obtain ⟨n, count, run⟩ := bind_ok_iff.1 run
  simp only [lift, bind_ok] at run
  split at run
  · simp at run
  next small =>
  obtain ⟨most, -, run⟩ := bind_ok_iff.1 run
  split at run
  · simp at run
  obtain ⟨half, -, run⟩ := bind_ok_iff.1 run
  split at run
  · simp at run
  obtain ⟨values, -, run⟩ := bind_ok_iff.1 run
  split at run
  · simp at run
  obtain ⟨declined, declined_, run⟩ := bind_ok_iff.1 run
  obtain ⟨heads, heads_, run⟩ := bind_ok_iff.1 run
  obtain ⟨places, places_, run⟩ := bind_ok_iff.1 run
  obtain rfl := by simpa using run
  have size : (UScalar.cast .Usize n).val = leasedCount b.settings.pools.val := by
    have fits := usize_cast n
    rw [ite_eq_right small] at fits
    rw [← pool_addresses_ok count, fits]
  have heads_ : heads.val = 2 * b.settings.pools.val.length := by
    obtain ⟨_, heads', value⟩ := ok_of_spec (UScalar.mul_spec (x := 2#usize)
      (y := b.settings.pools.len) (by
        have := UScalar.mul_equiv 2#usize b.settings.pools.len
        have run : (2#usize).mul b.settings.pools.len = ok heads := heads_
        rw [run, Result.match.ok] at this
        exact this.1))
    cases ok_inj (heads_.symm.trans heads')
    simpa using value
  exact {
    bindings := rfl
    offers := rfl
    declined := by rw [← size]; exact DhcpEffect.add_val declined_
    places := by rw [← size, ← heads_]; exact DhcpEffect.add_val places_
    joined := JOINED_BYTES_val
    pools := Slice.len_val _
    parameters := Slice.len_val _
    client_parameters := Slice.len_val _
    class_parameters := Slice.len_val _
    subnet_parameters := Slice.len_val _ }

end DhcpServerSetup
