import FictionetEngineDhcp.Groups.server_setup_Pool_row
import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Effect.Builder.Checks

/-! # `Pool::row`, the one place proofs read it

`row` is a pool of the settings in the numbers the server compares: its IPv4 subnet as an
address and a mask, and its timers in the seconds a message carries (`row_ok`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpAddress (num)
open DhcpEffect (Says carried_ok)

set_option autoImplicit false

namespace DhcpServerSetup

/-- The row `r` is the pool `p`. -/
structure RowOf (p : server.setup.Pool) (r : server.config.PoolRow) : Prop where
  short : p.network.length.val ≤ 32
  mask : r.mask.val = 2 ^ 32 - 2 ^ (32 - p.network.length.val)
  network : ∃ octets, p.network.address = .V4 octets ∧
    r.network = core.num.U32.from_be_bytes octets &&& r.mask
  server : r.server_address = num p.server_address
  first : r.first = num p.first
  last : r.last = num p.last
  authority : r.authority = p.authority
  renewal : Option.Rel Says p.renewal_time r.renewal_time
  rebinding : Option.Rel Says p.rebinding_time r.rebinding_time

theorem mask_ok {length : U8} {m : U32} (run : server.setup.mask length = ok m) :
    length.val ≤ 32 ∧ m.val = 2 ^ 32 - 2 ^ (32 - length.val) := by
  unfold server.setup.mask at run
  split at run
  · next none_ =>
    obtain rfl := ok_inj run
    simp [none_]
  next some_ =>
  simp only [lift, bind_ok] at run
  obtain ⟨n, less, run⟩ := bind_ok_iff.1 run
  have cast : (UScalar.cast .U32 length).val = length.val :=
    U8.cast_U32_val_eq length
  have sub := UScalar.sub_equiv 32#u32 (UScalar.cast .U32 length)
  rw [less, Result.match.ok] at sub
  have few := sub.1
  have n_ := DhcpEffect.sub_val less
  have some_ : length.val ≠ 0 := fun h => some_ (UScalar.eq_of_val_eq h)
  simp only [cast, UScalar.ofNatCore_val_eq] at few n_
  obtain ⟨z, shifted, value, -⟩ := ok_of_spec
    (U32.ShiftLeft_spec core.num.U32.MAX n (by omega))
  cases ok_inj (run.symm.trans shifted)
  refine ⟨few, ?_⟩
  rw [value, show core.num.U32.MAX.val = 4294967295 from rfl,
    show U32.size = 2 ^ 32 by simp [U32.size, U32.numBits],
    show n.val = 32 - length.val by omega]
  exact (by decide : ∀ k < 32, (4294967295 <<< k) % 2 ^ 32 = 2 ^ 32 - 2 ^ k) (32 - length.val)
    (by omega)

theorem timer_ok {time : Option LeaseTime} {t : Option Duration}
    (run : server.setup.timer time = ok (.Ok t)) : Option.Rel Says time t := by
  unfold server.setup.timer at run
  cases time with
  | none =>
    obtain rfl := by simpa using run
    exact .none
  | some time =>
    obtain ⟨r, carried, run⟩ := bind_ok_iff.1 run
    cases r with
    | Err e => simp at run
    | Ok d =>
      obtain rfl := by simpa using run
      exact .some (carried_ok carried)

private theorem no_ok {T E : Type} {x : Result U32} {f : U32 → E} {r : T} (_ : Unit) :
    (do let most ← x; ok (core.result.Result.Err (f most))) ≠
      ok (core.result.Result.Ok r) := by
  intro run
  obtain ⟨_, -, run⟩ := bind_ok_iff.1 run
  simp at run

/-- The effect lemma of `Pool::row`. -/
theorem row_ok {p : server.setup.Pool} {r : server.config.PoolRow}
    (run : server.setup.Pool.row p = ok (.Ok r)) : RowOf p r := by
  unfold server.setup.Pool.row fictionet_core.addresses.Cidr.impl.address
    fictionet_core.addresses.Cidr.impl.length at run
  simp only [bind_ok, DhcpAddress.to_bits_eq, lift] at run
  cases address : p.network.address with
  | V6 octets => simp [address] at run
  | V4 octets =>
    simp only [address] at run
    obtain ⟨m, mask, run⟩ := bind_ok_iff.1 run
    obtain ⟨t1, renewal, run⟩ := bind_ok_iff.1 run
    cases t1 with
    | Err e => exact absurd run (no_ok ())
    | Ok t1 =>
      obtain ⟨t2, rebinding, run⟩ := bind_ok_iff.1 run
      cases t2 with
      | Err e => exact absurd run (no_ok ())
      | Ok t2 =>
        obtain rfl := by simpa using run
        obtain ⟨short, mask⟩ := mask_ok mask
        exact ⟨short, mask, ⟨octets, address, rfl⟩, rfl, rfl, rfl, rfl, timer_ok renewal,
          timer_ok rebinding⟩

end DhcpServerSetup
