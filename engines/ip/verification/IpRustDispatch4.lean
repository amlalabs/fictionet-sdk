import IpRustDeliver
import IpRustQueries
import IpRustSizes
import IpRustNextHop
import IpRustReceive4

/-! # A whole IPv4 datagram goes to its protocol: the leaves

`set256_has_spec` (a protocol set lookup is the configuration's `bit`, so
`upper4` and `upper6`), `first_local4_mine` (the host's first IPv4 address,
none exactly when it has none) and `spec_dest4_spec` (the engine's specific
destination is one `IpSpec.SpecDest` allows, RFC 1122 3.2.1.3). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

/-- A protocol set lookup reads the configuration's bit for the value. -/
theorem set256_has_spec (s : config.Set256) (v : U8) :
    config.Set256.has s v = ok (bit s v.val) := by
  have hv : v.val < 256 := by scalar_tac
  unfold config.Set256.has
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec (x := v) (y := 6#i32)
    (by decide) (by decide))
  have iu : (UScalar.cast .Usize i).val = v.val / 64 := by
    rw [U8.cast_Usize_val_eq, hiv.1, Nat.shiftRight_eq_div_pow]; rfl
  obtain ⟨w, hw, e⟩ := index_ok s.words (UScalar.cast .Usize i) (by rw [iu]; simp; omega)
  have and63 : (v &&& 63#u8).val = v.val % 64 := by
    rw [UScalar.val_and, show (63#u8).val = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec (UScalar.ShiftRight_spec w (v &&& 63#u8)
    (by rw [and63]; simp; omega))
  rw [and63] at hzv
  simp only [hi, lift, bind_ok, hw, hz]
  congr 1
  have get : s.words.val.getD (v.val / 64) 0#u64 = w := by
    rw [← iu, List.getD_eq_getElem?_getD, e]; rfl
  unfold bit
  rw [get, ← Nat.shiftRight_eq_div_pow, ← hzv]
  have one : (z &&& 1#u64).val = z.val % 2 := by simp [Nat.and_one_is_mod]
  simp only [hv, decide_true, Bool.true_and]
  apply decide_eq_decide.mpr
  constructor
  · intro h; rw [h] at one; simp at one; omega
  · intro h; apply UScalar.eq_of_val_eq; rw [one]; simp; omega

/-- The host's first IPv4 address: a host address, and none only when the
host has no IPv4 address at all. -/
theorem first_local4_mine (c : config.Config) (Q S F H : Usize) (valid : (conf c Q S F H).Valid) :
    ∃ o, engine.Config.first_local4 c = ok o ∧
      (∀ x, o = some x → (conf c Q S F H).local4 (a4 x) = true) ∧
      (o = none → ∀ a, (conf c Q S F H).local4 a = false) := by
  obtain ⟨o, ho, choice⟩ := first_local4_spec c Q S F H valid
  refine ⟨o, ho, fun x e => ?_, fun e a => ?_⟩
  · subst e
    exact choice.2.1
  · subst e
    by_contra loc
    have loc : (conf c Q S F H).local4 a = true := by simpa using loc
    -- An address the configuration lists, so the engine's first one exists.
    have view : ∃ l ∈ listed c.local4, a = a4 l.address := by
      simp only [conf, List.any_eq_true, beq_iff_eq] at loc
      obtain ⟨l, mem, e⟩ := loc
      exact ⟨l, mem, e⟩
    obtain ⟨n, hn, hnv⟩ := count_spec config.Local4.Insts.CoreMarkerCopy c.local4
    have hl := min_len_eq c.local4 n hnv
    unfold engine.Config.first_local4 at ho
    rw [hn, bind_ok] at ho
    by_cases zero : n = 0#usize
    · obtain ⟨l, mem, -⟩ := view
      have em : listed c.local4 = [] := by rw [hl, zero]; simp
      rw [em] at mem
      cases mem
    · simp only [zero, ↓reduceIte] at ho
      obtain ⟨l, hx, -⟩ := index_ok c.local4.items 0#usize (by simp)
      rw [hx, bind_ok] at ho
      simp at ho

/-- RFC 1122 3.2.1.3: the specific destination `spec_dest4` picks is one
`SpecDest` allows (the destination itself, or for a broadcast or multicast
destination the host's first address, none when it has none), and an IPv4
address. -/
theorem spec_dest4_spec {B Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (valid : (conf s.config Q S F H).Valid) (dst : U32) :
    ∃ o, receive.Ip.spec_dest4 inst s dst = ok o ∧
      IpSpec.SpecDest (conf s.config Q S F H) false (a4 dst) (optAddr o) ∧
      ∀ a, o = some a → ∃ x, a = .V4 x := by
  unfold receive.Ip.spec_dest4
  rw [broadcast_to4_spec s.config Q S F H dst, multicast4_spec, bind_ok, bind_ok]
  unfold IpSpec.SpecDest
  cases g : (IpSpec.broadcastTo4 (conf s.config Q S F H) (a4 dst) || IpSpec.multicast4 (a4 dst))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨some (.V4 dst), rfl, by simp [optAddr, addr], fun a e => ⟨dst, ?_⟩⟩
    simp only [Option.some.injEq] at e
    exact e.symm
  · simp only [↓reduceIte]
    obtain ⟨o, ho, mine, none_⟩ := first_local4_mine s.config Q S F H valid
    rw [ho, bind_ok]
    cases o with
    | none =>
      refine ⟨none, rfl, ⟨fun a e => ?_, fun _ a => none_ rfl a⟩, fun a e => ?_⟩
      · simp [optAddr] at e
      · simp at e
    | some x =>
      refine ⟨some (.V4 x), rfl, ⟨fun a e => ?_, fun e => ?_⟩, fun a e => ⟨x, ?_⟩⟩
      · simp only [optAddr, addr, Option.some.injEq] at e
        subst e
        exact mine x rfl
      · simp [optAddr] at e
      · simp only [Option.some.injEq] at e
        exact e.symm

end IpRust

#print axioms IpRust.set256_has_spec
#print axioms IpRust.first_local4_mine
#print axioms IpRust.spec_dest4_spec
