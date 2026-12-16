import StackProofs.Top.Glue.PollStandardStackCopy
import StackProofs.Top.Glue.PollReceivePrepBootstrap

/-! # The configuration generation moves with the IPv6 change count

`Stack.copied` computes `config_gen` from the copied sources, sizes,
gateways, address lists and the IPv6 change count `generation`, which enters
rotated left by seven bits. Bit 7 of the result is therefore bit 0 of the
change count XOR bits the other inputs fix, so two runs that agree on
everything else and whose change counts differ by one give different
generations. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- The gateway part of `Stack.copied`'s generation mix. -/
def routedGatewayMix (gw4 : U32) (gw6 : U128) : Result U64 := do
  let g ← lift (core.convert.num.FromU64U32.from gw4)
  let i ← rotl64 g 11#u32
  let i1 ← lift (UScalar.cast .U64 gw6)
  let i2 ← rotl64 i1 23#u32
  let i3 ← lift (i ^^^ i2)
  let i4 ← gw6 >>> 64#i32
  let i5 ← lift (UScalar.cast .U64 i4)
  let i6 ← rotl64 i5 41#u32
  lift (i3 ^^^ i6)

/-- The generation `Stack.copied` writes, in terms of the copied fields. -/
theorem routed_copied_config_gen {R MB : Usize} (t t' : Stack R MB) (run : Stack.copied t = ok t') :
    ∃ base K r h : U64,
      config_gen_hash t'.sources.1 t'.sources.2 t'.sizes.1 t'.sizes.2 = ok base ∧
      routedGatewayMix t.ip.host.config.gateway4 t.ip.host.config.gateway6 = ok K ∧
      rotl64 t'.generation 7#u32 = ok r ∧ addresses_hash t'.addresses = ok h ∧
      t'.config_gen = ((base ^^^ ((K ^^^ r) ^^^ h)) ||| 1#u64) &&& ~~~9223372036854775808#u64 := by
  unfold Stack.copied at run
  obtain ⟨c, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨p, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨a, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨s4, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨b, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨s6, _, run⟩ := Library.bind_ok_inv run
  rcases p with ⟨v4, v6⟩
  obtain ⟨base, baseRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨g, gRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨i, iRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨i1, i1Run, run⟩ := Library.bind_ok_inv run
  obtain ⟨i2, i2Run, run⟩ := Library.bind_ok_inv run
  obtain ⟨i3, i3Run, run⟩ := Library.bind_ok_inv run
  obtain ⟨i4, i4Run, run⟩ := Library.bind_ok_inv run
  obtain ⟨i5, i5Run, run⟩ := Library.bind_ok_inv run
  obtain ⟨i6, i6Run, run⟩ := Library.bind_ok_inv run
  obtain ⟨i7, i7Run, run⟩ := Library.bind_ok_inv run
  obtain ⟨i8, i8Run, run⟩ := Library.bind_ok_inv run
  obtain ⟨i9, i9Run, run⟩ := Library.bind_ok_inv run
  obtain ⟨i10, i10Run, run⟩ := Library.bind_ok_inv run
  obtain ⟨extra, extraRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨i11, i11Run, run⟩ := Library.bind_ok_inv run
  obtain ⟨i12, i12Run, run⟩ := Library.bind_ok_inv run
  obtain ⟨i13, i13Run, run⟩ := Library.bind_ok_inv run
  obtain ⟨i14, i14Run, run⟩ := Library.bind_ok_inv run
  obtain ⟨i15, i15Run, run⟩ := Library.bind_ok_inv run
  have out := Library.ok_inj run
  subst out
  rw [aux_gen_bit_ok] at i13Run
  obtain rfl := Library.ok_inj i13Run
  obtain rfl := Library.ok_inj i3Run
  obtain rfl := Library.ok_inj i7Run
  obtain rfl := Library.ok_inj i9Run
  obtain rfl := Library.ok_inj extraRun
  obtain rfl := Library.ok_inj i11Run
  obtain rfl := Library.ok_inj i12Run
  obtain rfl := Library.ok_inj i14Run
  obtain rfl := Library.ok_inj i15Run
  refine ⟨base, _, i8, i10, baseRun, ?_, i8Run, i10Run, rfl⟩
  unfold routedGatewayMix
  rw [gRun, Std.bind_ok, iRun, Std.bind_ok, i1Run, Std.bind_ok, i2Run, Std.bind_ok]
  simp only [lift, Std.bind_ok]
  rw [i4Run, Std.bind_ok]
  simp only [lift] at i5Run
  obtain rfl := Library.ok_inj i5Run
  rw [i6Run, Std.bind_ok]

/-- Rotating left by seven bits moves bit 0 to bit 7. -/
theorem routed_rotl7_bit (x r : U64) (run : rotl64 x 7#u32 = ok r) : r.bv.getLsbD 7 = x.bv.getLsbD 0 := by
  unfold rotl64 at run
  obtain ⟨i, left, _, leftBv⟩ := Library.ok_of_spec (U64.ShiftLeft_spec x 7#u32 (by decide))
  obtain ⟨d, sub, subVal⟩ := Library.ok_of_spec (U32.sub_spec (x := 64#u32) (y := 7#u32) (by decide))
  have d57 : d = 57#u32 := UScalar.eq_of_val_eq (by rw [subVal.1]; rfl)
  subst d57
  obtain ⟨j, right, _, rightBv⟩ := Library.ok_of_spec (U64.ShiftRight_spec x 57#u32 (by decide))
  rw [left, Std.bind_ok, sub, Std.bind_ok, right, Std.bind_ok] at run
  obtain rfl := Library.ok_inj run
  change (i.bv ||| j.bv).getLsbD 7 = _
  rw [leftBv, rightBv]
  simp

/-- Adding one flips bit 0. -/
theorem routed_wrapping_add_one_bit (c : U64) :
    (core.num.U64.wrapping_add c 1#u64).bv.getLsbD 0 = !c.bv.getLsbD 0 := by
  rw [core.num.U64.wrapping_add_bv_eq]
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, BitVec.toNat_add]
  simp only [Nat.testBit_zero]
  have one : (1#u64 : U64).bv.toNat = 1 := rfl
  rw [one]
  have even : 2 ∣ 2 ^ 64 := ⟨2 ^ 63, by norm_num⟩
  rw [Nat.mod_mod_of_dvd _ even]
  simp [Nat.add_mod]
  omega

/-- Two copied generations whose inputs agree except for a rotated change
count with a different bit 7 differ. -/
theorem routed_config_gen_ne (base K h a b : U64) (bit : a.bv.getLsbD 7 ≠ b.bv.getLsbD 7) :
    ((base ^^^ ((K ^^^ a) ^^^ h)) ||| 1#u64) &&& ~~~9223372036854775808#u64 ≠
      ((base ^^^ ((K ^^^ b) ^^^ h)) ||| 1#u64) &&& ~~~9223372036854775808#u64 := by
  intro same
  have seventh := congrArg (fun v : U64 => v.bv.getLsbD 7) same
  change (((base.bv ^^^ ((K.bv ^^^ a.bv) ^^^ h.bv)) ||| 1#64) &&& ~~~9223372036854775808#64).getLsbD 7 =
    (((base.bv ^^^ ((K.bv ^^^ b.bv) ^^^ h.bv)) ||| 1#64) &&& ~~~9223372036854775808#64).getLsbD 7 at seventh
  simp at seventh
  exact bit seventh

/-- Two `Stack.copied` runs with the same copied sources, sizes, gateways and
address lists, whose change counts differ by one, give different
generations. -/
theorem routed_copied_generation_moves {R MB : Usize} (t t' u u' : Stack R MB)
    (first : Stack.copied t = ok t') (second : Stack.copied u = ok u')
    (sources : u'.sources = t'.sources) (sizes : u'.sizes = t'.sizes) (addresses : u'.addresses = t'.addresses)
    (gateway4 : u.ip.host.config.gateway4 = t.ip.host.config.gateway4)
    (gateway6 : u.ip.host.config.gateway6 = t.ip.host.config.gateway6)
    (count : u'.generation = core.num.U64.wrapping_add t'.generation 1#u64) :
    u'.config_gen ≠ t'.config_gen := by
  obtain ⟨base, K, r, h, baseRun, kRun, rRun, hRun, gen⟩ := routed_copied_config_gen t t' first
  obtain ⟨base', K', r', h', baseRun', kRun', rRun', hRun', gen'⟩ := routed_copied_config_gen u u' second
  rw [sources, sizes, baseRun] at baseRun'
  rw [gateway4, gateway6, kRun] at kRun'
  rw [addresses, hRun] at hRun'
  obtain rfl := Library.ok_inj baseRun'
  obtain rfl := Library.ok_inj kRun'
  obtain rfl := Library.ok_inj hRun'
  have bits : r'.bv.getLsbD 7 ≠ r.bv.getLsbD 7 := by
    rw [routed_rotl7_bit _ _ rRun', routed_rotl7_bit _ _ rRun, count, routed_wrapping_add_one_bit]
    cases t'.generation.bv.getLsbD 0 <;> simp
  rw [gen, gen']
  exact routed_config_gen_ne base K h r' r bits

#print axioms routed_copied_generation_moves

end StackGlue.Poll
