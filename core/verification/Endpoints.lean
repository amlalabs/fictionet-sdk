module

public import FictionetCore
public import EntropySpec
public import Table

@[expose] public section

/-! # Endpoints

Theorems about the Aeneas translation of `core/src/endpoints.rs`: the
endpoint table UDP's bindings and TCP's listeners share, and RFC 6056 port
selection. Each is stated for every input.

`select_port_spec`: the translated `select_port` is the entropy spec's
Algorithm 3 (`EntropySpec.alg3`, RFC 6056 section 3.3.3) on the range, for
any suitability test that is a function of the port.
-/

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_core

namespace EndpointsProofs

open TableProofs (ok_of_spec)

/-- The translated suitability test `inst` at `s` and `key` computes the
function `q` of the port. -/
def PureSuitable {S K : Type} (inst : endpoints.Suitable S K) (s : S) (key : K)
    (q : Nat → Bool) : Prop :=
  ∀ port : U16, inst.suitable s key port = ok (q port.val)

/-- The spec's range of a translated one, when it is ordered. -/
def range (r : endpoints.PortRange) (h : r.low.val ≤ r.high.val) : EntropySpec.PortRange :=
  ⟨r.low.val, r.high.val, h, r.high.hmax⟩

theorem u32_size : U32.size = 2 ^ 32 := U32.size_eq

theorem cast_u16_u32 (x : U16) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have : x.val < 65536 := by scalar_tac
  exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

theorem wrapping_add_u32 (x y : U32) :
    (core.num.U32.wrapping_add x y).val = (x.val + y.val) % 2 ^ 32 := by
  rw [core.num.U32.wrapping_add_val_eq, UScalar.size_UScalarTyU32, u32_size]

/-- One try of the loop, as the spec's `alg3` takes it: the port is
`low + (next + offset) mod 2^32 mod count`, `next` moves on by one, and the
loop ends at a suitable port. -/
theorem select_port_body_spec {S K : Type} (inst : endpoints.Suitable S K) (s : S) (key : K)
    (q : Nat → Bool) (hq : PureSuitable inst s key q) (r : EntropySpec.PortRange)
    (low : U16) (hlow : low.val = r.low) (offset count next left : U32)
    (hcount : count.val = r.count) (hleft : 0 < left.val) :
    ∃ n1 l1 : U32, n1.val = (next.val + 1) % 2 ^ 32 ∧ l1.val = left.val - 1 ∧
      ∃ port : U16, port.val = r.low + (next.val + offset.val) % 2 ^ 32 % r.count ∧
        endpoints.select_port_loop.body inst low offset s key count next left =
          ok (if q port.val then done (some port, n1) else cont (n1, l1)) := by
  have hpos := r.count_pos
  have hle := r.low_le
  have hhi := r.high_lt
  have hg : left > 0#u32 := (UScalar.lt_equiv _ _).mpr (by simp; omega)
  have hcz : count.val ≠ 0 := by omega
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U32.rem_spec (core.num.U32.wrapping_add next offset)
    (y := count) hcz)
  rw [wrapping_add_u32] at hi3v
  have hlt3 : i3.val < r.count := by rw [hi3v, ← hcount]; exact Nat.mod_lt _ (by omega)
  have hcast : (UScalar.cast .U32 low).val = r.low := by rw [cast_u16_u32, hlow]
  have hcnt : r.count = r.high + 1 - r.low := rfl
  obtain ⟨port, hport, hportv⟩ := ok_of_spec (U32.add_spec (x := UScalar.cast .U32 low)
    (y := i3) (by rw [hcast]; scalar_tac))
  obtain ⟨l1, hl1, hl1v⟩ := ok_of_spec (U32.sub_spec (x := left) (y := 1#u32) (by simp; omega))
  have hpv : port.val = r.low + (next.val + offset.val) % 2 ^ 32 % r.count := by
    rw [hportv, hcast, hi3v, hcount]
  have hp16 : (UScalar.cast .U16 port).val = port.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  refine ⟨core.num.U32.wrapping_add next 1#u32, l1, by rw [wrapping_add_u32]; rfl,
    by simp at hl1v; omega, UScalar.cast .U16 port, by rw [hp16, hpv], ?_⟩
  have hs := hq (UScalar.cast .U16 port)
  simp only [endpoints.select_port_loop.body, hg, ↓reduceIte, hi3, hport, hl1, bind_ok, lift,
    hs]
  cases q (UScalar.cast .U16 port).val <;> rfl

/-- The loop: `left` more tries from `next`, each the spec's next try. -/
theorem select_port_loop_spec {S K : Type} (inst : endpoints.Suitable S K) (s : S) (key : K)
    (q : Nat → Bool) (hq : PureSuitable inst s key q) (r : EntropySpec.PortRange)
    (low : U16) (hlow : low.val = r.low) (offset count : U32) (hcount : count.val = r.count) :
    ∀ (k : Nat) (left next : U32), left.val = k →
      ∃ p, endpoints.select_port_loop inst low offset s key count next left = ok p ∧
        p.1.map (·.val) = (EntropySpec.alg3 r q offset.val k next.val).1 ∧
        p.2.val = (EntropySpec.alg3 r q offset.val k next.val).2 := by
  intro k
  induction k with
  | zero =>
    intro left next hk
    have hz : ¬ left > 0#u32 := by
      intro hg; have := (UScalar.lt_equiv _ _).mp hg; simp at this; omega
    refine ⟨(none, next), ?_, by simp [EntropySpec.alg3], by simp [EntropySpec.alg3]⟩
    unfold endpoints.select_port_loop
    rw [loop]
    simp [endpoints.select_port_loop.body, hz]
  | succ n ih =>
    intro left next hk
    obtain ⟨n1, l1, hn1, hl1, port, hport, hbody⟩ :=
      select_port_body_spec inst s key q hq r low hlow offset count next left hcount (by omega)
    obtain ⟨p, hp, hp1, hp2⟩ := ih l1 n1 (by omega)
    have hstep : EntropySpec.alg3 r q offset.val (n + 1) next.val =
        (if q (r.low + (next.val + offset.val) % 2 ^ 32 % r.count) then
          (some (r.low + (next.val + offset.val) % 2 ^ 32 % r.count), (next.val + 1) % 2 ^ 32)
        else EntropySpec.alg3 r q offset.val n ((next.val + 1) % 2 ^ 32)) := by
      simp only [EntropySpec.alg3]
    rw [hstep, ← hport]
    unfold endpoints.select_port_loop
    rw [loop]
    simp only [hbody, bind_ok]
    cases hqv : q port.val with
    | true => exact ⟨(some port, n1), by simp, by simp, by simp [hn1]⟩
    | false =>
      refine ⟨p, ?_, by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hp1, hn1],
        by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hp2, hn1]⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hp

/-- RFC 6056 section 3.3.3: `select_port` on an ordered range is Algorithm
3 with `count` tries from `next`. -/
theorem select_port_spec {S K : Type} (inst : endpoints.Suitable S K) (s : S) (key : K)
    (q : Nat → Bool) (hq : PureSuitable inst s key q) (r : endpoints.PortRange)
    (ordered : r.low.val ≤ r.high.val) (offset next : U32) :
    ∃ p, endpoints.select_port inst r offset next s key = ok p ∧
      p.1.map (·.val) = (EntropySpec.alg3 (range r ordered) q offset.val
        (range r ordered).count next.val).1 ∧
      p.2.val = (EntropySpec.alg3 (range r ordered) q offset.val
        (range r ordered).count next.val).2 := by
  have hn : ¬ r.low > r.high := by
    intro h; have := (UScalar.lt_equiv _ _).mp h; omega
  have hhi := r.high.hmax
  have hh := cast_u16_u32 r.high
  have hl := cast_u16_u32 r.low
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (U32.sub_spec (x := UScalar.cast .U32 r.high)
    (y := UScalar.cast .U32 r.low) (by rw [hh, hl]; exact ordered))
  have h16 : r.high.val < 65536 := by scalar_tac
  have hfit : d.val + (1#u32).val ≤ U32.max := by
    have hd1 := hdv.1
    rw [hh, hl] at hd1
    have : U32.max = 4294967295 := by scalar_tac
    simp only [this, hd1]
    have : (1#u32).val = 1 := rfl
    omega
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (U32.add_spec (x := d) (y := 1#u32) hfit)
  have hcount : c.val = (range r ordered).count := by
    rw [hcv, hdv.1, hh, hl]
    simp [range, EntropySpec.PortRange.count]
    omega
  obtain ⟨p, hp, h1, h2⟩ := select_port_loop_spec inst s key q hq (range r ordered) r.low rfl
    offset c hcount _ c next rfl
  refine ⟨p, ?_, by rw [h1, hcount], by rw [h2, hcount]⟩
  simp only [endpoints.select_port, hn, ↓reduceIte, lift, hd, hc, bind_ok]
  exact hp

#print axioms select_port_spec

end EndpointsProofs
