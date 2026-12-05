module

public import FictionetCore
public import EntropySpec
public import Table
public import AddressOctets

@[expose] public section

/-! # Endpoints

Theorems about the Aeneas translation of `base/core/src/endpoints.rs`: the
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

open endpoints

instance : DecidableEq fictionet_core.addresses.Address := fun a b => by
  cases a <;> cases b <;> simp only [fictionet_core.addresses.Address.V4.injEq,
    fictionet_core.addresses.Address.V6.injEq, reduceCtorEq] <;> infer_instance

instance : DecidableEq Binding := fun a b =>
  decidable_of_iff (a.address = b.address ∧ a.port = b.port) (by
    cases a; cases b; simp)

def isV4 : fictionet_core.addresses.Address → Bool
  | .V4 _ => true
  | .V6 _ => false

/-- A multicast or limited-broadcast address, read on the number its octets
spell: IPv4 class D and 255.255.255.255, IPv6 `ff00::/8`. -/
def isGroup : fictionet_core.addresses.Address → Bool
  | .V4 a => decide ((core.num.U32.from_be_bytes a).val / 2 ^ 28 = 14 ∨
      (core.num.U32.from_be_bytes a).val = 2 ^ 32 - 1)
  | .V6 a => decide ((core.num.U128.from_be_bytes a).val / 2 ^ 120 = 255)

def overlap (a b : Binding) : Bool :=
  decide (a.port = b.port) &&
    (a.address.isNone || b.address.isNone || decide (a.address = b.address))

theorem is_v4_spec (a : fictionet_core.addresses.Address) : Address.is_v4 a = ok (isV4 a) := by
  cases a <;> rfl

theorem same_spec (a b : fictionet_core.addresses.Address) : Address.same a b = ok (decide (a = b)) := by
  cases a with
  | V4 x =>
    cases b with
    | V4 y =>
      simp only [Address.same, lift, bind_ok, fictionet_core.addresses.Address.V4.injEq]
      congr 1
      exact decide_eq_decide.mpr
        ⟨AddressOctets.u32_from_be_bytes_inj x y, fun h => congrArg _ h⟩
    | V6 _ => simp [Address.same]
  | V6 x =>
    cases b with
    | V4 _ => simp [Address.same]
    | V6 y =>
      simp only [Address.same, lift, bind_ok, fictionet_core.addresses.Address.V6.injEq]
      congr 1
      exact decide_eq_decide.mpr
        ⟨AddressOctets.u128_from_be_bytes_inj x y, fun h => congrArg _ h⟩

theorem shr_val {ty} (x : UScalar ty) (k : I32) (h0 : 0 ≤ k.val) (h1 : k.val < ty.numBits) :
    ∃ z, (x >>> k) = ok z ∧ z.val = x.val / 2 ^ k.toNat := by
  obtain ⟨z, hz, hzv, _⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec x k h0 h1)
  exact ⟨z, hz, by rw [hzv, Nat.shiftRight_eq_div_pow]⟩

theorem is_group_spec (a : fictionet_core.addresses.Address) : Address.is_group a = ok (isGroup a) := by
  cases a with
  | V4 o =>
    simp only [Address.is_group, lift, bind_ok, isGroup]
    generalize core.num.U32.from_be_bytes o = x
    obtain ⟨z, hz, hzv⟩ := shr_val x 28#i32 (by decide) (by decide)
    change z.val = x.val / 2 ^ 28 at hzv
    have he : (z = 14#u32) ↔ x.val / 2 ^ 28 = 14 := by
      exact ⟨fun h => by rw [← hzv, h]; rfl,
        fun h => UScalar.eq_of_val_eq (by rw [hzv, h]; rfl)⟩
    have hm : (x = core.num.U32.MAX) ↔ x.val = 2 ^ 32 - 1 := by
      exact ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
    simp only [hz, bind_ok]
    split <;> simp_all
  | V6 o =>
    simp only [Address.is_group, lift, bind_ok, isGroup]
    generalize core.num.U128.from_be_bytes o = x
    obtain ⟨z, hz, hzv⟩ := shr_val x 120#i32 (by decide) (by decide)
    change z.val = x.val / 2 ^ 120 at hzv
    simp only [hz, bind_ok]
    congr 1
    apply decide_eq_decide.mpr
    exact ⟨fun h => by rw [← hzv, h]; rfl,
      fun h => UScalar.eq_of_val_eq (by rw [hzv, h]; rfl)⟩

theorem binding_same_spec (a b : Binding) : Binding.same a b = ok (decide (a = b)) := by
  cases a with | mk aa ap =>
    cases b with | mk ba bp =>
      by_cases hp : ap = bp
      · subst bp
        cases aa <;> cases ba <;> simp [Binding.same, same_spec]
      · simp [Binding.same, hp]

theorem binding_clone_spec (a : Binding) : Binding.Insts.CoreCloneClone.clone a = ok a := rfl

theorem binding_eq_spec (a b : Binding) :
    Binding.Insts.CoreCmpPartialEqBinding.eq a b = ok (decide (a = b)) :=
  binding_same_spec a b

theorem overlaps_spec (a b : Binding) : Binding.overlaps a b = ok (overlap a b) := by
  cases a with | mk aa ap =>
    cases b with | mk ba bp =>
      by_cases hp : ap = bp
      · subst bp
        cases aa <;> cases ba <;> simp [Binding.overlaps, overlap, same_spec]
      · simp [Binding.overlaps, overlap, hp]

theorem exact_pure (w : Binding) :
    TableProofs.Pure Exact.Insts.Fictionet_coreTableMatchesBinding w
      (fun k => decide (k = w)) := fun k => binding_same_spec k w

theorem overlapping_pure (w : Binding) :
    TableProofs.Pure Overlapping.Insts.Fictionet_coreTableMatchesBinding w
      (fun k => overlap k w) := fun k => overlaps_spec k w

variable {V : Type} {N : Usize}

theorem new_spec (V : Type) (N : Usize) :
    ∃ t, Endpoints.new V N = ok t ∧ t.table.rows.val = List.replicate N.val none := by
  obtain ⟨t, ht, hv⟩ := TableProofs.new_spec Binding V N
  exact ⟨⟨t⟩, by simp [Endpoints.new, ht], hv⟩

theorem default_spec (V : Type) (N : Usize) :
    ∃ t, Endpoints.Insts.CoreDefaultDefault.default V N = ok t ∧
      t.table.rows.val = List.replicate N.val none := new_spec V N

theorem find_spec (t : Endpoints V N) (w : Binding) :
    ∃ r, Endpoints.find t w = ok r ∧
      r.map (·.val) = t.table.rows.val.findIdx? (TableProofs.hit (fun k => decide (k = w))) :=
  TableProofs.find_spec _ t.table w _ (exact_pure w)

theorem lookup_spec (t : Endpoints V N) (a : fictionet_core.addresses.Address) (p : U16) :
    ∃ r, Endpoints.lookup t a p = ok r ∧ r.map (·.val) =
      (t.table.rows.val.findIdx? (TableProofs.hit (fun k => decide (k = ⟨some a, p⟩)))).or
      (t.table.rows.val.findIdx? (TableProofs.hit (fun k => decide (k = ⟨none, p⟩)))) := by
  obtain ⟨r, hr, hv⟩ := find_spec t ⟨some a, p⟩
  obtain ⟨w, hw, hwv⟩ := find_spec t ⟨none, p⟩
  change table.Table.find _ _ _ = _ at hr hw
  cases r with
  | none => exact ⟨w, by simp [Endpoints.lookup, hr, hw], by rw [← hv, ← hwv]; rfl⟩
  | some i => exact ⟨some i, by simp [Endpoints.lookup, hr], by rw [← hv]; rfl⟩

def conflicts (t : Endpoints V N) (b : Binding) : Bool :=
  t.table.rows.val.any (TableProofs.hit (fun k => overlap k b))

theorem conflicts_spec (t : Endpoints V N) (b : Binding) :
    Endpoints.conflicts t b = ok (conflicts t b) := by
  obtain ⟨r, hr, hv⟩ := TableProofs.find_spec _ t.table b _ (overlapping_pure b)
  simp only [Endpoints.conflicts, hr, bind_ok, core.option.Option.is_some]
  congr 1
  have hm : (r.map (·.val)).isSome = r.isSome := by cases r <;> rfl
  rw [← hm, hv]
  simp [conflicts, List.findIdx?_isSome]

theorem binding_spec (t : Endpoints V N) (i : Usize) :
    Endpoints.binding t i = ok ((t.table.rows.val[i.val]?).bind TableProofs.keyOf) :=
  TableProofs.key_spec t.table i

theorem get_spec (t : Endpoints V N) (i : Usize) :
    Endpoints.get t i = ok ((t.table.rows.val[i.val]?).bind TableProofs.valueOf) :=
  TableProofs.get_spec t.table i

theorem get_mut_spec (t : Endpoints V N) (i : Usize) :
    ∃ back, Endpoints.get_mut t i = ok ((t.table.rows.val[i.val]?).bind TableProofs.valueOf, back) ∧
      ∀ x, (back x).table.rows.val = t.table.rows.val.modify i.val (TableProofs.putValue x) := by
  obtain ⟨back, hb, hv⟩ := TableProofs.get_mut_spec t.table i
  exact ⟨fun x => ⟨back x⟩, by simp [Endpoints.get_mut, hb], hv⟩

theorem insert_spec (t : Endpoints V N) (b : Binding) (v : V) :
    ∃ r t', Endpoints.insert t b v = ok (r, t') ∧
      match t.table.rows.val.findIdx? Option.isNone with
      | none => r = .Err BindError.NoRoom ∧ t' = t
      | some j => ∃ i : Usize, i.val = j ∧ r = .Ok i ∧
          t'.table.rows.val = t.table.rows.val.set j (some (b, v)) := by
  obtain ⟨r, t', ht, hv⟩ := TableProofs.insert_spec t.table b v
  cases h : t.table.rows.val.findIdx? Option.isNone with
  | none =>
    rw [h] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact ⟨.Err .NoRoom, t, by simp [Endpoints.insert, ht], rfl, rfl⟩
  | some j =>
    rw [h] at hv
    obtain ⟨i, hi, rfl, hv⟩ := hv
    exact ⟨.Ok i, ⟨t'⟩, by simp [Endpoints.insert, ht], i, hi, rfl, hv⟩

theorem remove_spec (t : Endpoints V N) (i : Usize) :
    ∃ t', Endpoints.remove t i = ok ((t.table.rows.val[i.val]?).bind id, t') ∧
      t'.table.rows.val = t.table.rows.val.set i.val none := by
  obtain ⟨t', ht, hv⟩ := TableProofs.remove_spec t.table i
  exact ⟨⟨t'⟩, by simp [Endpoints.remove, ht], hv⟩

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
    (low : U32) (hlow : low.val = r.low) (offset count next left : U32)
    (hcount : count.val = r.count) (hleft : 0 < left.val) :
    ∃ n1 l1 : U32, n1.val = (next.val + 1) % 2 ^ 32 ∧ l1.val = left.val - 1 ∧
      ∃ port : U16, port.val = r.low + (next.val + offset.val) % 2 ^ 32 % r.count ∧
        endpoints.select_port_loop.body inst offset s key low count next left =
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
  have hcast : low.val = r.low := hlow
  have hcnt : r.count = r.high + 1 - r.low := rfl
  obtain ⟨port, hport, hportv⟩ := ok_of_spec (U32.add_spec (x := low)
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
    (low : U32) (hlow : low.val = r.low) (offset count : U32) (hcount : count.val = r.count) :
    ∀ (k : Nat) (left next : U32), left.val = k →
      ∃ p, endpoints.select_port_loop inst offset s key low count next left = ok p ∧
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
  obtain ⟨p, hp, h1, h2⟩ := select_port_loop_spec inst s key q hq (range r ordered) (UScalar.cast .U32 r.low) (cast_u16_u32 r.low)
    offset c hcount _ c next rfl
  refine ⟨p, ?_, by rw [h1, hcount], by rw [h2, hcount]⟩
  have hfrom (x : U16) : core.convert.num.FromU32U16.from x = UScalar.cast .U32 x := by
    apply UScalar.eq_of_val_eq
    rw [cast_u16_u32]
    rfl
  simp only [endpoints.select_port, hn, ↓reduceIte, lift, hfrom, hd, hc, bind_ok]
  exact hp

theorem suitable_pure (t : Endpoints V N) (a : Option fictionet_core.addresses.Address) :
    PureSuitable (Endpoints.Insts.Fictionet_coreEndpointsSuitableOptionAddress V N) t a
      (fun p => !(t.table.rows.val.any (TableProofs.hit (fun k =>
        decide (k.port.val = p) &&
          (k.address.isNone || a.isNone || decide (k.address = a)))))) := by
  intro p
  have he (x : U16) : decide (x = p) = decide (x.val = p.val) :=
    decide_eq_decide.mpr ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
  simp only [Endpoints.Insts.Fictionet_coreEndpointsSuitableOptionAddress.suitable,
    conflicts_spec, bind_ok, conflicts, overlap]
  simp only [Bool.not_eq_true]
  have hrows : t.table.rows.val.any (TableProofs.hit (fun k =>
      decide (k.port = p) && (k.address.isNone || a.isNone || decide (k.address = a)))) =
      t.table.rows.val.any (TableProofs.hit (fun k =>
      decide (k.port.val = p.val) && (k.address.isNone || a.isNone || decide (k.address = a)))) := by
    congr 1
    funext row
    cases row <;> simp [TableProofs.hit, he]
  rw [hrows]
  cases t.table.rows.val.any (TableProofs.hit (fun k =>
    decide (k.port.val = p.val) && (k.address.isNone || a.isNone || decide (k.address = a)))) <;> rfl

def suitable (t : Endpoints V N) (a : Option fictionet_core.addresses.Address) (p : Nat) : Bool :=
  !(t.table.rows.val.any (TableProofs.hit (fun k =>
    decide (k.port.val = p) &&
      (k.address.isNone || a.isNone || decide (k.address = a)))))

theorem suitable_port (t : Endpoints V N) (a : Option fictionet_core.addresses.Address) (p : U16) :
    suitable t a p.val = !conflicts t ⟨a, p⟩ := by
  have h := suitable_pure t a p
  simpa [Endpoints.Insts.Fictionet_coreEndpointsSuitableOptionAddress,
    Endpoints.Insts.Fictionet_coreEndpointsSuitableOptionAddress.suitable, conflicts_spec,
    bind_ok, suitable] using h.symm

theorem bind_result_foreign_spec (t : Endpoints V N) (a : Option fictionet_core.addresses.Address)
    (p : U16) (r : PortRange) (offset next : U32) :
    Endpoints.bind_result t a p true r offset next = ok (.Err .AddressNotLocal, next) := by
  rfl

theorem bind_result_named_spec (t : Endpoints V N) (a : Option fictionet_core.addresses.Address)
    (p : U16) (hp : p ≠ 0#u16) (r : PortRange) (offset next : U32) :
    Endpoints.bind_result t a p false r offset next =
      ok ((if conflicts t ⟨a, p⟩ then .Err .InUse else .Ok ⟨a, p⟩), next) := by
  have hne : (p != 0#u16) = true := by simp [hp]
  simp only [Endpoints.bind_result, Bool.false_eq_true, hne, ↓reduceIte,
    conflicts_spec, bind_ok]
  cases conflicts t ⟨a, p⟩ <;> rfl

theorem bind_result_zero_spec (t : Endpoints V N) (a : Option fictionet_core.addresses.Address)
    (r : PortRange) (ordered : r.low.val ≤ r.high.val) (offset next : U32) :
    ∃ found after, Endpoints.bind_result t a 0#u16 false r offset next =
        ok ((match found with | none => .Err .NoEphemeral | some p => .Ok ⟨a, p⟩), after) ∧
      found.map (·.val) = (EntropySpec.alg3 (range r ordered) (suitable t a)
        offset.val (range r ordered).count next.val).1 ∧
      after.val = (EntropySpec.alg3 (range r ordered) (suitable t a)
        offset.val (range r ordered).count next.val).2 ∧
      ∀ p, found = some p → conflicts t ⟨a, p⟩ = false ∧
        r.low.val ≤ p.val ∧ p.val ≤ r.high.val := by
  obtain ⟨⟨found, after⟩, hs, hv, ha⟩ := select_port_spec _ t a _ (suitable_pure t a)
    r ordered offset next
  change found.map (·.val) = (EntropySpec.alg3 (range r ordered) (suitable t a)
    offset.val (range r ordered).count next.val).1 at hv
  refine ⟨found, after, ?_, hv, ha, fun p hp => ?_⟩
  · cases found <;> simp [Endpoints.bind_result, hs]
  · have he : EntropySpec.alg3 (range r ordered) (suitable t a) offset.val
        (range r ordered).count next.val = (some p.val, after.val) := by
      apply Prod.ext
      · rw [← hv, hp]; rfl
      · exact ha.symm
    have h := EntropySpec.alg3_sound _ _ _ _ _ _ _ he
    rw [suitable_port] at h
    exact ⟨by simpa using h.1, h.2⟩

theorem alg3_exhausted (r : EntropySpec.PortRange) (q : Nat → Bool) :
    ∀ c next after, next + c ≤ r.count →
      EntropySpec.alg3 r q 0 c next = (none, after) →
      ∀ i, i < c → q (r.low + next + i) = false := by
  have hcount : r.count ≤ 65536 := by
    have := r.high_lt
    simp only [EntropySpec.PortRange.count]; omega
  intro c
  induction c with
  | zero => intro next after _ _ i hi; omega
  | succ c ih =>
    intro next after hn he i hi
    have hnext : next < r.count := by omega
    have hw : next < 2 ^ 32 := by omega
    have hw1 : next + 1 < 2 ^ 32 := by omega
    simp only [EntropySpec.alg3, Nat.add_zero, Nat.mod_eq_of_lt hw,
      Nat.mod_eq_of_lt hnext, Nat.mod_eq_of_lt hw1] at he
    cases hq : q (r.low + next) with
    | true => simp [hq] at he
    | false =>
      simp only [hq, Bool.false_eq_true, ↓reduceIte] at he
      cases i with
      | zero => simpa using hq
      | succ i =>
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          (ih (next + 1) after (by omega) he i (by omega))

theorem select_port_exhausted (t : Endpoints V N) (a : Option fictionet_core.addresses.Address)
    (r : PortRange) (ordered : r.low.val ≤ r.high.val) (after : U32)
    (call : select_port (Endpoints.Insts.Fictionet_coreEndpointsSuitableOptionAddress V N)
      r 0#u32 0#u32 t a = ok (none, after)) :
    ∀ p : U16, r.low.val ≤ p.val → p.val ≤ r.high.val → conflicts t ⟨a, p⟩ = true := by
  obtain ⟨res, hs, hv, ha⟩ := select_port_spec _ t a _ (suitable_pure t a) r ordered 0#u32 0#u32
  rw [call] at hs
  have he : res = (none, after) := by simpa using hs.symm
  subst res
  have hex : EntropySpec.alg3 (range r ordered) (suitable t a) 0
      (range r ordered).count 0 = (none, after.val) := by
    apply Prod.ext
    · exact hv.symm
    · exact ha.symm
  intro p hlo hhi
  have h := alg3_exhausted _ _ _ _ _ (by omega) hex (p.val - r.low.val)
    (by simp [range, EntropySpec.PortRange.count]; omega)
  have hidx : (range r ordered).low + 0 + (p.val - r.low.val) = p.val := by
    simp [range]; omega
  rw [hidx, suitable_port] at h
  simpa using h

/-- One constructor per actual translated table-loop invocation. This
counts vacant rows as well as occupied rows and the terminal test. -/
inductive TableTrace {K W T : Type} (inst : fictionet_core.table.Matches T K)
    (table : fictionet_core.table.Table K W N) (wanted : T) :
    Usize → Option Usize → Nat → Prop where
  | done {i r} (call : fictionet_core.table.Table.find_loop.body inst table wanted i =
      ok (.done r)) : TableTrace inst table wanted i r 1
  | next {i j r n} (call : fictionet_core.table.Table.find_loop.body inst table wanted i =
      ok (.cont j)) (tail : TableTrace inst table wanted j r n) :
      TableTrace inst table wanted i r (n + 1)

theorem TableTrace.exec {K W T : Type} {inst : fictionet_core.table.Matches T K}
    {table : fictionet_core.table.Table K W N} {wanted i r n}
    (h : TableTrace inst table wanted i r n) :
    fictionet_core.table.Table.find_loop inst table wanted i = ok r := by
  change loop _ i = ok r
  induction h with
  | done call => rw [loop]; simp [call]
  | next call _ ih => rw [loop]; simpa [call] using ih

/-- Every pure matcher inspects at most the physical array size and one terminal test. -/
theorem table_loop_work {K W T : Type} (inst : fictionet_core.table.Matches T K)
    (table : fictionet_core.table.Table K W N) (wanted : T)
    (test : K → Bool) (pure : TableProofs.Pure inst wanted test) :
    ∀ k (i : Usize), N.val - i.val = k → i.val ≤ N.val →
      ∃ r n, TableTrace inst table wanted i r n ∧ n ≤ k + 1 := by
  have body : fictionet_core.table.Table.find_loop.body inst table wanted =
      TableProofs.scanBody table (fun row => ok (TableProofs.hit test row)) := by
    funext i
    simp only [fictionet_core.table.Table.find_loop.body, TableProofs.scanBody]
    split
    · congr 1
      funext row
      cases row with
      | none => rfl
      | some e =>
        cases e with
        | mk key value =>
          simp only [Aeneas.Std.uncurry, pure key, TableProofs.hit]
    · rfl
  intro k
  induction k with
  | zero =>
    intro i hk hi
    have hn : ¬ i < N := by
      intro bad
      have := (UScalar.lt_equiv _ _).mp bad
      omega
    exact ⟨none, 1, .done (by rw [body]; simp [TableProofs.scanBody, hn]), by omega⟩
  | succ k ih =>
    intro i hk hi
    have lt : i.val < N.val := by omega
    have lt' : i < N := (UScalar.lt_equiv _ _).mpr lt
    have len : i.val < table.rows.val.length := by rw [TableProofs.rows_length]; exact lt
    have hb : fictionet_core.table.Table.find_loop.body inst table wanted i =
        (if TableProofs.hit test table.rows.val[i.val] then
          (ok (ControlFlow.done (some i)) : Result (ControlFlow Usize (Option Usize)))
        else do
          let j ← i + 1#usize
          ok (ControlFlow.cont j)) := by
      rw [body]
      simp only [TableProofs.scanBody, lt', ↓reduceIte,
        TableProofs.index_eq table i len, bind_ok]
    cases hit : TableProofs.hit test table.rows.val[i.val] with
    | true => exact ⟨some i, 1, .done (by simp [hb, hit]), by omega⟩
    | false =>
      obtain ⟨j, add, val⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have jval : j.val = i.val + 1 := val
      obtain ⟨r, n, trace, bound⟩ := ih j (by omega) (by omega)
      exact ⟨r, n + 1, .next (by simp [hb, hit, add]) trace, by omega⟩

theorem table_find_work {K W T : Type} (inst : fictionet_core.table.Matches T K)
    (table : fictionet_core.table.Table K W N) (wanted : T)
    (test : K → Bool) (pure : TableProofs.Pure inst wanted test) :
    ∃ r n, fictionet_core.table.Table.find inst table wanted = ok r ∧
      TableTrace inst table wanted 0#usize r n ∧ n ≤ N.val + 1 := by
  obtain ⟨r, n, trace, bound⟩ := table_loop_work inst table wanted test pure N.val 0#usize
    (by simp) (by simp)
  exact ⟨r, n, trace.exec, trace, bound⟩

/-- Each constructor records one translated loop body and counts its suitability calls. -/
inductive PortTrace {S K : Type} (inst : Suitable S K) (s : S) (key : K)
    (low offset count : U32) : U32 → U32 → (Option U16 × U32) → Nat → Prop where
  | done {next left result}
      (call : select_port_loop.body inst offset s key low count next left = ok (.done result)) :
      PortTrace inst s key low offset count next left result (if left.val = 0 then 0 else 1)
  | more {next left next' left' result n}
      (call : select_port_loop.body inst offset s key low count next left = ok (.cont (next', left')))
      (tail : PortTrace inst s key low offset count next' left' result n) :
      PortTrace inst s key low offset count next left result (n + 1)

theorem PortTrace.exec {S K : Type} {inst : Suitable S K} {s : S} {key : K}
    {low offset count next left result n} (h : PortTrace inst s key low offset count next left result n) :
    select_port_loop inst offset s key low count next left = ok result := by
  change loop _ (next, left) = ok result
  induction h with
  | done call => rw [loop]; simp [call]
  | more call _ ih => rw [loop]; simpa [call] using ih

theorem port_loop_work {S K : Type} (inst : Suitable S K) (s : S) (key : K)
    (q : Nat → Bool) (hq : PureSuitable inst s key q) (r : EntropySpec.PortRange)
    (low : U32) (hlow : low.val = r.low) (offset count : U32) (hcount : count.val = r.count) :
    ∀ k (left next : U32), left.val = k →
      ∃ result n, PortTrace inst s key low offset count next left result n ∧ n ≤ k := by
  intro k
  induction k with
  | zero =>
    intro left next hk
    have hn : ¬ left > 0#u32 := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; simp at this; omega
    refine ⟨(none, next), 0, ?_, by omega⟩
    have h := PortTrace.done (inst := inst) (s := s) (key := key) (low := low)
      (offset := offset) (count := count) (next := next) (left := left)
      (result := (none, next))
      (by simp [select_port_loop.body, hn])
    simpa [hk] using h
  | succ k ih =>
    intro left next hk
    obtain ⟨next', left', -, hl, port, -, hb⟩ :=
      select_port_body_spec inst s key q hq r low hlow offset count next left hcount (by omega)
    cases hp : q port.val with
    | true =>
      refine ⟨(some port, next'), 1, ?_, by omega⟩
      have h := PortTrace.done (by simpa [hp] using hb)
      simpa [show left.val ≠ 0 by omega] using h
    | false =>
      obtain ⟨result, n, trace, bound⟩ := ih left' next' (by omega)
      exact ⟨result, n + 1, .more (by simpa [hp] using hb) trace, by omega⟩

theorem select_port_work {S K : Type} (inst : Suitable S K) (s : S) (key : K)
    (q : Nat → Bool) (hq : PureSuitable inst s key q) (r : PortRange)
    (ordered : r.low.val ≤ r.high.val) (offset next : U32) :
    ∃ count result n, count.val = (range r ordered).count ∧
      select_port inst r offset next s key = ok result ∧
      PortTrace inst s key (UScalar.cast .U32 r.low) offset count next count result n ∧
      n ≤ (range r ordered).count := by
  have hn : ¬ r.low > r.high := by
    intro h; have := (UScalar.lt_equiv _ _).mp h; omega
  have hh := cast_u16_u32 r.high
  have hl := cast_u16_u32 r.low
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (U32.sub_spec (x := UScalar.cast .U32 r.high)
    (y := UScalar.cast .U32 r.low) (by rw [hh, hl]; exact ordered))
  have h16 : r.high.val < 65536 := by scalar_tac
  obtain ⟨count, hc, hcv⟩ := ok_of_spec (U32.add_spec (x := d) (y := 1#u32)
    (by have := hdv.1; rw [hh, hl] at this; scalar_tac))
  have hcount : count.val = (range r ordered).count := by
    rw [hcv, hdv.1, hh, hl]
    simp [range, EntropySpec.PortRange.count]; omega
  obtain ⟨result, n, trace, bound⟩ := port_loop_work inst s key q hq (range r ordered)
    (UScalar.cast .U32 r.low) hl offset count hcount _ count next rfl
  refine ⟨count, result, n, hcount, ?_, trace, by omega⟩
  have hfrom (x : U16) : core.convert.num.FromU32U16.from x = UScalar.cast .U32 x := by
    apply UScalar.eq_of_val_eq
    rw [cast_u16_u32]; rfl
  simp only [select_port, hn, ↓reduceIte, lift, hfrom, hd, hc, bind_ok]
  exact trace.exec

theorem select_port_unordered_spec {S K : Type} (inst : Suitable S K) (s : S) (key : K)
    (r : PortRange) (unordered : r.high.val < r.low.val) (offset next : U32) :
    select_port inst r offset next s key = ok (none, next) := by
  have h : r.low > r.high := (UScalar.lt_equiv _ _).mpr unordered
  simp [select_port, h]

theorem bind_result_zero_unordered_spec (t : Endpoints V N) (a : Option fictionet_core.addresses.Address)
    (r : PortRange) (unordered : r.high.val < r.low.val) (offset next : U32) :
    Endpoints.bind_result t a 0#u16 false r offset next = ok (.Err .NoEphemeral, next) := by
  simp [Endpoints.bind_result, select_port_unordered_spec _ t a r unordered offset next]

/-- Every bind request returns its decision and cursor. Foreign and named requests
leave the cursor alone; an ephemeral request follows Algorithm 3, or refuses an empty range. -/
theorem bind_result_spec (t : Endpoints V N) (a : Option fictionet_core.addresses.Address)
    (p : U16) (foreign : Bool) (r : PortRange) (offset next : U32) :
    ∃ result after, Endpoints.bind_result t a p foreign r offset next = ok (result, after) ∧
      if foreign then result = .Err .AddressNotLocal ∧ after = next
      else if p = 0#u16 then
        if ordered : r.low.val ≤ r.high.val then
          ∃ found : Option U16,
            result = (match found with | none => .Err .NoEphemeral | some q => .Ok ⟨a, q⟩) ∧
            found.map (·.val) = (EntropySpec.alg3 (range r ordered) (suitable t a)
              offset.val (range r ordered).count next.val).1 ∧
            after.val = (EntropySpec.alg3 (range r ordered) (suitable t a)
              offset.val (range r ordered).count next.val).2 ∧
            ∀ q, found = some q → conflicts t ⟨a, q⟩ = false ∧
              r.low.val ≤ q.val ∧ q.val ≤ r.high.val
        else result = .Err .NoEphemeral ∧ after = next
      else result = (if conflicts t ⟨a, p⟩ then .Err .InUse else .Ok ⟨a, p⟩) ∧ after = next := by
  cases foreign with
  | true => exact ⟨_, next, rfl, by simp⟩
  | false =>
    by_cases hp : p = 0#u16
    · subst p
      by_cases ho : r.low.val ≤ r.high.val
      · obtain ⟨found, after, call, hv, ha, hs⟩ := bind_result_zero_spec t a r ho offset next
        refine ⟨_, after, call, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, ho]
        exact ⟨found, rfl, hv, ha, hs⟩
      · exact ⟨_, next, bind_result_zero_unordered_spec t a r (by omega) offset next,
          by simp [ho]⟩
    · exact ⟨_, next, bind_result_named_spec t a p hp r offset next, by simp [hp]⟩

/-! ## SipHash-2-4 endpoint PRF totality -/

theorem siphash_init_total (k0 k1 : U64) :
    ∃ s, siphash.init k0 k1 = ok s := by
  unfold siphash.init
  simp only [lift, bind_ok]
  exact ⟨_, rfl⟩

theorem siphash_round_total (s : siphash.State) :
    ∃ s', siphash.sip_round s = ok s' := by
  unfold siphash.sip_round
  simp only [lift, bind_ok]
  exact ⟨_, rfl⟩

theorem siphash_compress_total (s : siphash.State) (m : U64) :
    ∃ s', siphash.compress s m = ok s' := by
  unfold siphash.compress
  simp only [lift, bind_ok]
  obtain ⟨s1, hs1⟩ := siphash_round_total { s with v3 := s.v3 ^^^ m }
  obtain ⟨s2, hs2⟩ := siphash_round_total s1
  rw [hs1, bind_ok, hs2, bind_ok]
  exact ⟨_, rfl⟩

theorem siphash_finalize_total (s : siphash.State) :
    ∃ tag, siphash.finalize s = ok tag := by
  unfold siphash.finalize
  simp only [lift, bind_ok]
  obtain ⟨s1, hs1⟩ := siphash_round_total { s with v2 := s.v2 ^^^ 255#u64 }
  obtain ⟨s2, hs2⟩ := siphash_round_total s1
  obtain ⟨s3, hs3⟩ := siphash_round_total s2
  obtain ⟨s4, hs4⟩ := siphash_round_total s3
  rw [hs1, bind_ok, hs2, bind_ok, hs3, bind_ok, hs4, bind_ok]
  exact ⟨_, rfl⟩

theorem siphash24_2blocks_total (k0 k1 m0 m1 : U64) :
    ∃ tag, siphash.siphash24_2blocks k0 k1 m0 m1 = ok tag := by
  unfold siphash.siphash24_2blocks
  obtain ⟨s0, hs0⟩ := siphash_init_total k0 k1
  obtain ⟨s1, hs1⟩ := siphash_compress_total s0 m0
  obtain ⟨s2, hs2⟩ := siphash_compress_total s1 m1
  rw [hs0, bind_ok, hs1, bind_ok, hs2, bind_ok]
  exact siphash_finalize_total s2

theorem siphash24_5blocks_total (k0 k1 m0 m1 m2 m3 m4 : U64) :
    ∃ tag, siphash.siphash24_5blocks k0 k1 m0 m1 m2 m3 m4 = ok tag := by
  unfold siphash.siphash24_5blocks
  obtain ⟨s0, hs0⟩ := siphash_init_total k0 k1
  obtain ⟨s1, hs1⟩ := siphash_compress_total s0 m0
  obtain ⟨s2, hs2⟩ := siphash_compress_total s1 m1
  obtain ⟨s3, hs3⟩ := siphash_compress_total s2 m2
  obtain ⟨s4, hs4⟩ := siphash_compress_total s3 m3
  obtain ⟨s5, hs5⟩ := siphash_compress_total s4 m4
  rw [hs0, bind_ok, hs1, bind_ok, hs2, bind_ok, hs3, bind_ok, hs4, bind_ok, hs5, bind_ok]
  exact siphash_finalize_total s5

theorem siphash_key_word_total (key : Array U8 32#usize) (offset : Usize)
    (hoff : offset.val + 7 < 32) :
    ∃ w, siphash.key_word key offset = ok w := by
  have hspec : siphash.key_word key offset ⦃ _ => True ⦄ := by
    unfold siphash.key_word
    step*
  obtain ⟨w, hw, -⟩ := ok_of_spec hspec
  exact ⟨w, hw⟩

theorem siphash_fold_key_total (key : Array U8 32#usize) :
    ∃ k, siphash.fold_key key = ok k := by
  unfold siphash.fold_key
  obtain ⟨w0, hw0⟩ := siphash_key_word_total key 0#usize (by decide)
  obtain ⟨w1, hw1⟩ := siphash_key_word_total key 8#usize (by decide)
  obtain ⟨w2, hw2⟩ := siphash_key_word_total key 16#usize (by decide)
  obtain ⟨w3, hw3⟩ := siphash_key_word_total key 24#usize (by decide)
  simp only [hw0, hw1, hw2, hw3, lift, bind_ok]
  exact ⟨_, rfl⟩

private theorem siphash_compress_spec (s : siphash.State) (m : U64) :
    siphash.compress s m ⦃ _ => True ⦄ := by
  obtain ⟨s', hs'⟩ := siphash_compress_total s m
  simp [hs']

private theorem siphash_finalize_spec (s : siphash.State) :
    siphash.finalize s ⦃ _ => True ⦄ := by
  obtain ⟨t, ht⟩ := siphash_finalize_total s
  simp [ht]

private theorem siphash_init_spec (k0 k1 : U64) :
    siphash.init k0 k1 ⦃ _ => True ⦄ := by
  obtain ⟨s, hs⟩ := siphash_init_total k0 k1
  simp [hs]

private theorem siphash_fold_key_spec (key : Array U8 32#usize) :
    siphash.fold_key key ⦃ _ => True ⦄ := by
  obtain ⟨k, hk⟩ := siphash_fold_key_total key
  simp [hk]

private theorem siphash24_2blocks_spec (k0 k1 m0 m1 : U64) :
    siphash.siphash24_2blocks k0 k1 m0 m1 ⦃ _ => True ⦄ := by
  obtain ⟨t, ht⟩ := siphash24_2blocks_total k0 k1 m0 m1
  simp [ht]

private theorem siphash24_5blocks_spec (k0 k1 m0 m1 m2 m3 m4 : U64) :
    siphash.siphash24_5blocks k0 k1 m0 m1 m2 m3 m4 ⦃ _ => True ⦄ := by
  obtain ⟨t, ht⟩ := siphash24_5blocks_total k0 k1 m0 m1 m2 m3 m4
  simp [ht]

theorem siphash24_total (k0 k1 : U64) (message : Slice U8) :
    ∃ tag, siphash.siphash24 k0 k1 message = ok tag := by
  have h8 : (8#usize : Usize).val = 8 := rfl
  have hl0 : ∀ (full : Usize), full.val ≤ message.length → full.val % 8 = 0 →
      ∀ k (st : siphash.State) (pos : Usize),
        pos.val ≤ full.val → pos.val % 8 = 0 → full.val - pos.val ≤ k →
        ∃ st' endPos, siphash.siphash24_loop0 message st full pos = ok (st', endPos) ∧
          endPos.val = full.val := by
    intro full hfull_le hfull_mod k; induction k with
    | zero =>
      intro st pos hle _ hk
      unfold siphash.siphash24_loop0; rw [loop]
      dsimp only
      unfold siphash.siphash24_loop0.body
      have hnot : ¬ (pos < full) := by intro h; have : pos.val < full.val := h; omega
      simp only [hnot, ↓reduceIte, bind_ok]
      exact ⟨st, pos, rfl, by omega⟩
    | succ k ih =>
      intro st pos hle hmod hk
      unfold siphash.siphash24_loop0; rw [loop]
      dsimp only
      by_cases hlt : pos < full
      · have hltv : pos.val < full.val := hlt
        have hstep8 : pos.val + 8 ≤ full.val := by omega
        have hb : siphash.siphash24_loop0.body message full st pos ⦃ r =>
            ∃ st1 pos1, r = cont (st1, pos1) ∧ pos1.val = pos.val + 8 ⦄ := by
          unfold siphash.siphash24_loop0.body
          simp only [hlt, ↓reduceIte, lift, bind_ok]
          step*
          step with siphash_compress_spec
          step*
        obtain ⟨r, hr, st1, pos1, hr_eq, hpos1v⟩ := ok_of_spec hb
        rw [hr, hr_eq, bind_ok]
        exact ih st1 pos1 (by omega) (by omega) (by omega)
      · unfold siphash.siphash24_loop0.body
        simp only [hlt, ↓reduceIte, bind_ok]
        have hnot : ¬ pos.val < full.val := fun h => hlt h
        exact ⟨st, pos, rfl, by omega⟩
  have hl1 : ∀ (len base : Usize), len.val = message.length → base.val ≤ len.val →
      len.val - base.val < 8 →
      ∀ k (last : U64) (rem : Usize), base.val + rem.val ≤ len.val →
        len.val - (base.val + rem.val) ≤ k →
        ∃ last', siphash.siphash24_loop1 message len base last rem = ok last' := by
    intro len base hlen hbase hrem_lt8 k; induction k with
    | zero =>
      intro last rem hle hk
      unfold siphash.siphash24_loop1; rw [loop]
      dsimp only
      unfold siphash.siphash24_loop1.body
      obtain ⟨idx, hidx, hidxv⟩ := ok_of_spec
        (UScalar.add_spec (x := base) (y := rem) (by scalar_tac))
      rw [hidx, bind_ok]
      have hnot : ¬ (idx < len) := by intro h; have : idx.val < len.val := h; omega
      simp [hnot]
    | succ k ih =>
      intro last rem hle hk
      unfold siphash.siphash24_loop1; rw [loop]
      dsimp only
      unfold siphash.siphash24_loop1.body
      obtain ⟨idx, hidx, hidxv⟩ := ok_of_spec
        (UScalar.add_spec (x := base) (y := rem) (by scalar_tac))
      rw [hidx, bind_ok]
      by_cases hlt : idx < len
      · have hltv : idx.val < len.val := hlt
        have hrem_lt : rem.val < 8 := by omega
        have hb : (do
            let i1 ← Slice.index_usize message idx
            let i2 ← lift (core.convert.num.FromU64U8.from i1)
            let i3 ← 8#usize * rem
            let i4 ← i2 <<< i3
            let last1 ← lift (last ||| i4)
            let rem1 ← rem + 1#usize
            (ok (cont (last1, rem1)) : Result (ControlFlow (U64 × Usize) U64)))
            ⦃ r => ∃ l' r', r = cont (l', r') ∧ r'.val = rem.val + 1 ⦄ := by
          simp only [lift, bind_ok]
          step*
        obtain ⟨r, hr, l', r', hr_eq, hr'⟩ := ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih l' r' (by omega) (by omega)
      · simp [hlt]
  unfold siphash.siphash24
  obtain ⟨st0, hst0⟩ := siphash_init_total k0 k1
  rw [hst0, bind_ok]
  set len : Usize := Slice.len message
  have hlen : len.val = message.length := by simp [len]
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.rem_spec len (y := 8#usize) (by decide))
  rw [h8] at hiv
  have hi_le : i.val ≤ len.val := by rw [hiv]; exact Nat.mod_le _ _
  have hi_lt : i.val < 8 := by rw [hiv]; exact Nat.mod_lt _ (by decide)
  obtain ⟨full, hfull, hfullv⟩ := ok_of_spec (Usize.sub_spec (x := len) (y := i) hi_le)
  dsimp only
  rw [hi, bind_ok, hfull, bind_ok]
  obtain ⟨st1, pos, hloop0, hpos⟩ := hl0 full (by omega) (by omega) full.val st0 0#usize (by simp) (by simp) (by simp)
  rw [hloop0, bind_ok]
  simp only [Aeneas.Std.uncurry, lift, bind_ok]
  have hshl : (UScalar.cast .U64 (len &&& 255#usize) <<< 56#i32) ⦃ _ => True ⦄ := by step*
  obtain ⟨last0, hlast0, -⟩ := ok_of_spec hshl
  rw [hlast0, bind_ok]
  obtain ⟨last1, hlast1⟩ := hl1 len pos hlen (by omega) (by omega) (len.val - pos.val) last0 0#usize (by simp; omega) (by simp)
  rw [hlast1, bind_ok]
  obtain ⟨st2, hst2⟩ := siphash_compress_total st1 last1
  rw [hst2, bind_ok]
  exact siphash_finalize_total st2

private theorem siphash24_spec (k0 k1 : U64) (message : Slice U8) :
    siphash.siphash24 k0 k1 message ⦃ _ => True ⦄ := by
  obtain ⟨tag, htag⟩ := siphash24_total k0 k1 message
  simp [htag]

private theorem put_address_v4_total (out : Array U8 40#usize) (pos : Usize) (a : Array U8 4#usize)
    (hpos : pos.val + 5 ≤ 40) :
    ∃ pos' out', endpoints.put_address out pos (.V4 a) = ok (pos', out') ∧
      pos'.val = pos.val + 5 := by
  have hloop : ∀ k (o : Array U8 40#usize) (i : Usize), 4 - i.val ≤ k →
      ∃ o', endpoints.put_address_loop0 o pos a i = ok o' := by
    intro k; induction k with
    | zero =>
      intro o i hk
      unfold endpoints.put_address_loop0; rw [loop]
      unfold endpoints.put_address_loop0.body
      have hnot : ¬ (i < 4#usize) := by intro h; have : i.val < 4 := h; omega
      simp [hnot]
    | succ k ih =>
      intro o i hk
      unfold endpoints.put_address_loop0; rw [loop]
      unfold endpoints.put_address_loop0.body
      by_cases hlt : i < 4#usize
      · have hlt_v : i.val < 4 := hlt
        have hb : (do
            let i1 ← Array.index_usize a i
            let i2 ← pos + 1#usize
            let i3 ← i2 + i
            let a1 ← Array.update o i3 i1
            let i4 ← i + 1#usize
            (ok (cont (a1, i4)) : Result (ControlFlow ((Array U8 40#usize) × Usize) (Array U8 40#usize))))
            ⦃ r => ∃ o' i', r = cont (o', i') ∧ i'.val = i.val + 1 ⦄ := by
          step*
        obtain ⟨r, hr, o', i', hr_eq, hi'⟩ := ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih o' i' (by omega)
      · simp [hlt]
  unfold endpoints.put_address; dsimp only
  obtain ⟨a1, ha1, -⟩ := ok_of_spec (Array.update_spec out pos 4#u8 (by simp; omega))
  obtain ⟨o1, ho1⟩ := hloop 4 a1 0#usize (by decide)
  obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (UScalar.add_spec (x := pos) (y := 5#usize) (by scalar_tac))
  rw [ha1, bind_ok, ho1, bind_ok, hp1, bind_ok]
  exact ⟨p1, o1, rfl, by simpa using hp1v⟩

private theorem put_address_v6_total (out : Array U8 40#usize) (pos : Usize) (a : Array U8 16#usize)
    (hpos : pos.val + 17 ≤ 40) :
    ∃ pos' out', endpoints.put_address out pos (.V6 a) = ok (pos', out') ∧
      pos'.val = pos.val + 17 := by
  have hloop : ∀ k (o : Array U8 40#usize) (i : Usize), 16 - i.val ≤ k →
      ∃ o', endpoints.put_address_loop1 o pos a i = ok o' := by
    intro k; induction k with
    | zero =>
      intro o i hk
      unfold endpoints.put_address_loop1; rw [loop]
      unfold endpoints.put_address_loop1.body
      have hnot : ¬ (i < 16#usize) := by intro h; have : i.val < 16 := h; omega
      simp [hnot]
    | succ k ih =>
      intro o i hk
      unfold endpoints.put_address_loop1; rw [loop]
      unfold endpoints.put_address_loop1.body
      by_cases hlt : i < 16#usize
      · have hlt_v : i.val < 16 := hlt
        have hb : (do
            let i1 ← Array.index_usize a i
            let i2 ← pos + 1#usize
            let i3 ← i2 + i
            let a1 ← Array.update o i3 i1
            let i4 ← i + 1#usize
            (ok (cont (a1, i4)) : Result (ControlFlow ((Array U8 40#usize) × Usize) (Array U8 40#usize))))
            ⦃ r => ∃ o' i', r = cont (o', i') ∧ i'.val = i.val + 1 ⦄ := by
          step*
        obtain ⟨r, hr, o', i', hr_eq, hi'⟩ := ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih o' i' (by omega)
      · simp [hlt]
  unfold endpoints.put_address; dsimp only
  obtain ⟨a1, ha1, -⟩ := ok_of_spec (Array.update_spec out pos 16#u8 (by simp; omega))
  obtain ⟨o1, ho1⟩ := hloop 16 a1 0#usize (by decide)
  obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (UScalar.add_spec (x := pos) (y := 17#usize) (by scalar_tac))
  rw [ha1, bind_ok, ho1, bind_ok, hp1, bind_ok]
  exact ⟨p1, o1, rfl, by simpa using hp1v⟩

private theorem put_address_v4_spec (out : Array U8 40#usize) (pos : Usize) (a : Array U8 4#usize)
    (hpos : pos.val + 5 ≤ 40) :
    endpoints.put_address out pos (.V4 a) ⦃ r => r.1.val = pos.val + 5 ⦄ := by
  obtain ⟨p', o', hr, hp'⟩ := put_address_v4_total out pos a hpos
  simp [hr, hp']

private theorem put_address_v6_spec (out : Array U8 40#usize) (pos : Usize) (a : Array U8 16#usize)
    (hpos : pos.val + 17 ≤ 40) :
    endpoints.put_address out pos (.V6 a) ⦃ r => r.1.val = pos.val + 17 ⦄ := by
  obtain ⟨p', o', hr, hp'⟩ := put_address_v6_total out pos a hpos
  simp [hr, hp']

private theorem put_port_spec (out : Array U8 40#usize) (pos : Usize) (port : U16)
    (hpos : pos.val + 2 ≤ 40) :
    endpoints.put_port out pos port ⦃ r => r.1.val = pos.val + 2 ⦄ := by
  unfold endpoints.put_port
  step*

theorem endpoint_4tuple_hash_total (key : Array U8 32#usize) (domain : U8)
    (l : addresses.Address) (lp : U16) (r : addresses.Address) (rp : U16) :
    ∃ v : U32, endpoints.endpoint_4tuple_hash key domain l lp r rp = ok v := by
  have hspec : endpoints.endpoint_4tuple_hash key domain l lp r rp ⦃ _ => True ⦄ := by
    unfold endpoints.endpoint_4tuple_hash
    step with siphash_fold_key_spec as ⟨kk⟩
    rcases kk with ⟨k0, k1⟩
    cases l with
    | V4 la =>
      cases r with
      | V4 ra =>
        simp only [lift, bind_ok]
        step*
        step with siphash24_2blocks_spec
      | V6 ra =>
        step*
        step with put_address_v4_spec as ⟨x1, hx1⟩
        rcases x1 with ⟨p1, m2⟩
        dsimp only at hx1 ⊢
        step with put_port_spec as ⟨x2, hx2⟩
        rcases x2 with ⟨p2, m3⟩
        dsimp only at hx2 ⊢
        step with put_address_v6_spec as ⟨x3, hx3⟩
        rcases x3 with ⟨p3, m4⟩
        dsimp only at hx3 ⊢
        step with put_port_spec as ⟨x4, hx4⟩
        rcases x4 with ⟨p4, m5⟩
        dsimp only at hx4 ⊢
        step*
        step with siphash24_spec
    | V6 la =>
      cases r with
      | V4 ra =>
        step*
        step with put_address_v6_spec as ⟨x1, hx1⟩
        rcases x1 with ⟨p1, m2⟩
        dsimp only at hx1 ⊢
        step with put_port_spec as ⟨x2, hx2⟩
        rcases x2 with ⟨p2, m3⟩
        dsimp only at hx2 ⊢
        step with put_address_v4_spec as ⟨x3, hx3⟩
        rcases x3 with ⟨p3, m4⟩
        dsimp only at hx3 ⊢
        step with put_port_spec as ⟨x4, hx4⟩
        rcases x4 with ⟨p4, m5⟩
        dsimp only at hx4 ⊢
        step*
        step with siphash24_spec
      | V6 ra =>
        simp only [lift, bind_ok]
        step*
        step with siphash24_5blocks_spec
  obtain ⟨v, hv, -⟩ := ok_of_spec hspec
  exact ⟨v, hv⟩

theorem isn_hash_total (key : Array U8 32#usize)
    (l : addresses.Address) (lp : U16) (r : addresses.Address) (rp : U16) :
    ∃ v : U32, endpoints.isn_hash key l lp r rp = ok v :=
  endpoint_4tuple_hash_total key endpoints.DOMAIN_ISN l lp r rp

theorem ts_offset_hash_total (key : Array U8 32#usize)
    (l : addresses.Address) (lp : U16) (r : addresses.Address) (rp : U16) :
    ∃ v : U32, endpoints.ts_offset_hash key l lp r rp = ok v :=
  endpoint_4tuple_hash_total key endpoints.DOMAIN_TS_OFFSET l lp r rp

theorem port_hash_total (key : Array U8 32#usize)
    (l : addresses.Address) (r : addresses.Address) (rp : U16) :
    ∃ v : U32, endpoints.port_hash key l r rp = ok v := by
  have hspec : endpoints.port_hash key l r rp ⦃ _ => True ⦄ := by
    unfold endpoints.port_hash
    step with siphash_fold_key_spec as ⟨kk⟩
    rcases kk with ⟨k0, k1⟩
    cases l with
    | V4 la =>
      cases r with
      | V4 ra =>
        simp only [lift, bind_ok]
        step*
        step with siphash24_2blocks_spec
      | V6 ra =>
        step*
        step with put_address_v4_spec as ⟨x1, hx1⟩
        rcases x1 with ⟨p1, m2⟩
        dsimp only at hx1 ⊢
        step with put_address_v6_spec as ⟨x2, hx2⟩
        rcases x2 with ⟨p2, m3⟩
        dsimp only at hx2 ⊢
        step with put_port_spec as ⟨x3, hx3⟩
        rcases x3 with ⟨p3, m4⟩
        dsimp only at hx3 ⊢
        step*
        step with siphash24_spec
    | V6 la =>
      cases r with
      | V4 ra =>
        step*
        step with put_address_v6_spec as ⟨x1, hx1⟩
        rcases x1 with ⟨p1, m2⟩
        dsimp only at hx1 ⊢
        step with put_address_v4_spec as ⟨x2, hx2⟩
        rcases x2 with ⟨p2, m3⟩
        dsimp only at hx2 ⊢
        step with put_port_spec as ⟨x3, hx3⟩
        rcases x3 with ⟨p3, m4⟩
        dsimp only at hx3 ⊢
        step*
        step with siphash24_spec
      | V6 ra =>
        simp only [lift, bind_ok]
        step*
        step with siphash24_5blocks_spec
  obtain ⟨v, hv, -⟩ := ok_of_spec hspec
  exact ⟨v, hv⟩

#print axioms siphash_fold_key_total
#print axioms siphash24_total
#print axioms endpoint_4tuple_hash_total
#print axioms isn_hash_total
#print axioms ts_offset_hash_total
#print axioms port_hash_total
#print axioms select_port_work
#print axioms table_find_work
#print axioms is_v4_spec
#print axioms same_spec
#print axioms is_group_spec
#print axioms binding_same_spec
#print axioms binding_clone_spec
#print axioms binding_eq_spec
#print axioms overlaps_spec
#print axioms exact_pure
#print axioms overlapping_pure
#print axioms new_spec
#print axioms default_spec
#print axioms find_spec
#print axioms lookup_spec
#print axioms conflicts_spec
#print axioms binding_spec
#print axioms get_spec
#print axioms get_mut_spec
#print axioms insert_spec
#print axioms remove_spec
#print axioms suitable_pure
#print axioms select_port_spec
#print axioms select_port_unordered_spec
#print axioms bind_result_foreign_spec
#print axioms bind_result_named_spec
#print axioms bind_result_zero_spec
#print axioms bind_result_zero_unordered_spec
#print axioms bind_result_spec
#print axioms select_port_exhausted

end EndpointsProofs
