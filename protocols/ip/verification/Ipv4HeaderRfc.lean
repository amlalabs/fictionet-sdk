import FictionetProtoIp
import IpCodecWire
import IpProtoSpec
import IpReceive4
import Ipv4Options

/-! # The IPv4 header reader against RFC 791 3.1 and RFC 1122 3.2.1

`ip::ReadIpv4` fed a datagram one octet at a time (the `Bytewise` byte, as
`pull` feeds it) and then read (`Source::next`), stated against the header
layout of `rfc/ip` (`v4Version`, `v4Ihl`, `v4Tos`, `v4TotalLength`, ...), the
options framing (`frameIpv4Options`), the rules each option breaks
(`ipv4OptionErrors`, through `Ipv4Options`) and the receive errors
(`Ipv4HasError`, `Ipv4OptionsError`, `V4HeaderTrusted`, `ChecksumVerifies`).

The reader ends at the header: the datagram's data and its length against
Total Length are the caller's. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

namespace Ipv4HeaderRfc

/-! ## The options area, octet by octet

The reader walks the options area left to right; the spec frames it
recursively (`frameIpv4Options`). The walk, with the count of octets of the
area still to come, and its agreement with the framing. -/

/-- Where the walk is: after End of Option List (`padding`), after a
multi-octet option's type (`pending`), or inside an option's data (`left`
octets of it still to come). -/
structure OSt where
  padding : Bool
  pending : Bool
  left : Nat
  deriving DecidableEq

def normal : OSt := ⟨false, false, 0⟩

/-- One octet `x` of the area, with `rem` octets of the area after it. -/
def ostep (σ : OSt) (x rem : Nat) : Option OSt :=
  if σ.padding then (if x = 0 then some σ else none)
  else if σ.pending then
    (if x < 2 then none else if x - 2 > rem then none else some ⟨false, false, x - 2⟩)
  else if 0 < σ.left then some ⟨false, false, σ.left - 1⟩
  else if x = 0 then some ⟨true, false, 0⟩
  else if x = 1 then some σ
  else some ⟨false, true, 0⟩

/-- The walk over `l`, with `n` octets of the area from the start of `l`. -/
def orun : OSt → List Nat → Nat → Option OSt
  | σ, [], _ => some σ
  | σ, x :: l, n => (ostep σ x (n - 1)).bind (fun τ => orun τ l (n - 1))

def Clean (σ : OSt) : Prop := σ.pending = false ∧ σ.left = 0

theorem orun_append (σ : OSt) (l₁ l₂ : List Nat) (n : Nat) :
    orun σ (l₁ ++ l₂) n = (orun σ l₁ n).bind (fun τ => orun τ l₂ (n - l₁.length)) := by
  induction l₁ generalizing σ n with
  | nil => simp [orun]
  | cons x l ih =>
    simp only [List.cons_append, orun, List.length_cons]
    cases ostep σ x (n - 1) with
    | none => rfl
    | some τ =>
      simp only [Option.bind_some, ih]
      congr 1
      funext ρ
      congr 1
      omega

/-- After End of Option List: every octet must be zero. -/
theorem orun_padding (l : List Nat) (n : Nat) :
    orun ⟨true, false, 0⟩ l n = if l.all (· = 0) then some ⟨true, false, 0⟩ else none := by
  induction l generalizing n with
  | nil => simp [orun]
  | cons x l ih =>
    simp only [orun, ostep, ↓reduceIte, List.all_cons]
    by_cases hx : x = 0
    · simp [hx, ih]
    · simp [hx]

/-- Inside an option's data. -/
theorem orun_left (k : Nat) (l : List Nat) (n : Nat) (hk : k ≤ l.length) :
    orun ⟨false, false, k⟩ l n = orun normal (l.drop k) (n - k) := by
  induction k generalizing l n with
  | zero => rfl
  | succ k ih =>
    match l, hk with
    | x :: l, hk =>
      simp only [orun, ostep, Bool.false_eq_true, ↓reduceIte, Nat.zero_lt_succ,
        Nat.add_sub_cancel, Option.bind_some, List.drop_succ_cons]
      rw [ih l (n - 1) (by simp at hk; omega)]
      congr 1
      omega

theorem orun_left_short (k : Nat) (l : List Nat) (n : Nat) (hk : l.length < k) :
    ∃ τ, orun ⟨false, false, k⟩ l n = some τ ∧ ¬ Clean τ := by
  induction l generalizing k n with
  | nil => exact ⟨_, rfl, fun h => by simp [Clean] at h; omega⟩
  | cons x l ih =>
    simp only [List.length_cons] at hk
    simp only [orun, ostep, Bool.false_eq_true, ↓reduceIte, show 0 < k by omega,
      Option.bind_some]
    exact ih (k - 1) (n - 1) (by omega)

/-- The octets of the prelude's bytes. -/
def nats (l : Bytes) : List Nat := l.map UInt8.toNat

/-- The walk from the start of an area that runs to its end agrees with the
spec's framing: it ends in a clean state exactly when the framing finds no
error and the padding is zero. -/
theorem frame_iff (l : Bytes) (pos : Nat) :
    (∃ τ, orun normal (nats l) l.length = some τ ∧ Clean τ) ↔
      ((frameIpv4Options pos l).error = none ∧
        ∀ k, k < (frameIpv4Options pos l).padding.length →
          byteAt (frameIpv4Options pos l).padding k = 0) := by
  induction h : l.length using Nat.strong_induction_on generalizing l pos with
  | _ n ih =>
    match l with
    | [] =>
      simp at h
      subst h
      rw [frameIpv4Options.eq_def]
      exact ⟨fun _ => ⟨rfl, fun k hk => by simp at hk⟩, fun _ => ⟨normal, rfl, rfl, rfl⟩⟩
    | t :: rest =>
      have hn : n = rest.length + 1 := by simp at h; omega
      subst hn
      rw [frameIpv4Options.eq_def]
      by_cases t0 : t.toNat = 0
      · simp only [t0, ↓reduceIte]
        simp only [nats, List.map_cons, orun, Nat.add_sub_cancel, ostep, normal,
          Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl, t0, Option.bind_some, orun_padding]
        constructor
        · rintro ⟨τ, hτ, -⟩
          refine ⟨trivial, fun k hk => ?_⟩
          split at hτ
          · rename_i hall
            simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq, forall_exists_index,
              and_imp, forall_apply_eq_imp_iff₂] at hall
            simp [byteAt, List.getElem?_eq_getElem hk, hall _ (List.getElem_mem hk)]
          · cases hτ
        · rintro ⟨-, hz⟩
          refine ⟨⟨true, false, 0⟩, ?_, ⟨rfl, rfl⟩⟩
          have hall : (rest.map UInt8.toNat).all (· = 0) = true := by
            simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq, forall_exists_index,
              and_imp, forall_apply_eq_imp_iff₂]
            intro x hx
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
            have := hz k hk
            simpa [byteAt, List.getElem?_eq_getElem hk] using this
          simp [hall]
      by_cases t1 : t.toNat = 1
      · simp only [t1, ↓reduceIte]
        simp only [nats, List.map_cons, orun, Nat.add_sub_cancel, ostep, normal,
          Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl, t1]
        exact ih rest.length (by omega) rest (pos + 1) rfl
      · simp only [t0, t1, ↓reduceIte]
        match rest with
        | [] =>
          simp [nats, orun, ostep, normal, t0, t1, Clean]
        | len :: data =>
          by_cases bad : len.toNat < 2 ∨ len.toNat - 2 > data.length
          · simp only [bad, ↓reduceIte]
            simp only [reduceCtorEq, false_and, iff_false]
            rintro ⟨τ, hτ, -⟩
            simp only [nats, List.map_cons, orun, List.length_cons, Nat.add_sub_cancel, ostep,
              normal, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl, t0, t1, Option.bind_some] at hτ
            rcases bad with b | b
            · simp [b] at hτ
            · by_cases b2 : len.toNat < 2
              · simp [b2] at hτ
              · simp [b2, show len.toNat - 2 > data.length from b] at hτ
          · simp only [bad, ↓reduceIte]
            simp only [not_or, not_lt] at bad
            have step2 : orun normal (nats (t :: len :: data)) (data.length + 1 + 1) =
                orun ⟨false, false, len.toNat - 2⟩ (nats data) data.length := by
              simp only [nats, List.map_cons, orun, ostep, normal, Bool.false_eq_true, ↓reduceIte,
                Nat.lt_irrefl, t0, t1, Option.bind_some, Nat.add_sub_cancel]
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
                ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))]
              simp
            simp only [List.length_cons] at step2 ⊢
            rw [step2, orun_left _ _ _ (by simp [nats]; omega)]
            have := ih (data.drop (len.toNat - 2)).length (by simp; omega)
              (data.drop (len.toNat - 2)) (pos + len.toNat) rfl
            simp only [nats, List.map_drop, List.length_drop] at this ⊢
            simpa using this

/-! ## The reader part way through a header -/

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- The reader's byte. -/
abbrev byte := ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.byte

/-- The options octets among the first `k` of `m`. -/
def optsTaken (m : List U8) (k : Nat) : List Nat := ((m.drop 20).take (k - 20)).map (·.val)

/-- The reader has taken the first `k` octets of `m`, found no error in them,
and not finished the header. -/
structure Pre4 (m : List U8) (k : Nat) (s : ip.ReadIpv4) : Prop where
  at_eq : s.at.val = k
  done : s.done = false
  out : s.out = none
  bytes : ∀ i, i < k → s.header.val[i]! = m[i]!
  start : k = 0 → s.length = 20#usize
  ver : 0 < k → m[0]!.val / 16 = 4 ∧ s.length.val = m[0]!.val % 16 * 4 ∧ 20 ≤ s.length.val
  lt : k < s.length.val
  rsv : 6 < k → m[6]!.val / 128 % 2 = 0
  opts : orun normal (optsTaken m k) (s.length.val - 20) =
    some ⟨s.padding, s.option_length, s.option_left.val⟩

theorem pre_new (m : List U8) : ip.ReadIpv4.new ⦃ s => Pre4 m 0 s ⦄ := by
  unfold ip.ReadIpv4.new
  rw [WP.spec_ok]
  exact ⟨rfl, rfl, rfl, fun _ h => absurd h (by omega), fun _ => rfl, fun h => absurd h (by omega),
    by simp, fun h => absurd h (by omega), by simp [optsTaken, orun, normal]⟩

theorem full_pre {m : List U8} {k : Nat} {s : ip.ReadIpv4} (h : Pre4 m k s) :
    ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.full s = ok false := by
  unfold ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.full
  simp [h.done, h.out, core.option.Option.is_some]

/-- A full reader takes nothing more. -/
theorem fold_full (s : ip.ReadIpv4) (hs : s.done = true) (l : List U8) :
    l.foldlM byte s = ok s := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldlM_cons]
    have : byte s x = ok s := by
      unfold byte ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.byte
        ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.full
      simp [hs]
    simp [this, ih]

theorem set_opt_some (l : List U8) (i : Nat) (x : U8) : l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons hd tl ih =>
    cases i with
    | zero => simp
    | succ i => simp [List.set_opt, ih]

/-- Storing the octet at `at`. -/
theorem store (a : Std.Array U8 60#usize) (k : Usize) (x : U8) :
    (Array.from_slice a ((Array.to_slice a).set_opt k (some x))).val = a.val.set k.val x := by
  rw [Array.from_slice_val]
  · simp [Slice.set_opt, Array.to_slice, set_opt_some]
  · simp [Slice.set_opt, Array.to_slice]

/-- What `advance_byte` does in front of `header_byte`: it stores the octet. -/
theorem advance (s : ip.ReadIpv4) (x : U8) (h : s.at.val < 60) :
    ip.ReadIpv4.advance_byte s x = (do
      let (r, s1) ← ip.ReadIpv4.header_byte
        { s with header := Array.from_slice s.header ((Array.to_slice s.header).set_opt s.at (some x)) } x
      match r with
      | .Ok _ => ip.ReadIpv4.finish_byte s1
      | .Err e => ok (.Err e, s1)) := by
  unfold ip.ReadIpv4.advance_byte
  have hl : s.at.val < s.header.val.length := by simp; omega
  have hi : s.header.val[s.at.val]? = some (s.header.val[s.at.val]) :=
    List.getElem?_eq_getElem hl
  simp [lift, Array.to_slice_mut, core.slice.Slice.get_mut, hi]
  congr 1
  funext p
  obtain ⟨r, s1⟩ := p
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The octets held after storing one more. -/
theorem stored {m : List U8} {k : Nat} {s : ip.ReadIpv4} (hs : Pre4 m k s) (hk : k < 60)
    (hm : k < m.length) (i : Nat) (hi : i < k + 1) :
    (Array.from_slice s.header ((Array.to_slice s.header).set_opt s.at (some m[k]))).val[i]! =
      m[i]! := by
  rw [store, hs.at_eq]
  have hlen : s.header.val.length = 60 := by simp
  by_cases last : i = k
  · subst last
    simp [hlen, hk, getElem!_pos m i hm]
  · have hi' : i < k := by omega
    have old := hs.bytes i hi'
    simp only [List.getElem!_eq_getElem?_getD] at old ⊢
    rw [List.getElem?_set_ne (Ne.symm last), old]

/-! ## The arithmetic of the fixed header's octets -/

theorem shr4 (x : U8) : x >>> 4#i32 = ok ⟨x.bv.ushiftRight 4⟩ := by
  show UScalar.shiftRight_IScalar x 4#i32 = _
  rfl

theorem shr4_val (x : U8) : (⟨x.bv.ushiftRight 4⟩ : U8).val = x.val / 16 := by
  show (x.bv >>> 4).toNat = x.bv.toNat / 16
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem bits_lt (x : U8) : x.val < 256 := by
  have := x.hBounds; simpa using this

theorem and15_val (x : U8) : (x &&& 15#u8).val = x.val % 16 := by
  rw [UScalar.val_and]
  show x.val &&& (2 ^ 4 - 1) = x.val % 2 ^ 4
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem bne_u8 (x y : U8) : (x != y) = !decide (x.val = y.val) := by
  by_cases h : x.val = y.val
  · have := UScalar.eq_of_val_eq h
    subst this
    simp
  · have hne : x ≠ y := fun e => h (by rw [e])
    simp [hne, h]

theorem and_pow_zero (x i : Nat) : x &&& 2 ^ i = 0 ↔ x / 2 ^ i % 2 = 0 := by
  constructor
  · intro h
    have := congrArg (fun n => Nat.testBit n i) h
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at this
    rw [Nat.testBit_eq_decide_div_mod_eq] at this
    simp at this
    omega
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hj : i = j
    · subst hj
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp [h]
    · simp [hj]

theorem and_u8_zero (x : U8) (i : Nat) (c : U8) (hc : c.val = 2 ^ i) :
    ((x &&& c) != 0#u8) = !decide (x.val / 2 ^ i % 2 = 0) := by
  rw [bne_u8, UScalar.val_and, hc]
  have := and_pow_zero x.val i
  by_cases h : x.val / 2 ^ i % 2 = 0
  · simp [this.mpr h, h]
  · have : ¬ (x.val &&& 2 ^ i = 0) := fun e => h (this.mp e)
    simp [this, h]

theorem checked_mul4 (x : Usize) (h : x.val < 16) :
    Usize.checked_mul x 4#usize = some (UScalar.ofNatCore (x.val * 4) (by scalar_tac)) := by
  have spec := Usize.checked_mul_bv_spec x 4#usize
  cases hm : Usize.checked_mul x 4#usize with
  | none => rw [hm] at spec; simp at spec; scalar_tac
  | some r =>
    rw [hm] at spec
    exact congrArg some (UScalar.eq_of_val_eq (by simp at spec ⊢; omega))

theorem checked_add_one (x : Usize) (h : x.val < 60) :
    Usize.checked_add x 1#usize = some (UScalar.ofNatCore (x.val + 1) (by scalar_tac)) := by
  have spec := Usize.checked_add_bv_spec x 1#usize
  cases hAdd : Usize.checked_add x 1#usize with
  | none => rw [hAdd] at spec; simp at spec; scalar_tac
  | some result =>
    rw [hAdd] at spec
    exact congrArg some (UScalar.eq_of_val_eq (by simp at spec ⊢; omega))

theorem usize_ne (x y : Usize) : (x != y) = !decide (x.val = y.val) := by
  by_cases h : x.val = y.val
  · have := UScalar.eq_of_val_eq h
    subst this
    simp
  · have hne : x ≠ y := fun e => h (by rw [e])
    simp [hne, h]

/-! ## One octet at a time -/

/-- The first octet: version and IHL. -/
theorem step0 {m : List U8} {s : ip.ReadIpv4} (hs : Pre4 m 0 s) (hm : 0 < m.length) :
    byte s m[0] ⦃ s' =>
      (m[0].val / 16 ≠ 4 ∧ s'.done = true ∧ s'.out = some (.Err .Version)) ∨
      (m[0].val / 16 = 4 ∧ m[0].val % 16 * 4 < 20 ∧ s'.done = true ∧ s'.out = some (.Err .Length)) ∨
      (m[0].val / 16 = 4 ∧ 20 ≤ m[0].val % 16 * 4 ∧ Pre4 m 1 s') ⦄ := by
  have h0 : s.at = 0#usize := UScalar.eq_of_val_eq (by simpa using hs.at_eq)
  unfold byte ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.byte
  simp only [full_pre hs, bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [advance s _ (by rw [h0]; decide)]
  have v0 : (0#usize : Usize).val = 0 := by simp
  have v4 : (4#u8 : U8).val = 4 := by simp
  have hc := checked_mul4 (core.convert.num.FromUsizeU8.from (m[0] &&& 15#u8))
    (by rw [core.convert.num.FromUsizeU8.from_val_eq, and15_val]; omega)
  have hcv : (core.convert.num.FromUsizeU8.from (m[0] &&& 15#u8)).val = m[0].val % 16 := by
    rw [core.convert.num.FromUsizeU8.from_val_eq, and15_val]
  simp only [ip.ReadIpv4.header_byte, h0, shr4, bind_ok, bne_u8, shr4_val, v0, v4, lift, hc,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, hcv]
  by_cases v : m[0].val / 16 = 4
  · simp only [v, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases l20 : m[0].val % 16 * 4 < 20
    · have : (UScalar.ofNatCore (m[0].val % 16 * 4) (by scalar_tac) : Usize) < 20#usize := by
        show _ < _; simp; omega
      simp [this, l20]
    · have : ¬ (UScalar.ofNatCore (m[0].val % 16 * 4) (by scalar_tac) : Usize) < 20#usize := by
        show ¬ (_ < _); simp; omega
      have ne1 : ¬ (1 = m[0].val % 16 * 4) := by omega
      simp [this, l20, ip.ReadIpv4.finish_byte, checked_add_one 0#usize (by decide), usize_ne,
        core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, lift, ne1]
      have o0 := hs.opts
      simp only [optsTaken, Nat.zero_sub, List.take_zero, List.map_nil, orun, Option.some.injEq]
        at o0
      have m0 : m[0]! = m[0] := getElem!_pos m 0 hm
      refine ⟨by omega, ⟨by simp, hs.done, hs.out, fun i hi => ?_, fun h => by omega,
        fun _ => ⟨by rw [m0]; exact v, by simp [m0], by simp; omega⟩, by simp; omega,
        fun h => by omega, ?_⟩⟩
      · have : i = 0 := by omega
        subst this
        rw [store]
        simp [m0]
      · simp only [optsTaken, List.take_zero, List.map_nil, orun, show 1 - 20 = 0 from rfl]
        rw [o0]
  · simp [v]

/-- The fixed header's octets other than the first and the flags: nothing is
checked. -/
theorem header_plain (s : ip.ReadIpv4) (x : U8) (h1 : 1 ≤ s.at.val) (h19 : s.at.val ≤ 19)
    (h6 : s.at.val ≠ 6) : ip.ReadIpv4.header_byte s x = ok (.Ok (), s) := by
  unfold ip.ReadIpv4.header_byte
  split
  · omega
  · omega
  · have a : (1#usize : Usize) ≤ s.at := by show (1 : Nat) ≤ s.at.val; simpa using h1
    have b : s.at ≤ (19#usize : Usize) := by show s.at.val ≤ (19 : Nat); simpa using h19
    simp [a, b]

/-- The flags octet: the reserved bit. -/
theorem header_six (s : ip.ReadIpv4) (x : U8) (h6 : s.at.val = 6) :
    ip.ReadIpv4.header_byte s x =
      ok (if x.val / 128 % 2 = 0 then .Ok () else .Err .Reserved, s) := by
  unfold ip.ReadIpv4.header_byte
  rw [h6]
  simp only [lift, bind_ok, and_u8_zero x 7 128#u8 (by simp)]
  by_cases r : x.val / 2 ^ 7 % 2 = 0
  · have : x.val / 128 % 2 = 0 := by simpa using r
    simp [this]
  · have : ¬ x.val / 128 % 2 = 0 := by simpa using r
    simp [this]

theorem checked_sub_le (x y : Usize) (h : y.val ≤ x.val) :
    Usize.checked_sub x y = some (UScalar.ofNatCore (x.val - y.val) (by scalar_tac)) := by
  have spec := Usize.checked_sub_bv_spec x y
  cases hSub : Usize.checked_sub x y with
  | none => rw [hSub] at spec; simp at spec; omega
  | some result =>
    rw [hSub] at spec
    exact congrArg some (UScalar.eq_of_val_eq (by simp at spec ⊢; omega))

theorem checked_sub_gt (x y : Usize) (h : x.val < y.val) : Usize.checked_sub x y = none := by
  have spec := Usize.checked_sub_bv_spec x y
  cases hSub : Usize.checked_sub x y with
  | none => rfl
  | some result => rw [hSub] at spec; simp at spec; omega

/-- The state an options octet leaves, by the walk's step. -/
def Took (s : ip.ReadIpv4) (τ : OSt) (s' : ip.ReadIpv4) : Prop :=
  s'.padding = τ.padding ∧ s'.option_length = τ.pending ∧ s'.option_left.val = τ.left ∧
    s'.at = s.at ∧ s'.length = s.length ∧ s'.header = s.header ∧ s'.done = s.done ∧
    s'.out = s.out ∧ s'.payload_length = s.payload_length

/-- An octet of the options area: the walk's step. -/
theorem header_opt (s : ip.ReadIpv4) (x : U8) (h20 : 20 ≤ s.at.val) (hlt : s.at.val < s.length.val)
    (hs : s.padding = true → s.option_length = false ∧ s.option_left.val = 0) :
    ip.ReadIpv4.header_byte s x ⦃ p =>
      (ostep ⟨s.padding, s.option_length, s.option_left.val⟩ x.val (s.length.val - s.at.val - 1) = none ∧
        p.1 = .Err .Option) ∨
      (∃ τ, ostep ⟨s.padding, s.option_length, s.option_left.val⟩ x.val
          (s.length.val - s.at.val - 1) = some τ ∧ p.1 = .Ok () ∧ Took s τ p.2) ⦄ := by
  unfold ip.ReadIpv4.header_byte
  split
  · omega
  · omega
  have a : (1#usize : Usize) ≤ s.at := by
    show (1#usize : Usize).val ≤ s.at.val; rw [show (1#usize : Usize).val = 1 by simp]; omega
  have b : ¬ s.at ≤ (19#usize : Usize) := by
    show ¬ s.at.val ≤ (19#usize : Usize).val; rw [show (19#usize : Usize).val = 19 by simp]; omega
  simp only [a, b, ↓reduceIte]
  have xv : (core.convert.num.FromUsizeU8.from x).val = x.val :=
    core.convert.num.FromUsizeU8.from_val_eq x
  cases hp : s.padding
  · cases hl : s.option_length
    · by_cases hleft : s.option_left.val = 0
      · have nz : ¬ (s.option_left > 0#usize) := by
          show ¬ (0#usize : Usize).val < s.option_left.val; rw [show (0#usize : Usize).val = 0 by simp]; omega
        simp only [Bool.false_eq_true, ↓reduceIte, nz]
        have e0 : ((0#8#uscalar : U8)).val = 0 := by decide
        have e1 : ((1#8#uscalar : U8)).val = 1 := by decide
        split
        · rw [WP.spec_ok]
          right
          refine ⟨⟨true, false, 0⟩, ?_, rfl, ?_⟩
          · simp [ostep, hleft, e0]
          · simp [Took, hleft]
        · rw [WP.spec_ok]
          right
          refine ⟨⟨false, false, s.option_left.val⟩, ?_, rfl, ?_⟩
          · simp [ostep, hleft, e1]
          · simp [Took, hp, hl]
        · rename_i n0 n1
          have x0 : x.val ≠ 0 := fun e => n0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
          have x1 : x.val ≠ 1 := fun e => n1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
          rw [WP.spec_ok]
          right
          refine ⟨⟨false, true, 0⟩, ?_, rfl, ?_⟩
          · simp [ostep, hleft, x0, x1]
          · simp [Took, hleft]
      · have pz : s.option_left > 0#usize := by
          show (0#usize : Usize).val < s.option_left.val; rw [show (0#usize : Usize).val = 0 by simp]; omega
        simp only [Bool.false_eq_true, ↓reduceIte, pz, lift, bind_ok,
          checked_sub_le s.option_left 1#usize (by simp; omega), core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok]
        right
        refine ⟨⟨false, false, s.option_left.val - 1⟩, ?_, trivial, ?_⟩
        · simp only [ostep, Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
        · simp [Took]
    · simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch]
      by_cases x2 : x.val < 2
      · rw [checked_sub_gt _ _ (by rw [xv]; simp; omega)]
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, ostep, x2]
      · rw [checked_sub_le _ _ (by rw [xv]; simp; omega)]
        simp only [bind_ok]
        rw [checked_sub_le s.length s.at (by omega)]
        simp only [bind_ok]
        rw [checked_sub_le _ 1#usize (by simp; omega)]
        simp only [bind_ok]
        have lhs : (UScalar.ofNatCore ((core.convert.num.FromUsizeU8.from x).val - (2#usize : Usize).val)
            (by scalar_tac) : Usize).val = x.val - 2 := by simp [xv]
        by_cases big : x.val - 2 > s.length.val - s.at.val - 1
        · have : (UScalar.ofNatCore ((core.convert.num.FromUsizeU8.from x).val - (2#usize : Usize).val)
              (by scalar_tac) : Usize) > UScalar.ofNatCore
                ((UScalar.ofNatCore (s.length.val - s.at.val) (by scalar_tac) : Usize).val -
                  (1#usize : Usize).val) (by scalar_tac) := by
            show _ < _; simp [xv] at lhs ⊢; omega
          simp only [this, ↓reduceIte, WP.spec_ok]
          left
          simp [ostep, x2, big]
        · have : ¬ (UScalar.ofNatCore ((core.convert.num.FromUsizeU8.from x).val - (2#usize : Usize).val)
              (by scalar_tac) : Usize) > UScalar.ofNatCore
                ((UScalar.ofNatCore (s.length.val - s.at.val) (by scalar_tac) : Usize).val -
                  (1#usize : Usize).val) (by scalar_tac) := by
            show ¬ (_ < _); simp [xv] at lhs ⊢; omega
          simp only [this, ↓reduceIte, WP.spec_ok]
          right
          refine ⟨⟨false, false, x.val - 2⟩, ?_, trivial, ?_⟩
          · simp [ostep, x2, big]
          · simp [Took, xv]
  · obtain ⟨pl, pz⟩ := hs hp
    simp only [↓reduceIte, bne_u8]
    by_cases x0 : x.val = 0
    · have : (0#u8 : U8).val = 0 := by simp
      simp only [x0, this, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      right
      refine ⟨⟨true, s.option_length, s.option_left.val⟩, ?_, trivial, ?_⟩
      · simp [ostep]
      · simp [Took, hp]
    · have : (0#u8 : U8).val = 0 := by simp
      simp only [x0, this, decide_false, Bool.not_false, ↓reduceIte, WP.spec_ok]
      left
      simp [ostep, x0]

/-! ## Steps past the first octet -/

theorem finish_mid (st : ip.ReadIpv4) (h60 : st.at.val < 60) (hlt : st.at.val + 1 ≠ st.length.val) :
    ip.ReadIpv4.finish_byte st =
      ok (.Ok (), { st with «at» := UScalar.ofNatCore (st.at.val + 1) (by scalar_tac) }) := by
  unfold ip.ReadIpv4.finish_byte
  simp [lift, checked_add_one st.at h60, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, usize_ne, hlt]

theorem opts_succ (m : List U8) (k : Nat) (hk : 20 ≤ k) (hm : k < m.length) :
    optsTaken m (k + 1) = optsTaken m k ++ [m[k].val] := by
  simp only [optsTaken]
  rw [show k + 1 - 20 = (k - 20) + 1 by omega, List.take_add_one]
  simp only [List.map_append]
  congr
  rw [List.getElem?_drop, show 20 + (k - 20) = k by omega, List.getElem?_eq_getElem hm]
  rfl

theorem opts_fixed (m : List U8) (k : Nat) (hk : k < 20) : optsTaken m (k + 1) = optsTaken m k := by
  simp [optsTaken, show k + 1 - 20 = 0 by omega, show k - 20 = 0 by omega]

/-- The reader with one more octet stored and counted. -/
def stored4 (s : ip.ReadIpv4) (x : U8) (h : s.at.val + 1 < 2 ^ UScalarTy.Usize.numBits) : ip.ReadIpv4 :=
  { s with
    header := Array.from_slice s.header ((Array.to_slice s.header).set_opt s.at (some x))
    «at» := UScalar.ofNatCore (s.at.val + 1) h }

@[simp] theorem stored4_length (s : ip.ReadIpv4) (x : U8) (h) : (stored4 s x h).length = s.length := rfl
@[simp] theorem stored4_done (s : ip.ReadIpv4) (x : U8) (h) : (stored4 s x h).done = s.done := rfl
@[simp] theorem stored4_out (s : ip.ReadIpv4) (x : U8) (h) : (stored4 s x h).out = s.out := rfl
@[simp] theorem stored4_at (s : ip.ReadIpv4) (x : U8) (h) : (stored4 s x h).at.val = s.at.val + 1 := by
  simp [stored4]
@[simp] theorem stored4_padding (s : ip.ReadIpv4) (x : U8) (h) : (stored4 s x h).padding = s.padding := rfl
@[simp] theorem stored4_option_length (s : ip.ReadIpv4) (x : U8) (h) :
    (stored4 s x h).option_length = s.option_length := rfl
@[simp] theorem stored4_option_left (s : ip.ReadIpv4) (x : U8) (h) :
    (stored4 s x h).option_left = s.option_left := rfl

/-- The byte when `advance_byte` takes the octet without error. -/
theorem byte_ok {m : List U8} {k : Nat} {s : ip.ReadIpv4} (hs : Pre4 m k s) (x : U8) (st : ip.ReadIpv4)
    (h : ip.ReadIpv4.advance_byte s x = ok (.Ok (), st)) : byte s x = ok st := by
  unfold byte ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.byte
  simp [full_pre hs, h]

/-- The byte when `advance_byte` refuses the octet. -/
theorem byte_err {m : List U8} {k : Nat} {s : ip.ReadIpv4} (hs : Pre4 m k s) (x : U8) (st : ip.ReadIpv4)
    (e : ip.Error) (h : ip.ReadIpv4.advance_byte s x = ok (.Err e, st)) :
    byte s x = ok { st with done := true, out := some (.Err e) } := by
  unfold byte ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.byte
  simp [full_pre hs, h]

theorem advance_ok (s : ip.ReadIpv4) (x : U8) (h : s.at.val < 60) (st : ip.ReadIpv4)
    (hb : ip.ReadIpv4.header_byte
      { s with header := Array.from_slice s.header ((Array.to_slice s.header).set_opt s.at (some x)) } x =
      ok (.Ok (), st)) :
    ip.ReadIpv4.advance_byte s x = ip.ReadIpv4.finish_byte st := by
  rw [advance s x h, hb]
  simp

theorem advance_err (s : ip.ReadIpv4) (x : U8) (h : s.at.val < 60) (st : ip.ReadIpv4) (e : ip.Error)
    (hb : ip.ReadIpv4.header_byte
      { s with header := Array.from_slice s.header ((Array.to_slice s.header).set_opt s.at (some x)) } x =
      ok (.Err e, st)) :
    ip.ReadIpv4.advance_byte s x = ok (.Err e, st) := by
  rw [advance s x h, hb]
  simp

/-- The reader after one more octet of the fixed header, the octet checked. -/
theorem pre_fixed {m : List U8} {k : Nat} {s : ip.ReadIpv4} (hs : Pre4 m k s) (hk1 : 1 ≤ k)
    (hk : k < 19 ∨ (k = 19 ∧ k + 1 < s.length.val)) (hm : k < m.length)
    (hr : k = 6 → m[6]!.val / 128 % 2 = 0) (h) :
    Pre4 m (k + 1) (stored4 s m[k] h) := by
  have v := hs.ver (by omega)
  refine ⟨by simp [hs.at_eq], hs.done, hs.out, stored hs (by omega) hm, fun h => by omega,
    fun _ => v, by simp; omega, fun h => ?_, ?_⟩
  · by_cases e : k = 6
    · subst e; exact hr rfl
    · exact hs.rsv (by omega)
  · rw [opts_fixed m k (by omega)]
    simpa using hs.opts

/-- An octet of the fixed header after the first, other than the flags. -/
theorem step_plain {m : List U8} {k : Nat} {s : ip.ReadIpv4} (hs : Pre4 m k s) (hk1 : 1 ≤ k)
    (hk : k < 19 ∨ (k = 19 ∧ k + 1 < s.length.val)) (h6 : k ≠ 6) (hm : k < m.length) :
    byte s m[k] ⦃ s' => Pre4 m (k + 1) s' ⦄ := by
  have v := hs.ver (by omega)
  have adv := advance_ok s m[k] (by rw [hs.at_eq]; omega) _ (header_plain _ _ (by simp [hs.at_eq]; omega)
    (by simp [hs.at_eq]; omega) (by simp [hs.at_eq]; omega))
  rw [finish_mid _ (by simp [hs.at_eq]; omega) (by simp [hs.at_eq]; omega)] at adv
  rw [byte_ok hs _ _ adv, WP.spec_ok]
  exact pre_fixed hs hk1 hk hm (fun h => absurd h h6) _

/-- The flags octet. -/
theorem step_six {m : List U8} {s : ip.ReadIpv4} (hs : Pre4 m 6 s) (hm : 6 < m.length) :
    byte s m[6] ⦃ s' => (m[6].val / 128 % 2 ≠ 0 ∧ s'.done = true ∧ s'.out = some (.Err .Reserved)) ∨
      Pre4 m 7 s' ⦄ := by
  have v := hs.ver (by omega)
  have six := header_six
    { s with header := Array.from_slice s.header ((Array.to_slice s.header).set_opt s.at (some m[6])) }
    m[6] (by simp [hs.at_eq])
  by_cases r : m[6].val / 128 % 2 = 0
  · simp only [r, ↓reduceIte] at six
    have adv := advance_ok s _ (by rw [hs.at_eq]; omega) _ six
    rw [finish_mid _ (by simp [hs.at_eq]) (by simp [hs.at_eq]; omega)] at adv
    rw [byte_ok hs _ _ adv, WP.spec_ok]
    exact Or.inr (pre_fixed hs (by omega) (Or.inl (by omega)) hm
      (fun _ => by rw [getElem!_pos m 6 hm]; exact r) _)
  · simp only [r, ↓reduceIte] at six
    rw [byte_err hs _ _ _ (advance_err s _ (by rw [hs.at_eq]; omega) _ _ six), WP.spec_ok]
    exact Or.inl ⟨r, rfl, rfl⟩

/-- The header array after storing `x` at `at`. -/
abbrev hdr (s : ip.ReadIpv4) (x : U8) : Std.Array U8 60#usize :=
  Array.from_slice s.header ((Array.to_slice s.header).set_opt s.at (some x))

/-- An octet of the options area that does not end the header. -/
theorem step_opt {m : List U8} {k : Nat} {s : ip.ReadIpv4} (hs : Pre4 m k s) (h20 : 20 ≤ k)
    (hlt : k + 1 < s.length.val) (hm : k < m.length)
    (hpad : s.padding = true → s.option_length = false ∧ s.option_left.val = 0) :
    byte s m[k] ⦃ s' =>
      (ostep ⟨s.padding, s.option_length, s.option_left.val⟩ m[k].val (s.length.val - k - 1) = none ∧
        s'.done = true ∧ s'.out = some (.Err .Option)) ∨
      (∃ τ, ostep ⟨s.padding, s.option_length, s.option_left.val⟩ m[k].val (s.length.val - k - 1) =
          some τ ∧ s'.padding = τ.padding ∧ s'.option_length = τ.pending ∧
          s'.option_left.val = τ.left ∧ s'.at.val = k + 1 ∧ s'.length = s.length ∧
          s'.header = hdr s m[k] ∧ s'.done = false ∧ s'.out = none) ⦄ := by
  have v := hs.ver (by omega)
  have h60 : s.length.val ≤ 60 := by have := bits_lt m[0]!; omega
  have hopt := header_opt { s with header := hdr s m[k] } m[k] (by simp [hs.at_eq]; omega)
    (by simp [hs.at_eq]; omega) hpad
  simp only [hs.at_eq] at hopt
  unfold byte ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.byte
  simp only [full_pre hs, bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [advance s _ (by rw [hs.at_eq]; omega)]
  refine WP.spec_bind (Pₘ := fun q =>
    (ostep ⟨s.padding, s.option_length, s.option_left.val⟩ m[k].val (s.length.val - k - 1) = none ∧
      q.1 = .Err .Option) ∨
    (q.1 = .Ok () ∧ ∃ τ, ostep ⟨s.padding, s.option_length, s.option_left.val⟩ m[k].val
        (s.length.val - k - 1) = some τ ∧ q.2.padding = τ.padding ∧ q.2.option_length = τ.pending ∧
        q.2.option_left.val = τ.left ∧ q.2.at.val = k + 1 ∧ q.2.length = s.length ∧
        q.2.header = hdr s m[k] ∧ q.2.done = false ∧ q.2.out = none)) ?_ ?_
  · refine WP.spec_bind hopt ?_
    intro p hp
    obtain ⟨r, s1⟩ := p
    rcases hp with ⟨hn, hr⟩ | ⟨τ, hτ, hr, took⟩
    · subst hr
      change WP.spec (ok (core.result.Result.Err ip.Error.Option, s1)) _
      rw [WP.spec_ok]
      exact Or.inl ⟨hn, rfl⟩
    · subst hr
      obtain ⟨tp, tl, tleft, tat, tlen, thead, tdone, tout, tpay⟩ := took
      simp only at tp tl tleft tat tlen thead tdone tout tpay
      change WP.spec (ip.ReadIpv4.finish_byte s1) _
      have a1 : s1.at.val = k := by rw [tat, hs.at_eq]
      rw [finish_mid _ (by omega) (by rw [a1, tlen]; omega), WP.spec_ok]
      exact Or.inr ⟨rfl, τ, hτ, tp, tl, tleft, by simp [a1], tlen, thead,
        by rw [tdone, hs.done], by rw [tout, hs.out]⟩
  · intro q hq
    obtain ⟨r, s1⟩ := q
    rcases hq with ⟨hn, hr⟩ | ⟨hr, rest⟩
    · subst hr
      change WP.spec (ok { s1 with done := true, out := some (core.result.Result.Err ip.Error.Option) }) _
      rw [WP.spec_ok]
      exact Or.inl ⟨hn, rfl, rfl⟩
    · subst hr
      change WP.spec (ok s1) _
      rw [WP.spec_ok]
      exact Or.inr rest

/-! ## The octet that ends the header -/

/-- Total Length as the reader holds it: octets 2 and 3, high first. -/
def total4 (st : ip.ReadIpv4) : Nat := st.header.val[2]!.val * 256 + st.header.val[3]!.val

theorem header_index (st : ip.ReadIpv4) (i : Usize) (h : i.val < 60) :
    Array.index_usize st.header i = ok st.header.val[i.val]! := by
  have hl : i.val < st.header.val.length := by simp; omega
  simp only [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl,
    getElem!_pos st.header.val i.val hl]

theorem shl8 (x : U16) : x <<< 8#i32 = ok ⟨x.bv.shiftLeft 8⟩ := by
  show UScalar.shiftLeft_IScalar x 8#i32 = _
  rfl

/-- The spec's framing of the options area of the header the reader holds. -/
abbrev frameHeld (st : ip.ReadIpv4) : OptionFraming :=
  frameIpv4Options 20 ((Ipv4Options.hb st.header st.length.val).drop 20)

/-- What the finishing checks give: options framed, the contents of each
option, Total Length at least the header, the checksum. -/
def FinPost (st : ip.ReadIpv4) (q : (core.result.Result Unit ip.Error) × ip.ReadIpv4) : Prop :=
  ((st.option_length = true ∨ st.option_left.val ≠ 0) ∧ q.1 = .Err .Option) ∨
  (st.option_length = false ∧ st.option_left.val = 0 ∧ ¬ Ipv4Options.AllOk (frameHeld st) ∧
    q.1 = .Err .Option) ∨
  (st.option_length = false ∧ st.option_left.val = 0 ∧ total4 st < st.length.val ∧
    q.1 = .Err .Length) ∨
  (st.option_length = false ∧ st.option_left.val = 0 ∧ st.length.val ≤ total4 st ∧
    ¬ ChecksumVerifies (wire (st.header.val.take st.length.val)) ∧ q.1 = .Err .Checksum) ∨
  (st.option_length = false ∧ st.option_left.val = 0 ∧ Ipv4Options.AllOk (frameHeld st) ∧
    st.length.val ≤ total4 st ∧
    ChecksumVerifies (wire (st.header.val.take st.length.val)) ∧ q.1 = .Ok () ∧
    q.2.done = true ∧ q.2.out = some (.Ok ()) ∧ q.2.header = st.header ∧
    q.2.length = st.length ∧ q.2.payload_length.val = total4 st - st.length.val)

/-- The finishing checks, for a header whose options the spec frames once the
walk has closed them. -/
theorem finish_last (st : ip.ReadIpv4) (hat : st.at.val + 1 = st.length.val) (h60 : st.length.val ≤ 60)
    (h20 : 20 ≤ st.length.val)
    (hfr : st.option_length = false → st.option_left.val = 0 → (frameHeld st).error = none) :
    ip.ReadIpv4.finish_byte st ⦃ q => FinPost st q ⦄ := by
  have add := checked_add_one st.at (by omega)
  unfold FinPost
  unfold ip.ReadIpv4.finish_byte
  simp only [lift, add, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    usize_ne]
  have eqlen : (UScalar.ofNatCore (st.at.val + 1) (by scalar_tac) : Usize).val = st.length.val := by
    simp [hat]
  simp only [eqlen, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have z0 : (0#usize : Usize).val = 0 := by simp
  cases hol : st.option_length
  · by_cases hleft : st.option_left.val = 0
    · simp only [Bool.false_eq_true, ↓reduceIte, z0, hleft, decide_true, Bool.not_true]
      apply WP.spec_bind (Ipv4Options.contents_spec st.header st.length h20 h60 (hfr hol hleft))
      intro r hr
      obtain ⟨hr, hiff⟩ := hr
      rcases hr with rfl | rfl
      swap
      · simp only [bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
        refine Or.inr (Or.inl ⟨trivial, trivial, fun h => ?_, trivial⟩)
        have := hiff.mpr h
        cases this
      have okc : Ipv4Options.AllOk (frameHeld st) := hiff.mp rfl
      simp only [bind_ok]
      have i2 := header_index st 2#usize (by simp)
      have i3 := header_index st 3#usize (by simp)
      simp only [show (2#usize : Usize).val = 2 by simp, show (3#usize : Usize).val = 3 by simp] at i2 i3
      simp only [i2, i3, bind_ok, shl8]
      have fieldVal := IpCodecWire.be16_val st.header.val[2]! st.header.val[3]!
      generalize hfield : ((⟨(core.convert.num.FromU16U8.from st.header.val[2]!).bv.shiftLeft 8⟩ : U16) |||
        core.convert.num.FromU16U8.from st.header.val[3]!) = field at fieldVal
      have wideVal : (core.convert.num.FromUsizeU16.from field).val = total4 st := by
        rw [core.convert.num.FromUsizeU16.from_val_eq, fieldVal]; rfl
      by_cases short : total4 st < st.length.val
      · rw [checked_sub_gt _ _ (by rw [wideVal]; exact short)]
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok, bind_tc_ok, WP.spec_ok]
        refine Or.inr (Or.inr (Or.inl ?_))
        simp [short]
      · rw [checked_sub_le _ _ (by rw [wideVal]; omega)]
        simp only [bind_ok]
        have headerFits : st.length ≤ (Array.to_slice st.header).length := by
          have h := st.header.property
          scalar_tac
        simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
          ite_eq_left headerFits, bind_ok]
        apply WP.spec_bind (IpCodecWire.checksum_verifies _)
        intro sum verified
        simp only [List.slice, Nat.sub_zero, List.drop_zero, Slice.from_val, Array.to_slice] at verified
        have lengthEq : (UScalar.cast .U16 (UScalar.ofNatCore ((core.convert.num.FromUsizeU16.from field).val -
            st.length.val) (by scalar_tac) : Usize)).val = total4 st - st.length.val := by
          rw [UScalar.cast_val_eq]
          simp only [UScalar.ofNatCore_val_eq, wideVal]
          apply Nat.mod_eq_of_lt
          have : total4 st < 65536 := by
            have hb := field.hBounds
            have e : total4 st = field.val := by rw [fieldVal]; rfl
            rw [e]; simpa using hb
          simp; omega
        split
        · rename_i bad
          have nz : sum.val ≠ 0 := by
            intro z
            have : sum = 0#u16 := UScalar.eq_of_val_eq (by rw [z]; rfl)
            subst this
            simp at bad
          simp only [WP.spec_ok]
          have nv : ¬ ChecksumVerifies (wire (st.header.val.take st.length.val)) :=
            fun c => nz (verified.mpr c)
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, nv, ?_⟩))) <;> first | trivial | omega
        · rename_i good
          have same : sum = 0#u16 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr good)
          have zero : sum.val = 0 := by rw [same]; rfl
          simp only [WP.spec_ok]
          have cv : ChecksumVerifies (wire (st.header.val.take st.length.val)) := verified.mp zero
          refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, okc, ?_, cv, ?_, ?_, ?_, ?_, ?_,
            lengthEq⟩))) <;> first | trivial | omega
    · simp only [Bool.false_eq_true, ↓reduceIte, z0, hleft, decide_false, Bool.not_false,
        WP.spec_ok]
      exact Or.inl ⟨Or.inr hleft, trivial⟩
  · simp only [↓reduceIte, WP.spec_ok]
    exact Or.inl ⟨by simp, trivial⟩

/-! ## The walk keeps its padding state clean -/

def PadOk (σ : OSt) : Prop := σ.padding = true → σ.pending = false ∧ σ.left = 0

theorem ostep_pad {σ τ : OSt} {x r : Nat} (h : ostep σ x r = some τ) (hσ : PadOk σ) : PadOk τ := by
  unfold ostep at h
  intro hp
  split at h
  · split at h
    · cases h; exact hσ hp
    · cases h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; simp at hp
    · split at h
      · cases h; simp at hp
      · split at h
        · cases h; exact ⟨rfl, rfl⟩
        · split at h
          · cases h; exact hσ hp
          · cases h; simp at hp

theorem orun_pad (l : List Nat) : ∀ (σ τ : OSt) (n : Nat), PadOk σ → orun σ l n = some τ → PadOk τ := by
  induction l with
  | nil => intro σ τ n h e; cases e; exact h
  | cons x l ih =>
    intro σ τ n h e
    simp only [orun] at e
    cases hs : ostep σ x (n - 1) with
    | none => rw [hs] at e; cases e
    | some ρ => rw [hs] at e; exact ih ρ τ (n - 1) (ostep_pad hs h) e

theorem pre_pad {m : List U8} {k : Nat} {s : ip.ReadIpv4} (hs : Pre4 m k s) :
    s.padding = true → s.option_length = false ∧ s.option_left.val = 0 := by
  intro hp
  have := orun_pad _ normal _ _ (fun h => by simp [normal] at h) hs.opts hp
  exact this

/-! ## The octet that ends the header, from the reader part way -/

/-- The options area of a header of `L` octets is walked cleanly. -/
def CleanArea (m : List U8) (L : Nat) : Prop :=
  ∃ τ, orun normal (optsTaken m L) (L - 20) = some τ ∧ Clean τ

/-- Total Length, from the message. -/
def tl4 (m : List U8) : Nat := m[2]!.val * 256 + m[3]!.val

/-- No option the spec frames in the options area of a header of `L` octets
breaks a rule of its definition (`ipv4OptionErrors`, receiving). -/
def OptsOk (m : List U8) (L : Nat) : Prop :=
  Ipv4Options.AllOk (frameIpv4Options 20 (slice (wire m) 20 (L - 20)))

/-- What the reader holds once the header of `L` octets has ended. -/
def FinOut (m : List U8) (L : Nat) (s' : ip.ReadIpv4) : Prop :=
  s'.done = true ∧
  ((s'.out = some (.Err .Option) ∧ (¬ CleanArea m L ∨ (CleanArea m L ∧ ¬ OptsOk m L))) ∨
   (CleanArea m L ∧ tl4 m < L ∧ s'.out = some (.Err .Length)) ∨
   (CleanArea m L ∧ L ≤ tl4 m ∧ ¬ ChecksumVerifies (wire (m.take L)) ∧ s'.out = some (.Err .Checksum)) ∨
   (CleanArea m L ∧ OptsOk m L ∧ L ≤ tl4 m ∧ ChecksumVerifies (wire (m.take L)) ∧
     s'.out = some (.Ok ()) ∧
     (∀ i, i < L → s'.header.val[i]! = m[i]!) ∧ s'.length.val = L ∧
     s'.payload_length.val = tl4 m - L))

theorem hdr_holds {m : List U8} {k : Nat} {s : ip.ReadIpv4} (hs : Pre4 m k s) (hk : k < 60)
    (hm : k < m.length) (i : Nat) (hi : i < k + 1) : (hdr s m[k]).val[i]! = m[i]! :=
  stored hs hk hm i hi

theorem take_wire (m : List U8) (H : Std.Array U8 60#usize) (L : Nat) (hL : L ≤ 60) (hm : L ≤ m.length)
    (h : ∀ i, i < L → H.val[i]! = m[i]!) : (wire (H.val.take L)) = (wire (m.take L)) := by
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp at h1
    have := h i (by omega)
    simp only [List.getElem_take]
    rw [← getElem!_pos H.val i (by simp; omega), ← getElem!_pos m i (by omega)]
    exact this

theorem area_w (m : List U8) (L : Nat) (hL : 20 ≤ L) (hm : L ≤ m.length) :
    nats (slice (wire m) 20 (L - 20)) = optsTaken m L ∧ (slice (wire m) 20 (L - 20)).length = L - 20 := by
  constructor
  · simp only [nats, slice, optsTaken, List.map_take, List.map_drop, List.map_map]
    congr 2
  · simp [slice]; omega

/-- The walk is clean exactly when the spec's framing finds no error and the
padding is zero. -/
theorem clean_w (m : List U8) (L : Nat) (hL : 20 ≤ L) (hm : L ≤ m.length) :
    CleanArea m L ↔
      ((frameIpv4Options 20 (slice (wire m) 20 (L - 20))).error = none ∧
        ∀ k, k < (frameIpv4Options 20 (slice (wire m) 20 (L - 20))).padding.length →
          byteAt (frameIpv4Options 20 (slice (wire m) 20 (L - 20))).padding k = 0) := by
  obtain ⟨n, l⟩ := area_w m L hL hm
  have := frame_iff (slice (wire m) 20 (L - 20)) 20
  rw [n, l] at this
  exact this

/-- The options area the reader holds is the spec's options area of the octets. -/
theorem held_eq (m : List U8) (H : Std.Array U8 60#usize) (L : Nat) (h60 : L ≤ 60)
    (hm : L ≤ m.length) (hold : ∀ i, i < L → H.val[i]! = m[i]!) :
    (Ipv4Options.hb H L).drop 20 = slice (wire m) 20 (L - 20) := by
  have e := take_wire m H L h60 hm hold
  unfold Ipv4Options.hb slice
  rw [← List.map_take, e, List.map_take, List.drop_take]

/-- Once the walk has closed the options of the header the reader holds, the
spec frames them without error. -/
theorem held_frame {m : List U8} {L : Nat} (st : ip.ReadIpv4) (hL : st.length.val = L) (h60 : L ≤ 60)
    (h20 : 20 ≤ L) (hm : L ≤ m.length) (hold : ∀ i, i < L → st.header.val[i]! = m[i]!)
    (τ : OSt) (hτ : orun normal (optsTaken m L) (L - 20) = some τ)
    (hst : st.option_length = τ.pending ∧ st.option_left.val = τ.left) :
    st.option_length = false → st.option_left.val = 0 → (frameHeld st).error = none := by
  intro a b
  have cl : CleanArea m L := ⟨τ, hτ, hst.1 ▸ a, hst.2 ▸ b⟩
  unfold frameHeld
  rw [hL, held_eq m st.header L h60 hm hold]
  exact ((clean_w m L h20 hm).mp cl).1

/-- From the finishing checks of a state that holds the header, to `FinOut`. -/
theorem fin_of {m : List U8} {L : Nat} (st : ip.ReadIpv4) (hL : st.length.val = L) (h60 : L ≤ 60)
    (h20 : 20 ≤ L) (hm : L ≤ m.length) (hold : ∀ i, i < L → st.header.val[i]! = m[i]!)
    (τ : OSt) (hτ : orun normal (optsTaken m L) (L - 20) = some τ)
    (hst : st.option_length = τ.pending ∧ st.option_left.val = τ.left)
    (q : (core.result.Result Unit ip.Error) × ip.ReadIpv4) (hq : FinPost st q) :
    (q.1 = .Ok () ∧ FinOut m L q.2) ∨
    (∃ e, q.1 = .Err e ∧ FinOut m L { q.2 with done := true, out := some (.Err e) }) := by
  have tt : total4 st = tl4 m := by
    unfold total4 tl4; rw [hold 2 (by omega), hold 3 (by omega)]
  have cw : (wire (st.header.val.take st.length.val)) = (wire (m.take L)) := by
    rw [hL]; exact take_wire m st.header L h60 hm hold
  have fh : frameHeld st = frameIpv4Options 20 (slice (wire m) 20 (L - 20)) := by
    unfold frameHeld; rw [hL, held_eq m st.header L h60 hm hold]
  unfold FinPost at hq
  rw [fh] at hq
  have clean_iff : CleanArea m L ↔ st.option_length = false ∧ st.option_left.val = 0 := by
    constructor
    · rintro ⟨τ', h', c⟩
      rw [hτ] at h'
      cases h'
      exact ⟨hst.1.trans c.1, hst.2.trans c.2⟩
    · rintro ⟨a, b⟩
      exact ⟨τ, hτ, hst.1 ▸ a, hst.2 ▸ b⟩
  rw [tt, cw, hL] at hq
  rcases hq with ⟨bad, e⟩ | ⟨a, b, nok, e⟩ | ⟨a, b, short, e⟩ | ⟨a, b, le, nc, e⟩ |
    ⟨a, b, okc, le, cv, e, d, o, h, l, p⟩
  · refine Or.inr ⟨_, e, rfl, Or.inl ⟨rfl, Or.inl fun c => ?_⟩⟩
    have := clean_iff.mp c
    rcases bad with x | x
    · rw [this.1] at x; cases x
    · exact x this.2
  · exact Or.inr ⟨_, e, rfl, Or.inl ⟨rfl, Or.inr ⟨clean_iff.mpr ⟨a, b⟩, nok⟩⟩⟩
  · exact Or.inr ⟨_, e, rfl, Or.inr (Or.inl ⟨clean_iff.mpr ⟨a, b⟩, short, rfl⟩)⟩
  · exact Or.inr ⟨_, e, rfl, Or.inr (Or.inr (Or.inl ⟨clean_iff.mpr ⟨a, b⟩, le, nc, rfl⟩))⟩
  · refine Or.inl ⟨e, d, Or.inr (Or.inr (Or.inr ⟨clean_iff.mpr ⟨a, b⟩, okc, le, cv, o, ?_, ?_, ?_⟩))⟩
    · rw [h]; exact hold
    · rw [l, hL]
    · rw [p]

theorem opts_step {m : List U8} {k : Nat} {s : ip.ReadIpv4} (hs : Pre4 m k s) (h20 : 20 ≤ k)
    (hm : k < m.length) (hlt : k < s.length.val) :
    orun normal (optsTaken m (k + 1)) (s.length.val - 20) =
      ostep ⟨s.padding, s.option_length, s.option_left.val⟩ m[k].val (s.length.val - k - 1) := by
  rw [opts_succ m k h20 hm, orun_append, hs.opts]
  have hl : (optsTaken m k).length = k - 20 := by simp [optsTaken]; omega
  simp only [Option.bind_some, orun, hl]
  rw [show s.length.val - 20 - (k - 20) - 1 = s.length.val - k - 1 by omega]
  cases ostep _ _ _ <;> rfl

/-- The last octet of a header with options. -/
theorem step_last_opt {m : List U8} {k : Nat} {s : ip.ReadIpv4} (hs : Pre4 m k s) (h20 : 20 ≤ k)
    (hk : k + 1 = s.length.val) (hm : k < m.length) :
    byte s m[k] ⦃ s' => FinOut m s.length.val s' ⦄ := by
  have hpad := pre_pad hs
  have v := hs.ver (by omega)
  have h60 : s.length.val ≤ 60 := by have := bits_lt m[0]!; omega
  have hopt := header_opt { s with header := hdr s m[k] } m[k] (by simp [hs.at_eq]; omega)
    (by simp [hs.at_eq]; omega) hpad
  simp only [hs.at_eq] at hopt
  have ostep_eq := opts_step hs h20 hm (by omega)
  rw [hk] at ostep_eq
  unfold byte ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.byte
  simp only [full_pre hs, bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [advance s _ (by rw [hs.at_eq]; omega)]
  refine WP.spec_bind (Pₘ := fun q => (q.1 = .Ok () ∧ FinOut m s.length.val q.2) ∨
    (∃ e, q.1 = .Err e ∧ FinOut m s.length.val { q.2 with done := true, out := some (.Err e) })) ?_ ?_
  · refine WP.spec_bind hopt ?_
    intro p hp
    obtain ⟨r, s1⟩ := p
    rcases hp with ⟨hn, hr⟩ | ⟨τ, hτ, hr, took⟩
    · subst hr
      change WP.spec (ok (core.result.Result.Err ip.Error.Option, s1)) _
      rw [WP.spec_ok]
      refine Or.inr ⟨_, rfl, rfl, Or.inl ⟨rfl, Or.inl ?_⟩⟩
      rintro ⟨τ, h', -⟩
      rw [ostep_eq, hn] at h'
      cases h'
    · subst hr
      obtain ⟨tp, tl, tleft, tat, tlen, thead, tdone, tout, tpay⟩ := took
      simp only at tp tl tleft tat tlen thead tdone tout tpay
      change WP.spec (ip.ReadIpv4.finish_byte s1) _
      have a1 : s1.at.val = k := by rw [tat, hs.at_eq]
      have hold1 : ∀ i, i < s.length.val → s1.header.val[i]! = m[i]! := fun i hi => by
        rw [thead]; exact hdr_holds hs (by omega) hm i (by omega)
      have hτ1 : orun normal (optsTaken m s.length.val) (s.length.val - 20) = some τ := by
        rw [ostep_eq]; exact hτ
      apply WP.spec_mono (finish_last s1 (by rw [a1, tlen]; omega) (by rw [tlen]; exact h60)
        (by rw [tlen]; omega)
        (held_frame s1 (by rw [tlen]) h60 (by omega) (by omega) hold1 τ hτ1 ⟨tl, tleft⟩))
      intro q hq
      exact fin_of s1 (by rw [tlen]) h60 (by omega) (by omega) hold1 τ hτ1 ⟨tl, tleft⟩ q hq
  · intro q hq
    obtain ⟨r, s1⟩ := q
    rcases hq with ⟨hr, fin⟩ | ⟨e, hr, fin⟩
    · subst hr
      change WP.spec (ok s1) _
      rw [WP.spec_ok]
      exact fin
    · subst hr
      change WP.spec (ok { s1 with done := true, out := some (core.result.Result.Err e) }) _
      rw [WP.spec_ok]
      exact fin

/-- The last octet of a header without options. -/
theorem step_last_19 {m : List U8} {s : ip.ReadIpv4} (hs : Pre4 m 19 s) (hk : 20 = s.length.val)
    (hm : 19 < m.length) :
    byte s m[19] ⦃ s' => FinOut m s.length.val s' ⦄ := by
  have o := hs.opts
  simp only [optsTaken, show 19 - 20 = 0 from rfl, List.take_zero, List.map_nil, orun,
    Option.some.injEq] at o
  have o1 : s.option_length = false := by have := congrArg OSt.pending o; simpa [normal] using this.symm
  have o2 : s.option_left.val = 0 := by have := congrArg OSt.left o; simpa [normal] using this.symm
  have adv := advance_ok s m[19] (by rw [hs.at_eq]; omega) _ (header_plain _ _ (by simp [hs.at_eq])
    (by simp [hs.at_eq]) (by simp [hs.at_eq]))
  unfold byte ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.byte
  simp only [full_pre hs, bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [adv]
  refine WP.spec_bind (Pₘ := fun q => (q.1 = .Ok () ∧ FinOut m s.length.val q.2) ∨
    (∃ e, q.1 = .Err e ∧ FinOut m s.length.val { q.2 with done := true, out := some (.Err e) })) ?_ ?_
  · have hn : orun normal (optsTaken m s.length.val) (s.length.val - 20) = some normal := by
      rw [← hk]; simp only [optsTaken, show (20 : Nat) - 20 = 0 from rfl, List.take_zero,
        List.map_nil, orun]
    apply WP.spec_mono (finish_last _ (by simp [hs.at_eq]; omega) (by simp; omega) (by simp; omega)
      (held_frame (L := s.length.val) { s with header := hdr s m[19] } rfl (by omega) (by omega)
        (by omega) (fun i hi => hdr_holds hs (by omega) hm i (by omega)) normal hn ⟨o1, o2⟩))
    intro q hq
    exact fin_of (L := s.length.val) { s with header := hdr s m[19] } rfl (by omega) (by omega) (by omega)
      (fun i hi => hdr_holds hs (by omega) hm i (by omega)) normal hn ⟨o1, o2⟩ q hq
  · intro q hq
    obtain ⟨r, s1⟩ := q
    rcases hq with ⟨hr, fin⟩ | ⟨e, hr, fin⟩
    · subst hr
      change WP.spec (ok s1) _
      rw [WP.spec_ok]
      exact fin
    · subst hr
      change WP.spec (ok { s1 with done := true, out := some (core.result.Result.Err e) }) _
      rw [WP.spec_ok]
      exact fin

/-! ## The reader over a whole datagram -/

/-- The header length the first octet gives. -/
def hl4 (m : List U8) : Nat := m[0]!.val % 16 * 4

/-- The first octet is version 4 with a header of at least twenty octets. -/
def Start (m : List U8) : Prop := m ≠ [] ∧ m[0]!.val / 16 = 4 ∧ 20 ≤ hl4 m

/-- What the reader holds after the whole of `m`. -/
def Out4 (m : List U8) (s : ip.ReadIpv4) : Prop :=
  (s.out = none ∧ (m = [] ∨ (Start m ∧ m.length < hl4 m))) ∨
  (s.out = some (.Err .Version) ∧ m ≠ [] ∧ m[0]!.val / 16 ≠ 4) ∨
  (s.out = some (.Err .Length) ∧ m ≠ [] ∧ m[0]!.val / 16 = 4 ∧ hl4 m < 20) ∨
  (s.out = some (.Err .Reserved) ∧ Start m ∧ 6 < m.length ∧ m[6]!.val / 128 % 2 ≠ 0) ∨
  (s.out = some (.Err .Option) ∧ Start m ∧ ∃ k, 20 ≤ k ∧ k < hl4 m ∧ k < m.length ∧
    orun normal (optsTaken m (k + 1)) (hl4 m - 20) = none) ∨
  (Start m ∧ hl4 m ≤ m.length ∧ m[6]!.val / 128 % 2 = 0 ∧ FinOut m (hl4 m) s)

theorem pre_length {m : List U8} {k : Nat} {s : ip.ReadIpv4} (hs : Pre4 m k s) (hk : 0 < k) :
    s.length.val = hl4 m ∧ Start m := by
  have v := hs.ver hk
  refine ⟨v.2.1, ?_, v.1, by unfold hl4; omega⟩
  intro h; subst h
  have := hs.lt
  simp at v

theorem run_from (m : List U8) : ∀ (n k : Nat) (s : ip.ReadIpv4), m.length - k = n → Pre4 m k s →
    (m.drop k).foldlM byte s ⦃ s' => Out4 m s' ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k s hn hs
    rw [List.drop_eq_nil_of_le (by omega), List.foldlM_nil]
    show WP.spec (ok s) _
    rw [WP.spec_ok]
    refine Or.inl ⟨hs.out, ?_⟩
    by_cases k0 : k = 0
    · subst k0
      left
      cases m with
      | nil => rfl
      | cons _ _ => simp at hn
    · right
      obtain ⟨len, st⟩ := pre_length hs (by omega)
      have := hs.lt
      exact ⟨st, by omega⟩
  | succ n ih =>
    intro k s hn hs
    have hk : k < m.length := by omega
    rw [List.drop_eq_getElem_cons hk, List.foldlM_cons, bind_tc_eq]
    have ne : m ≠ [] := by intro h; subst h; simp at hk
    have g0 : m[0]! = m[0] := getElem!_pos m 0 (by omega)
    by_cases k0 : k = 0
    · subst k0
      apply WP.spec_bind (step0 hs hk)
      intro s1 h1
      rcases h1 with ⟨v, d, o⟩ | ⟨v, l, d, o⟩ | ⟨v, l, p1⟩
      · rw [fold_full s1 d, WP.spec_ok]
        exact Or.inr (Or.inl ⟨o, ne, by rw [g0]; exact v⟩)
      · rw [fold_full s1 d, WP.spec_ok]
        exact Or.inr (Or.inr (Or.inl ⟨o, ne, by rw [g0]; exact v, by unfold hl4; rw [g0]; exact l⟩))
      · exact ih 1 s1 (by omega) p1
    obtain ⟨len, st⟩ := pre_length hs (by omega)
    by_cases k6 : k = 6
    · subst k6
      apply WP.spec_bind (step_six hs hk)
      intro s1 h1
      rcases h1 with ⟨r, d, o⟩ | p1
      · rw [fold_full s1 d, WP.spec_ok]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨o, st, hk, by rw [getElem!_pos m 6 hk]; exact r⟩)))
      · exact ih 7 s1 (by omega) p1
    by_cases klt : k < 19 ∨ (k = 19 ∧ k + 1 < s.length.val)
    · apply WP.spec_bind (step_plain hs (by omega) klt k6 hk)
      intro s1 p1
      exact ih (k + 1) s1 (by omega) p1
    have hlt := hs.lt
    by_cases k19 : k = 19
    · subst k19
      apply WP.spec_bind (step_last_19 hs (by omega) hk)
      intro s1 h1
      rw [fold_full s1 h1.1, WP.spec_ok]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨st, by omega, hs.rsv (by omega),
        by rw [← len]; exact h1⟩))))
    have k20 : 20 ≤ k := by omega
    have k60 : k < 60 := by have := bits_lt m[0]!; have v := hs.ver (by omega); omega
    by_cases kl : k + 1 < s.length.val
    · apply WP.spec_bind (step_opt hs k20 kl hk (pre_pad hs))
      intro s1 h1
      rcases h1 with ⟨hn, d, o⟩ | ⟨τ, hτ, tp, tl, tleft, tat, tlen, thead, tdone, tout⟩
      · rw [fold_full s1 d, WP.spec_ok]
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, st, k, k20, by omega, hk, ?_⟩))))
        rw [← len, opts_step hs k20 hk (by omega), hn]
      · apply ih (k + 1) s1 (by omega)
        refine ⟨by rw [tat], tdone, tout, fun i hi => by rw [thead]; exact hdr_holds hs k60 hk i hi,
          fun h => by omega, fun _ => by rw [tlen]; exact hs.ver (by omega), by rw [tlen]; omega,
          fun h => hs.rsv (by omega), ?_⟩
        rw [tlen, opts_step hs k20 hk (by omega), hτ, tp, tl, tleft]
    · apply WP.spec_bind (step_last_opt hs k20 (by omega) hk)
      intro s1 h1
      rw [fold_full s1 h1.1, WP.spec_ok]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨st, by omega, hs.rsv (by omega),
        by rw [← len]; exact h1⟩))))

/-! ## The spec's reading of the octets -/

theorem byteAt_w (m : List U8) (i : Nat) (h : i < m.length) : byteAt (wire m) i = m[i]!.val := by
  simp [byteAt, List.getElem?_eq_getElem h, getElem!_pos m i h]

theorem len_w (m : List U8) : (wire m).length = m.length := by simp

theorem ver_w (m : List U8) (h : m ≠ []) : v4Version (wire m) = m[0]!.val / 16 := by
  unfold v4Version; rw [byteAt_w m 0 (by cases m <;> simp_all)]

theorem hl_w (m : List U8) (h : m ≠ []) : v4HeaderLen (wire m) = hl4 m := by
  unfold v4HeaderLen v4Ihl hl4; rw [byteAt_w m 0 (by cases m <;> simp_all)]

theorem ihl_w (m : List U8) (h : m ≠ []) : v4Ihl (wire m) = m[0]!.val % 16 := by
  unfold v4Ihl; rw [byteAt_w m 0 (by cases m <;> simp_all)]

theorem tl_w (m : List U8) (h : 4 ≤ m.length) : v4TotalLength (wire m) = tl4 m := by
  have two : ∀ (b : Bytes) (i : Nat), beNat b i 2 = byteAt b i * 256 + byteAt b (i + 1) := by
    intro b i; simp [beNat, List.range_succ]
  unfold v4TotalLength be16 tl4
  rw [two, byteAt_w m 2 (by omega), byteAt_w m 3 (by omega)]

theorem rsv_w (m : List U8) (h : 6 < m.length) :
    v4ReservedFlag (wire m) = decide (m[6]!.val / 128 % 2 = 1) := by
  unfold v4ReservedFlag; rw [byteAt_w m 6 h]

theorem cv_w (m : List U8) (L : Nat) :
    ChecksumVerifies ((wire m).take L) ↔ ChecksumVerifies (wire (m.take L)) := by
  rw [List.map_take]

theorem trusted_w (m : List U8) (st : Start m) (hm : hl4 m ≤ m.length)
    (cv : ChecksumVerifies (wire (m.take (hl4 m)))) : V4HeaderTrusted (wire m) := by
  obtain ⟨ne, v, h20⟩ := st
  refine ⟨by rw [len_w]; omega, by rw [ver_w m ne]; exact v, by rw [ihl_w m ne]; unfold hl4 at h20; omega,
    by rw [len_w, hl_w m ne]; exact hm, ?_⟩
  rw [hl_w m ne, cv_w]; exact cv

/-- A header whose options area the walk does not accept breaks a rule. -/
theorem unclean_w (m : List U8) (st : Start m) (hm : hl4 m ≤ m.length) (nc : ¬ CleanArea m (hl4 m)) :
    ∃ E, Ipv4HasError (wire m) E := by
  obtain ⟨ne, v, h20⟩ := st
  by_cases cv : ChecksumVerifies (wire (m.take (hl4 m)))
  · have tr := trusted_w m ⟨ne, v, h20⟩ hm cv
    rw [clean_w m _ h20 hm] at nc
    have ar : slice (wire m) 20 (v4HeaderLen (wire m) - 20) = slice (wire m) 20 (hl4 m - 20) := by
      rw [hl_w m ne]
    cases he : (frameIpv4Options 20 (slice (wire m) 20 (hl4 m - 20))).error with
    | some e =>
      have k := (Witness.frame_error_kind _ _ e he).1
      refine ⟨e, (Witness.hasError_option k).mpr ⟨tr, ?_⟩⟩
      rw [ar]
      exact Or.inl he
    | none =>
      have : ∃ k, k < (frameIpv4Options 20 (slice (wire m) 20 (hl4 m - 20))).padding.length ∧
          byteAt (frameIpv4Options 20 (slice (wire m) 20 (hl4 m - 20))).padding k ≠ 0 := by
        by_contra hn
        apply nc
        refine ⟨he, fun k hk => ?_⟩
        by_contra hz
        exact hn ⟨k, hk, hz⟩
      obtain ⟨k, hk, hz⟩ := this
      refine ⟨.nonzeroPadding ((frameIpv4Options 20 (slice (wire m) 20 (hl4 m - 20))).padStart + k),
        (Witness.hasError_option rfl).mpr ⟨tr, ?_⟩⟩
      rw [ar]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, hz, rfl⟩)))
  · refine ⟨.badChecksum, ?_⟩
    show _ ∧ _ ∧ _ ∧ _
    refine ⟨by rw [len_w]; omega, by rw [ihl_w m ne]; unfold hl4 at h20; omega,
      by rw [len_w, hl_w m ne]; exact hm, ?_⟩
    rw [hl_w m ne, cv_w]; exact cv

/-- A header shorter than its IHL. -/
theorem trunc_w (m : List U8) (st : Start m) (hm : m.length < hl4 m) :
    Ipv4HasError (wire m) .truncated := by
  obtain ⟨ne, v, h20⟩ := st
  show _ ∨ _ ∨ _
  by_cases l20 : m.length < 20
  · exact Or.inl (by rw [len_w]; exact l20)
  · exact Or.inr (Or.inl ⟨by rw [ihl_w m ne]; unfold hl4 at h20; omega, by rw [len_w, hl_w m ne]; exact hm⟩)

/-- Once the version and IHL hold, a broken rule or a cut header. -/
theorem checked_w (m : List U8) (st : Start m) {E : Ipv4Error}
    (hE : hl4 m ≤ m.length → ChecksumVerifies (wire (m.take (hl4 m))) → Ipv4HasError (wire m) E) :
    ∃ E, Ipv4HasError (wire m) E := by
  by_cases hm : hl4 m ≤ m.length
  · by_cases cv : ChecksumVerifies (wire (m.take (hl4 m)))
    · exact ⟨E, hE hm cv⟩
    · obtain ⟨ne, v, h20⟩ := st
      refine ⟨.badChecksum, ?_⟩
      show _ ∧ _ ∧ _ ∧ _
      refine ⟨by rw [len_w]; omega, by rw [ihl_w m ne]; unfold hl4 at h20; omega,
        by rw [len_w, hl_w m ne]; exact hm, ?_⟩
      rw [hl_w m ne, cv_w]; exact cv
  · exact ⟨.truncated, trunc_w m st (by omega)⟩

/-- Framing stops only on a missing or a bad option length. -/
theorem frame_error_shape (pos : Nat) (l : Bytes) :
    ∀ e, (frameIpv4Options pos l).error = some e →
      ∃ p, e = .optionNoLength p ∨ e = .optionBadLength p := by
  induction pos, l using frameIpv4Options.induct with
  | case1 pos => intro e h; simp [frameIpv4Options] at h
  | case2 pos t rest h0 =>
    intro e h; rw [frameIpv4Options.eq_def] at h; simp only [h0, ↓reduceIte] at h; cases h
  | case3 pos t rest h0 h1 ih =>
    intro e h; rw [frameIpv4Options.eq_def] at h; simp only [h1, ↓reduceIte] at h
    exact ih e h
  | case4 pos t h0 h1 =>
    intro e h; rw [frameIpv4Options.eq_def] at h; simp only [h0, h1, ↓reduceIte] at h
    cases h; exact ⟨pos, Or.inl rfl⟩
  | case5 pos t h0 h1 len data bad =>
    intro e h; rw [frameIpv4Options.eq_def] at h; simp only [h0, h1, bad, ↓reduceIte] at h
    cases h; exact ⟨pos + 1, Or.inr rfl⟩
  | case6 pos t h0 h1 len data good ih =>
    intro e h; rw [frameIpv4Options.eq_def] at h; simp only [h0, h1, good, ↓reduceIte] at h
    exact ih e h

/-- A header whose options area the walk does not accept has a bad checksum,
an option without its length, an option of a bad length, or padding that is
not zero. -/
theorem unclean_or (m : List U8) (st : Start m) (hm : hl4 m ≤ m.length) (nc : ¬ CleanArea m (hl4 m)) :
    Ipv4HasError (wire m) .badChecksum ∨ ∃ p, Ipv4HasError (wire m) (.optionNoLength p) ∨
      Ipv4HasError (wire m) (.optionBadLength p) ∨ Ipv4HasError (wire m) (.nonzeroPadding p) ∨
      Ipv4HasError (wire m) (.optionBadPointer p) ∨ Ipv4HasError (wire m) (.optionBadFlag p) ∨
      Ipv4HasError (wire m) (.optionNoRoom p) := by
  obtain ⟨ne, v, h20⟩ := st
  by_cases cv : ChecksumVerifies (wire (m.take (hl4 m)))
  · have tr := trusted_w m ⟨ne, v, h20⟩ hm cv
    rw [clean_w m _ h20 hm] at nc
    have ar : slice (wire m) 20 (v4HeaderLen (wire m) - 20) = slice (wire m) 20 (hl4 m - 20) := by
      rw [hl_w m ne]
    right
    cases he : (frameIpv4Options 20 (slice (wire m) 20 (hl4 m - 20))).error with
    | some e =>
      have k := (Witness.frame_error_kind _ _ e he).1
      have err : Ipv4HasError (wire m) e := (Witness.hasError_option k).mpr ⟨tr, by rw [ar]; exact Or.inl he⟩
      obtain ⟨p, hp⟩ := frame_error_shape _ _ e he
      rcases hp with rfl | rfl
      · exact ⟨p, Or.inl err⟩
      · exact ⟨p, Or.inr (Or.inl err)⟩
    | none =>
      have : ∃ k, k < (frameIpv4Options 20 (slice (wire m) 20 (hl4 m - 20))).padding.length ∧
          byteAt (frameIpv4Options 20 (slice (wire m) 20 (hl4 m - 20))).padding k ≠ 0 := by
        by_contra hn
        apply nc
        refine ⟨he, fun k hk => ?_⟩
        by_contra hz
        exact hn ⟨k, hk, hz⟩
      obtain ⟨k, hk, hz⟩ := this
      refine ⟨(frameIpv4Options 20 (slice (wire m) 20 (hl4 m - 20))).padStart + k,
        Or.inr (Or.inr (Or.inl ?_))⟩
      refine (Witness.hasError_option rfl).mpr ⟨tr, ?_⟩
      rw [ar]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, hz, rfl⟩)))
  · left
    show _ ∧ _ ∧ _ ∧ _
    refine ⟨by rw [len_w]; omega, by rw [ihl_w m ne]; unfold hl4 at h20; omega,
      by rw [len_w, hl_w m ne]; exact hm, ?_⟩
    rw [hl_w m ne, cv_w]; exact cv

/-- Once the version and IHL hold, the error `E` the reader found, a cut
header or a bad checksum. -/
theorem checked_or (m : List U8) (st : Start m) {E : Ipv4Error}
    (hE : hl4 m ≤ m.length → ChecksumVerifies (wire (m.take (hl4 m))) → Ipv4HasError (wire m) E) :
    Ipv4HasError (wire m) E ∨ Ipv4HasError (wire m) .truncated ∨ Ipv4HasError (wire m) .badChecksum := by
  by_cases hm : hl4 m ≤ m.length
  · by_cases cv : ChecksumVerifies (wire (m.take (hl4 m)))
    · exact Or.inl (hE hm cv)
    · obtain ⟨ne, v, h20⟩ := st
      refine Or.inr (Or.inr ?_)
      show _ ∧ _ ∧ _ ∧ _
      refine ⟨by rw [len_w]; omega, by rw [ihl_w m ne]; unfold hl4 at h20; omega,
        by rw [len_w, hl_w m ne]; exact hm, ?_⟩
      rw [hl_w m ne, cv_w]; exact cv
  · exact Or.inr (Or.inl (trunc_w m st (by omega)))

/-- The errors the contents of one option can give. -/
def contentKind : Ipv4Error → Bool
  | .optionBadLength _ | .optionBadPointer _ | .optionBadFlag _ | .optionNoRoom _ => true
  | _ => false

/-- An option breaks a rule of its definition only with a bad length, a bad
pointer, a bad flag or no room for an entry. -/
theorem content_shape (pos : Nat) (r : RawOption) (s : Bool) (e : Ipv4Error)
    (h : e ∈ ipv4OptionErrors pos r s) :
    ∃ p, e = .optionBadLength p ∨ e = .optionBadPointer p ∨ e = .optionBadFlag p ∨
      e = .optionNoRoom p := by
  have all : (ipv4OptionErrors pos r s).all contentKind = true := by
    unfold ipv4OptionErrors
    split
    · rfl
    · split_ifs <;> (try simp only [List.all_append]) <;> (try split_ifs) <;> simp [contentKind]
  have k := List.all_eq_true.mp all e h
  cases e <;> simp [contentKind] at k <;> simp

/-- A header whose options the walk closes but some option of which breaks a
rule of its definition has a bad checksum or that option error. -/
theorem contents_or (m : List U8) (st : Start m) (hm : hl4 m ≤ m.length) (nok : ¬ OptsOk m (hl4 m)) :
    Ipv4HasError (wire m) .badChecksum ∨ ∃ p, Ipv4HasError (wire m) (.optionBadLength p) ∨
      Ipv4HasError (wire m) (.optionBadPointer p) ∨ Ipv4HasError (wire m) (.optionBadFlag p) ∨
      Ipv4HasError (wire m) (.optionNoRoom p) := by
  obtain ⟨ne, v, h20⟩ := st
  by_cases cv : ChecksumVerifies (wire (m.take (hl4 m)))
  · have tr := trusted_w m ⟨ne, v, h20⟩ hm cv
    have ar : slice (wire m) 20 (v4HeaderLen (wire m) - 20) = slice (wire m) 20 (hl4 m - 20) := by
      rw [hl_w m ne]
    right
    unfold OptsOk Ipv4Options.AllOk at nok
    push Not at nok
    obtain ⟨p, o, mem, ne'⟩ := nok
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ ne'
    have err : Ipv4HasError (wire m) e :=
      (Witness.hasError_option (Witness.optionErrors_kind p o false e he).1).mpr
        ⟨tr, by rw [ar]; exact Or.inr (Or.inl ⟨p, o, mem, he⟩)⟩
    obtain ⟨q, hq⟩ := content_shape p o false e he
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨q, Or.inl err⟩
    · exact ⟨q, Or.inr (Or.inl err)⟩
    · exact ⟨q, Or.inr (Or.inr (Or.inl err))⟩
    · exact ⟨q, Or.inr (Or.inr (Or.inr err))⟩
  · left
    show _ ∧ _ ∧ _ ∧ _
    refine ⟨by rw [len_w]; omega, by rw [ihl_w m ne]; unfold hl4 at h20; omega,
      by rw [len_w, hl_w m ne]; exact hm, ?_⟩
    rw [hl_w m ne, cv_w]; exact cv

/-- An options area the spec frames without error, with zero padding and no
option breaking a rule of its definition, has no option error but a repeated
option or two source routes (both may-reject). -/
theorem accepted_options (m : List U8) (L : Nat) (h20 : 20 ≤ L) (hm : L ≤ m.length)
    (cl : CleanArea m L) (ok : OptsOk m L) :
    ∀ e, Ipv4OptionsError (slice (wire m) 20 (L - 20)) e →
      ∃ p, e = .optionDuplicate p ∨ e = .twoSourceRoutes p := by
  obtain ⟨fe, fp⟩ := (clean_w m L h20 hm).mp cl
  intro e ho
  rcases ho with f | ⟨p, r, mem, err⟩ | ⟨i, j, pi, pj, ri, rj, kk, -, -, -, -, -, rfl⟩ |
    ⟨i, j, pi, pj, ri, rj, -, -, -, -, -, -, rfl⟩ | ⟨i, hi, hz, -⟩
  · rw [fe] at f; cases f
  · rw [ok p r mem] at err; cases err
  · exact ⟨pj, Or.inl rfl⟩
  · exact ⟨pj, Or.inr rfl⟩
  · exact absurd (fp i hi) hz

/-- A header the reader accepts breaks only rules it leaves to others: the
datagram is shorter than Total Length (the reader ends at the header), More
Fragments with data not a multiple of eight, or an option that appears twice
or two source routes (both may-reject, RFC 791 3.2, RFC 1122 3.2.1.8). -/
theorem accepted_errors (m : List U8) (st : Start m) (hm : hl4 m ≤ m.length)
    (cv : ChecksumVerifies (wire (m.take (hl4 m)))) (le : hl4 m ≤ tl4 m)
    (r6 : m[6]!.val / 128 % 2 = 0) (cl : CleanArea m (hl4 m)) (ok : OptsOk m (hl4 m)) :
    ∀ e, Ipv4HasError (wire m) e →
      ((wire m).length < v4TotalLength (wire m) ∧ e = .truncated) ∨ e = .fragmentMisaligned ∨
        ∃ p, e = .optionDuplicate p ∨ e = .twoSourceRoutes p := by
  obtain ⟨ne, v, h20⟩ := st
  have tr := trusted_w m ⟨ne, v, h20⟩ hm cv
  have hlw := hl_w m ne
  have tlw := tl_w m (by omega)
  have ar : slice (wire m) 20 (v4HeaderLen (wire m) - 20) = slice (wire m) 20 (hl4 m - 20) := by
    rw [hlw]
  intro e he
  by_cases k : Witness.optionKind e = true
  · rw [Witness.hasError_option k, ar] at he
    obtain ⟨-, ho⟩ := he
    exact Or.inr (Or.inr (accepted_options m (hl4 m) h20 hm cl ok e ho))
  · obtain ⟨t20, tv, tihl, tlen, tcv⟩ := tr
    cases e with
    | truncated =>
      left; refine ⟨?_, rfl⟩
      rcases he with h | ⟨-, h⟩ | ⟨-, h⟩
      · omega
      · omega
      · exact h
    | badVersion => exact absurd tv he.2
    | badIhl => have := he.2; omega
    | badChecksum => exact absurd tcv he.2.2.2
    | badTotalLength => have := he.2; rw [tlw, hlw] at this; omega
    | reservedFlag =>
      have := he.2
      rw [rsv_w m (by omega)] at this
      simp only [decide_eq_true_eq] at this
      omega
    | fragmentMisaligned => exact Or.inr (Or.inl rfl)
    | _ => simp [Witness.optionKind] at k

/-! ## The header the reader gives -/

theorem next_none (s : ip.ReadIpv4) (h : s.out = none) :
    ip.ReadIpv4.Insts.Fictionet_codecMachineSourceResultFedIpv4Error.next s = ok (none, { s with out := none }) := by
  unfold ip.ReadIpv4.Insts.Fictionet_codecMachineSourceResultFedIpv4Error.next
  simp [core.option.Option.take, h]

theorem next_err (s : ip.ReadIpv4) (e : ip.Error) (h : s.out = some (.Err e)) :
    ip.ReadIpv4.Insts.Fictionet_codecMachineSourceResultFedIpv4Error.next s =
      ok (some (.Err e), { s with out := none }) := by
  unfold ip.ReadIpv4.Insts.Fictionet_codecMachineSourceResultFedIpv4Error.next
  simp [core.option.Option.take, h]

theorem next_ok (s : ip.ReadIpv4) (h : s.out = some (.Ok ())) :
    ip.ReadIpv4.Insts.Fictionet_codecMachineSourceResultFedIpv4Error.next s =
      (do let i ← ip.ReadIpv4.impl.header { s with out := none }
          ok (some (.Ok (fictionet_codec.parse.Fed.Last i)), { s with out := none })) := by
  unfold ip.ReadIpv4.Insts.Fictionet_codecMachineSourceResultFedIpv4Error.next
  simp [core.option.Option.take, h]

theorem shl8_val (x : U8) : ((⟨(core.convert.num.FromU16U8.from x).bv.shiftLeft 8⟩ : U16)).val = x.val * 256 := by
  have := IpCodecWire.be16_val x 0#u8
  have z : (core.convert.num.FromU16U8.from (0#u8 : U8)).val = 0 := by
    rw [core.convert.num.FromU16U8.from_val_eq]; rfl
  rw [UScalar.val_or, z, Nat.or_zero] at this
  simpa using this

theorem header_eq (st : ip.ReadIpv4) :
    ip.ReadIpv4.impl.header st = ok
      { traffic_class := st.header.val[1]!
        payload_length := st.payload_length
        identification := ⟨(core.convert.num.FromU16U8.from st.header.val[4]!).bv.shiftLeft 8⟩ |||
          core.convert.num.FromU16U8.from st.header.val[5]!
        dont_fragment := (st.header.val[6]! &&& 64#u8) != 0#u8
        more_fragments := (st.header.val[6]! &&& 32#u8) != 0#u8
        fragment_offset := ⟨(core.convert.num.FromU16U8.from (st.header.val[6]! &&& 31#u8)).bv.shiftLeft 8⟩ |||
          core.convert.num.FromU16U8.from st.header.val[7]!
        ttl := st.header.val[8]!
        protocol := st.header.val[9]!
        source := Std.Array.make 4#usize [st.header.val[12]!, st.header.val[13]!, st.header.val[14]!,
          st.header.val[15]!]
        destination := Std.Array.make 4#usize [st.header.val[16]!, st.header.val[17]!,
          st.header.val[18]!, st.header.val[19]!]
        options := { start := 20#usize, «end» := st.length } } := by
  unfold ip.ReadIpv4.impl.header
  simp (disch := simp) only [header_index, shl8, lift, bind_ok]
  simp

theorem bit_bool (x : Nat) (i : Nat) : (!decide (x / 2 ^ i % 2 = 0)) = decide (x / 2 ^ i % 2 = 1) := by
  by_cases h : x / 2 ^ i % 2 = 0
  · simp [h]
  · have : x / 2 ^ i % 2 = 1 := by omega
    simp [this]

theorem and31_val (x : U8) : (x &&& 31#u8).val = x.val % 32 := by
  rw [UScalar.val_and]
  show x.val &&& (2 ^ 5 - 1) = x.val % 2 ^ 5
  exact Nat.and_two_pow_sub_one_eq_mod _ _

/-- The fields of the header the reader gives, as the spec reads the octets. -/
theorem fields (m : List U8) (H : Std.Array U8 60#usize) (L : Nat) (hL : 20 ≤ L) (hm : L ≤ m.length)
    (hold : ∀ i, i < L → H.val[i]! = m[i]!) :
    H.val[1]!.val = v4Tos (wire m) ∧
    ((⟨(core.convert.num.FromU16U8.from H.val[4]!).bv.shiftLeft 8⟩ : U16) |||
      core.convert.num.FromU16U8.from H.val[5]!).val = v4Identification (wire m) ∧
    ((H.val[6]! &&& 64#u8) != 0#u8) = v4DF (wire m) ∧
    ((H.val[6]! &&& 32#u8) != 0#u8) = v4MF (wire m) ∧
    ((⟨(core.convert.num.FromU16U8.from (H.val[6]! &&& 31#u8)).bv.shiftLeft 8⟩ : U16) |||
      core.convert.num.FromU16U8.from H.val[7]!).val = v4FragmentOffset (wire m) ∧
    H.val[8]!.val = v4Ttl (wire m) ∧ H.val[9]!.val = v4Protocol (wire m) ∧
    beNat (wire (Std.Array.make 4#usize [H.val[12]!, H.val[13]!, H.val[14]!, H.val[15]!]).val) 0 4 =
      v4Src (wire m) ∧
    beNat (wire (Std.Array.make 4#usize [H.val[16]!, H.val[17]!, H.val[18]!, H.val[19]!]).val) 0 4 =
      v4Dst (wire m) := by
  have b : ∀ i, i < 20 → H.val[i]!.val = byteAt (wire m) i := fun i hi => by
    rw [hold i (by omega), byteAt_w m i (by omega)]
  have two : ∀ (c : Bytes) (i : Nat), beNat c i 2 = byteAt c i * 256 + byteAt c (i + 1) := by
    intro c i; simp [beNat, List.range_succ]
  have four : ∀ (c : Bytes) (i : Nat), beNat c i 4 =
      ((byteAt c i * 256 + byteAt c (i + 1)) * 256 + byteAt c (i + 2)) * 256 + byteAt c (i + 3) := by
    intro c i; simp [beNat, List.range_succ]
  have l6 := bits_lt H.val[6]!
  have l7 := bits_lt H.val[7]!
  refine ⟨by rw [b 1 (by omega)]; rfl, ?_, ?_, ?_, ?_, by rw [b 8 (by omega)]; rfl,
    by rw [b 9 (by omega)]; rfl, ?_, ?_⟩
  · rw [IpCodecWire.be16_val, b 4 (by omega), b 5 (by omega)]
    unfold v4Identification be16; rw [two]
  · rw [and_u8_zero _ 6 64#u8 (by simp), bit_bool, b 6 (by omega)]
    unfold v4DF; norm_num
  · rw [and_u8_zero _ 5 32#u8 (by simp), bit_bool, b 6 (by omega)]
    unfold v4MF; norm_num
  · rw [IpCodecWire.be16_val, and31_val]
    unfold v4FragmentOffset be16; rw [two, ← b 6 (by omega), ← b 7 (by omega)]
    omega
  · unfold v4Src be32
    rw [four, four, ← b 12 (by omega), ← b 13 (by omega), ← b 14 (by omega), ← b 15 (by omega)]
    rfl
  · unfold v4Dst be32
    rw [four, four, ← b 16 (by omega), ← b 17 (by omega), ← b 18 (by omega), ← b 19 (by omega)]
    rfl

theorem opts_prefix (m : List U8) (j L : Nat) (h : j ≤ L) :
    optsTaken m L = optsTaken m j ++ (optsTaken m L).drop (j - 20) := by
  have e : (optsTaken m L).take (j - 20) = optsTaken m j := by
    unfold optsTaken
    rw [List.map_take, List.map_take, List.take_take]
    congr 1
    omega
  rw [← e, List.take_append_drop]

/-! ## The top theorem -/

/-- RFC 791 3.1 and RFC 1122 3.2.1.1-3.2.1.2, receiving the header: the IPv4
reader, fed a datagram one octet at a time and then read, gives no header
only when the datagram is cut inside its header (`.truncated`); refuses only
octets that break a rule of the spec, each Rust error for the spec errors it
can come from (a version other than 4 as `.badVersion`, a failed checksum as
`.badChecksum`, an option as an option error); and otherwise has found the
header trusted (version 4, IHL at least 5, the checksum verified), Total
Length at least the header, the reserved flag clear, an options area the
spec frames without error and with zero padding, no option breaking a rule
of its definition (`ipv4OptionErrors`), and so no error at all
(`Ipv4HasError`) but a datagram shorter than Total Length, a misaligned
fragment, or a repeated option or two source routes; and gives every field
the spec reads from the octets, with the options as the octets 20 to the
header length. -/
theorem ipv4_header_decode (m : List U8) :
    (do let p ← ip.ReadIpv4.new; m.foldlM ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.byte p)
      ⦃ s => ip.ReadIpv4.Insts.Fictionet_codecMachineSourceResultFedIpv4Error.next s ⦃ r _ =>
        match r with
        | some (.Ok (.Last h)) =>
          V4HeaderTrusted (wire m) ∧ v4HeaderLen (wire m) ≤ v4TotalLength (wire m) ∧
          v4ReservedFlag (wire m) = false ∧
          (frameIpv4Options 20 (slice (wire m) 20 (v4HeaderLen (wire m) - 20))).error = none ∧
          (∀ k, k < (frameIpv4Options 20 (slice (wire m) 20 (v4HeaderLen (wire m) - 20))).padding.length →
            byteAt (frameIpv4Options 20 (slice (wire m) 20 (v4HeaderLen (wire m) - 20))).padding k = 0) ∧
          (∀ p o, (p, o) ∈ (frameIpv4Options 20 (slice (wire m) 20 (v4HeaderLen (wire m) - 20))).items →
            ipv4OptionErrors p o = []) ∧
          (∀ e, Ipv4OptionsError (slice (wire m) 20 (v4HeaderLen (wire m) - 20)) e →
            ∃ p, e = .optionDuplicate p ∨ e = .twoSourceRoutes p) ∧
          (∀ e, Ipv4HasError (wire m) e →
            ((wire m).length < v4TotalLength (wire m) ∧ e = .truncated) ∨ e = .fragmentMisaligned ∨
              ∃ p, e = .optionDuplicate p ∨ e = .twoSourceRoutes p) ∧
          h.traffic_class.val = v4Tos (wire m) ∧
          h.payload_length.val = v4TotalLength (wire m) - v4HeaderLen (wire m) ∧
          h.identification.val = v4Identification (wire m) ∧
          h.dont_fragment = v4DF (wire m) ∧ h.more_fragments = v4MF (wire m) ∧
          h.fragment_offset.val = v4FragmentOffset (wire m) ∧
          h.ttl.val = v4Ttl (wire m) ∧ h.protocol.val = v4Protocol (wire m) ∧
          beNat (wire h.source.val) 0 4 = v4Src (wire m) ∧
          beNat (wire h.destination.val) 0 4 = v4Dst (wire m) ∧
          h.options.start.val = 20 ∧ h.options.end.val = v4HeaderLen (wire m)
        | some (.Ok (.More _)) => False
        | some (.Err e) =>
          (∃ E, Ipv4HasError (wire m) E) ∧
          (match e with
           | .Version => Ipv4HasError (wire m) .badVersion
           | .Length =>
             Ipv4HasError (wire m) .badIhl ∨ Ipv4HasError (wire m) .badTotalLength ∨
               Ipv4HasError (wire m) .truncated ∨ Ipv4HasError (wire m) .badChecksum
           | .Reserved =>
             Ipv4HasError (wire m) .reservedFlag ∨ Ipv4HasError (wire m) .truncated ∨
               Ipv4HasError (wire m) .badChecksum
           | .Checksum => Ipv4HasError (wire m) .badChecksum
           | .Option =>
             Ipv4HasError (wire m) .truncated ∨ Ipv4HasError (wire m) .badChecksum ∨
               ∃ p, Ipv4HasError (wire m) (.optionNoLength p) ∨
                 Ipv4HasError (wire m) (.optionBadLength p) ∨ Ipv4HasError (wire m) (.nonzeroPadding p) ∨
                 Ipv4HasError (wire m) (.optionBadPointer p) ∨ Ipv4HasError (wire m) (.optionBadFlag p) ∨
                 Ipv4HasError (wire m) (.optionNoRoom p)
           | _ => False)
        | none => Ipv4HasError (wire m) .truncated ⦄ ⦄ := by
  apply WP.spec_bind (pre_new m)
  intro p hp
  have run := run_from m m.length 0 p (by simp) hp
  rw [List.drop_zero] at run
  apply WP.spec_mono run
  intro s hs
  rcases hs with ⟨o, c⟩ | ⟨o, ne, v⟩ | ⟨o, ne, v, l⟩ | ⟨o, st, h6, r⟩ | ⟨o, st, k, k20, kl, km, hn⟩ |
    ⟨st, hm, r6, d, fin⟩
  · rw [next_none s o, WP.spec_ok, WP.uncurry'_pair]
    rcases c with rfl | ⟨st, short⟩
    · show _ ∨ _ ∨ _
      exact Or.inl (by simp)
    · exact trunc_w m st short
  · rw [next_err s _ o, WP.spec_ok, WP.uncurry'_pair]
    have bv : Ipv4HasError (wire m) .badVersion :=
      ⟨by rw [len_w]; cases m <;> simp_all, by rw [ver_w m ne]; exact v⟩
    exact ⟨⟨_, bv⟩, bv⟩
  · rw [next_err s _ o, WP.spec_ok, WP.uncurry'_pair]
    have bi : Ipv4HasError (wire m) .badIhl :=
      ⟨by rw [len_w]; cases m <;> simp_all, by rw [ihl_w m ne]; unfold hl4 at l; omega⟩
    exact ⟨⟨_, bi⟩, Or.inl bi⟩
  · rw [next_err s _ o, WP.spec_ok, WP.uncurry'_pair]
    have rf : hl4 m ≤ m.length → ChecksumVerifies (wire (m.take (hl4 m))) →
        Ipv4HasError (wire m) .reservedFlag := fun hm cv => ⟨trusted_w m st hm cv, by
      rw [rsv_w m h6]
      simp only [decide_eq_true_eq]
      omega⟩
    exact ⟨checked_w m st rf, checked_or m st rf⟩
  · rw [next_err s _ o, WP.spec_ok, WP.uncurry'_pair]
    by_cases hm : hl4 m ≤ m.length
    · have nc : ¬ CleanArea m (hl4 m) := by
        rintro ⟨τ, h', -⟩
        rw [opts_prefix m (k + 1) (hl4 m) (by omega), orun_append, hn] at h'
        cases h'
      exact ⟨unclean_w m st hm nc, Or.inr (unclean_or m st hm nc)⟩
    · have tr := trunc_w m st (by omega)
      exact ⟨⟨.truncated, tr⟩, Or.inl tr⟩
  · obtain ⟨ne, v, h20⟩ := st
    have st : Start m := ⟨ne, v, h20⟩
    have hlw := hl_w m ne
    have tlw := tl_w m (by omega)
    rcases fin with ⟨o, nc | ⟨cl, nok⟩⟩ | ⟨cl, short, o⟩ | ⟨cl, le, nc, o⟩ |
      ⟨cl, okc, le, cv, o, hold, len, pay⟩
    · rw [next_err s _ o, WP.spec_ok, WP.uncurry'_pair]
      exact ⟨unclean_w m st hm nc, Or.inr (unclean_or m st hm nc)⟩
    · rw [next_err s _ o, WP.spec_ok, WP.uncurry'_pair]
      have co := contents_or m st hm nok
      refine ⟨?_, Or.inr ?_⟩
      · rcases co with h | ⟨p, h | h | h | h⟩ <;> exact ⟨_, h⟩
      · rcases co with h | ⟨p, h | h | h | h⟩
        · exact Or.inl h
        · exact Or.inr ⟨p, Or.inr (Or.inl h)⟩
        · exact Or.inr ⟨p, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
        · exact Or.inr ⟨p, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
        · exact Or.inr ⟨p, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
    · rw [next_err s _ o, WP.spec_ok, WP.uncurry'_pair]
      have bt : hl4 m ≤ m.length → ChecksumVerifies (wire (m.take (hl4 m))) →
          Ipv4HasError (wire m) .badTotalLength := fun hm cv => ⟨trusted_w m st hm cv, by
        rw [tlw, hlw]; exact short⟩
      exact ⟨checked_w m st bt, Or.inr (checked_or m st bt)⟩
    · rw [next_err s _ o, WP.spec_ok, WP.uncurry'_pair]
      have bc : Ipv4HasError (wire m) .badChecksum := by
        show _ ∧ _ ∧ _ ∧ _
        refine ⟨by rw [len_w]; omega, by rw [ihl_w m ne]; unfold hl4 at h20; omega,
          by rw [len_w, hlw]; exact hm, ?_⟩
        rw [hlw, cv_w]; exact nc
      exact ⟨⟨_, bc⟩, bc⟩
    · rw [next_ok s o, header_eq, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := fields m s.header (hl4 m) h20 hm hold
      obtain ⟨fe, fp⟩ := (clean_w m (hl4 m) h20 hm).mp cl
      refine ⟨trusted_w m st hm cv, by rw [tlw, hlw]; exact le, ?_, by rw [hlw]; exact fe,
        by rw [hlw]; exact fp, by rw [hlw]; exact okc,
        by rw [hlw]; exact accepted_options m (hl4 m) h20 hm cl okc,
        accepted_errors m st hm cv le r6 cl okc,
        f1, ?_, f2, f3, f4, f5, f6, f7, f8, f9, by simp, ?_⟩
      · rw [rsv_w m (by omega)]; exact decide_eq_false (by omega)
      · rw [pay, tlw, hlw]
      · show s.length.val = _
        rw [len, hlw]

end Ipv4HeaderRfc
