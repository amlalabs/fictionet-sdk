import FictionetProtoIp
import IpProtoSpec

/-! # The contents of the IPv4 options against RFC 791 3.1

`ip::check_v4_option_contents`, the check the IPv4 header reader runs once a
header's options are framed, stated against the spec's framing
(`frameIpv4Options`) and the rules each option breaks (`ipv4OptionErrors`):
over a framed area it refuses (`Option`) exactly when some option breaks a
rule (`loop_spec`), and it always ends (`loop_total`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

namespace Ipv4Options

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l


/-- The receive rules of one Internet Timestamp, on numbers. -/
def tsBad (len ptr fl : Nat) : Bool := decide (
  len < 4 ∨ ptr < 5 ∨ ¬ (fl % 16 = 0 ∨ fl % 16 = 1 ∨ fl % 16 = 3) ∨
  (len < ptr ∧ fl / 16 = 15) ∨
  (ptr ≤ len ∧ ((ptr - 5) % (if fl % 16 = 0 then 4 else 8) ≠ 0 ∨
    ptr + (if fl % 16 = 0 then 4 else 8) - 1 > len)))

/-- The rules of a route option, on numbers. -/
def routeBad (len ptr : Nat) : Bool := decide (
  len < 3 ∨ (len - 3) % 4 ≠ 0 ∨ ptr < 4 ∨ (ptr ≤ len ∧ (ptr % 4 ≠ 0 ∨ ptr + 3 > len)))

/-- The rules of one option, on numbers. -/
def optBad (k len ptr fl : Nat) : Bool :=
  if k = 68 then tsBad len ptr fl
  else if k = 131 ∨ k = 137 ∨ k = 7 then routeBad len ptr
  else decide (k = 148 ∧ len ≠ 4)

theorem and15 (x : U8) : (x &&& 15#u8).val = x.val % 16 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.val 4

theorem u8_eq_lit (x : U8) (n : Nat) (y : U8) (hy : y.val = n) : (x = y) ↔ x.val = n := by
  constructor
  · rintro rfl; exact hy
  · intro h; exact UScalar.eq_of_val_eq (by rw [h, hy])

theorem lit (n : BitVec 8) : (UScalar.mk n : U8).val = n.toNat := rfl

/-- One flag's branch of the timestamp rules. -/
theorem ts_branch (size pointer flags : U8) (e : U16) (he : e.val = 4 ∨ e.val = 8)
    (h4 : 4 ≤ size.val) (h5 : 5 ≤ pointer.val)
    (hfl : flags.val % 16 = 0 ∨ flags.val % 16 = 1 ∨ flags.val % 16 = 3)
    (hent : e.val = if flags.val % 16 = 0 then 4 else 8) :
    (if pointer > size then do
        let i1 ← flags >>> 4#i32
        ok (decide (i1 = 15#u8))
      else do
        let i2 ← UScalar.cast .U16 pointer - 5#u16
        let b ← core.num.U16.is_multiple_of i2 e
        if b then do
          let i4 ← UScalar.cast .U16 pointer + e
          let i5 ← i4 - 1#u16
          ok (decide (i5 > UScalar.cast .U16 size))
        else ok true) ⦃ b => b = tsBad size.val pointer.val flags.val ⦄ := by
  have hs := size.hBounds
  have hp := pointer.hBounds
  have cp := U8.cast_U16_val_eq pointer
  have cs := U8.cast_U16_val_eq size
  split
  · rename_i gt
    have : size.val < pointer.val := by scalar_tac
    step as ⟨i1, hi1⟩
    have : i1.val = flags.val / 16 := by rw [hi1]; simp [Nat.shiftRight_eq_div_pow]
    simp only [tsBad, u8_eq_lit i1 15 15#u8 rfl, this]
    simp only [decide_eq_decide]
    constructor
    · intro h; right; right; right; left; exact ⟨by omega, h⟩
    · intro h; omega
  · rename_i le
    have hle : pointer.val ≤ size.val := by scalar_tac
    step as ⟨i2, hi2⟩
    step as ⟨b, hb⟩
    split
    · rename_i hm
      have hmax : (UScalar.cast .U16 pointer).val + e.val ≤ U16.max := by
        rw [cp]; rcases he with h | h <;> rw [h] <;> scalar_tac
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      simp only [tsBad, decide_eq_decide, gt_iff_lt, UScalar.lt_equiv]
      have hm' : i2.val % e.val = 0 := by rw [← hb]; exact hm
      rw [hi2, cp] at hm'
      rw [hi5, hi4, cp, cs, ← hent]
      constructor
      · intro h; right; right; right; right; exact ⟨hle, Or.inr (by omega)⟩
      · intro h; omega
    · rename_i hm
      rw [WP.spec_ok]
      have hm' : ¬ i2.val % e.val = 0 := by rw [← hb]; exact hm
      rw [hi2, cp, hent] at hm'
      simp only [tsBad]
      symm
      simp only [decide_eq_true_eq]
      right; right; right; right; exact ⟨hle, Or.inl hm'⟩

theorem ts_spec (size pointer flags : U8) :
    ip.timestamp_breaks size pointer flags ⦃ b => b = tsBad size.val pointer.val flags.val ⦄ := by
  unfold ip.timestamp_breaks
  have a := and15 flags
  simp only [lift, bind_ok]
  split
  · have : size.val < 4 := by scalar_tac
    rw [WP.spec_ok]; simp [tsBad, this]
  split
  · have : pointer.val < 5 := by scalar_tac
    rw [WP.spec_ok]; simp [tsBad, this]
  have h4 : 4 ≤ size.val := by scalar_tac
  have h5 : 5 ≤ pointer.val := by scalar_tac
  split
  · rename_i heq
    have f : flags.val % 16 = 0 := by rw [← a, heq]; rfl
    exact ts_branch size pointer flags 4#u16 (by simp) h4 h5 (by omega) (by simp [f])
  · rename_i heq
    have f : flags.val % 16 = 1 := by rw [← a, heq]; rfl
    exact ts_branch size pointer flags 8#u16 (by simp) h4 h5 (by omega) (by simp [f])
  · rename_i heq
    have f : flags.val % 16 = 3 := by rw [← a, heq]; rfl
    exact ts_branch size pointer flags 8#u16 (by simp) h4 h5 (by omega) (by simp [f])
  · rename_i n0 n1 n3
    have f0 : flags.val % 16 ≠ 0 := fun h => n0 (UScalar.eq_of_val_eq (by rw [a, h]; rfl))
    have f1 : flags.val % 16 ≠ 1 := fun h => n1 (UScalar.eq_of_val_eq (by rw [a, h]; rfl))
    have f3 : flags.val % 16 ≠ 3 := fun h => n3 (UScalar.eq_of_val_eq (by rw [a, h]; rfl))
    rw [WP.spec_ok]
    simp [tsBad, f0, f1, f3]

theorem route_spec (size pointer : U8) :
    ip.route_breaks size pointer ⦃ b => b = routeBad size.val pointer.val ⦄ := by
  unfold ip.route_breaks
  split
  · have : size.val < 3 := by scalar_tac
    rw [WP.spec_ok]; simp [routeBad, this]
  have h3 : 3 ≤ size.val := by scalar_tac
  step as ⟨i, hi⟩
  step as ⟨b, hb⟩
  split
  · rename_i hm
    have hm' : i.val % 4 = 0 := by rw [← hb]; exact hm
    rw [hi] at hm'
    split
    · have : pointer.val < 4 := by scalar_tac
      rw [WP.spec_ok]; simp [routeBad, this]
    have h4 : 4 ≤ pointer.val := by scalar_tac
    split
    · have : size.val < pointer.val := by scalar_tac
      rw [WP.spec_ok]; simp [routeBad]; omega
    have hle : pointer.val ≤ size.val := by scalar_tac
    step as ⟨b1, hb1⟩
    split
    · rename_i hp
      have hp' : pointer.val % 4 = 0 := by rw [← hb1]; exact hp
      rw [WP.spec_ok]
      simp only [routeBad, gt_iff_lt, UScalar.lt_equiv, decide_eq_decide, hi]
      omega
    · rename_i hp
      have hp' : ¬ pointer.val % 4 = 0 := by rw [← hb1]; exact hp
      rw [WP.spec_ok]; simp [routeBad]; omega
  · rename_i hm
    have hm' : ¬ i.val % 4 = 0 := by rw [← hb]; exact hm
    rw [hi] at hm'
    rw [WP.spec_ok]; simp [routeBad]; omega

theorem option_spec (kind size pointer flags : U8) :
    ip.option_breaks kind size pointer flags ⦃ b => b = optBad kind.val size.val pointer.val flags.val ⦄ := by
  unfold ip.option_breaks
  split
  · simpa [optBad, lit] using ts_spec size pointer flags
  · simpa [optBad, lit] using route_spec size pointer
  · simpa [optBad, lit] using route_spec size pointer
  · simpa [optBad, lit] using route_spec size pointer
  · rw [WP.spec_ok]
    simp only [optBad, lit]
    simp only [ne_eq]
    by_cases h : size.val = 4
    · have : size = 4#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
      simp [this]
    · have : size ≠ 4#u8 := fun e => h (by rw [e]; rfl)
      simp [this, h]
  · rename_i n68 n7 n131 n137 n148
    have a : kind.val ≠ 68 := fun h => n68 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have b : kind.val ≠ 7 := fun h => n7 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have c : kind.val ≠ 131 := fun h => n131 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have d : kind.val ≠ 137 := fun h => n137 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have e : kind.val ≠ 148 := fun h => n148 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    rw [WP.spec_ok]; simp [optBad, a, b, c, d, e]

theorem optBad_iff (pos k len ptr fl : Nat) (d : Bytes)
    (hp : 3 ≤ len → byteAt d 0 = ptr) (hf : 4 ≤ len → byteAt d 1 = fl) :
    optBad k len ptr fl = decide (ipv4OptionErrors pos (.tlv k len d) ≠ []) := by
  unfold ipv4OptionErrors optBad
  by_cases k68 : k = 68
  · subst k68
    simp only [↓reduceIte]
    by_cases l4 : len < 4
    · simp [tsBad, l4]
    · rw [hp (by omega), hf (by omega)]
      simp only [tsBad, l4, ↓reduceIte]
      split_ifs <;> simp_all
  · simp only [k68, ↓reduceIte]
    by_cases kr : k = 131 ∨ k = 137 ∨ k = 7
    · simp only [kr, ↓reduceIte]
      by_cases l3 : len < 3
      · simp [routeBad, l3]
      · rw [hp (by omega)]
        simp only [routeBad, l3, ↓reduceIte]
        split_ifs <;> simp_all
    · simp only [kr, ↓reduceIte]
      by_cases ka : k = 148 ∧ len ≠ 4
      · simp [ka]
      · simp [ka]

/-- The octet at `i` of the header, zero past its sixty. -/
def oct (header : Std.Array U8 60#usize) (i : Nat) : Nat := if i < 60 then header.val[i]!.val else 0

@[step] theorem octet_spec (header : Std.Array U8 60#usize) (i : Usize) :
    ip.octet header i ⦃ x => x.val = oct header i.val ⦄ := by
  unfold ip.octet oct
  split
  · rename_i h
    have h' : i.val < 60 := by scalar_tac
    have hl : i.val < header.val.length := by simp; omega
    simp only [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl,
      getElem!_pos header.val i.val hl, WP.spec_ok, h', ↓reduceIte]
  · rename_i h
    have h' : ¬ i.val < 60 := by scalar_tac
    rw [WP.spec_ok]; simp [h']

/-- What the step over one option gives. -/
theorem next_spec (header : Std.Array U8 60#usize) (pos L : Usize) (hpos : pos.val < L.val)
    (hL : L.val ≤ 60) :
    ip.next_v4_option header pos L ⦃ r =>
      (oct header pos.val = 0 ∧ r = .Ok L) ∨
      (oct header pos.val = 1 ∧ ∃ q : Usize, r = .Ok q ∧ q.val = pos.val + 1) ∨
      (2 ≤ oct header pos.val ∧ oct header (pos.val + 1) < 2 ∧ r = .Err .Option) ∨
      (2 ≤ oct header pos.val ∧ 2 ≤ oct header (pos.val + 1) ∧
        optBad (oct header pos.val) (oct header (pos.val + 1)) (oct header (pos.val + 2))
          (oct header (pos.val + 3)) = true ∧ r = .Err .Option) ∨
      (2 ≤ oct header pos.val ∧ 2 ≤ oct header (pos.val + 1) ∧
        optBad (oct header pos.val) (oct header (pos.val + 1)) (oct header (pos.val + 2))
          (oct header (pos.val + 3)) = false ∧
        ∃ q : Usize, r = .Ok q ∧ q.val = pos.val + oct header (pos.val + 1)) ⦄ := by
  unfold ip.next_v4_option
  step as ⟨kind, hk⟩
  split
  · rename_i h0
    have : kind.val = 0 := by rw [h0]; rfl
    rw [WP.spec_ok]; left; exact ⟨by omega, rfl⟩
  split
  · rename_i h0 h1
    have : kind.val = 1 := by rw [h1]; rfl
    step as ⟨q, hq⟩
    right; left; exact ⟨by omega, q, rfl, hq⟩
  rename_i h0 h1
  have k2 : 2 ≤ kind.val := by
    have a : kind.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have b : kind.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    omega
  step as ⟨i, hi⟩
  step as ⟨size, hsize⟩
  step as ⟨i1, hi1⟩
  step as ⟨pointer, hpointer⟩
  step as ⟨i2, hi2⟩
  step as ⟨flags, hflags⟩
  rw [hi] at hsize; rw [hi1] at hpointer; rw [hi2] at hflags
  split
  · have : size.val < 2 := by scalar_tac
    rw [WP.spec_ok]; right; right; left; exact ⟨by omega, by omega, rfl⟩
  have s2 : 2 ≤ size.val := by scalar_tac
  apply WP.spec_bind (option_spec kind size pointer flags)
  intro b hb
  rw [hk, hsize, hpointer, hflags] at hb
  split
  · rename_i hbt
    rw [WP.spec_ok]; right; right; right; left
    exact ⟨by omega, by omega, by rw [← hb]; exact hbt, rfl⟩
  · rename_i hbf
    simp only [lift, bind_ok]
    step as ⟨q, hq⟩
    right; right; right; right
    refine ⟨by omega, by omega, by rw [← hb]; simpa using hbf, q, rfl, ?_⟩
    rw [hq, core.convert.num.FromUsizeU8.from_val_eq, hsize]


/-- The header's first `L` octets, as the spec reads them. -/
abbrev hb (header : Std.Array U8 60#usize) (L : Nat) : Bytes := (wire header.val).take L

theorem hb_length (header : Std.Array U8 60#usize) (L : Nat) (hL : L ≤ 60) :
    (hb header L).length = L := by simp [hb]; omega

theorem hb_get (header : Std.Array U8 60#usize) (L i : Nat) (hL : L ≤ 60) (hi : i < L) :
    ((hb header L)[i]'(by rw [hb_length header L hL]; exact hi)).toNat = oct header i := by
  have h60 : i < 60 := by omega
  have hl : i < header.val.length := by simp; omega
  simp [hb, oct, h60]

theorem hb_drop (header : Std.Array U8 60#usize) (L i : Nat) (hL : L ≤ 60) (hi : i < L) :
    (hb header L).drop i = (hb header L)[i]'(by rw [hb_length header L hL]; exact hi) ::
      (hb header L).drop (i + 1) :=
  List.drop_eq_getElem_cons _

theorem hb_drop_nil (header : Std.Array U8 60#usize) (L i : Nat) (hL : L ≤ 60) (hi : L ≤ i) :
    (hb header L).drop i = [] := by
  apply List.drop_eq_nil_of_le; rw [hb_length header L hL]; exact hi

/-- The items of a framing all break no rule. -/
def AllOk (f : OptionFraming) : Prop := ∀ p o, (p, o) ∈ f.items → ipv4OptionErrors p o = []

theorem frame0 (pos : Nat) (t : UInt8) (rest : Bytes) (h : t.toNat = 0) :
    frameIpv4Options pos (t :: rest) =
      { items := [(pos, .single 0)], padStart := pos + 1, padding := rest, error := none } := by
  rw [frameIpv4Options.eq_def]; simp [h]

theorem frame1 (pos : Nat) (t : UInt8) (rest : Bytes) (h : t.toNat = 1) :
    frameIpv4Options pos (t :: rest) =
      { frameIpv4Options (pos + 1) rest with
        items := (pos, .single 1) :: (frameIpv4Options (pos + 1) rest).items } := by
  rw [frameIpv4Options.eq_def]; simp [h]

theorem frame_short (pos : Nat) (t : UInt8) (h0 : t.toNat ≠ 0) (h1 : t.toNat ≠ 1) :
    (frameIpv4Options pos [t]).error ≠ none := by
  rw [frameIpv4Options]; simp [h0, h1]

theorem frame_bad (pos : Nat) (t len : UInt8) (data : Bytes) (h0 : t.toNat ≠ 0) (h1 : t.toNat ≠ 1)
    (bad : len.toNat < 2 ∨ len.toNat - 2 > data.length) :
    (frameIpv4Options pos (t :: len :: data)).error ≠ none := by
  rw [frameIpv4Options]
  have : len.toNat ≤ 1 ∨ data.length < len.toNat - 2 := by omega
  simp [h0, h1, this]

theorem frame_tlv (pos : Nat) (t len : UInt8) (data : Bytes) (h0 : t.toNat ≠ 0) (h1 : t.toNat ≠ 1)
    (good : ¬ (len.toNat < 2 ∨ len.toNat - 2 > data.length)) :
    frameIpv4Options pos (t :: len :: data) =
      { frameIpv4Options (pos + len.toNat) (data.drop (len.toNat - 2)) with
        items := (pos, .tlv t.toNat len.toNat (data.take (len.toNat - 2))) ::
          (frameIpv4Options (pos + len.toNat) (data.drop (len.toNat - 2))).items } := by
  rw [frameIpv4Options]; simp only [h0, h1, good, ↓reduceIte]

/-- A multi-octet option the framing accepts has its length octet in the header. -/
theorem decomp (header : Std.Array U8 60#usize) (L pos : Nat) (hL : L ≤ 60) (t : UInt8)
    (tn0 : t.toNat ≠ 0) (tn1 : t.toNat ≠ 1)
    (herr : (frameIpv4Options pos (t :: (hb header L).drop (pos + 1))).error = none) :
    pos + 1 < L ∧ ∃ u : UInt8, (hb header L).drop (pos + 1) = u :: (hb header L).drop (pos + 2) ∧
      u.toNat = oct header (pos + 1) ∧ ¬ (u.toNat < 2 ∨ u.toNat - 2 > ((hb header L).drop (pos + 2)).length) := by
  by_cases h1L : pos + 1 < L
  · refine ⟨h1L, ?_⟩
    have hd1 := hb_drop header L (pos + 1) hL h1L
    have hu := hb_get header L (pos + 1) hL h1L
    generalize (hb header L)[pos + 1]'(by rw [hb_length header L hL]; exact h1L) = u at hd1 hu
    refine ⟨u, hd1, hu, fun bad => ?_⟩
    rw [hd1] at herr
    exact frame_bad pos t u _ tn0 tn1 bad herr
  · rw [hb_drop_nil header L (pos + 1) hL (by omega)] at herr
    exact absurd herr (frame_short pos t tn0 tn1)

theorem byteAt_hb (header : Std.Array U8 60#usize) (L j n i : Nat) (hL : L ≤ 60) (hi : i < n)
    (hji : j + i < L) : byteAt (((hb header L).drop j).take n) i = oct header (j + i) := by
  have := hb_get header L (j + i) hL hji
  unfold byteAt
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop,
    List.getElem?_eq_getElem (by rw [hb_length header L hL]; exact hji)]
  simpa using this

theorem loop_spec (header : Std.Array U8 60#usize) (L : Usize) (hL : L.val ≤ 60) :
    ∀ (k : Nat) (pos : Usize), L.val - pos.val ≤ k → pos.val ≤ L.val →
      (frameIpv4Options pos.val ((hb header L.val).drop pos.val)).error = none →
      ip.check_v4_option_contents_loop header L pos ⦃ r => (r = .Ok () ∨ r = .Err .Option) ∧
        (r = .Ok () ↔ AllOk (frameIpv4Options pos.val ((hb header L.val).drop pos.val))) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro pos hk hle _
    have he : pos.val = L.val := by omega
    rw [ip.check_v4_option_contents_loop]
    have : ¬ pos < L := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    rw [hb_drop_nil header L.val pos.val hL (by omega)]
    simp [AllOk, frameIpv4Options]
  | succ k ih =>
    intro pos hk hle herr
    by_cases hlt : pos.val < L.val
    · have hdrop := hb_drop header L.val pos.val hL hlt
      have ht := hb_get header L.val pos.val hL hlt
      generalize (hb header L.val)[pos.val]'(by rw [hb_length header L.val hL]; exact hlt) = t at hdrop ht
      rw [ip.check_v4_option_contents_loop]
      have hlt' : pos < L := by scalar_tac
      simp only [hlt', ↓reduceIte]
      apply WP.spec_bind (next_spec header pos L hlt hL)
      intro r hr
      rw [hdrop] at herr ⊢
      rcases hr with ⟨k0, rfl⟩ | ⟨k1, q, rfl, hq⟩ | ⟨k2, s1, rfl⟩ | ⟨k2, s2, bad, rfl⟩ |
        ⟨k2, s2, good, q, rfl, hq⟩
      · have t0 : t.toNat = 0 := by rw [ht]; exact k0
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have nil := hb_drop_nil header L.val L.val hL (le_refl _)
        apply WP.spec_mono (ih L (by omega) (le_refl _) (by rw [nil]; simp [frameIpv4Options]))
        intro r hr
        obtain ⟨h1, h2⟩ := hr
        rw [nil] at h2
        refine ⟨h1, ?_⟩
        rw [h2, frame0 _ _ _ t0]
        simp [AllOk, frameIpv4Options, ipv4OptionErrors]
      · have t1 : t.toNat = 1 := by rw [ht]; exact k1
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        rw [frame1 _ _ _ t1] at herr ⊢
        simp only at herr
        apply WP.spec_mono (ih q (by omega) (by omega) (by rw [hq]; exact herr))
        intro r hr
        obtain ⟨h1, h2⟩ := hr
        refine ⟨h1, ?_⟩
        rw [h2, hq]
        simp only [AllOk, List.mem_cons]
        constructor
        · intro h p o m
          rcases m with e | m
          · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; simp [ipv4OptionErrors]
          · exact h p o m
        · intro h p o m; exact h p o (Or.inr m)
      · have tn0 : t.toNat ≠ 0 := by omega
        have tn1 : t.toNat ≠ 1 := by omega
        obtain ⟨_, u, hd1, hu, good⟩ := decomp header L.val pos.val hL t tn0 tn1 herr
        exact absurd (by omega : u.toNat < 2) (fun h => good (Or.inl h))
      · have tn0 : t.toNat ≠ 0 := by omega
        have tn1 : t.toNat ≠ 1 := by omega
        obtain ⟨h1L, u, hd1, hu, fr⟩ := decomp header L.val pos.val hL t tn0 tn1 herr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        simp only [bind_tc_ok]
        rw [WP.spec_ok]
        refine ⟨Or.inr rfl, ?_⟩
        rw [hd1, frame_tlv _ _ _ _ tn0 tn1 fr]
        simp only [AllOk, List.mem_cons, reduceCtorEq, false_iff]
        intro h
        have e := h pos _ (Or.inl rfl)
        have hb2 := optBad_iff pos t.toNat u.toNat (oct header (pos.val + 2)) (oct header (pos.val + 3))
          (((hb header L.val).drop (pos.val + 2)).take (u.toNat - 2))
          (fun h3 => by rw [byteAt_hb header L.val _ _ 0 hL (by omega) (by simp at fr; omega)])
          (fun h4 => by rw [byteAt_hb header L.val _ _ 1 hL (by omega) (by simp at fr; omega)])
        rw [← ht, ← hu] at bad
        rw [bad, e] at hb2
        simp at hb2
      · have tn0 : t.toNat ≠ 0 := by omega
        have tn1 : t.toNat ≠ 1 := by omega
        obtain ⟨h1L, u, hd1, hu, fr⟩ := decomp header L.val pos.val hL t tn0 tn1 herr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        rw [hd1, frame_tlv _ _ _ _ tn0 tn1 fr] at herr ⊢
        simp only at herr
        have rest : ((hb header L.val).drop (pos.val + 2)).drop (u.toNat - 2) =
            (hb header L.val).drop q.val := by
          rw [List.drop_drop, hq, ← hu]; congr 1; simp at fr; omega
        have qpos : pos.val + u.toNat = q.val := by rw [hq, hu]
        rw [rest, qpos] at herr ⊢
        have hqL : q.val ≤ L.val := by
          rw [← qpos]; simp [hb_length header L.val hL] at fr; omega
        apply WP.spec_mono (ih q (by omega) hqL herr)
        intro r hr
        obtain ⟨h1, h2⟩ := hr
        refine ⟨h1, ?_⟩
        rw [h2]
        have hb2 := optBad_iff pos t.toNat u.toNat (oct header (pos.val + 2)) (oct header (pos.val + 3))
          (((hb header L.val).drop (pos.val + 2)).take (u.toNat - 2))
          (fun h3 => by rw [byteAt_hb header L.val _ _ 0 hL (by omega) (by simp at fr; omega)])
          (fun h4 => by rw [byteAt_hb header L.val _ _ 1 hL (by omega) (by simp at fr; omega)])
        rw [← ht, ← hu] at good
        rw [good] at hb2
        simp only [AllOk, List.mem_cons]
        constructor
        · intro h p o m
          rcases m with e | m
          · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
            simpa using hb2.symm
          · exact h p o m
        · intro h p o m; exact h p o (Or.inr m)
    · rw [ip.check_v4_option_contents_loop]
      have : ¬ pos < L := by scalar_tac
      simp only [this, ↓reduceIte, WP.spec_ok]
      rw [hb_drop_nil header L.val pos.val hL (by omega)]
      simp [AllOk, frameIpv4Options]

/-- The check ends, refusing only with `Option`. -/
theorem loop_total (header : Std.Array U8 60#usize) (L : Usize) (hL : L.val ≤ 60) :
    ∀ (k : Nat) (pos : Usize), L.val - pos.val ≤ k →
      ip.check_v4_option_contents_loop header L pos ⦃ r => r = .Ok () ∨ r = .Err .Option ⦄ := by
  intro k
  induction k with
  | zero =>
    intro pos hk
    rw [ip.check_v4_option_contents_loop]
    have : ¬ pos < L := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact Or.inl trivial
  | succ k ih =>
    intro pos hk
    rw [ip.check_v4_option_contents_loop]
    by_cases hlt : pos.val < L.val
    · have hlt' : pos < L := by scalar_tac
      simp only [hlt', ↓reduceIte]
      apply WP.spec_bind (next_spec header pos L hlt hL)
      intro r hr
      rcases hr with ⟨_, rfl⟩ | ⟨_, q, rfl, hq⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, s2, _, q, rfl, hq⟩
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        exact ih L (by omega)
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        exact ih q (by omega)
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        rw [WP.spec_ok]; exact Or.inr rfl
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        rw [WP.spec_ok]; exact Or.inr rfl
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        exact ih q (by omega)
    · have : ¬ pos < L := by scalar_tac
      simp only [this, ↓reduceIte, WP.spec_ok]
      exact Or.inl trivial

/-- `check_v4_option_contents` over a header of `L` octets whose options area
the spec frames without error: it refuses only with `Option`, and accepts
exactly when no framed option breaks a rule of its definition. -/
theorem contents_spec (header : Std.Array U8 60#usize) (L : Usize) (h20 : 20 ≤ L.val)
    (hL : L.val ≤ 60) (hfr : (frameIpv4Options 20 ((hb header L.val).drop 20)).error = none) :
    ip.check_v4_option_contents header L ⦃ r => (r = .Ok () ∨ r = .Err .Option) ∧
      (r = .Ok () ↔ AllOk (frameIpv4Options 20 ((hb header L.val).drop 20))) ⦄ := by
  have v : (20#usize : Usize).val = 20 := by simp
  have := loop_spec header L hL (L.val - 20) 20#usize (by rw [v]) (by rw [v]; exact h20)
    (by rw [v]; exact hfr)
  rw [v] at this
  exact this

/-- `check_v4_option_contents` ends, refusing only with `Option`. -/
theorem contents_total (header : Std.Array U8 60#usize) (L : Usize) (hL : L.val ≤ 60) :
    ip.check_v4_option_contents header L ⦃ r => r = .Ok () ∨ r = .Err .Option ⦄ :=
  loop_total header L hL L.val 20#usize (by omega)

end Ipv4Options
