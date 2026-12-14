import Ipv4Options.Checks

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

namespace Ipv4Options

local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-! ## The walk over the framed options

`walkOk` reads the framed options in order the way the check does: before
sending, an option whose kind appeared before, or the second source route,
stops it (`onceBad`, on the bits `once_bit` gives), and so does an option that
breaks a rule of its definition (`optErr`). -/

/-- The bit `once_bit` gives a kind and a length. -/
def bitNum (k len : Nat) : Nat :=
  if k = 130 then (if len = 11 then 1 else 0)
  else if k = 131 then 2 else if k = 137 then 4 else if k = 7 then 8
  else if k = 136 then (if len = 4 then 16 else 0)
  else if k = 68 then 32 else 0

/-- The bit of a framed option. -/
def bitOf : RawOption → Nat
  | .single _ => 0
  | .tlv t len _ => bitNum t len

/-- `check_once` refuses: before sending, the bit was seen, or both source
routes are there. -/
def onceBad (s : Bool) (seen b : Nat) : Bool :=
  s && (seen &&& b != 0 || (seen ||| b) &&& 6 == 6)

/-- An option breaks a rule of its definition, or, before sending, is a
Security option that may not be sent. -/
def optErr (s : Bool) (p : Nat) (r : RawOption) : Bool :=
  decide (ipv4OptionErrors p r s ≠ [] ∨ (s = true ∧ SecBadOpt r))

/-- A framed Loose or Strict Source Route whose pointer is not past its
length: a source route that is not complete (RFC 791 3.1: "If the pointer is
greater than the length, the source route is empty"). -/
def openRoute : RawOption → Bool
  | .tlv t len d => decide ((t = 131 ∨ t = 137) ∧ byteAt d 0 ≤ len)
  | .single _ => false

/-- The check's walk over framed options, from the once bits `seen`; `dl`, on
delivery, also stops at a source route that is not complete. -/
def walkOk (s dl : Bool) : Nat → List (Nat × RawOption) → Bool
  | _, [] => true
  | seen, (p, r) :: rest =>
    if onceBad s seen (bitOf r) then false
    else if optErr s p r || (dl && openRoute r) then false
    else walkOk s dl (if s then seen ||| bitOf r else seen) rest

/-- The rules of one framed option in a direction, on numbers, are those of
the framed option: its errors, before sending a Security option that may not
be sent, and on delivery a source route that is not complete. -/
theorem optBadD_iff (s dl : Bool) (pos k len ptr fl : Nat) (d : Bytes)
    (hp : 3 ≤ len → byteAt d 0 = ptr) (hf : 4 ≤ len → byteAt d 1 = fl) :
    optBadD s dl k len ptr fl = (optErr s pos (.tlv k len d) || (dl && openRoute (.tlv k len d))) := by
  unfold optBadD
  rw [optBad_iff s pos k len ptr fl d hp hf]
  simp only [optErr]
  by_cases h3 : 3 ≤ len
  · simp [openBad, openRoute, hp h3]
  · by_cases hk : k = 131 ∨ k = 137
    · have : ipv4OptionErrors pos (.tlv k len d) s ≠ [] := by
        unfold ipv4OptionErrors
        rcases hk with rfl | rfl <;> simp [show len < 3 by omega]
      simp [this]
    · simp only [not_or] at hk
      simp [openBad, openRoute, hk.1, hk.2]

theorem once_spec (k len : U8) : ip.once_bit k len ⦃ b => b.val = bitNum k.val len.val ⦄ := by
  unfold ip.once_bit
  split
  · split
    · rename_i hl
      have : len.val = 11 := by rw [hl]; rfl
      rw [WP.spec_ok]; simp [bitNum, lit, this]
    · rename_i hl
      have : len.val ≠ 11 := fun e => hl (UScalar.eq_of_val_eq (by rw [e]; rfl))
      rw [WP.spec_ok]; simp [bitNum, lit, this]
  · rw [WP.spec_ok]; simp [bitNum, lit]
  · rw [WP.spec_ok]; simp [bitNum, lit]
  · rw [WP.spec_ok]; simp [bitNum, lit]
  · split
    · rename_i hl
      have : len.val = 4 := by rw [hl]; rfl
      rw [WP.spec_ok]; simp [bitNum, lit, this]
    · rename_i hl
      have : len.val ≠ 4 := fun e => hl (UScalar.eq_of_val_eq (by rw [e]; rfl))
      rw [WP.spec_ok]; simp [bitNum, lit, this]
  · rw [WP.spec_ok]; simp [bitNum, lit]
  · rename_i n130 n131 n137 n7 n136 n68
    have a : k.val ≠ 130 := fun h => n130 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have b : k.val ≠ 131 := fun h => n131 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have c : k.val ≠ 137 := fun h => n137 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have d : k.val ≠ 7 := fun h => n7 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have e : k.val ≠ 136 := fun h => n136 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have f : k.val ≠ 68 := fun h => n68 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    rw [WP.spec_ok]; simp [bitNum, a, b, c, d, e, f]

theorem check_once_spec (d : ip.Direction) (seen bit : U8) :
    ip.check_once d seen bit ⦃ r =>
      (onceBad (snd d) seen.val bit.val = true ∧ r = .Err .Option) ∨
      (onceBad (snd d) seen.val bit.val = false ∧ ∃ x : U8, r = .Ok x ∧
        x.val = if snd d then seen.val ||| bit.val else seen.val) ⦄ := by
  unfold ip.check_once
  cases d
  case Receive =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    right; exact ⟨by simp [onceBad, snd], seen, rfl, by simp [snd]⟩
  case Deliver =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    right; exact ⟨by simp [onceBad, snd], seen, rfl, by simp [snd]⟩
  case Send =>
    simp only [bind_ok, ↓reduceIte, lift]
    have va := UScalar.val_and seen bit
    have vo := UScalar.val_or seen bit
    split
    · rename_i h
      have : seen.val &&& bit.val ≠ 0 := by
        intro z; apply (bne_iff_ne).mp h; apply UScalar.eq_of_val_eq; rw [va, z]; rfl
      rw [WP.spec_ok]; left; refine ⟨?_, rfl⟩; simp [onceBad, snd, this]
    · rename_i h
      have z : seen.val &&& bit.val = 0 := by
        have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr h)
        rw [← va, this]; rfl
      have v6 := UScalar.val_and (seen ||| bit) 6#u8
      split
      · rename_i h6
        have : (seen.val ||| bit.val) &&& 6 = 6 := by
          rw [← vo]; have := congrArg UScalar.val h6; rw [v6] at this; simpa using this
        rw [WP.spec_ok]; left; refine ⟨?_, rfl⟩; simp [onceBad, snd, this]
      · rename_i h6
        have : (seen.val ||| bit.val) &&& 6 ≠ 6 := by
          intro e; apply h6; apply UScalar.eq_of_val_eq; rw [v6, vo, show (6#u8 : U8).val = 6 from rfl, e]
        rw [WP.spec_ok]; right
        exact ⟨by simp [onceBad, snd, z, this], _, rfl, by rw [vo]; rfl⟩

/-- The first framed option of a non-empty, cleanly framed area starts at its
first octet and has the bit `once_bit` gives its first two octets. -/
theorem head_item (header : Std.Array U8 60#usize) (L pos : Nat) (hL : L ≤ 60) (hlt : pos < L)
    (herr : (frameIpv4Options pos ((hb header L).drop pos)).error = none) :
    ∃ r rest, (frameIpv4Options pos ((hb header L).drop pos)).items = (pos, r) :: rest ∧
      bitOf r = bitNum (oct header pos) (oct header (pos + 1)) := by
  have hdrop := hb_drop header L pos hL hlt
  have ht := hb_get header L pos hL hlt
  generalize (hb header L)[pos]'(by rw [hb_length header L hL]; exact hlt) = t at hdrop ht
  rw [hdrop] at herr ⊢
  by_cases t0 : t.toNat = 0
  · rw [frame0 _ _ _ t0]
    exact ⟨_, _, rfl, by simp [bitOf, bitNum, ← ht, t0]⟩
  by_cases t1 : t.toNat = 1
  · rw [frame1 _ _ _ t1]
    exact ⟨_, _, rfl, by simp [bitOf, bitNum, ← ht, t1]⟩
  obtain ⟨-, u, hd1, hu, fr⟩ := decomp header L pos hL t t0 t1 herr
  rw [hd1, frame_tlv _ _ _ _ t0 t1 fr]
  exact ⟨_, _, rfl, by simp [bitOf, ← ht, ← hu]⟩

theorem loop_spec (header : Std.Array U8 60#usize) (L : Usize) (d : ip.Direction) (hL : L.val ≤ 60) :
    ∀ (k : Nat) (pos : Usize) (seen : U8), L.val - pos.val ≤ k → pos.val ≤ L.val →
      (frameIpv4Options pos.val ((hb header L.val).drop pos.val)).error = none →
      ip.check_v4_option_contents_loop header L d pos seen ⦃ r => (r = .Ok () ∨ r = .Err .Option) ∧
        (r = .Ok () ↔ walkOk (snd d) (dlv d) seen.val
          (frameIpv4Options pos.val ((hb header L.val).drop pos.val)).items = true) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro pos seen hk hle _
    rw [ip.check_v4_option_contents_loop]
    have : ¬ pos < L := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    rw [hb_drop_nil header L.val pos.val hL (by omega)]
    simp [walkOk, frameIpv4Options]
  | succ k ih =>
    intro pos seen hk hle herr
    by_cases hlt : pos.val < L.val
    · obtain ⟨r0, rest0, hitems, hbit0⟩ := head_item header L.val pos.val hL hlt herr
      have hdrop := hb_drop header L.val pos.val hL hlt
      have ht := hb_get header L.val pos.val hL hlt
      generalize (hb header L.val)[pos.val]'(by rw [hb_length header L.val hL]; exact hlt) = t at hdrop ht
      rw [ip.check_v4_option_contents_loop]
      have hlt' : pos < L := by scalar_tac
      simp only [hlt', ↓reduceIte]
      step as ⟨i0, hi0⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      apply WP.spec_bind (once_spec i0 i2)
      intro bit hbit
      rw [hi0, hi2, hi1] at hbit
      apply WP.spec_bind (check_once_spec d seen bit)
      intro c hc
      rcases hc with ⟨bad0, rfl⟩ | ⟨ok0, x, rfl, hx⟩
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
        refine ⟨Or.inr trivial, ?_⟩
        rw [hitems]
        simp only [reduceCtorEq, false_iff, walkOk]
        rw [hbit0, ← hbit, bad0]
        simp
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply WP.spec_bind (next_spec header pos L d hlt hL)
      intro r hr
      rw [hdrop] at herr hitems ⊢
      rcases hr with ⟨k0, rfl⟩ | ⟨k1, q, rfl, hq⟩ | ⟨k2, s1, rfl⟩ | ⟨k2, -, s2, -, bad, rfl⟩ |
        ⟨k2, -, s2, -, good, q, rfl, hq⟩
      · have t0 : t.toNat = 0 := by rw [ht]; exact k0
        simp only [bind_ok]
        have nil := hb_drop_nil header L.val L.val hL (le_refl _)
        apply WP.spec_mono (ih L x (by omega) (le_refl _) (by rw [nil]; simp [frameIpv4Options]))
        intro r hr
        obtain ⟨h1, h2⟩ := hr
        rw [nil] at h2
        refine ⟨h1, ?_⟩
        rw [h2, frame0 _ _ _ t0]
        have b0 : bitNum (oct header pos.val) (oct header (pos.val + 1)) = 0 := by
          rw [← ht, t0]; simp [bitNum]
        rw [b0] at hbit
        rw [hbit] at ok0
        simp [walkOk, frameIpv4Options, bitOf, ok0, optErr, ipv4OptionErrors, SecBadOpt, openRoute]
      · have t1 : t.toNat = 1 := by rw [ht]; exact k1
        simp only [bind_ok]
        rw [frame1 _ _ _ t1] at herr ⊢
        simp only at herr
        apply WP.spec_mono (ih q x (by omega) (by omega) (by rw [hq]; exact herr))
        intro r hr
        obtain ⟨h1, h2⟩ := hr
        refine ⟨h1, ?_⟩
        have b0 : bitNum (oct header pos.val) (oct header (pos.val + 1)) = 0 := by
          rw [← ht, t1]; simp [bitNum]
        rw [b0] at hbit
        rw [hbit] at ok0 hx
        rw [h2, hq]
        have hx' : x.val = seen.val := by rw [hx]; split <;> simp
        simp [walkOk, bitOf, ok0, optErr, ipv4OptionErrors, SecBadOpt, openRoute, hx']
      · have tn0 : t.toNat ≠ 0 := by omega
        have tn1 : t.toNat ≠ 1 := by omega
        obtain ⟨h1L, u, hd1, hu, good⟩ := decomp header L.val pos.val hL t tn0 tn1 herr
        have hlen : ((hb header L.val).drop (pos.val + 2)).length = L.val - (pos.val + 2) := by
          rw [List.length_drop, hb_length header L.val hL]
        rw [hlen] at good
        exfalso; omega
      · have tn0 : t.toNat ≠ 0 := by omega
        have tn1 : t.toNat ≠ 1 := by omega
        obtain ⟨h1L, u, hd1, hu, fr⟩ := decomp header L.val pos.val hL t tn0 tn1 herr
        simp only [bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        simp only [bind_tc_ok]
        rw [WP.spec_ok]
        refine ⟨Or.inr rfl, ?_⟩
        rw [hd1, frame_tlv _ _ _ _ tn0 tn1 fr]
        simp only [reduceCtorEq, false_iff]
        have hb2 := optBadD_iff (snd d) (dlv d) pos t.toNat u.toNat (oct header (pos.val + 2))
          (oct header (pos.val + 3))
          (((hb header L.val).drop (pos.val + 2)).take (u.toNat - 2))
          (fun h3 => by rw [byteAt_hb header L.val _ _ 0 hL (by omega) (by simp at fr; omega)])
          (fun h4 => by rw [byteAt_hb header L.val _ _ 1 hL (by omega) (by simp at fr; omega)])
        rw [← ht, ← hu] at bad
        rw [bad] at hb2
        have hbt : bitOf (.tlv t.toNat u.toNat (((hb header L.val).drop (pos.val + 2)).take
            (u.toNat - 2))) = bit.val := by
          rw [hbit]; simp [bitOf, ← ht, ← hu]
        simp only [walkOk, hbt, ok0, Bool.false_eq_true, ↓reduceIte, ← hb2]
        simp
      · have tn0 : t.toNat ≠ 0 := by omega
        have tn1 : t.toNat ≠ 1 := by omega
        obtain ⟨h1L, u, hd1, hu, fr⟩ := decomp header L.val pos.val hL t tn0 tn1 herr
        simp only [bind_ok]
        rw [hd1, frame_tlv _ _ _ _ tn0 tn1 fr] at herr ⊢
        simp only at herr
        have rest : ((hb header L.val).drop (pos.val + 2)).drop (u.toNat - 2) =
            (hb header L.val).drop q.val := by
          rw [List.drop_drop, hq, ← hu]; congr 1; simp at fr; omega
        have qpos : pos.val + u.toNat = q.val := by rw [hq, hu]
        rw [rest, qpos] at herr ⊢
        have hqL : q.val ≤ L.val := by
          rw [← qpos]; simp [hb_length header L.val hL] at fr; omega
        apply WP.spec_mono (ih q x (by omega) hqL herr)
        intro r hr
        obtain ⟨h1, h2⟩ := hr
        refine ⟨h1, ?_⟩
        rw [h2]
        have hb2 := optBadD_iff (snd d) (dlv d) pos t.toNat u.toNat (oct header (pos.val + 2))
          (oct header (pos.val + 3))
          (((hb header L.val).drop (pos.val + 2)).take (u.toNat - 2))
          (fun h3 => by rw [byteAt_hb header L.val _ _ 0 hL (by omega) (by simp at fr; omega)])
          (fun h4 => by rw [byteAt_hb header L.val _ _ 1 hL (by omega) (by simp at fr; omega)])
        rw [← ht, ← hu] at good
        rw [good] at hb2
        have hbt : bitOf (.tlv t.toNat u.toNat (((hb header L.val).drop (pos.val + 2)).take
            (u.toNat - 2))) = bit.val := by
          rw [hbit]; simp [bitOf, ← ht, ← hu]
        simp only [walkOk, hbt, ok0, Bool.false_eq_true, ↓reduceIte, ← hb2, hx]
    · rw [ip.check_v4_option_contents_loop]
      have : ¬ pos < L := by scalar_tac
      simp only [this, ↓reduceIte, WP.spec_ok]
      rw [hb_drop_nil header L.val pos.val hL (by omega)]
      simp [walkOk, frameIpv4Options]

/-- The check ends, refusing only with `Option`. -/
theorem loop_total (header : Std.Array U8 60#usize) (L : Usize) (d : ip.Direction) (hL : L.val ≤ 60) :
    ∀ (k : Nat) (pos : Usize) (seen : U8), L.val - pos.val ≤ k →
      ip.check_v4_option_contents_loop header L d pos seen ⦃ r => r = .Ok () ∨ r = .Err .Option ⦄ := by
  intro k
  induction k with
  | zero =>
    intro pos seen hk
    rw [ip.check_v4_option_contents_loop]
    have : ¬ pos < L := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact Or.inl trivial
  | succ k ih =>
    intro pos seen hk
    rw [ip.check_v4_option_contents_loop]
    by_cases hlt : pos.val < L.val
    · have hlt' : pos < L := by scalar_tac
      simp only [hlt', ↓reduceIte]
      step as ⟨i0, _⟩
      step as ⟨i1, _⟩
      step as ⟨i2, _⟩
      apply WP.spec_bind (once_spec i0 i2)
      intro bit _
      apply WP.spec_bind (check_once_spec d seen bit)
      intro c hc
      rcases hc with ⟨-, rfl⟩ | ⟨-, x, rfl, -⟩
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
        exact Or.inr trivial
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply WP.spec_bind (next_spec header pos L d hlt hL)
      intro r hr
      rcases hr with ⟨_, rfl⟩ | ⟨_, q, rfl, hq⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
        ⟨_, _, s2, _, _, q, rfl, hq⟩
      · simp only [bind_ok]
        exact ih L x (by omega)
      · simp only [bind_ok]
        exact ih q x (by omega)
      · simp only [bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        rw [WP.spec_ok]; exact Or.inr rfl
      · simp only [bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        rw [WP.spec_ok]; exact Or.inr rfl
      · simp only [bind_ok]
        exact ih q x (by omega)
    · have : ¬ pos < L := by scalar_tac
      simp only [this, ↓reduceIte, WP.spec_ok]
      exact Or.inl trivial

/-- On receipt the walk passes exactly when no framed option breaks a rule of
its definition. -/
theorem walk_receive (seen : Nat) (items : List (Nat × RawOption)) :
    walkOk false false seen items = true ↔ ∀ p o, (p, o) ∈ items → ipv4OptionErrors p o = [] := by
  induction items generalizing seen with
  | nil => simp [walkOk]
  | cons hd tl ih =>
    obtain ⟨p0, r0⟩ := hd
    simp only [walkOk, onceBad, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      optErr, Bool.false_eq_true, false_and, or_false, List.mem_cons, Prod.mk.injEq]
    by_cases h : ipv4OptionErrors p0 r0 = []
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro a p o m
        rcases m with ⟨rfl, rfl⟩ | m
        · exact h
        · exact a p o m
      · intro a p o m; exact a p o (Or.inr m)
    · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, Bool.false_eq_true,
        false_iff, not_forall]
      exact ⟨p0, r0, Or.inl ⟨rfl, rfl⟩, h⟩

/-- On delivery the walk passes exactly when no framed option breaks a rule of
its definition and no source route is open. -/
theorem walk_deliver (seen : Nat) (items : List (Nat × RawOption)) :
    walkOk false true seen items = true ↔
      ∀ p o, (p, o) ∈ items → ipv4OptionErrors p o = [] ∧ openRoute o = false := by
  induction items generalizing seen with
  | nil => simp [walkOk]
  | cons hd tl ih =>
    obtain ⟨p0, r0⟩ := hd
    by_cases h : ipv4OptionErrors p0 r0 = [] ∧ openRoute r0 = false
    · have hc : (optErr false p0 r0 || (true && openRoute r0)) = false := by
        simp [optErr, h.1, h.2]
      simp only [walkOk, onceBad, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hc, ih]
      constructor
      · intro a p o m
        rcases List.mem_cons.mp m with e | m
        · simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact h
        · exact a p o m
      · intro a p o m; exact a p o (List.mem_cons_of_mem _ m)
    · have hc : (optErr false p0 r0 || (true && openRoute r0)) = true := by
        by_cases e : ipv4OptionErrors p0 r0 = []
        · have : openRoute r0 = true := by simpa [e] using h
          simp [this]
        · simp [optErr, e]
      simp only [walkOk, onceBad, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hc]
      constructor
      · intro hf; cases hf
      · intro a; exact absurd (a p0 r0 (by simp)) h

/-- A run of the check, read twice. -/
theorem spec_both {α : Type} {m : Result α} {P Q : α → Prop} (h1 : m ⦃ P ⦄) (h2 : m ⦃ Q ⦄) :
    m ⦃ fun x => P x ∧ Q x ⦄ := by
  cases m <;> simp_all

/-- The check accepts only an options area the spec frames without error. -/
theorem loop_frames (header : Std.Array U8 60#usize) (L : Usize) (d : ip.Direction) (hL : L.val ≤ 60) :
    ∀ (k : Nat) (pos : Usize) (seen : U8), L.val - pos.val ≤ k → pos.val ≤ L.val →
      ip.check_v4_option_contents_loop header L d pos seen ⦃ r =>
        r = .Ok () → (frameIpv4Options pos.val ((hb header L.val).drop pos.val)).error = none ⦄ := by
  intro k
  induction k with
  | zero =>
    intro pos seen hk hle
    rw [ip.check_v4_option_contents_loop]
    have : ¬ pos < L := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    intro _
    rw [hb_drop_nil header L.val pos.val hL (by omega)]
    simp [frameIpv4Options]
  | succ k ih =>
    intro pos seen hk hle
    by_cases hlt : pos.val < L.val
    · have hdrop := hb_drop header L.val pos.val hL hlt
      have ht := hb_get header L.val pos.val hL hlt
      generalize (hb header L.val)[pos.val]'(by rw [hb_length header L.val hL]; exact hlt) = t at hdrop ht
      rw [ip.check_v4_option_contents_loop]
      have hlt' : pos < L := by scalar_tac
      simp only [hlt', ↓reduceIte]
      step as ⟨i0, hi0⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      apply WP.spec_bind (once_spec i0 i2)
      intro bit _
      apply WP.spec_bind (check_once_spec d seen bit)
      intro c hc
      rcases hc with ⟨-, rfl⟩ | ⟨-, x, rfl, -⟩
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
        intro h; cases h
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply WP.spec_bind (next_spec header pos L d hlt hL)
      intro r hr
      rw [hdrop]
      rcases hr with ⟨k0, rfl⟩ | ⟨k1, q, rfl, hq⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
        ⟨k2, h1L, s2, hend, _, q, rfl, hq⟩
      · have t0 : t.toNat = 0 := by rw [ht]; exact k0
        simp only [bind_ok]
        apply WP.spec_mono (loop_total header L d hL (L.val - L.val) L x (by omega))
        intro _ _ _
        rw [frame0 _ _ _ t0]
      · have t1 : t.toNat = 1 := by rw [ht]; exact k1
        simp only [bind_ok]
        apply WP.spec_mono (ih q x (by omega) (by omega))
        intro r hr hok
        rw [frame1 _ _ _ t1]
        have := hr hok
        rw [hq] at this
        exact this
      · simp only [bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        rw [WP.spec_ok]; intro h; cases h
      · simp only [bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        rw [WP.spec_ok]; intro h; cases h
      · have tn0 : t.toNat ≠ 0 := by omega
        have tn1 : t.toNat ≠ 1 := by omega
        have hd1 := hb_drop header L.val (pos.val + 1) hL h1L
        have hu := hb_get header L.val (pos.val + 1) hL h1L
        generalize (hb header L.val)[pos.val + 1]'(by rw [hb_length header L.val hL]; exact h1L) = u at hd1 hu
        have hlen : ((hb header L.val).drop (pos.val + 2)).length = L.val - (pos.val + 2) := by
          rw [List.length_drop, hb_length header L.val hL]
        have fr : ¬ (u.toNat < 2 ∨ u.toNat - 2 > ((hb header L.val).drop (pos.val + 2)).length) := by
          rw [hlen]; omega
        simp only [bind_ok]
        apply WP.spec_mono (ih q x (by omega) (by omega))
        intro r hr hok
        rw [hd1, frame_tlv _ _ _ _ tn0 tn1 fr]
        have rest : ((hb header L.val).drop (pos.val + 2)).drop (u.toNat - 2) =
            (hb header L.val).drop q.val := by
          rw [List.drop_drop, hq, ← hu]; congr 1; omega
        have qpos : pos.val + u.toNat = q.val := by rw [hq, hu]
        simp only
        rw [rest, qpos]
        exact hr hok
    · rw [ip.check_v4_option_contents_loop]
      have : ¬ pos < L := by scalar_tac
      simp only [this, ↓reduceIte, WP.spec_ok]
      intro _
      rw [hb_drop_nil header L.val pos.val hL (by omega)]
      simp [frameIpv4Options]

/-- `check_v4_option_contents` on delivery to this host, over a header of `L`
octets: it refuses only with `Option`, and accepts exactly when the spec frames
the options area without error, no framed option breaks a rule of its
definition, and no source route is open. -/
theorem contents_deliver (header : Std.Array U8 60#usize) (L : Usize) (h20 : 20 ≤ L.val)
    (hL : L.val ≤ 60) :
    ip.check_v4_option_contents header L .Deliver ⦃ r => (r = .Ok () ∨ r = .Err .Option) ∧
      (r = .Ok () ↔ (frameIpv4Options 20 ((hb header L.val).drop 20)).error = none ∧
        ∀ p o, (p, o) ∈ (frameIpv4Options 20 ((hb header L.val).drop 20)).items →
          ipv4OptionErrors p o = [] ∧ openRoute o = false) ⦄ := by
  have v : (20#usize : Usize).val = 20 := by simp
  by_cases hfr : (frameIpv4Options 20 ((hb header L.val).drop 20)).error = none
  · have := loop_spec header L .Deliver hL (L.val - 20) 20#usize 0#u8 (by rw [v])
      (by rw [v]; exact h20) (by rw [v]; exact hfr)
    rw [v] at this
    apply WP.spec_mono this
    intro r ⟨a, b⟩
    exact ⟨a, b.trans ((walk_deliver _ _).trans ⟨fun h => ⟨hfr, h⟩, fun h => h.2⟩)⟩
  · have hf := loop_frames header L .Deliver hL (L.val - 20) 20#usize 0#u8 (by rw [v])
      (by rw [v]; exact h20)
    have ht := loop_total header L .Deliver hL (L.val - 20) 20#usize 0#u8 (by rw [v])
    rw [v] at hf
    apply WP.spec_mono (spec_both hf ht)
    intro r ⟨a, b⟩
    refine ⟨b, fun h => absurd (a h) hfr, fun h => absurd h.1 hfr⟩

/-- `check_v4_option_contents` on receipt, over a header of `L` octets whose
options area the spec frames without error: it refuses only with `Option`,
and accepts exactly when no framed option breaks a rule of its definition. -/
theorem contents_spec (header : Std.Array U8 60#usize) (L : Usize) (h20 : 20 ≤ L.val)
    (hL : L.val ≤ 60) (hfr : (frameIpv4Options 20 ((hb header L.val).drop 20)).error = none) :
    ip.check_v4_option_contents header L .Receive ⦃ r => (r = .Ok () ∨ r = .Err .Option) ∧
      (r = .Ok () ↔ AllOk (frameIpv4Options 20 ((hb header L.val).drop 20))) ⦄ := by
  have v : (20#usize : Usize).val = 20 := by simp
  have := loop_spec header L .Receive hL (L.val - 20) 20#usize 0#u8 (by rw [v])
    (by rw [v]; exact h20) (by rw [v]; exact hfr)
  rw [v] at this
  apply WP.spec_mono this
  intro r ⟨a, b⟩
  exact ⟨a, b.trans (walk_receive _ _)⟩

/-- `check_v4_option_contents` ends, refusing only with `Option`. -/
theorem contents_total (header : Std.Array U8 60#usize) (L : Usize) (d : ip.Direction)
    (hL : L.val ≤ 60) :
    ip.check_v4_option_contents header L d ⦃ r => r = .Ok () ∨ r = .Err .Option ⦄ :=
  loop_total header L d hL L.val 20#usize 0#u8 (by omega)

end Ipv4Options
