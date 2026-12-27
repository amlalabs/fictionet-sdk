import Ipv6Walk.Relations

/-! # The Fragment header: `ipv6.fragment` meets the spec's walk -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6Walk

open Ipv6WalkInternal

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

variable {R : Type} {inst : ipv6.Recognizes R} {cfg : Ipv6Config} (hrep : Represents inst cfg)
-- `ipv6::decode` hands every upper-layer protocol to its caller, so the node it
-- is read against recognizes them all (`R::upper` is the sender's, `ipv6::encode`'s).
variable (hup : ∀ n, cfg.recognizesUpper n = true)

namespace Ipv6WalkInternal

include hrep in
/-- A Fragment header. -/
theorem frag_spec (p : Slice U8) (bd : ipv6.Bounds) (at' : Usize) (nhPos : Nat) (first : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ at'.val) (hpos : at'.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ipv6.fragment inst p bd at' ⦃ s =>
      StepRel cfg p bd (WC cfg p bd nhFragment nhPos first at'.val)
        (WL cfg p bd nhFragment nhPos first at'.val) at'.val s ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [hb]; exact hE
  have sl := seg_length (wire p.val) at'.val bd.end.val hE'
  generalize hcw : WC cfg p bd nhFragment nhPos first at'.val = cw
  generalize hwl : WL cfg p bd nhFragment nhPos first at'.val = wl
  unfold WC at hcw
  unfold WL at hwl
  rw [walkChain] at hcw
  rw [walkChainOptionLimit] at hwl
  simp (config := { decide := true }) only [nhHopByHop,
    ↓reduceIte, false_and] at hcw hwl
  unfold ipv6.fragment
  rw [ProtoIp.ipv6_PAYLOAD_MAX_eq]
  split
  · rename_i hj
    have : bd.payload.val > 65535 := by scalar_tac
    simp only [this, ↓reduceIte] at hcw hwl
    simp only [WP.spec_ok, StepRel, spec6]; rw [← hcw, ← hwl]
    exact ⟨refuses_one _ _ (by simp) (by simp), rfl⟩
  rename_i hj
  have hj' : ¬ bd.payload.val > 65535 := by scalar_tac
  simp only [hj', ↓reduceIte] at hcw hwl
  step as ⟨i, hi⟩
  split
  · rename_i h8
    have : (seg (wire p.val) at'.val bd.end.val).length < 8 := by rw [sl]; scalar_tac
    simp only [this, ↓reduceDIte] at hcw hwl
    simp only [WP.spec_ok, StepRel, spec6]; rw [← hcw, ← hwl]
    exact ⟨refuses_one _ _ (by simp) (by simp), rfl⟩
  rename_i h8
  have h8' : ¬ (seg (wire p.val) at'.val bd.end.val).length < 8 := by rw [sl]; scalar_tac
  simp only [h8', ↓reduceDIte] at hcw hwl
  have b0 := byteAt_segk (wire p.val) at'.val bd.end.val 0 (by scalar_tac)
  simp only [Nat.add_zero] at b0
  have w2 := be16_segk (wire p.val) at'.val bd.end.val 2 (by scalar_tac)
  rw [b0, w2, seg_drop, sl] at hcw
  rw [b0, w2, seg_drop] at hwl
  step with idx_spec p at' (by omega) as ⟨nx, hnx⟩
  step as ⟨i1, hi1⟩
  step with be16_spec p i1 (by scalar_tac) as ⟨word, hword⟩
  rw [hi1] at hword
  step as ⟨i2, hi2⟩
  step as ⟨offset, hoff⟩
  step as ⟨i3, hi3⟩
  have ov : offset.val = be16 (wire p.val) (at'.val + 2) / 8 := by
    rw [hoff, U16.cast_Usize_val_eq, hi2, hword]
  have mv : i3.val = be16 (wire p.val) (at'.val + 2) % 2 := by rw [hi3, hword]
  have eo : (offset = 0#usize) ↔ be16 (wire p.val) (at'.val + 2) / 8 = 0 := by
    rw [← ov]; constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
  have en : (nx = ipv6.HOP_BY_HOP) ↔ byteAt (wire p.val) at'.val = 0 := by
    rw [ProtoIp.ipv6_HOP_BY_HOP_eq, ← hnx]; constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
  have em : (i3 = 1#u16) ↔ be16 (wire p.val) (at'.val + 2) % 2 = 1 := by
    rw [← mv]; constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
  simp only [eo, en, em]
  by_cases hh : be16 (wire p.val) (at'.val + 2) / 8 = 0 ∧ byteAt (wire p.val) at'.val = 0
  · obtain ⟨ho, hn⟩ := hh
    simp only [ho, hn, and_self, ↓reduceIte] at hcw hwl
    simp only [ho, hn, decide_true, Bool.and_self, ↓reduceIte, WP.spec_ok, StepRel, spec6]
    rw [← hcw, ← hwl]; exact ⟨refuses_one _ _ (by simp) (by simp), rfl⟩
  by_cases ha : be16 (wire p.val) (at'.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (at'.val + 2) % 2 = 1
  · obtain ⟨ho, hm⟩ := ha
    have hn : ¬ byteAt (wire p.val) at'.val = 0 := fun h => hh ⟨ho, h⟩
    simp only [ho, hn, hm, and_self, and_false, not_false_eq_true, ↓reduceIte] at hcw hwl
    simp only [ho, hn, hm, decide_true, decide_false, Bool.and_false, Bool.and_self,
      Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
    step as ⟨i4, hi4⟩
    simp only [StepRel]
    rw [← hcw, ← hwl]
    refine ⟨by rw [hi4]; omega, by rw [hi4]; scalar_tac, ?_, ?_, ?_⟩
    · simp only [WC, hnx, hi4]
    · intro e he; simpa [WC, hnx, hi4] using he
    · simp only [WL, hnx, hi4]
  simp only [hh, ha, ↓reduceIte] at hcw hwl
  simp only [Bool.and_eq_true, decide_eq_true_eq, hh, ha, ↓reduceIte]
  step as ⟨length, hlen⟩
  step as ⟨bm, hbm⟩
  have lv : length.val = bd.end.val - at'.val - 8 := by rw [hlen, hi]
  simp only [hbm, lv]
  have Bl : be16 (wire p.val) (at'.val + 2) < 65536 := by
    rw [be16_eq]; have := byteAt_lt (wire p.val) (at'.val + 2)
    have := byteAt_lt (wire p.val) (at'.val + 2 + 1); omega
  have hpl : bd.payload.val ≤ 65535 := by omega
  by_cases hmis : be16 (wire p.val) (at'.val + 2) % 2 = 1 ∧ ¬ (bd.end.val - at'.val - 8) % 8 = 0
  · simp only [hmis, not_false_eq_true, and_self, ↓reduceIte, WP.spec_ok, StepRel]
    rw [← hcw, ← hwl]
    obtain ⟨hm1, hm2⟩ := hmis
    exact ⟨by simp [Refuses, spec6, hm1, hm2], rfl⟩
  simp only [hmis, ↓reduceIte]
  have hfine : be16 (wire p.val) (at'.val + 2) % 2 = 1 → (bd.end.val - at'.val - 8) % 8 = 0 := by
    intro h; by_contra h'; exact hmis ⟨h, h'⟩
  rw [ProtoIp.ipv6_HEADER_eq]
  step as ⟨before, hbv⟩
  have bl : before.val ≤ 65575 := by rw [hbv]; omega
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  have i6v : i6.val = (at'.val - 40) +
      8 * (be16 (wire p.val) (at'.val + 2) / 8) + (bd.end.val - at'.val - 8) := by
    rw [hi6, hi5, hi4, hbv, ov, lv]
  split
  · rename_i hbig
    have big : (at'.val - 40) +
        8 * (be16 (wire p.val) (at'.val + 2) / 8) + (bd.end.val - at'.val - 8) > 65535 := by
      rw [← i6v]; scalar_tac
    simp only [WP.spec_ok, StepRel]
    rw [← hcw, ← hwl]
    simp only [big, ↓reduceIte]
    exact ⟨by simp [Refuses, spec6, hi1], trivial⟩
  rename_i hsmall
  have small : ¬ (at'.val - 40) +
      8 * (be16 (wire p.val) (at'.val + 2) / 8) + (bd.end.val - at'.val - 8) > 65535 := by
    rw [← i6v]; scalar_tac
  simp only [small, ↓reduceIte] at hcw
  step as ⟨i7, hi7⟩
  have hlen := len_lt_u64 p
  step with chain_complete_spec inst cfg hrep p nx i7 bd.end (by scalar_tac) hE
    (by scalar_tac) as ⟨b1, hb1⟩
  rw [hi7, hnx] at hb1
  have hcc : chainComplete cfg (byteAt (wire p.val) at'.val) (seg (wire p.val) (at'.val + 8) bd.end.val) = b1 :=
    hb1.symm
  rw [hcc] at hcw
  split
  · rename_i hffi
    simp only [WP.spec_ok, StepRel, spec6]
    rw [← hcw, ← hwl]
    refine ⟨⟨Or.inl ?_, by simp, by simp⟩, rfl⟩
    split <;> simp [hffi]
  rename_i hok
  simp only [WP.spec_ok, StepRel]
  rw [← hcw, ← hwl]
  have e1 : ¬ (be16 (wire p.val) (at'.val + 2) % 2 = 1 ∧ (bd.end.val - at'.val - 8) % 8 ≠ 0) := by
    intro ⟨h1, h2⟩; exact h2 (hfine h1)
  exact ⟨by simp [e1, tailSpec], rfl⟩

end Ipv6WalkInternal

/-- What a step past an atomic Fragment header at `a` to `a'` shows (RFC 8200 4.5, RFC 6946). -/
structure FragAtomProps (p : Slice U8) (bd : ipv6.Bounds) (n' : U8) (a a' : Usize) : Prop where
  payload_le : bd.payload.val ≤ 65535
  header_fits : a.val + 8 ≤ bd.end.val
  next_at : a'.val = a.val + 8
  next_eq : n'.val = byteAt (wire p.val) a.val
  offset_zero : be16 (wire p.val) (a.val + 2) / 8 = 0
  more_clear : be16 (wire p.val) (a.val + 2) % 2 = 0
  next_nonzero : byteAt (wire p.val) a.val ≠ 0

/-- What a walk ending at the Fragment header at `a` shows about that header (RFC 8200 4.5). -/
structure FragEndProps (cfg : Ipv6Config) (p : Slice U8) (bd : ipv6.Bounds) (a at_f : Usize) : Prop where
  at_eq : at_f = a
  payload_le : bd.payload.val ≤ 65535
  header_fits : a.val + 8 ≤ bd.end.val
  not_atomic : ¬ (be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (a.val + 2) % 2 = 1)
  more_aligned : (be16 (wire p.val) (a.val + 2) % 2 = 1 → (bd.end.val - (a.val + 8)) % 8 = 0)
  reassembled_le : (a.val - 40) + 8 * (be16 (wire p.val) (a.val + 2) / 8) + (bd.end.val - (a.val + 8)) ≤ 65535
  first_chain : (be16 (wire p.val) (a.val + 2) / 8 = 0 →
      byteAt (wire p.val) a.val ≠ nhHopByHop ∧
      chainComplete cfg (byteAt (wire p.val) a.val) (seg (wire p.val) (a.val + 8) bd.end.val) = true)

/-- What the answer to the Fragment header at `a` shows: the walk goes on past
an atomic one, ends at any other, and ends nowhere else. `frag_spec` says which
error a refusal names. -/
def FragmentShows (cfg : Ipv6Config) (p : Slice U8) (bd : ipv6.Bounds) (a : Usize) : ipv6.Step → Prop
  | .Next n a' f => f = a ∧ FragAtomProps p bd n a a'
  | .End (.Fragment f) => FragEndProps cfg p bd a f
  | .End _ => False
  | .Refused e => ∀ at_ field, e ≠ .IpsecMalformed at_ field

private theorem sub_answers (x y : Usize) (h : y.val ≤ x.val) : ∃ z, x - y = ok z :=
  (ok_of_spec (Usize.sub_spec h)).imp fun _ h => h.1

private theorem sub_means (x y : Usize) (z : Usize) (run : x - y = ok z) : z.val = x.val - y.val := by
  have h := UScalar.sub_equiv x y
  simp only [run] at h
  have := h.2.1
  omega

private theorem add_answers (x y : Usize) (h : x.val + y.val ≤ Usize.max) : ∃ z, x + y = ok z :=
  (ok_of_spec (Usize.add_spec h)).imp fun _ h => h.1

private theorem add_means (x y : Usize) (z : Usize) (run : x + y = ok z) : z.val = x.val + y.val := by
  have h := UScalar.add_equiv x y
  simp only [run] at h
  have := h.2.1
  omega

include hrep in
private theorem fragment_walks (p : Slice U8) (bd : ipv6.Bounds) (a : Usize)
    (hE : bd.end.val ≤ p.length) (hpos : a.val ≤ bd.end.val) :
    Walks (ipv6.fragment inst p bd a) (FragmentShows cfg p bd a)
      (40 ≤ a.val ∧ bd.end.val = 40 + bd.payload.val) := by
  unfold ipv6.fragment
  rw [ProtoIp.ipv6_PAYLOAD_MAX_eq]
  split
  · rename_i hj
    exact walks_ok (by intro _ _ same; cases same)
  rename_i hj
  have hj' : ¬ bd.payload.val > 65535 := by scalar_tac
  refine walks_step (Usize.sub_spec (x := bd.end) (y := a) (by scalar_tac)) fun i hi => ?_
  have hi := hi.1
  split
  · rename_i h8
    exact walks_ok (by intro _ _ same; cases same)
  rename_i h8
  have fits : a.val + 8 ≤ bd.end.val := by scalar_tac
  refine walks_step (idx_spec p a (by omega)) fun nx hnx => ?_
  refine walks_step (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac)) fun i1 hi1 => ?_
  have hi1 : i1.val = a.val + 2 := by simpa using hi1
  refine walks_step (be16_spec p i1 (by scalar_tac)) fun word hword => ?_
  rw [hi1] at hword
  refine walks_step (U16.div_spec (x := word) (y := 8#u16) (by decide)) fun i2 hi2 => ?_
  have hi2 : i2.val = word.val / 8 := by simpa using hi2
  simp only [lift, bind_ok]
  refine walks_step (U16.rem_spec (x := word) (y := 2#u16) (by decide)) fun i3 hi3 => ?_
  have hi3 : i3.val = word.val % 2 := by simpa using hi3
  generalize hoff : (UScalar.cast .Usize i2 : Usize) = offset
  have ov : offset.val = be16 (wire p.val) (a.val + 2) / 8 := by
    rw [← hoff, U16.cast_Usize_val_eq, hi2, hword]
  have mv : i3.val = be16 (wire p.val) (a.val + 2) % 2 := by rw [hi3, hword]
  have eo : (offset = 0#usize) ↔ be16 (wire p.val) (a.val + 2) / 8 = 0 := by
    rw [← ov]; constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
  have en : (nx = ipv6.HOP_BY_HOP) ↔ byteAt (wire p.val) a.val = 0 := by
    rw [ProtoIp.ipv6_HOP_BY_HOP_eq, ← hnx]; constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
  have em : (i3 = 1#u16) ↔ be16 (wire p.val) (a.val + 2) % 2 = 1 := by
    rw [← mv]; constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
  simp only [eo, en, em]
  by_cases hh : be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ byteAt (wire p.val) a.val = 0
  · obtain ⟨ho, hn⟩ := hh
    simp only [ho, hn, decide_true, Bool.and_self, ↓reduceIte]; exact walks_ok (by intro _ _ same; cases same)
  by_cases ha : be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (a.val + 2) % 2 = 1
  · obtain ⟨ho, hm⟩ := ha
    have hn : ¬ byteAt (wire p.val) a.val = 0 := fun h => hh ⟨ho, h⟩
    simp only [ho, hn, hm, decide_true, decide_false, Bool.and_false, Bool.and_self,
      Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
    refine walks_step (Usize.add_spec (x := a) (y := 8#usize) (by scalar_tac)) fun i4 hi4 => walks_ok ?_
    have hi4 : i4.val = a.val + 8 := by simpa using hi4
    exact ⟨rfl,
      { payload_le := by omega
        header_fits := fits
        next_at := hi4
        next_eq := hnx
        offset_zero := ho
        more_clear := by omega
        next_nonzero := hn }⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, hh, ha, ↓reduceIte]
  refine walks_step (Usize.sub_spec (x := i) (y := 8#usize) (by scalar_tac)) fun length hlen => ?_
  have hlen : length.val = i.val - 8 := by simpa using hlen.1
  have multiple : core.num.Usize.is_multiple_of length 8#usize ⦃ m => m = true ↔ length.val % 8 = 0 ⦄ := by
    step as ⟨m, hm⟩
    simpa using hm
  refine walks_step multiple fun bm hbm => ?_
  have lv : length.val = bd.end.val - a.val - 8 := by rw [hlen, hi]
  simp only [hbm, lv]
  have Bl : be16 (wire p.val) (a.val + 2) < 65536 := by
    rw [be16_eq]; have := byteAt_lt (wire p.val) (a.val + 2)
    have := byteAt_lt (wire p.val) (a.val + 2 + 1); omega
  have hpl : bd.payload.val ≤ 65535 := by omega
  by_cases hmis : be16 (wire p.val) (a.val + 2) % 2 = 1 ∧ ¬ (bd.end.val - a.val - 8) % 8 = 0
  · simp only [hmis, not_false_eq_true, and_self, ↓reduceIte]; exact walks_ok (by intro _ _ same; cases same)
  simp only [hmis, ↓reduceIte]
  have hfine : be16 (wire p.val) (a.val + 2) % 2 = 1 → (bd.end.val - a.val - 8) % 8 = 0 := by
    intro h; by_contra h'; exact hmis ⟨h, h'⟩
  rw [ProtoIp.ipv6_HEADER_eq]
  refine walks_bind (sub_means a 40#usize) (fun ⟨h40, _⟩ => sub_answers a 40#usize (by simpa using h40)) fun before hbv => ?_
  have hbv : before.val = a.val - 40 := by simpa using hbv
  refine walks_step (Usize.mul_spec (x := 8#usize) (y := offset) (by scalar_tac)) fun i4 hi4 => ?_
  have hi4 : i4.val = 8 * offset.val := by simpa using hi4
  refine walks_bind (add_means before i4) (fun ⟨_, hend⟩ => add_answers before i4 (by scalar_tac)) fun i5 hi5 => ?_
  refine walks_bind (add_means i5 length) (fun ⟨_, hend⟩ => add_answers i5 length (by scalar_tac)) fun i6 hi6 => ?_
  have i6v : i6.val = (a.val - 40) +
      8 * (be16 (wire p.val) (a.val + 2) / 8) + (bd.end.val - a.val - 8) := by
    rw [hi6, hi5, hi4, hbv, ov, lv]
  split
  · rename_i hbig
    exact walks_ok (by intro _ _ same; cases same)
  rename_i hsmall
  have small : ¬ (a.val - 40) +
      8 * (be16 (wire p.val) (a.val + 2) / 8) + (bd.end.val - a.val - 8) > 65535 := by
    rw [← i6v]; scalar_tac
  refine walks_step (Usize.add_spec (x := a) (y := 8#usize) (by scalar_tac)) fun i7 hi7 => ?_
  have hi7 : i7.val = a.val + 8 := by simpa using hi7
  have hlen := len_lt_u64 p
  refine walks_step (chain_complete_spec inst cfg hrep p nx i7 bd.end (by scalar_tac) hE
    (by scalar_tac)) fun b1 hb1 => ?_
  rw [hi7, hnx] at hb1
  have hcc : chainComplete cfg (byteAt (wire p.val) a.val) (seg (wire p.val) (a.val + 8) bd.end.val) = b1 :=
    hb1.symm
  split
  · rename_i hffi
    exact walks_ok (by intro _ _ same; cases same)
  rename_i hok
  exact walks_ok
    { at_eq := rfl
      payload_le := hpl
      header_fits := fits
      not_atomic := ha
      more_aligned := fun more => by have := hfine more; omega
      reassembled_le := by omega
      first_chain := fun first => ⟨fun zero => hh ⟨first, zero⟩, by
        rw [hcc]; by_contra no; exact hok (by simp [first, no])⟩ }

include hrep in
/-- Whatever `ipv6::fragment` answers, `FragmentShows` says what it means. -/
theorem fragment_shows (p : Slice U8) (bd : ipv6.Bounds) (a : Usize)
    (hE : bd.end.val ≤ p.length) (hpos : a.val ≤ bd.end.val) {s : ipv6.Step}
    (run : ipv6.fragment inst p bd a = ok s) : FragmentShows cfg p bd a s :=
  (fragment_walks hrep p bd a hE hpos).1 s run

include hrep in
/-- Past the fixed header of a packet whose end agrees with its Payload Length, it answers. -/
theorem fragment_answers (p : Slice U8) (bd : ipv6.Bounds) (a : Usize)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ a.val) (hpos : a.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) : ∃ s, ipv6.fragment inst p bd a = ok s :=
  (fragment_walks (cfg := cfg) hrep p bd a hE hpos).2 ⟨h40, hend⟩

/-- The spec's walk goes on past an atomic Fragment header, and records it. -/
theorem walk_past_atomic {p : Slice U8} {bd : ipv6.Bounds} {n : U8} {a a' : Usize}
    (hE : bd.end.val ≤ p.length) (atom : FragAtomProps p bd n a a') (field : Nat) (first : Bool) :
    (WC cfg p bd nhFragment field first a.val).result = (WC cfg p bd n.val a.val false a'.val).result ∧
      ∃ e, e.pos = a.val ∧
        (WC cfg p bd nhFragment field first a.val).exts = e :: (WC cfg p bd n.val a.val false a'.val).exts := by
  have sl := seg_length (wire p.val) a.val bd.end.val (by simpa [Slice.length] using hE)
  have fits := atom.header_fits
  have b0 := byteAt_segk (wire p.val) a.val bd.end.val 0 (by omega)
  rw [Nat.add_zero, ← atom.next_eq] at b0
  have b2 := be16_segk (wire p.val) a.val bd.end.val 2 (by omega)
  have long : ¬ (seg (wire p.val) a.val bd.end.val).length < 8 := by rw [sl]; omega
  have small : ¬ bd.payload.val > 65535 := by have := atom.payload_le; omega
  have named : ¬ n.val = nhHopByHop := by rw [atom.next_eq]; exact atom.next_nonzero
  generalize walked : WC cfg p bd nhFragment field first a.val = cw
  unfold WC at walked
  rw [walkChain] at walked
  simp only [show ¬ nhFragment = nhNoNext by decide, show ¬ nhFragment = nhHopByHop by decide,
    show ¬ nhFragment = nhDestination by decide, show ¬ nhFragment = nhRouting by decide, false_and, or_self, small, long, ↓reduceIte, ↓reduceDIte, b0, b2, seg_drop, ← atom.next_at, atom.offset_zero, named,
    atom.more_clear, and_false, zero_ne_one, not_false_eq_true, and_self] at walked
  rw [← walked]
  exact ⟨rfl, _, rfl, rfl⟩

/-- The spec's walk ends at a Fragment header that is kept for reassembly, and records only it. -/
theorem walk_ends_at_fragment {p : Slice U8} {bd : ipv6.Bounds} {a f : Usize}
    (hE : bd.end.val ≤ p.length) (kept : FragEndProps cfg p bd a f) (field : Nat) (first : Bool) :
    ∃ e, e.pos = a.val ∧
      (∃ i, e.ext = .fragment (be16 (wire p.val) (a.val + 2) / 8) (decide (be16 (wire p.val) (a.val + 2) % 2 = 1)) i) ∧
      (WC cfg p bd nhFragment field first a.val).exts = [e] := by
  have sl := seg_length (wire p.val) a.val bd.end.val (by simpa [Slice.length] using hE)
  have fits := kept.header_fits
  have b0 := byteAt_segk (wire p.val) a.val bd.end.val 0 (by omega)
  rw [Nat.add_zero] at b0
  have b2 := be16_segk (wire p.val) a.val bd.end.val 2 (by omega)
  have long : ¬ bd.end.val - a.val < 8 := by omega
  have small : ¬ bd.payload.val > 65535 := by have := kept.payload_le; omega
  have named : ¬ (be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ byteAt (wire p.val) a.val = nhHopByHop) :=
    fun both => (kept.first_chain both.1).1 both.2
  have short : ¬ (a.val - 40) + 8 * (be16 (wire p.val) (a.val + 2) / 8) + (bd.end.val - a.val - 8) > 65535 := by
    have := kept.reassembled_le; omega
  have whole : ¬ (be16 (wire p.val) (a.val + 2) % 2 = 1 ∧ (bd.end.val - a.val - 8) % 8 ≠ 0) :=
    fun both => both.2 (by have := kept.more_aligned both.1; omega)
  generalize walked : WC cfg p bd nhFragment field first a.val = cw
  unfold WC at walked
  rw [walkChain] at walked
  simp only [show ¬ nhFragment = nhNoNext by decide, show ¬ nhFragment = nhHopByHop by decide,
    show ¬ nhFragment = nhDestination by decide, show ¬ nhFragment = nhRouting by decide, false_and, or_self,
    small, long, ↓reduceIte, ↓reduceDIte, b0, b2, sl, named, kept.not_atomic, whole, short, List.append_nil] at walked
  rw [← walked]
  exact ⟨_, rfl, ⟨_, rfl⟩, rfl⟩

end Ipv6Walk
