import Ipv6Walk.Options
import Ipv6Walk.Chain
import Ipv6Walk.Constants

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


/-! ## One step of the walk over the headers -/

/-- The spec's walk from the header `nh` at `pos`, named by the field at
`nhPos`, over the payload's octets from `pos`. -/
def WC (cfg : Ipv6Config) (p : Slice U8) (bd : ipv6.Bounds) (nh nhPos : Nat) (first : Bool) (pos : Nat) : ChainWalk :=
  walkChain cfg bd.payload.val nh nhPos first pos (seg (wire p.val) pos bd.end.val) bd.base.val


/-- The walk breaks the rule behind `e`. -/
def Refuses (cw : ChainWalk) (e : Ipv6Error) : Prop :=
  (e ∈ cw.soft ∨ ∃ es, cw.result = .error es ∧ e ∈ es) ∧ e ≠ .truncated ∧ e ≠ .badVersion



theorem refuses_one (cw : ChainWalk) (e : Ipv6Error) (hn : e ≠ .truncated ∧ e ≠ .badVersion)
    (h : cw.result = .error [e]) : Refuses cw e :=
  ⟨Or.inr ⟨[e], h, by simp⟩, hn⟩

/-- The options walk never stops for a reason outside the headers. -/
theorem wo_ne (hbh : Bool) (hs base : Nat) : ∀ n (pos : Nat) (l : Bytes), l.length ≤ n →
    (walkOptions cfg hbh hs base pos l).stop ≠ some .truncated ∧
      (walkOptions cfg hbh hs base pos l).stop ≠ some .badVersion := by
  intro n
  induction n with
  | zero =>
    intro pos l hl
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [walkOptions_nil]
  | succ n ih =>
    intro pos l hl
    match l with
    | [] => simp [walkOptions_nil]
    | t :: rest =>
      by_cases h0 : t.toNat = 0
      · rw [walkOptions_pad1 _ _ _ _ _ _ h0]; exact ih _ _ (by simp at hl; omega)
      match rest with
      | [] => rw [walkOptions_short _ _ _ _ _ h0]; simp
      | len :: data =>
        by_cases hl2 : data.length < len.toNat
        · rw [walkOptions_long _ _ _ _ _ _ _ h0 hl2]; simp
        rw [walkOptions_tlv _ _ _ _ _ _ _ h0 (by omega)]
        split
        · rename_i e heq
          unfold optStop at heq
          constructor <;> intro h <;> simp only [Option.some.injEq] at h <;> subst h <;>
            split_ifs at heq <;> simp at heq
        · exact ih _ _ (by simp at hl ⊢; omega)

theorem slice_seg2 (b : Bytes) (a e size : Nat) (h : a + size ≤ e) (h2 : 2 ≤ size) :
    slice (seg b a e) 2 (size - 2) = seg b (a + 2) (a + size) := by
  unfold slice
  rw [seg_drop, seg_take _ _ _ _ (by omega)]
  congr 1; omega

theorem byteAt_segk (b : Bytes) (a e k : Nat) (h : a + k < e) :
    byteAt (seg b a e) k = byteAt b (a + k) := by
  rw [byteAt_seg _ _ _ _]; simp [h]


namespace Ipv6WalkInternal

/-- The spec's tail for a Rust tail: a fragment's data starts after its
header. -/
def tailSpec : ipv6.Tail → Ipv6Tail
  | .Upper pr a => .upper pr.val a.val
  | .Ipsec pr a => .ipsec pr.val a.val
  | .NoNext a => .noNext a.val
  | .Fragment a => .fragmentData (a.val + 8)


/-- A Rust step against the spec walk `cw` from `pos`. -/
def StepRel (cfg : Ipv6Config) (p : Slice U8) (bd : ipv6.Bounds) (cw : ChainWalk) (pos : Nat) : ipv6.Step → Prop
  | .Next n a f => pos < a.val ∧ a.val ≤ bd.end.val ∧
      (WC cfg p bd n.val f.val false a.val).result = cw.result ∧
      ∀ e ∈ (WC cfg p bd n.val f.val false a.val).soft, e ∈ cw.soft
  | .End t => cw.result = .ok (tailSpec t)
  | .Refused e => Refuses cw (spec6 e)

include hrep in
/-- A Hop-by-Hop Options, Destination Options or Routing header. -/
theorem ext_spec (p : Slice U8) (bd : ipv6.Bounds) (next : U8) (at' field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (hpos : at'.val ≤ bd.end.val)
    (hx : next.val = 0 ∨ next.val = 60 ∨ next.val = 43) (hf : next.val = 0 → first = true) :
    ipv6.extension inst p bd next at' field ⦃ s =>
      StepRel cfg p bd (WC cfg p bd next.val field.val first at'.val) at'.val s ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [hb]; exact hE
  have sl := seg_length (wire p.val) at'.val bd.end.val hE'
  have n59 : ¬ next.val = nhNoNext := by unfold nhNoNext; omega
  have hmis : ¬ (next.val = nhHopByHop ∧ ¬ first = true) := by
    unfold nhHopByHop; intro ⟨h0, h1⟩; exact h1 (hf h0)
  have hx' : next.val = nhHopByHop ∨ next.val = nhDestination ∨ next.val = nhRouting := by
    unfold nhHopByHop nhDestination nhRouting; omega
  generalize hcw : WC cfg p bd next.val field.val first at'.val = cw
  unfold WC at hcw
  rw [walkChain] at hcw
  simp only [n59, ↓reduceIte, hmis, hx'] at hcw
  unfold ipv6.extension
  step as ⟨i, hi⟩
  split
  · rename_i hshort
    have : (seg (wire p.val) at'.val bd.end.val).length < 2 := by rw [sl]; scalar_tac
    simp only [this, ↓reduceIte] at hcw
    simp only [WP.spec_ok, StepRel]
    rw [← hcw]; exact refuses_one _ _ (by simp [spec6]) (by simp [spec6])
  rename_i hlong
  have hl2 : ¬ (seg (wire p.val) at'.val bd.end.val).length < 2 := by rw [sl]; scalar_tac
  simp only [hl2, ↓reduceIte] at hcw
  have b1 := byteAt_segk (wire p.val) at'.val bd.end.val 1 (by scalar_tac)
  rw [b1] at hcw
  step as ⟨i1, hi1⟩
  step with idx_spec p i1 (by scalar_tac) as ⟨l1, hl1⟩
  step as ⟨c, hc⟩
  step as ⟨i4, hi4⟩
  step as ⟨size, hsize⟩
  have sv : size.val = 8 + 8 * byteAt (wire p.val) (at'.val + 1) := by
    rw [hsize, hi4, hc, U8.cast_Usize_val_eq, hl1, hi1]
  split
  · rename_i hbig
    have : ¬ 8 + 8 * byteAt (wire p.val) (at'.val + 1) ≤ (seg (wire p.val) at'.val bd.end.val).length := by
      rw [sl, ← sv]; scalar_tac
    simp only [this, ↓reduceDIte] at hcw
    simp only [WP.spec_ok, StepRel]
    rw [← hcw]; exact refuses_one _ _ (by simp [spec6]) (by simp [spec6, hi1])
  rename_i hfit
  have fit : 8 + 8 * byteAt (wire p.val) (at'.val + 1) ≤ (seg (wire p.val) at'.val bd.end.val).length := by
    rw [sl, ← sv]; scalar_tac
  simp only [fit, ↓reduceDIte] at hcw
  have b0 := byteAt_segk (wire p.val) at'.val bd.end.val 0 (by scalar_tac)
  simp only [Nat.add_zero] at b0
  rw [b0, slice_seg2 _ _ _ _ (by rw [← sv]; scalar_tac) (by omega), seg_drop] at hcw
  rw [← sv] at hcw
  have hfit' : at'.val + size.val ≤ bd.end.val := by scalar_tac
  have s8 : 8 ≤ size.val := by omega
  split
  · rename_i hr
    have k43 : next.val = nhRouting := by rw [hr, ProtoIp.ipv6_ROUTING_eq]; rfl
    simp only [k43, ↓reduceIte] at hcw
    have b3 := byteAt_segk (wire p.val) (at'.val + 2) (at'.val + size.val) 1 (by omega)
    rw [b3] at hcw
    step as ⟨i5, hi5⟩
    step with idx_spec p i5 (by scalar_tac) as ⟨l3, hl3⟩
    rw [hi5] at hl3
    split
    · rename_i hne
      have : byteAt (wire p.val) (at'.val + 2 + 1) ≠ 0 := by
        rw [show at'.val + 2 + 1 = at'.val + 3 by omega, ← hl3]; simpa using hne
      simp only [this, ↓reduceIte, ne_eq, not_false_eq_true] at hcw
      step as ⟨i7, hi7⟩
      simp only [StepRel]
      rw [← hcw]; exact refuses_one _ _ (by simp [spec6]) (by simp [spec6, hi7])
    rename_i heq
    have : byteAt (wire p.val) (at'.val + 2 + 1) = 0 := by
      rw [show at'.val + 2 + 1 = at'.val + 3 by omega, ← hl3]; simpa using heq
    simp only [this, ↓reduceIte, ne_eq, not_true_eq_false] at hcw
    step with idx_spec p at' (by omega) as ⟨n0, hn0⟩
    step as ⟨i8, hi8⟩
    simp only [StepRel]
    rw [← hcw]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · simp only [WC, hn0, hi8, seg_drop]
    · intro e he; simpa [WC, hn0, hi8, seg_drop] using he
  rename_i hnr
  have n43 : ¬ next.val = nhRouting := by
    intro e; apply hnr; rw [ProtoIp.ipv6_ROUTING_eq]; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  simp only [n43, ↓reduceIte] at hcw
  have hcar : ∃ carrier, (carrier = ipv6.Carrier.HopByHop ↔ next.val = nhHopByHop) ∧
      (if next = ipv6.HOP_BY_HOP then ok ipv6.Carrier.HopByHop else ok ipv6.Carrier.Destination) =
        (ok carrier : Result ipv6.Carrier) := by
    by_cases hh : next = ipv6.HOP_BY_HOP
    · refine ⟨ipv6.Carrier.HopByHop, ?_, by simp [hh]⟩
      rw [hh, ProtoIp.ipv6_HOP_BY_HOP_eq]; simp; rfl
    · refine ⟨ipv6.Carrier.Destination, ?_, by simp [hh]⟩
      simp only [reduceCtorEq, false_iff]
      unfold nhHopByHop
      intro e; apply hh; rw [ProtoIp.ipv6_HOP_BY_HOP_eq]; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  obtain ⟨carrier, hc, hce⟩ := hcar
  rw [hce]; simp only [bind_ok]
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  have hopt : ipv6.options inst p i5 i6 carrier bd.base ⦃ r => OptRel r (walkOptions cfg (decide (next.val = nhHopByHop))
        at'.val bd.base.val (at'.val + 2) (seg (wire p.val) (at'.val + 2) (at'.val + size.val))).stop ⦄ := by
    have h := options_spec hrep p i5 i6 bd.base carrier (decide (next.val = nhHopByHop))
      (by simpa using hc.symm) at'.val (by scalar_tac) (by scalar_tac)
    rw [hi5, hi6] at h
    exact h
  apply WP.spec_bind hopt
  intro r hr
  cases r with
  | Err e =>
    simp only [OptRel] at hr
    have hn := wo_ne (cfg := cfg) (decide (next.val = nhHopByHop)) at'.val bd.base.val (size.val - 2) (at'.val + 2)
      (seg (wire p.val) (at'.val + 2) (at'.val + size.val)) (by rw [seg_length _ _ _ (by omega)]; omega)
    rw [hr] at hn
    simp only [WP.spec_ok, StepRel]
    rw [← hcw, hr]
    exact refuses_one _ _ ⟨fun h => hn.1 (by rw [h]), fun h => hn.2 (by rw [h])⟩ rfl
  | Ok u =>
    simp only [OptRel] at hr
    step with idx_spec p at' (by omega) as ⟨n0, hn0⟩
    simp only [StepRel]
    rw [← hcw, hr]
    refine ⟨by rw [hi6]; omega, by rw [hi6]; omega, ?_, ?_⟩
    · simp only [WC, hn0, hi6, seg_drop]
    · intro e he; simp only [List.mem_append]; right; simpa [WC, hn0, hi6, seg_drop] using he

end Ipv6WalkInternal

theorem be16_segk (b : Bytes) (a e k : Nat) (h : a + k + 1 < e) :
    be16 (seg b a e) k = be16 b (a + k) := by
  rw [be16_eq, be16_eq, byteAt_segk _ _ _ _ (by omega), byteAt_segk _ _ _ _ (by omega)]
  rfl

theorem be32_segk (b : Bytes) (a e k : Nat) (h : a + k + 3 < e) :
    be32 (seg b a e) k = be32 b (a + k) := by
  rw [be32_eq, be32_eq, byteAt_segk _ _ _ _ (by omega), byteAt_segk _ _ _ _ (by omega),
    byteAt_segk _ _ _ _ (by omega), byteAt_segk _ _ _ _ (by omega)]
  simp only [Nat.add_assoc]

namespace Ipv6WalkInternal

include hrep in
/-- A Fragment header. -/
theorem frag_spec (p : Slice U8) (bd : ipv6.Bounds) (at' : Usize) (nhPos : Nat) (first : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ at'.val) (hpos : at'.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ipv6.fragment inst p bd at' ⦃ s =>
      StepRel cfg p bd (WC cfg p bd nhFragment nhPos first at'.val) at'.val s ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [hb]; exact hE
  have sl := seg_length (wire p.val) at'.val bd.end.val hE'
  generalize hcw : WC cfg p bd nhFragment nhPos first at'.val = cw
  unfold WC at hcw
  rw [walkChain] at hcw
  simp (config := { decide := true }) only [nhHopByHop,
    ↓reduceIte, false_and] at hcw
  unfold ipv6.fragment
  rw [ProtoIp.ipv6_PAYLOAD_MAX_eq]
  split
  · rename_i hj
    have : bd.payload.val > 65535 := by scalar_tac
    simp only [this, ↓reduceIte] at hcw
    simp only [WP.spec_ok, StepRel]; rw [← hcw]; exact refuses_one _ _ (by simp [spec6]) (by simp [spec6])
  rename_i hj
  have hj' : ¬ bd.payload.val > 65535 := by scalar_tac
  simp only [hj', ↓reduceIte] at hcw
  step as ⟨i, hi⟩
  split
  · rename_i h8
    have : (seg (wire p.val) at'.val bd.end.val).length < 8 := by rw [sl]; scalar_tac
    simp only [this, ↓reduceDIte] at hcw
    simp only [WP.spec_ok, StepRel]; rw [← hcw]; exact refuses_one _ _ (by simp [spec6]) (by simp [spec6])
  rename_i h8
  have h8' : ¬ (seg (wire p.val) at'.val bd.end.val).length < 8 := by rw [sl]; scalar_tac
  simp only [h8', ↓reduceDIte] at hcw
  have b0 := byteAt_segk (wire p.val) at'.val bd.end.val 0 (by scalar_tac)
  simp only [Nat.add_zero] at b0
  have w2 := be16_segk (wire p.val) at'.val bd.end.val 2 (by scalar_tac)
  rw [b0, w2, seg_drop, sl] at hcw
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
    simp only [ho, hn, and_self, ↓reduceIte] at hcw
    simp only [ho, hn, decide_true, Bool.and_self, ↓reduceIte, WP.spec_ok, StepRel]
    rw [← hcw]; exact refuses_one _ _ (by simp [spec6]) (by simp [spec6])
  by_cases ha : be16 (wire p.val) (at'.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (at'.val + 2) % 2 = 1
  · obtain ⟨ho, hm⟩ := ha
    have hn : ¬ byteAt (wire p.val) at'.val = 0 := fun h => hh ⟨ho, h⟩
    simp only [ho, hn, hm, and_self, and_false, not_false_eq_true, ↓reduceIte] at hcw
    simp only [ho, hn, hm, decide_true, decide_false, Bool.and_false, Bool.and_self,
      Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
    step as ⟨i4, hi4⟩
    simp only [StepRel]
    rw [← hcw]
    refine ⟨by rw [hi4]; omega, by rw [hi4]; scalar_tac, ?_, ?_⟩
    · simp only [WC, hnx, hi4]
    · intro e he; simpa [WC, hnx, hi4] using he
  simp only [hh, ha, ↓reduceIte] at hcw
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
    rw [← hcw]
    obtain ⟨hm1, hm2⟩ := hmis
    simp [Refuses, spec6, hm1, hm2]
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
    rw [← hcw]
    simp only [big, ↓reduceIte]
    simp [Refuses, spec6, hi1]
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
    simp only [WP.spec_ok, StepRel]
    rw [← hcw]
    refine ⟨Or.inl ?_, by simp [spec6], by simp [spec6]⟩
    split <;> simp [spec6, hffi]
  rename_i hok
  simp only [WP.spec_ok, StepRel]
  rw [← hcw]
  have e1 : ¬ (be16 (wire p.val) (at'.val + 2) % 2 = 1 ∧ (bd.end.val - at'.val - 8) % 8 ≠ 0) := by
    intro ⟨h1, h2⟩; exact h2 (hfine h1)
  simp [e1, tailSpec]

/-- An Authentication Header. -/
theorem ah_spec (p : Slice U8) (bd : ipv6.Bounds) (at' : Usize) (nhPos : Nat) (first : Bool)
    (hE : bd.end.val ≤ p.length) (hpos : at'.val ≤ bd.end.val) :
    ipv6.ah p bd.end at' ⦃ s => StepRel cfg p bd (WC cfg p bd nhAuth nhPos first at'.val) at'.val s ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [hb]; exact hE
  have sl := seg_length (wire p.val) at'.val bd.end.val hE'
  generalize hcw : WC cfg p bd nhAuth nhPos first at'.val = cw
  unfold WC at hcw
  rw [walkChain] at hcw
  simp (config := { decide := true }) only [
    nhAuth, ↓reduceIte, false_and] at hcw
  unfold ipv6.ah
  step as ⟨i, hi⟩
  have iv : i.val = (seg (wire p.val) at'.val bd.end.val).length := by rw [hi, sl]
  split
  · rename_i h12
    have : ¬ (seg (wire p.val) at'.val bd.end.val).length ≥ 12 := by rw [← iv]; scalar_tac
    simp only [WP.spec_ok, StepRel]; rw [← hcw]
    exact refuses_one _ _ (by simp [spec6]) (by simp [ahMeaning, this, spec6])
  rename_i h12
  have l12 : (seg (wire p.val) at'.val bd.end.val).length ≥ 12 := by rw [← iv]; scalar_tac
  have b1 := byteAt_segk (wire p.val) at'.val bd.end.val 1 (by omega)
  have b4 := be32_segk (wire p.val) at'.val bd.end.val 4 (by omega)
  rw [ProtoIp.ipv6_AH_eq]
  step as ⟨i1, hi1⟩
  step with idx_spec p i1 (by scalar_tac) as ⟨l1, hl1⟩
  step with extsize_spec as ⟨sz, hsz⟩
  step with ahmis_eq as ⟨m, hm⟩
  have szv : sz.val = (byteAt (seg (wire p.val) at'.val bd.end.val) 1 + 2) * 4 := by
    rw [hsz, b1, hl1, hi1]; simp [extSize, nhFragment, nhAuth]
  have k51 : (51#u8 : U8).val = 51 := rfl
  split
  · rename_i hmis
    rw [hm] at hmis
    have : sz.val < 12 ∨ sz.val % 8 ≠ 0 := by simpa [k51] using hmis
    simp only [WP.spec_ok, StepRel]; rw [← hcw]
    refine refuses_one _ _ (by simp [spec6]) ?_
    have hn : (ahMeaning true (seg (wire p.val) at'.val bd.end.val)).isSome = false := by
      simp only [ahMeaning, ← szv]
      rcases this with h | h
      · simp [show ¬ sz.val ≥ 12 by omega]
      · simp [h]
    simp [hn, spec6]
  rename_i hok
  rw [hm] at hok
  have hal : 12 ≤ sz.val ∧ sz.val % 8 = 0 := by
    simp at hok; omega
  split
  · rename_i hbig
    have : ¬ sz.val ≤ (seg (wire p.val) at'.val bd.end.val).length := by rw [← iv]; scalar_tac
    simp only [WP.spec_ok, StepRel]; rw [← hcw]
    refine refuses_one _ _ (by simp [spec6]) ?_
    simp [ahMeaning, ← szv, this, spec6]
  rename_i hfit
  have fit : sz.val ≤ (seg (wire p.val) at'.val bd.end.val).length := by rw [← iv]; scalar_tac
  step as ⟨i3, hi3⟩
  step with be32_spec p i3 (by scalar_tac) as ⟨spi, hspi⟩
  rw [hi3, ← b4] at hspi
  split
  · rename_i h0
    have : be32 (seg (wire p.val) at'.val bd.end.val) 4 = 0 := by rw [← hspi, h0]; rfl
    simp only [WP.spec_ok, StepRel]; rw [← hcw]
    refine refuses_one _ _ (by simp [spec6]) ?_
    simp [ahMeaning, this, spec6]
  rename_i h0
  have : be32 (seg (wire p.val) at'.val bd.end.val) 4 ≠ 0 := by
    rw [← hspi]; intro e; apply h0; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  simp only [WP.spec_ok, StepRel]; rw [← hcw]
  have hs : (ahMeaning true (seg (wire p.val) at'.val bd.end.val)).isSome = true := by
    simp only [ahMeaning, ← szv]
    simp [l12, hal.1, fit, this, hal.2]
  simp [hs, tailSpec]

/-- An ESP header. -/
theorem esp_spec (p : Slice U8) (bd : ipv6.Bounds) (at' : Usize) (nhPos : Nat) (first : Bool)
    (hE : bd.end.val ≤ p.length) (hpos : at'.val ≤ bd.end.val) :
    ipv6.esp p bd.end at' ⦃ s => StepRel cfg p bd (WC cfg p bd 50 nhPos first at'.val) at'.val s ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [hb]; exact hE
  have sl := seg_length (wire p.val) at'.val bd.end.val hE'
  generalize hcw : WC cfg p bd 50 nhPos first at'.val = cw
  unfold WC at hcw
  rw [walkChain] at hcw
  simp (config := { decide := true }) only [
    ↓reduceIte, false_and] at hcw
  unfold ipv6.esp
  step as ⟨i, hi⟩
  have iv : i.val = (seg (wire p.val) at'.val bd.end.val).length := by rw [hi, sl]
  split
  · rename_i h8
    have : ¬ (seg (wire p.val) at'.val bd.end.val).length ≥ 8 := by rw [← iv]; scalar_tac
    simp only [WP.spec_ok, StepRel]; rw [← hcw]
    exact refuses_one _ _ (by simp [spec6]) (by simp [espMeaning, this, spec6])
  rename_i h8
  have l8 : (seg (wire p.val) at'.val bd.end.val).length ≥ 8 := by rw [← iv]; scalar_tac
  have b0 := be32_segk (wire p.val) at'.val bd.end.val 0 (by omega)
  simp only [Nat.add_zero] at b0
  step with be32_spec p at' (by scalar_tac) as ⟨spi, hspi⟩
  rw [← b0] at hspi
  split
  · rename_i h0
    have : be32 (seg (wire p.val) at'.val bd.end.val) 0 = 0 := by rw [← hspi, h0]; rfl
    simp only [WP.spec_ok, StepRel]; rw [← hcw]
    exact refuses_one _ _ (by simp [spec6]) (by simp [espMeaning, this, spec6])
  rename_i h0
  have : be32 (seg (wire p.val) at'.val bd.end.val) 0 ≠ 0 := by
    rw [← hspi]; intro e; apply h0; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  simp only [WP.spec_ok, StepRel]; rw [← hcw]
  have hs : (espMeaning (seg (wire p.val) at'.val bd.end.val)).isSome = true := by
    simp [espMeaning, l8, this]
  simp [hs, tailSpec, ProtoIp.ipv6_ESP_eq]

include hrep hup in
/-- One step of the walk is one step of `walkChain`. -/
theorem step_spec (p : Slice U8) (bd : ipv6.Bounds) (next : U8) (at' field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ at'.val) (hpos : at'.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ipv6.step inst p bd next at' field first ⦃ s =>
      StepRel cfg p bd (WC cfg p bd next.val field.val first at'.val) at'.val s ⦄ := by
  unfold ipv6.step
  rw [ProtoIp.ipv6_NO_NEXT_eq, ProtoIp.ipv6_HOP_BY_HOP_eq, ProtoIp.ipv6_DESTINATION_eq, ProtoIp.ipv6_ROUTING_eq, ProtoIp.ipv6_FRAGMENT_eq, ProtoIp.ipv6_AH_eq, ProtoIp.ipv6_ESP_eq]
  have nb := bits_lt next
  split
  · rename_i h
    have k : next.val = 59 := by rw [h]; rfl
    simp only [WP.spec_ok, StepRel, WC]
    rw [walkChain]; simp [nhNoNext, k, tailSpec]
  rename_i n59
  have n59' : next.val ≠ 59 := fun e => n59 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h0, hf⟩ := h
    have k : next.val = 0 := by rw [h0]; rfl
    simp only [WP.spec_ok, StepRel, WC]
    rw [walkChain]
    exact refuses_one _ _ (by simp [spec6]) (by simp [nhNoNext, nhHopByHop, k, hf, spec6])
  rename_i hnot
  have hf : next.val = 0 → first = true := by
    intro k; by_contra hf
    apply hnot
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨UScalar.eq_of_val_eq (by rw [k]; rfl), by simpa using hf⟩
  split
  · rename_i hx
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
    have hx' : next.val = 0 ∨ next.val = 60 ∨ next.val = 43 := by
      rcases hx with (h | h) | h
      · left; rw [h]; rfl
      · right; left; rw [h]; rfl
      · right; right; rw [h]; rfl
    exact ext_spec hrep p bd next at' field first hE hpos hx' hf
  rename_i hnx
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnx
  obtain ⟨⟨n0, n60⟩, n43⟩ := hnx
  have n0' : next.val ≠ 0 := fun e => n0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  have n60' : next.val ≠ 60 := fun e => n60 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  have n43' : next.val ≠ 43 := fun e => n43 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  split
  · rename_i h
    have k : next.val = nhFragment := by rw [h]; rfl
    rw [k]
    exact frag_spec hrep p bd at' field.val first hE h40 hpos hend
  rename_i n44
  have n44' : next.val ≠ 44 := fun e => n44 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  split
  · rename_i h
    have k : next.val = nhAuth := by rw [h]; rfl
    rw [k]
    exact ah_spec p bd at' field.val first hE hpos
  rename_i n51
  have n51' : next.val ≠ 51 := fun e => n51 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  split
  · rename_i h
    have k : next.val = 50 := by rw [h]; rfl
    rw [k]
    exact esp_spec p bd at' field.val first hE hpos
  rename_i n50
  have n50' : next.val ≠ 50 := fun e => n50 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  simp only [WP.spec_ok, StepRel, WC]
  rw [walkChain]
  simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth, n59', n0', n60', n43', n44',
    n51', n50', tailSpec, hup]

include hrep hup in
/-- The walk's loop: each step after the first is `walkChain`'s next. -/
theorem loop_spec (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ∀ n (going : ipv6.Step) (nh nhPos : Nat) (first : Bool) (pos : Nat) (nx : U8) (a f : Usize) (fst : Bool),
      bd.end.val - pos ≤ n → 40 ≤ pos → pos ≤ bd.end.val →
      StepRel cfg p bd (WC cfg p bd nh nhPos first pos) pos going →
      ipv6.walk_loop inst going p bd nx a f fst ⦃ r => match r.2 with
        | .Next _ _ _ => False
        | .End t => (WC cfg p bd nh nhPos first pos).result = .ok (tailSpec t)
        | .Refused e => Refuses (WC cfg p bd nh nhPos first pos) (spec6 e) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro going nh nhPos first pos nx a f fst hn h40 hle hrel
    cases going with
    | Next n' a' f' =>
      simp only [StepRel] at hrel; omega
    | End t =>
      rw [ipv6.walk_loop]; simpa [StepRel] using hrel
    | Refused e =>
      rw [ipv6.walk_loop]; simpa [StepRel] using hrel
  | succ n ih =>
    intro going nh nhPos first pos nx a f fst hn h40 hle hrel
    cases going with
    | Next n' a' f' =>
      simp only [StepRel] at hrel
      obtain ⟨hlt, hle', hres, hsoft⟩ := hrel
      rw [ipv6.walk_loop]
      apply WP.spec_bind (step_spec hrep hup p bd n' a' f' false hE (by omega) hle' hend)
      intro g hg
      have := ih g n'.val f'.val false a'.val n' a' f' false (by omega) (by omega) hle' hg
      apply WP.spec_mono this
      intro r hr
      split
      · rename_i heq; rw [heq] at hr; exact hr
      · rename_i t heq; rw [heq] at hr; simp only at hr; rw [← hres, hr]
      · rename_i e heq; rw [heq] at hr; simp only at hr
        obtain ⟨hr, hn⟩ := hr
        refine ⟨?_, hn⟩
        rcases hr with h | ⟨es, h1, h2⟩
        · exact Or.inl (hsoft _ h)
        · exact Or.inr ⟨es, by rw [← hres, h1], h2⟩
    | End t =>
      rw [ipv6.walk_loop]; simpa [StepRel] using hrel
    | Refused e =>
      rw [ipv6.walk_loop]; simpa [StepRel] using hrel

include hrep hup in
/-- The walk over the headers after the fixed header is `walkChain` from the
IPv6 header's Next Header. -/
theorem walk_spec (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ipv6.walk inst p bd ⦃ r => match r with
      | .Ok (t, _) => (WC cfg p bd (byteAt (wire p.val) 6) 6 true 40).result = .ok (tailSpec t)
      | .Err e => Refuses (WC cfg p bd (byteAt (wire p.val) 6) 6 true 40) (spec6 e) ⦄ := by
  unfold ipv6.walk
  step with idx_spec p 6#usize (by simp only [show (6#usize : Usize).val = 6 from rfl]; omega) as ⟨nx, hnx⟩
  rw [ProtoIp.ipv6_HEADER_eq]
  apply WP.spec_bind (step_spec hrep hup p bd nx 40#usize 6#usize true hE (by simp) (by simpa using h40) hend)
  intro g hg
  have := loop_spec hrep hup p bd hE hend (bd.end.val - 40) g nx.val 6 true 40 nx 40#usize 6#usize true
    (by omega) (le_refl _) h40 (by simpa using hg)
  apply WP.spec_bind this
  intro r hr
  obtain ⟨fld, g1⟩ := r
  simp only at hr
  rw [hnx] at hr
  cases g1 with
  | Next _ _ _ => exact hr.elim
  | End t => simpa using hr
  | Refused e => simpa using hr

/-! ## The whole packet -/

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
  | .Refused _ => True

/-- Every answer of `m` satisfies `Q`, and `m` answers when `T` holds. -/
private def Walks (m : Result ipv6.Step) (Q : ipv6.Step → Prop) (T : Prop) : Prop :=
  (∀ s, m = ok s → Q s) ∧ (T → ∃ s, m = ok s)

private theorem walks_ok {s : ipv6.Step} {Q : ipv6.Step → Prop} {T : Prop} (h : Q s) : Walks (ok s) Q T :=
  ⟨fun _ e => by simp only [ok.injEq] at e; exact e ▸ h, fun _ => ⟨s, rfl⟩⟩

private theorem walks_bind {α : Type} {m : Result α} {k : α → Result ipv6.Step} {P : α → Prop}
    {Q : ipv6.Step → Prop} {T : Prop} (means : ∀ x, m = ok x → P x) (answers : T → ∃ x, m = ok x)
    (next : ∀ x, P x → Walks (k x) Q T) : Walks (do let x ← m; k x) Q T := by
  cases run : m with
  | ret x => simpa only [bind_ok] using next x (means x run)
  | div => exact ⟨fun s e => by simp at e, fun t => by obtain ⟨x, e⟩ := answers t; simp [run] at e⟩
  | vis _ _ => exact ⟨fun s e => by simp at e, fun t => by obtain ⟨x, e⟩ := answers t; simp [run] at e⟩

private theorem answer_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ x => P x ⦄) : ∃ x, m = ok x ∧ P x := by
  cases m <;> simp_all

private theorem walks_step {α : Type} {m : Result α} {k : α → Result ipv6.Step} {P : α → Prop}
    {Q : ipv6.Step → Prop} {T : Prop} (spec : m ⦃ x => P x ⦄) (next : ∀ x, P x → Walks (k x) Q T) :
    Walks (do let x ← m; k x) Q T := by
  obtain ⟨x, run, holds⟩ := answer_of_spec spec
  exact walks_bind (fun y e => by rw [run, ok.injEq] at e; exact e ▸ holds) (fun _ => ⟨x, run⟩) next

private theorem sub_answers (x y : Usize) (h : y.val ≤ x.val) : ∃ z, x - y = ok z :=
  (answer_of_spec (Usize.sub_spec h)).imp fun _ h => h.1

private theorem sub_means (x y : Usize) (z : Usize) (run : x - y = ok z) : z.val = x.val - y.val := by
  have h := UScalar.sub_equiv x y
  simp only [run] at h
  have := h.2.1
  omega

private theorem add_answers (x y : Usize) (h : x.val + y.val ≤ Usize.max) : ∃ z, x + y = ok z :=
  (answer_of_spec (Usize.add_spec h)).imp fun _ h => h.1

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
    exact walks_ok trivial
  rename_i hj
  have hj' : ¬ bd.payload.val > 65535 := by scalar_tac
  refine walks_step (Usize.sub_spec (x := bd.end) (y := a) (by scalar_tac)) fun i hi => ?_
  have hi := hi.1
  split
  · rename_i h8
    exact walks_ok trivial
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
    simp only [ho, hn, decide_true, Bool.and_self, ↓reduceIte]; exact walks_ok trivial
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
  · simp only [hmis, not_false_eq_true, and_self, ↓reduceIte]; exact walks_ok trivial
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
    exact walks_ok trivial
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
    exact walks_ok trivial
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

theorem be128_loop_spec (p : Slice U8) (at' : Usize) (h : at'.val + 16 ≤ p.length) :
    ∀ k (i : Usize) (value : U128), i.val + k = 16 → value.val < 2 ^ (8 * i.val) →
      ipv6.be128_loop p at' value i ⦃ v => v.val =
        (List.range k).foldl (fun acc j => acc * 256 + byteAt (wire p.val) (at'.val + (i.val + j)))
          value.val ⦄ := by
  intro k
  induction k with
  | zero =>
    intro i value hk hv
    rw [ipv6.be128_loop]
    have : ¬ i < 16#usize := by scalar_tac
    simp [this]
  | succ k ih =>
    intro i value hk hv
    rw [ipv6.be128_loop]
    have : i < 16#usize := by scalar_tac
    simp only [this, ↓reduceIte]
    step as ⟨s0, hs0, _⟩
    step as ⟨j, hj⟩
    step with idx_spec p j (by scalar_tac) as ⟨x, hx⟩
    step as ⟨c, hc⟩
    step as ⟨v1, hv1⟩
    step as ⟨i1, hi1⟩
    have xl := bits_lt x
    have u : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
    have hv' : value.val < 2 ^ 120 := by
      have : 2 ^ (8 * i.val) ≤ 2 ^ 120 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have sv : s0.val = value.val * 256 := by
      rw [hs0, u, Nat.shiftLeft_eq]; simp; omega
    have vv : v1.val = value.val * 256 + x.val := by
      rw [hv1, UScalar.val_or, sv, hc, U8.cast_U128_val_eq]
      exact lor_eq_add _ _ 8 (by simp) (by omega)
    have := ih i1 v1 (by scalar_tac) (by
      have e : 2 ^ (8 * (i.val + 1)) = 2 ^ (8 * i.val) * 256 := by
        rw [Nat.mul_add, Nat.pow_add]
      rw [vv, hi1, e]; omega)
    apply WP.spec_mono this
    intro r hr
    rw [hr, List.range_succ_eq_map, List.foldl_cons, List.foldl_map, vv, hx, hj, hi1]
    simp only [Nat.add_zero]
    congr 1
    funext acc j
    rw [Nat.add_assoc i.val 1 j, Nat.add_comm 1 j]

theorem be128_spec (p : Slice U8) (at' : Usize) (h : at'.val + 16 ≤ p.length) :
    ipv6.be128 p at' ⦃ v => v.val = beNat (wire p.val) at'.val 16 ⦄ := by
  unfold ipv6.be128
  apply WP.spec_mono (be128_loop_spec p at' h 16 0#usize 0#u128 rfl (by simp))
  intro r hr
  rw [hr]
  simp [beNat]

theorem valid_none_iff (b : Bytes) (h : v6PayloadLength b = 0) :
    v6ValidJumboField b = none ↔ v6PacketPayloadLength b ≤ 65535 := by
  unfold v6PacketPayloadLength
  simp only [h, ↓reduceIte]
  unfold v6ValidJumboField
  cases v6JumboField b with
  | none => simp [Option.filter]
  | some j =>
    by_cases hj : 65535 < j.2
    · simp [Option.filter, hj]
    · simp [Option.filter, hj]

/-- The packet's errors: a walk that stops for a rule in the headers is an
error of the packet. -/
theorem hasError_of_refuses (b : Bytes) (x : Ipv6Error) (h40 : 40 ≤ b.length)
    (h1 : b.length ≥ 40 + v6PacketPayloadLength b)
    (h2 : v6Version b = 6) (h : Refuses (ipv6Walk cfg b) x) : Ipv6HasError cfg b x := by
  obtain ⟨h, n1, n2⟩ := h
  unfold Ipv6HasError
  split
  · exact absurd rfl n1
  · exact absurd rfl n2
  · exact ⟨h40, h2, Or.inr ⟨h1, h⟩⟩

theorem hasError_of_early (b : Bytes) (x : Ipv6Error) (h40 : 40 ≤ b.length)
    (h2 : v6Version b = 6) (h : v6EarlyHbhError cfg b = some x)
    (n1 : x ≠ .truncated) (n2 : x ≠ .badVersion) : Ipv6HasError cfg b x := by
  unfold Ipv6HasError
  split
  · exact absurd rfl n1
  · exact absurd rfl n2
  · exact ⟨h40, h2, Or.inl h⟩

namespace Ipv6WalkInternal

include hrep in
/-- A zero Payload Length with Hop-by-Hop Options first and no valid Jumbo
Payload option: the error of its options, or the missing option. -/
theorem missing_jumbo_spec (p : Slice U8) (h40 : 40 ≤ p.length)
    (hpl0 : v6PayloadLength (wire p.val) = 0) (hnh : v6NextHeader (wire p.val) = 0)
    (hv : v6ValidJumboField (wire p.val) = none) :
    ipv6.missing_jumbo inst p ⦃ e => Refuses (ipv6Walk cfg (wire p.val)) (spec6 e) ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  generalize hcw : ipv6Walk cfg (wire p.val) = cw
  unfold ipv6Walk at hcw
  simp only [hpl0, hnh, nhHopByHop, hv, and_self, ↓reduceIte] at hcw
  unfold ipv6.missing_jumbo
  rw [ProtoIp.ipv6_HEADER_eq]
  step as ⟨i1, hi1⟩
  split
  · rename_i hs
    have hlt : (wire p.val).length < 42 := by
      have : p.length < 42 := by scalar_tac
      omega
    simp only [hlt, ↓reduceIte] at hcw
    rw [WP.spec_ok, ← hcw]; exact refuses_one _ _ (by simp [spec6]) (by simp [spec6])
  rename_i hs
  have hge42 : ¬ (wire p.val).length < 42 := by
    have : 42 ≤ p.length := by scalar_tac
    omega
  simp only [hge42, ↓reduceIte] at hcw
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step with idx_spec p i3 (by scalar_tac) as ⟨l41, hl41⟩
  step as ⟨c, hc⟩
  step as ⟨i6, hi6⟩
  step as ⟨e, he⟩
  have ev : e.val = 48 + 8 * byteAt (wire p.val) 41 := by
    rw [he, hi6, hc, U8.cast_Usize_val_eq, hl41, hi3, hi2]
  split
  · rename_i hs2
    have hlt2 : (wire p.val).length < 48 + 8 * byteAt (wire p.val) 41 := by
      have : p.length < e.val := by scalar_tac
      omega
    simp only [hlt2, ↓reduceIte] at hcw
    rw [WP.spec_ok, ← hcw]; exact refuses_one _ _ (by simp [spec6]) (by simp [spec6, hi3])
  rename_i hs2
  have hfit : ¬ (wire p.val).length < 48 + 8 * byteAt (wire p.val) 41 := by
    have : e.val ≤ p.length := by scalar_tac
    omega
  simp only [hfit, ↓reduceIte] at hcw
  rw [slice_seg, show 42 + (6 + 8 * byteAt (wire p.val) 41) = e.val by omega] at hcw
  have h := options_spec hrep p i1 e 0#usize .HopByHop true (by simp) 40 (by scalar_tac) (by scalar_tac)
  apply WP.spec_bind h
  intro r hr
  have hn := wo_ne (cfg := cfg) true 40 0 (e.val - 42) 42 (seg (wire p.val) 42 e.val)
    (by rw [seg_length _ _ _ (by omega)])
  rw [hi1] at hr
  simp only [show (0#usize : Usize).val = 0 from rfl] at hr
  cases r with
  | Ok u =>
    simp only [OptRel] at hr
    simp only [hr] at hcw
    simp only [WP.spec_ok]; rw [← hcw]; exact refuses_one _ _ (by simp [spec6]) (by simp [spec6])
  | Err x =>
    simp only [OptRel] at hr
    simp only [hr] at hcw hn
    simp only [WP.spec_ok]; rw [← hcw]
    exact refuses_one _ _ ⟨fun h => hn.1 (by rw [h]), fun h => hn.2 (by rw [h])⟩ rfl

end Ipv6WalkInternal

theorem walk_eq (b : Bytes)
    (h : ¬ (v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ v6ValidJumboField b = none)) :
    ipv6Walk cfg b = walkChain cfg (v6PacketPayloadLength b) (v6NextHeader b) 6 true 40 (v6Payload b)
      (v6PayloadLength b) := by
  unfold ipv6Walk; simp only [h, ↓reduceIte]

end Ipv6Walk
