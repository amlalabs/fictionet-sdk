import Ipv6Walk.Step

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

/-! ## The whole packet: its addresses, and the errors found before the walk -/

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

/-- A packet refused for its missing Jumbo Payload option has no malformed AH or ESP. -/
theorem missing_jumbo_ne_ipsec (cfg : Ipv6Config) (b : Bytes) (zero : v6PayloadLength b = 0)
    (hbh : v6NextHeader b = 0) (missing : v6ValidJumboField b = none) (at_ : Nat) :
    ¬ Refuses (ipv6Walk cfg b) (.ipsecMalformed at_) := by
  have stops := walkOptions_stop_ne_ipsec cfg
  have softs := walkOptions_soft_ne_ipsec cfg
  unfold Refuses ipv6Walk
  simp only [zero, hbh, nhHopByHop, missing, and_self, ↓reduceIte]
  grind

namespace Ipv6WalkInternal

include hrep in
/-- A zero Payload Length with Hop-by-Hop Options first and no valid Jumbo
Payload option: the error of its options, or the missing option. -/
theorem missing_jumbo_spec (p : Slice U8) (h40 : 40 ≤ p.length)
    (hpl0 : v6PayloadLength (wire p.val) = 0) (hnh : v6NextHeader (wire p.val) = 0)
    (hv : v6ValidJumboField (wire p.val) = none) :
    ipv6.missing_jumbo inst p ⦃ e =>
      match e with
      | .OptionLimit q =>
        48 + 8 * byteAt (wire p.val) 41 ≤ (wire p.val).length ∧
        let area := slice (wire p.val) 42 (6 + 8 * byteAt (wire p.val) 41)
        optionLimitStop 8 42 0 0 area = some q.val ∧
        optionErrorBefore q.val (walkOptions cfg true 40 0 42 area).stop = false
      | _ => (match spec6 e with | some err => Refuses (ipv6Walk cfg (wire p.val)) err | none => False) ∧
        (48 + 8 * byteAt (wire p.val) 41 ≤ (wire p.val).length →
          let area := slice (wire p.val) 42 (6 + 8 * byteAt (wire p.val) 41)
          match optionLimitStop 8 42 0 0 area with
          | none => True
          | some rej => optionErrorBefore rej (walkOptions cfg true 40 0 42 area).stop = true) ⦄ := by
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
    simp only [WP.spec_ok, spec6]; rw [← hcw]
    exact ⟨refuses_one _ _ (by simp) (by simp), fun h => by omega⟩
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
    simp only [WP.spec_ok, spec6]; rw [← hcw]
    exact ⟨refuses_one _ _ (by simp) (by simp [hi3]), fun h => by omega⟩
  rename_i hs2
  have hfit : ¬ (wire p.val).length < 48 + 8 * byteAt (wire p.val) 41 := by
    have : e.val ≤ p.length := by scalar_tac
    omega
  simp only [hfit, ↓reduceIte] at hcw
  have hseg : seg (wire p.val) 42 e.val = slice (wire p.val) 42 (6 + 8 * byteAt (wire p.val) 41) := by
    rw [slice_seg, show 42 + (6 + 8 * byteAt (wire p.val) 41) = e.val by omega]
  rw [← hseg] at hcw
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
    obtain ⟨hstop, hlim⟩ := hr
    simp only [hstop] at hcw
    simp only [WP.spec_ok, spec6]; rw [← hcw, ← hseg, hlim]
    exact ⟨refuses_one _ _ (by simp) (by simp), fun _ => trivial⟩
  | Err x =>
    cases x with
    | OptionLimit q =>
      simp only [OptRel] at hr
      obtain ⟨hlim, hbef⟩ := hr
      simp only [WP.spec_ok]
      rw [← hseg]
      exact ⟨by omega, hlim, hbef⟩
    | Truncated | BadVersion | ExtOverrun _ | FragmentCut _ | OptionOverrun _
    | OptionUnrecognized _ _ | HopByHopMisplaced _ | RoutingUnrecognized _
    | FragmentMisaligned | FragmentTooLong _ | FirstFragmentIncomplete
    | IpsecMalformed _ _ | JumboMalformed _ =>
      simp only [OptRel, spec6] at hr
      obtain ⟨hstop, hlim⟩ := hr
      simp only [hstop] at hcw hn
      simp only [WP.spec_ok, spec6]; rw [← hcw, ← hseg]
      refine ⟨refuses_one _ _ ⟨fun h => hn.1 (by rw [h]), fun h => hn.2 (by rw [h])⟩ rfl, fun _ => ?_⟩
      cases hls : optionLimitStop 8 42 0 0 (seg (wire p.val) 42 e.val) with
      | none => simp
      | some rej => simpa [hls, hstop] using hlim

end Ipv6WalkInternal

theorem walk_eq (b : Bytes)
    (h : ¬ (v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ v6ValidJumboField b = none)) :
    ipv6Walk cfg b = walkChain cfg (v6PacketPayloadLength b) (v6NextHeader b) 6 true 40 (v6Payload b)
      (v6PayloadLength b) := by
  unfold ipv6Walk; simp only [h, ↓reduceIte]

end Ipv6Walk
