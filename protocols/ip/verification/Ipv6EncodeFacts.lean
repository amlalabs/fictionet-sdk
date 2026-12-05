import Ipv6EncodeSend

/-! # Spec-level facts about the option walk and the encoder's chain

These are facts about `rfc/ip` alone, for the walk over the options areas
(`walkOptions`, `findJumboPayload`), the options `ipv6::option_valid` admits
(`OptsSendable`, `seenAfter`), and the extension-header chain the encoder
writes (`chainHasFragment`, `entries`). They are the building blocks of the
theorems that tie `ipv6::encode` to RFC 8200. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6EncodeFacts

open Ipv6EncodeDefs Ipv6EncodeWalk Ipv6EncodeSend

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-! ## Octets and strong induction -/

theorem strong_bytes {P : Bytes → Prop}
    (step : ∀ l : Bytes, (∀ l', l'.length < l.length → P l') → P l) (l : Bytes) : P l := by
  have h : ∀ n (l : Bytes), l.length ≤ n → P l := by
    intro n; induction n with
    | zero => intro l hl; exact step l (fun l' hlt => by omega)
    | succ n ih => intro l hl; exact step l (fun l' hlt => ih l' (by omega))
  exact h l.length l (le_refl _)

theorem byteAt_lt' (b : Bytes) (i : Nat) : byteAt b i < 256 := by
  unfold byteAt
  cases h : b[i]? with
  | none => simp
  | some x => simpa using x.toNat_lt

theorem byteAt_take' (b : Bytes) (n i : Nat) (h : i < n) : byteAt (b.take n) i = byteAt b i := by
  simp [byteAt, h]

theorem byteAt_app_right (A B : Bytes) (k : Nat) :
    byteAt (A ++ B) (A.length + k) = byteAt B k := by
  simp [byteAt, List.getElem?_append_right]

theorem be16_eq' (b : Bytes) (i : Nat) : be16 b i = byteAt b i * 256 + byteAt b (i + 1) := by
  simp [be16, beNat, List.range_succ]

theorem be16_app_right (A B : Bytes) (k : Nat) :
    be16 (A ++ B) (A.length + k) = be16 B k := by
  rw [be16_eq' (A ++ B) (A.length + k), be16_eq' B k, byteAt_app_right A B k,
    show A.length + k + 1 = A.length + (k + 1) by omega, byteAt_app_right A B (k + 1)]

theorem be32_lt' (b : Bytes) (i : Nat) : be32 b i < 4294967296 := by
  have h0 := byteAt_lt' b i
  have h1 := byteAt_lt' b (i + 1)
  have h2 := byteAt_lt' b (i + 2)
  have h3 := byteAt_lt' b (i + 3)
  simp [be32, beNat, List.range_succ]
  omega

theorem be32_take4 (b : Bytes) : be32 (b.take 4) 0 = be32 b 0 := by
  simp [be32, beNat, List.range_succ, byteAt_take']

/-! ## The Jumbo Payload search (`findJumboPayload`) and the walk -/

theorem wo_pad1 (cfg : Ipv6Config) (hb : Bool) (hs base p : Nat) (t : UInt8) (rest : Bytes)
    (h0 : t.toNat = 0) :
    walkOptions cfg hb hs base p (t :: rest) =
      { walkOptions cfg hb hs base (p + 1) rest with
        options := .pad1 :: (walkOptions cfg hb hs base (p + 1) rest).options } := by
  conv_lhs => rw [walkOptions.eq_def]
  simp [h0]

theorem wo_short (cfg : Ipv6Config) (hb : Bool) (hs base p : Nat) (t : UInt8)
    (h0 : t.toNat ≠ 0) : (walkOptions cfg hb hs base p [t]).stop = some (.optionOverrun p) := by
  rw [walkOptions.eq_def]
  simp [h0]

theorem wo_overrun (cfg : Ipv6Config) (hb : Bool) (hs base p : Nat) (t len : UInt8)
    (data : Bytes) (h0 : t.toNat ≠ 0) (hl : data.length < len.toNat) :
    (walkOptions cfg hb hs base p (t :: len :: data)).stop = some (.optionOverrun (p + 1)) := by
  rw [walkOptions.eq_def]
  simp [h0, hl]

theorem fj_pad1 (p : Nat) (t : UInt8) (rest : Bytes) (h0 : t.toNat = 0) :
    findJumboPayload p (t :: rest) = findJumboPayload (p + 1) rest := by
  conv_lhs => rw [findJumboPayload.eq_def]
  simp [h0]

theorem fj_tlv (p : Nat) (t len : UInt8) (data : Bytes) (h0 : t.toNat ≠ 0) :
    findJumboPayload p (t :: len :: data) =
      (if len.toNat > data.length then none
        else if t.toNat = 194 then (if len.toNat = 4 then some (p, be32 data 0) else none)
        else findJumboPayload (p + 2 + len.toNat) (data.drop len.toNat)) := by
  conv_lhs => rw [findJumboPayload.eq_def]
  simp [h0]

theorem find_jumbo_walk_all_pos (cfg : Ipv6Config) (hs base : Nat) (area : Bytes) :
    ∀ pos : Nat, (walkOptions cfg true hs base pos area).stop = none →
      (findJumboPayload pos area).map Prod.snd =
        (firstJumbo (walkOptions cfg true hs base pos area).options).map BitVec.toNat := by
  refine strong_bytes (P := fun l => ∀ pos : Nat,
    (walkOptions cfg true hs base pos l).stop = none →
      (findJumboPayload pos l).map Prod.snd =
        (firstJumbo (walkOptions cfg true hs base pos l).options).map BitVec.toNat) ?_ area
  intro l ih pos hstop
  cases l with
  | nil => simp [findJumboPayload.eq_def, walkOptions.eq_def, firstJumbo]
  | cons t rest =>
    by_cases h0 : t.toNat = 0
    · rw [wo_pad1 cfg true hs base pos t rest h0] at hstop ⊢
      rw [fj_pad1 pos t rest h0]
      simpa [firstJumbo] using ih rest (by simp) (pos + 1) hstop
    · cases rest with
      | nil =>
        rw [wo_short cfg true hs base pos t h0] at hstop
        simp at hstop
      | cons len data =>
        by_cases hl : data.length < len.toNat
        · rw [wo_overrun cfg true hs base pos t len data h0 hl] at hstop
          simp at hstop
        · have hl' : ¬ (len.toNat > data.length) := by omega
          have key : (walkOptions cfg true hs base (pos + 2 + len.toNat) (data.drop len.toNat)).stop
                = none →
              (findJumboPayload (pos + 2 + len.toNat) (data.drop len.toNat)).map Prod.snd =
                (firstJumbo (walkOptions cfg true hs base (pos + 2 + len.toNat)
                  (data.drop len.toNat)).options).map BitVec.toNat :=
            ih (data.drop len.toNat) (by simp only [List.length_drop, List.length_cons]; omega)
              (pos + 2 + len.toNat)
          rw [fj_tlv pos t len data h0, walkOptions.eq_def]
          rw [walkOptions.eq_def] at hstop
          simp only [h0, hl', ↓reduceIte] at hstop ⊢
          by_cases h1 : t.toNat = 1
          · simp only [h1, ↓reduceIte] at hstop ⊢
            simpa [firstJumbo] using key (by simpa using hstop)
          by_cases h5 : t.toNat = 5
          · simp only [h5, and_true, ↓reduceIte] at hstop ⊢
            split_ifs at hstop ⊢ <;> first
              | (simp at hstop; done)
              | (exfalso; omega)
              | simpa [firstJumbo] using key (by simpa using hstop)
          by_cases h194 : t.toNat = 194
          · simp only [h194, not_true_eq_false, ↓reduceIte, ne_eq] at hstop ⊢
            by_cases h4 : len.toNat = 4
            · simp only [h4, ↓reduceIte, not_true_eq_false] at hstop ⊢
              by_cases hb0 : base = 0
              · simp only [hb0, not_true_eq_false, ↓reduceIte] at hstop ⊢
                by_cases hm : be32 (data.take 4) 0 ≤ 65535
                · simp [hm] at hstop
                · simp only [hm, ↓reduceIte] at hstop ⊢
                  simp [firstJumbo, be32_take4, Nat.mod_eq_of_lt (be32_lt' data 0)]
              · simp [hb0] at hstop
            · simp [h4] at hstop
          · simp only [h1, h5, h194, false_and, ↓reduceIte] at hstop ⊢
            split_ifs at hstop ⊢
            all_goals first
              | (simp at hstop; done)
              | simpa [firstJumbo] using key (by simpa using hstop)

/-- **The Jumbo Payload option the walk reads is the one `findJumboPayload` finds.**
With no stop, the walk over an options area reads its first Jumbo Payload option
exactly where `findJumboPayload` locates it. -/
theorem find_jumbo_walk (cfg : Ipv6Config) (hs base pos : Nat) (area : Bytes)
    (h : (walkOptions cfg true hs base pos area).stop = none) :
    (findJumboPayload pos area).map Prod.snd =
      (firstJumbo (walkOptions cfg true hs base pos area).options).map BitVec.toNat :=
  find_jumbo_walk_all_pos cfg hs base area pos h

#print axioms find_jumbo_walk

/-- **A destination options header never yields Router Alert or Jumbo Payload.**
With `hopByHop = false` the walk reads type 5 as an ordinary option and stops at
type 194, so no option it produces is a Router Alert or a Jumbo Payload. -/
theorem walkOptions_dest (cfg : Ipv6Config) (hs base pos : Nat) (area : Bytes) :
    ∀ o ∈ (walkOptions cfg false hs base pos area).options,
      (∀ v, o ≠ .routerAlert v) ∧ (∀ l, o ≠ .jumboPayload l) := by
  refine strong_bytes (P := fun l => ∀ p : Nat, ∀ o ∈ (walkOptions cfg false hs base p l).options,
    (∀ v, o ≠ .routerAlert v) ∧ (∀ l, o ≠ .jumboPayload l)) ?_ area pos
  intro l ih p
  cases l with
  | nil =>
    intro o ho
    rw [walkOptions.eq_def] at ho
    simp at ho
  | cons t rest =>
    intro o ho
    by_cases h0 : t.toNat = 0
    · rw [wo_pad1 cfg false hs base p t rest h0] at ho
      simp only [List.mem_cons] at ho
      rcases ho with rfl | ho'
      · exact ⟨fun v h => (by cases h), fun l h => (by cases h)⟩
      · exact ih rest (by simp) (p + 1) o ho'
    · cases rest with
      | nil =>
        rw [walkOptions.eq_def] at ho
        simp [h0] at ho
      | cons len data =>
        by_cases hl : data.length < len.toNat
        · rw [walkOptions.eq_def] at ho
          simp [h0, hl] at ho
        · have hl' : ¬ (len.toNat > data.length) := by omega
          have hR := ih (data.drop len.toNat)
            (by simp only [List.length_drop, List.length_cons]; omega) (p + 2 + len.toNat)
          rw [walkOptions.eq_def] at ho
          simp only [h0, hl', ↓reduceIte] at ho
          by_cases h1 : t.toNat = 1
          · simp only [h1, ↓reduceIte, List.mem_cons] at ho
            rcases ho with rfl | ho'
            · exact ⟨fun v h => (by cases h), fun l h => (by cases h)⟩
            · exact hR o ho'
          · by_cases h194 : t.toNat = 194
            · simp [h194] at ho
            · simp only [h1, h194, and_false, Bool.false_eq_true, ↓reduceIte] at ho
              split_ifs at ho with hr
              · simp only [List.mem_cons] at ho
                rcases ho with rfl | ho'
                · exact ⟨fun v h => (by cases h), fun l h => (by cases h)⟩
                · exact hR o ho'
              · simp at ho

#print axioms walkOptions_dest

/-! ## The options `ipv6::option_valid` admits -/

/-- **The Jumbo Payload an options area may carry is the packet's payload length.** -/
theorem optsSendable_jumbo (payload : Nat) (s : ipv6.Seen) (opts : List Ipv6Option)
    (h : OptsSendable payload s opts) : ∀ l, firstJumbo opts = some l → l.toNat = payload := by
  induction opts generalizing s with
  | nil => intro l hl; simp [firstJumbo] at hl
  | cons o rest ih =>
    intro l hl
    cases o with
    | pad1 =>
      simp only [OptsSendable] at h
      simp [firstJumbo] at hl
      exact ih _ h l hl
    | padN d =>
      simp only [OptsSendable] at h
      simp [firstJumbo] at hl
      exact ih _ h l hl
    | routerAlert v =>
      simp only [OptsSendable] at h
      simp [firstJumbo] at hl
      exact ih _ h.2 l hl
    | jumboPayload l' =>
      simp only [OptsSendable] at h
      simp [firstJumbo] at hl
      subst hl
      exact h.2.1
    | other t d =>
      simp only [OptsSendable] at h
      simp [firstJumbo] at hl
      exact ih _ h.2 l hl

#print axioms optsSendable_jumbo

theorem optsSendable_counts_by_seen (payload : Nat) (opts : List Ipv6Option) :
    ∀ s : ipv6.Seen, OptsSendable payload s opts →
      (opts.filter (fun o => match o with | .routerAlert _ => true | _ => false)).length ≤
          (if s.alert then 0 else 1) ∧
      (opts.filter (fun o => match o with | .jumboPayload _ => true | _ => false)).length ≤
          (if s.jumbo then 0 else 1) := by
  induction opts with
  | nil => intro s _; simp
  | cons o rest ih =>
    intro s h
    cases o with
    | pad1 =>
      simp only [OptsSendable] at h
      simpa [List.filter_cons] using ih s h
    | padN d =>
      simp only [OptsSendable] at h
      simpa [List.filter_cons] using ih s h
    | routerAlert v =>
      simp only [OptsSendable] at h
      obtain ⟨ha, hr⟩ := h
      obtain ⟨h1, h2⟩ := ih _ hr
      exact ⟨by simpa [List.filter_cons, ha] using h1, by simpa [List.filter_cons] using h2⟩
    | jumboPayload l =>
      simp only [OptsSendable] at h
      obtain ⟨hj, -, hr⟩ := h
      obtain ⟨h1, h2⟩ := ih _ hr
      exact ⟨by simpa [List.filter_cons] using h1, by simpa [List.filter_cons, hj] using h2⟩
    | other t d =>
      simp only [OptsSendable] at h
      simpa [List.filter_cons] using ih s h.2

/-- **An options area the encoder may send has at most one Router Alert and at most
one Jumbo Payload option, when no earlier header set either.** -/
theorem optsSendable_counts (payload : Nat) (s : ipv6.Seen) (opts : List Ipv6Option)
    (h : OptsSendable payload s opts) (ha : s.alert = false) (hj : s.jumbo = false) :
    (opts.filter (fun o => match o with | .routerAlert _ => true | _ => false)).length ≤ 1 ∧
    (opts.filter (fun o => match o with | .jumboPayload _ => true | _ => false)).length ≤ 1 := by
  obtain ⟨h1, h2⟩ := optsSendable_counts_by_seen payload opts s h
  exact ⟨by simpa [ha] using h1, by simpa [hj] using h2⟩

#print axioms optsSendable_counts

/-- **An options area the encoder may send holds no option of type 5 outside Hop-by-Hop
Options.** -/
theorem optsSendable_no_type5 (payload : Nat) (s : ipv6.Seen) (opts : List Ipv6Option)
    (h : OptsSendable payload s opts) : ∀ d, Ipv6Option.other 5 d ∉ opts := by
  induction opts generalizing s with
  | nil => intro d hm; simp at hm
  | cons o rest ih =>
    intro d hm
    cases o with
    | pad1 =>
      simp only [OptsSendable] at h
      rcases List.mem_cons.mp hm with e | e
      · cases e
      · exact ih _ h d e
    | padN d' =>
      simp only [OptsSendable] at h
      rcases List.mem_cons.mp hm with e | e
      · cases e
      · exact ih _ h d e
    | routerAlert v =>
      simp only [OptsSendable] at h
      rcases List.mem_cons.mp hm with e | e
      · cases e
      · exact ih _ h.2 d e
    | jumboPayload l =>
      simp only [OptsSendable] at h
      rcases List.mem_cons.mp hm with e | e
      · cases e
      · exact ih _ h.2.2 d e
    | other t d' =>
      simp only [OptsSendable] at h
      rcases List.mem_cons.mp hm with e | e
      · cases e
        exact h.1 rfl
      · exact ih _ h.2 d e

#print axioms optsSendable_no_type5

/-- What `seenAfter` says about Router Alert: the flag comes from an earlier header or
from a Router Alert in the options. -/
theorem seenAfter_rsvp (s : ipv6.Seen) (opts : List Ipv6Option) :
    (seenAfter s opts).rsvp = true →
      s.rsvp = true ∨ Ipv6Option.routerAlert (BitVec.ofNat 16 1) ∈ opts := by
  induction opts generalizing s with
  | nil => intro h; exact Or.inl (by simpa [seenAfter] using h)
  | cons o rest ih =>
    intro h
    cases o with
    | routerAlert v =>
      simp only [seenAfter] at h
      rcases ih _ h with h' | h'
      · have hv : v.toNat = 1 := by simpa using h'
        have hv' : v = BitVec.ofNat 16 1 := by
          apply BitVec.eq_of_toNat_eq
          simp [hv]
        subst hv'
        exact Or.inr (by simp)
      · exact Or.inr (List.mem_cons_of_mem _ h')
    | jumboPayload l =>
      simp only [seenAfter] at h
      rcases ih _ h with h' | h'
      · exact Or.inl (by simpa using h')
      · exact Or.inr (List.mem_cons_of_mem _ h')
    | pad1 =>
      simp only [seenAfter] at h
      rcases ih _ h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem _ h')
    | padN d =>
      simp only [seenAfter] at h
      rcases ih _ h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem _ h')
    | other t d =>
      simp only [seenAfter] at h
      rcases ih _ h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem _ h')

#print axioms seenAfter_rsvp

/-- What `seenAfter` says about Jumbo Payload: the flag comes from an earlier header or
from a Jumbo Payload option in the options. -/
theorem seenAfter_jumbo (s : ipv6.Seen) (opts : List Ipv6Option) :
    (seenAfter s opts).jumbo = true → s.jumbo = true ∨ ∃ l, firstJumbo opts = some l := by
  induction opts generalizing s with
  | nil => intro h; exact Or.inl (by simpa [seenAfter] using h)
  | cons o rest ih =>
    intro h
    cases o with
    | jumboPayload l =>
      exact Or.inr ⟨l, rfl⟩
    | routerAlert v =>
      simp only [seenAfter] at h
      rcases ih _ h with h' | ⟨l, hl⟩
      · exact Or.inl (by simpa using h')
      · exact Or.inr ⟨l, by simpa [firstJumbo] using hl⟩
    | pad1 =>
      simp only [seenAfter] at h
      rcases ih _ h with h' | ⟨l, hl⟩
      · exact Or.inl h'
      · exact Or.inr ⟨l, by simpa [firstJumbo] using hl⟩
    | padN d =>
      simp only [seenAfter] at h
      rcases ih _ h with h' | ⟨l, hl⟩
      · exact Or.inl h'
      · exact Or.inr ⟨l, by simpa [firstJumbo] using hl⟩
    | other t d =>
      simp only [seenAfter] at h
      rcases ih _ h with h' | ⟨l, hl⟩
      · exact Or.inl h'
      · exact Or.inr ⟨l, by simpa [firstJumbo] using hl⟩

#print axioms seenAfter_jumbo

/-! ## The extension-header chain -/

/-- Skipping a Hop-by-Hop, Routing or Destination Options header (`extSize` = `8 + 8 * len`)
leaves the same answer for the rest of the chain. -/
theorem chf_skip (nh n : Nat) (l r : Bytes) (hnh : nh = 0 ∨ nh = 43 ∨ nh = 60)
    (l0 : byteAt l 0 = n) (ld : l.drop (8 + 8 * byteAt l 1) = r)
    (lfit : 8 + 8 * byteAt l 1 ≤ l.length) :
    chainHasFragment nh l = chainHasFragment n r := by
  have hnf : ¬ nh = nhFragment := by
    rw [nhFragment_val]
    rcases hnh with e | e | e <;> subst e <;> decide
  have hext : extSize nh (byteAt l 1) = 8 + 8 * byteAt l 1 := by
    rcases hnh with e | e | e <;> subst e <;> simp [extSize, nhFragment, nhAuth]
  have hcond : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhAuth := by
    rcases hnh with e | e | e
    · subst e; exact Or.inl nhHopByHop_val.symm
    · subst e; exact Or.inr (Or.inl nhRouting_val.symm)
    · subst e; exact Or.inr (Or.inr (Or.inl nhDestination_val.symm))
  have hlen : ¬ l.length < 2 := by omega
  have hx : extSize nh (byteAt l 1) ≤ l.length := by rw [hext]; exact lfit
  conv_lhs => rw [chainHasFragment.eq_def]
  simp only [hnf, hcond, hlen, hx, ↓reduceIte, ↓reduceDIte]
  rw [hext, l0, ld]

theorem frag_bytes (n o : Nat) (m : Bool) (i : Nat) (T : Bytes) (ho : o < 8192) :
    byteAt ([UInt8.ofNat n, 0] ++ natBytes 2 (8 * o + if m then 1 else 0) ++
        (natBytes 4 i ++ T)) 1 = 0 ∧
      be16 ([UInt8.ofNat n, 0] ++ natBytes 2 (8 * o + if m then 1 else 0) ++
        (natBytes 4 i ++ T)) 2 / 2 % 4 = 0 := by
  have hX : 8 * o + (if m then 1 else 0) < 2 ^ 16 := by
    split <;> norm_num <;> omega
  have hb16 := be16_at [UInt8.ofNat n, 0] (8 * o + if m then 1 else 0) (natBytes 4 i ++ T)
  have hlen2 : ([UInt8.ofNat n, 0] : Bytes).length = 2 := rfl
  rw [hlen2] at hb16
  constructor
  · have hL : [UInt8.ofNat n, 0] ++ natBytes 2 (8 * o + if m then 1 else 0) ++
        (natBytes 4 i ++ T) =
        UInt8.ofNat n :: 0 :: (natBytes 2 (8 * o + if m then 1 else 0) ++ (natBytes 4 i ++ T)) := by
      simp
    rw [hL, byteAt_one]; rfl
  · rw [hb16, Nat.mod_eq_of_lt hX]
    split <;> omega

/-- **The chain the encoder writes has the same fragment answer as its tail.** -/
theorem chainHasFragment_chain (body : Bytes) :
    ∀ (hs : List (ip.Extension × Bytes)) (nh : Nat), Linked nh hs → (∀ x ∈ hs, Shaped x.1 x.2) →
      (∀ x ∈ hs, kindOf x.1 ≠ 44) →
      chainHasFragment nh (chainOctets hs ++ body) = chainHasFragment (after nh hs) body := by
  intro hs
  induction hs with
  | nil => intro nh _ _ _; simp [chainOctets, after]
  | cons x xs ih =>
    obtain ⟨h, d⟩ := x
    intro nh hlink hshape hnf
    obtain ⟨hk, hlink'⟩ := hlink
    have hsh : Shaped h d := hshape (h, d) (by simp)
    have hshape' : ∀ x ∈ xs, Shaped x.1 x.2 := fun x hx => hshape x (by simp [hx])
    have hnf' : ∀ x ∈ xs, kindOf x.1 ≠ 44 := fun x hx => hnf x (by simp [hx])
    have hrec := ih (namesOf h) hlink' hshape' hnf'
    have hn44 : nh ≠ 44 := fun e => hnf (h, d) (by simp) (hk.trans e)
    have hA : chainOctets ((h, d) :: xs) ++ body = headerOctets h d ++ (chainOctets xs ++ body) := by
      simp [chainOctets, List.append_assoc]
    rw [hA]
    simp only [after]
    cases h with
    | HopByHop nh' sp =>
      simp only [kindOf] at hk
      subst hk
      obtain ⟨h8, hmax⟩ := hsh
      obtain ⟨l0, -, -, ld, lfit⟩ := options_layout nh'.val d (chainOctets xs ++ body)
        (by scalar_tac) h8 hmax
      rw [show headerOctets (.HopByHop nh' sp) d ++ (chainOctets xs ++ body) =
          [UInt8.ofNat nh'.val, UInt8.ofNat ((2 + d.length) / 8 - 1)] ++ d ++ (chainOctets xs ++ body)
          by simp [headerOctets]]
      rw [chf_skip 0 nh'.val _ _ (Or.inl rfl) l0 ld lfit]
      exact hrec
    | DestinationOptions nh' sp =>
      simp only [kindOf] at hk
      subst hk
      obtain ⟨h8, hmax⟩ := hsh
      obtain ⟨l0, -, -, ld, lfit⟩ := options_layout nh'.val d (chainOctets xs ++ body)
        (by scalar_tac) h8 hmax
      rw [show headerOctets (.DestinationOptions nh' sp) d ++ (chainOctets xs ++ body) =
          [UInt8.ofNat nh'.val, UInt8.ofNat ((2 + d.length) / 8 - 1)] ++ d ++ (chainOctets xs ++ body)
          by simp [headerOctets]]
      rw [chf_skip 60 nh'.val _ _ (Or.inr (Or.inr rfl)) l0 ld lfit]
      exact hrec
    | Routing nh' rt sl sp =>
      simp only [kindOf] at hk
      subst hk
      obtain ⟨h8, hmax⟩ := hsh
      obtain ⟨l0, -, -, -, -, ld, lfit⟩ := routing_layout nh'.val rt.val sl.val d
        (chainOctets xs ++ body) (by scalar_tac) (by scalar_tac) (by scalar_tac) h8 hmax
      rw [show headerOctets (.Routing nh' rt sl sp) d ++ (chainOctets xs ++ body) =
          [UInt8.ofNat nh'.val, UInt8.ofNat ((4 + d.length) / 8 - 1), UInt8.ofNat rt.val,
            UInt8.ofNat sl.val] ++ d ++ (chainOctets xs ++ body)
          by simp [headerOctets]]
      rw [chf_skip 43 nh'.val _ _ (Or.inr (Or.inl rfl)) l0 ld lfit]
      exact hrec
    | Fragment _ _ _ _ =>
      simp only [kindOf] at hk
      exact absurd hk.symm hn44
    | Authentication _ _ _ _ => exact (show False from hsh).elim

/-- **The fragment headers of the encoder's chain sit where the octets say.** Each
Fragment header is an atomic-or-first fragment at its position, with a zero
reserved octet and an offset that is a multiple of eight octets. -/
theorem entries_fragment_bytes (cfg : Ipv6Config) (base : Nat) (rest : Bytes) :
    ∀ (hs : List (ip.Extension × Bytes)) (pos : Nat), (∀ x ∈ hs, Shaped x.1 x.2) →
      ∀ e ∈ entries cfg base pos hs, ∀ o m i, e.ext = .fragment o m i →
        pos ≤ e.pos ∧ byteAt (chainOctets hs ++ rest) (e.pos - pos + 1) = 0 ∧
        (be16 (chainOctets hs ++ rest) (e.pos - pos + 2) / 2) % 4 = 0 := by
  intro hs
  induction hs with
  | nil => intro pos _ e he; simp [entries] at he
  | cons x xs ih =>
    obtain ⟨h, d⟩ := x
    intro pos hshape e he o m i hext
    have hsh : Shaped h d := hshape (h, d) (by simp)
    have hshape' : ∀ x ∈ xs, Shaped x.1 x.2 := fun x hx => hshape x (by simp [hx])
    simp only [entries, List.mem_cons] at he
    rcases he with he | he
    · subst he
      cases h with
      | HopByHop nh' sp => simp [entryOf] at hext
      | DestinationOptions nh' sp => simp [entryOf] at hext
      | Routing nh' rt sl sp => simp [entryOf] at hext
      | Fragment nh' o' m' i' =>
        obtain ⟨ho, hd⟩ := hsh
        subst hd
        have key : chainOctets ((ip.Extension.Fragment nh' o' m' i', ([] : Bytes)) :: xs) ++ rest =
            [UInt8.ofNat nh'.val, 0] ++ natBytes 2 (8 * o'.val + if m' then 1 else 0) ++
              (natBytes 4 i'.val ++ (chainOctets xs ++ rest)) := by
          simp [chainOctets, headerOctets, List.append_assoc]
        have hpos : (entryOf cfg base pos (ip.Extension.Fragment nh' o' m' i') []).pos = pos := rfl
        obtain ⟨hA, hB⟩ := frag_bytes nh'.val o'.val m' i'.val (chainOctets xs ++ rest) ho
        rw [hpos, key, Nat.sub_self]
        exact ⟨le_refl _, hA, hB⟩
      | Authentication nh' sp1 sp2 sp3 => simp [entryOf] at hext
    · obtain ⟨h1, h2, h3⟩ := ih (pos + (headerOctets h d).length) hshape' e he o m i hext
      have hcat : chainOctets ((h, d) :: xs) ++ rest = headerOctets h d ++ (chainOctets xs ++ rest) := by
        simp [chainOctets, List.append_assoc]
      rw [hcat]
      refine ⟨by omega, ?_, ?_⟩
      · rw [show e.pos - pos + 1 =
            (headerOctets h d).length + (e.pos - (pos + (headerOctets h d).length) + 1) by omega,
          byteAt_app_right]
        exact h2
      · rw [show e.pos - pos + 2 =
            (headerOctets h d).length + (e.pos - (pos + (headerOctets h d).length) + 2) by omega,
          be16_app_right]
        exact h3

#print axioms chainHasFragment_chain
#print axioms entries_fragment_bytes

end Ipv6EncodeFacts
