import Ipv6EncodeWalk
import Ipv6Fragment
import Ip.Facts.EncodeUnique

/-! # Every header chain the walk takes is one the encoder writes

`invert_walk`: when `rfc/ip`'s `walkChain`, for a node `cfg`, goes through
octets `l` without an error and every Fragment header it records has its
reserved fields zero (as `Ipv6Encodes` asks of a sender), then `l` is the
octets `chainOctets hs ++ body` of some headers `hs` (as `ipv6::encode` takes
them) and what follows them, the chain `ChainOk` describes, ending where the
walk ends. With `Ipv6EncodeWalk.walk_chain` this gives back the headers the
walk recorded. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6EncodeInvert

open Ipv6EncodeDefs Ipv6EncodeWalk

/-- No span: the encoder's spans only say where data lies in its input. -/
def sp0 : fictionet_codec.parse.Span := ⟨0#usize, 0#usize⟩

/-- An octet as a translated `u8`. -/
def u8 (n : Nat) : U8 := ⟨BitVec.ofNat 8 n⟩

theorem u8_val (n : Nat) (h : n < 256) : (u8 n).val = n := by
  show (BitVec.ofNat 8 n).toNat = n
  rw [BitVec.toNat_ofNat]; omega

theorem byteAt_lt (b : Bytes) (i : Nat) : byteAt b i < 256 := Witness.byteAt_lt b i

theorem ofNat_byteAt (l : Bytes) (i : Nat) (h : i < l.length) :
    UInt8.ofNat (byteAt l i) = l[i] := by
  simp only [byteAt, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]
  exact Witness.ofNat_toNat _

/-- The first two octets of `l` and the rest. -/
theorem split2 (l : Bytes) (h : 2 ≤ l.length) :
    l = [UInt8.ofNat (byteAt l 0), UInt8.ofNat (byteAt l 1)] ++ l.drop 2 := by
  match l, h with
  | a :: b :: r, _ =>
    simp [byteAt]

/-- The first four octets of `l` and the rest. -/
theorem split4 (l : Bytes) (h : 4 ≤ l.length) :
    l = [UInt8.ofNat (byteAt l 0), UInt8.ofNat (byteAt l 1), UInt8.ofNat (byteAt l 2),
      UInt8.ofNat (byteAt l 3)] ++ l.drop 4 := by
  match l, h with
  | a :: b :: c :: e :: r, _ =>
    simp [byteAt]

theorem take_drop_eq (l : Bytes) (a n : Nat) : l = l.take a ++ (l.drop a).take n ++ l.drop (a + n) := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-- The octets of an options or Routing header, of `size` octets, of which the
first `k` are fields: those fields, its data, and the rest. -/
theorem split_header (l : Bytes) (k size : Nat) (hk : k ≤ size) (_hs : size ≤ l.length) :
    l = l.take k ++ slice l k (size - k) ++ l.drop size := by
  have := take_drop_eq l k (size - k)
  rw [show k + (size - k) = size by omega] at this
  exact this

theorem slice_length (l : Bytes) (k n : Nat) (h : k + n ≤ l.length) : (slice l k n).length = n := by
  simp [slice]; omega

theorem byteAt_slice (l : Bytes) (k n i : Nat) (h : i < n) (_hl : k + n ≤ l.length) :
    byteAt (slice l k n) i = byteAt l (k + i) := by
  simp only [slice, byteAt, List.getElem?_take, List.getElem?_drop, h, ↓reduceIte]

theorem take2 (l : Bytes) (h : 2 ≤ l.length) :
    l.take 2 = [UInt8.ofNat (byteAt l 0), UInt8.ofNat (byteAt l 1)] := by
  conv_lhs => rw [split2 l h]
  simp

theorem take4 (l : Bytes) (h : 4 ≤ l.length) :
    l.take 4 = [UInt8.ofNat (byteAt l 0), UInt8.ofNat (byteAt l 1), UInt8.ofNat (byteAt l 2),
      UInt8.ofNat (byteAt l 3)] := by
  conv_lhs => rw [split4 l h]
  simp

/-- A Fragment header's eight octets with its reserved fields zero are the
ones the encoder writes for its fields. -/
theorem fragment_octets_of (l : Bytes) (h8 : 8 ≤ l.length) (hr : byteAt l 1 = 0)
    (hres : (be16 l 2 / 2) % 4 = 0) :
    l.take 8 = [UInt8.ofNat (byteAt l 0), 0] ++
      natBytes 2 (8 * (be16 l 2 / 8) + if decide (be16 l 2 % 2 = 1) = true then 1 else 0) ++
      natBytes 4 (BitVec.ofNat 32 (be32 l 4)).toNat := by
  match l, h8 with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: r, _ =>
    have e16 : be16 (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: r) 2 = be16 [a2, a3] 0 := by
      simp [be16, beNat, byteAt, List.range_succ]
    have e32 : be32 (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: r) 4 = be32 [a4, a5, a6, a7] 0 := by
      simp [be32, beNat, byteAt, List.range_succ]
    have e1 : a1 = 0 := by
      have : a1.toNat = 0 := by simpa [byteAt] using hr
      exact UInt8.toNat_inj.mp (by simpa using this)
    rw [e16] at hres ⊢
    rw [e32, Witness.natBytes4_be32]
    have hlt : be16 [a2, a3] 0 < 65536 := Witness.be16_lt _ _
    have hv : 8 * (be16 [a2, a3] 0 / 8) + (if decide (be16 [a2, a3] 0 % 2 = 1) = true then 1 else 0) =
        (BitVec.ofNat 16 (be16 [a2, a3] 0)).toNat := by
      rw [BitVec.toNat_ofNat]
      split <;> rename_i hc <;> simp at hc <;> omega
    rw [hv, Witness.two_bytes]
    subst e1
    simp [byteAt]

/-- **Every chain the walk takes is one the encoder writes.** -/
theorem invert_walk (cfg : Ipv6Config) (pl base : Nat) (t : Ipv6Tail) :
    ∀ (l : Bytes) (nh nhPos pos : Nat) (first : Bool),
      (walkChain cfg.withIpsec pl nh nhPos first pos l base).result = .ok t →
      (∀ e ∈ (walkChain cfg.withIpsec pl nh nhPos first pos l base).exts, ∀ o m i, e.ext = .fragment o m i →
        byteAt l (e.pos - pos + 1) = 0 ∧ (be16 l (e.pos - pos + 2) / 2) % 4 = 0) →
      ∃ hs body, l = chainOctets hs ++ body ∧ Linked nh hs ∧ (∀ x ∈ hs, Shaped x.1 x.2) ∧
        ChainOk cfg pl base body t pos nh first hs ∧ t.offset = pos + (chainOctets hs).length := by
  intro l
  refine Ipv6Fragment.bytes_strong_rec (P := fun l => ∀ (nh nhPos pos : Nat) (first : Bool),
      (walkChain cfg.withIpsec pl nh nhPos first pos l base).result = .ok t →
      (∀ e ∈ (walkChain cfg.withIpsec pl nh nhPos first pos l base).exts, ∀ o m i, e.ext = .fragment o m i →
        byteAt l (e.pos - pos + 1) = 0 ∧ (be16 l (e.pos - pos + 2) / 2) % 4 = 0) →
      ∃ hs body, l = chainOctets hs ++ body ∧ Linked nh hs ∧ (∀ x ∈ hs, Shaped x.1 x.2) ∧
        ChainOk cfg pl base body t pos nh first hs ∧ t.offset = pos + (chainOctets hs).length)
    (fun l ih => ?_) l
  intro nh nhPos pos first hres hfr
  -- the walk goes on from `pos + size` over `l.drop size`: its headers and what follows
  have next : ∀ size n, 0 < size → size ≤ l.length →
      (walkChain cfg.withIpsec pl n pos false (pos + size) (l.drop size) base).result = .ok t →
      (∀ e ∈ (walkChain cfg.withIpsec pl n pos false (pos + size) (l.drop size) base).exts,
        ∀ o m i, e.ext = .fragment o m i →
          byteAt l (e.pos - pos + 1) = 0 ∧ (be16 l (e.pos - pos + 2) / 2) % 4 = 0) →
      ∃ hs body, l.drop size = chainOctets hs ++ body ∧ Linked n hs ∧ (∀ x ∈ hs, Shaped x.1 x.2) ∧
        ChainOk cfg pl base body t (pos + size) n false hs ∧
        t.offset = pos + size + (chainOctets hs).length := by
    intro size n hs0 hsl hr hf
    refine ih (l.drop size) (by simp [List.length_drop]; omega) n pos (pos + size) false hr ?_
    intro e he o m i hext
    obtain ⟨hpe, -, -⟩ := Ipv6Fragment.walkChain_fragment_ident cfg.withIpsec pl base (l.drop size) n pos
      (pos + size) false e he o m i hext
    obtain ⟨h1, h2⟩ := hf e he o m i hext
    rw [Ipv6Write.byteAt_drop, Ipv6Write.be16_drop,
      show size + (e.pos - (pos + size) + 1) = e.pos - pos + 1 by omega,
      show size + (e.pos - (pos + size) + 2) = e.pos - pos + 2 by omega]
    exact ⟨h1, h2⟩
  have hlt0 := byteAt_lt l 0
  have hlt1 := byteAt_lt l 1
  have hu0 := u8_val _ hlt0
  rw [walkChain.eq_def] at hres hfr
  simp only [walkOptions_withIpsec, chainComplete_withIpsec] at hres hfr
  by_cases c1 : nh = nhNoNext
  · rw [if_t c1] at hres
    simp only [Except.ok.injEq] at hres
    subst hres
    refine ⟨[], l, by simp [chainOctets], trivial, by simp, ?_, by simp [chainOctets, Ipv6Tail.offset]⟩
    simp only [ChainOk, TailOk]
    rw [nhNoNext_val] at c1
    subst c1
    exact ⟨by omega, by omega, by omega, by omega, Or.inl (by simp)⟩
  rw [if_f c1] at hres hfr
  by_cases c2 : nh = nhHopByHop ∧ ¬ first = true
  · rw [if_t c2] at hres; simp at hres
  rw [if_f c2] at hres hfr
  by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · rw [if_t c3] at hres hfr
    by_cases hl2 : l.length < 2
    · rw [if_t hl2] at hres; simp at hres
    rw [if_f hl2] at hres hfr
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [dif_t hfit] at hres hfr
      have hclen := slice_length l 2 (8 + 8 * byteAt l 1 - 2) (by omega)
      by_cases c4 : nh = nhRouting
      · rw [if_t c4] at hres hfr
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [if_t hsl] at hres; simp at hres
        rw [if_f hsl] at hres hfr
        simp only [ne_eq, Decidable.not_not] at hsl
        simp only at hres hfr
        obtain ⟨hs', body, hdrop, hlink, hshape, hok, hoff⟩ :=
          next (8 + 8 * byteAt l 1) (byteAt l 0) (by omega) hfit hres
            (fun e he => hfr e (List.mem_cons_of_mem _ he))
        -- the Routing header: its four octets of fields and its data
        have hb3 : byteAt l 3 = 0 := by
          rw [← hsl, byteAt_slice _ _ _ _ (by omega) (by omega)]
        have hlt2 := byteAt_lt l 2
        set d := slice l 4 (8 + 8 * byteAt l 1 - 4) with hd
        have hdlen : d.length = 8 + 8 * byteAt l 1 - 4 := slice_length _ _ _ (by omega)
        let h : ip.Extension := .Routing (u8 (byteAt l 0)) (u8 (byteAt l 2)) (u8 0) sp0
        have hfull : l = headerOctets h d ++ l.drop (8 + 8 * byteAt l 1) := by
          conv_lhs => rw [split_header l 4 (8 + 8 * byteAt l 1) (by omega) hfit]
          rw [take4 l (by omega), ← hd]
          simp only [headerOctets, h, hu0, u8_val _ hlt2, u8_val 0 (by omega), hdlen, hb3,
            show (4 + (8 + 8 * byteAt l 1 - 4)) / 8 - 1 = byteAt l 1 by omega]
        have hlenh : (headerOctets h d).length = 8 + 8 * byteAt l 1 := by
          simp only [headerOctets, h, List.length_append, List.length_cons, List.length_nil, hdlen]
          omega
        have hnames : namesOf h = byteAt l 0 := by simp [namesOf, h, hu0]
        have hkind : kindOf h = nh := by simp only [kindOf, h]; rw [c4, nhRouting_val]
        have hshh : Shaped h d := by simp only [Shaped, h, hdlen]; omega
        refine ⟨(h, d) :: hs', body, ?_, ⟨hkind, by rw [hnames]; exact hlink⟩, ?_,
          ⟨hkind, hshh, ?_, ?_⟩, ?_⟩
        · simp only [chainOctets, List.append_assoc]
          conv_lhs => rw [hfull]
          rw [hdrop]
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hshh
          · exact hshape x hx
        · simp only [HeaderOk, h]; exact u8_val 0 (by omega)
        · simp only [fragData, h, Bool.false_eq_true, ↓reduceIte]
          rw [hnames, hlenh]
          exact hok
        · rw [hoff]; simp only [chainOctets, List.length_append, hlenh]; omega
      · rw [if_f c4] at hres hfr
        cases hst : (walkOptions cfg (decide (nh = nhHopByHop)) pos base (pos + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
        | some e => rw [hst] at hres; simp at hres
        | none =>
          rw [hst] at hres hfr
          simp only at hres hfr
          obtain ⟨hs', body, hdrop, hlink, hshape, hok, hoff⟩ :=
            next (8 + 8 * byteAt l 1) (byteAt l 0) (by omega) hfit hres
              (fun e he => hfr e (List.mem_cons_of_mem _ he))
          set d := slice l 2 (8 + 8 * byteAt l 1 - 2) with hd
          let h : ip.Extension := if nh = nhHopByHop then .HopByHop (u8 (byteAt l 0)) sp0
            else .DestinationOptions (u8 (byteAt l 0)) sp0
          have hoct : headerOctets h d =
              [UInt8.ofNat (byteAt l 0), UInt8.ofNat (byteAt l 1)] ++ d := by
            by_cases h0 : nh = nhHopByHop <;>
              simp only [headerOctets, h, h0, ↓reduceIte, hu0, hclen,
                show (2 + (8 + 8 * byteAt l 1 - 2)) / 8 - 1 = byteAt l 1 by omega]
          have hfull : l = headerOctets h d ++ l.drop (8 + 8 * byteAt l 1) := by
            conv_lhs => rw [split_header l 2 (8 + 8 * byteAt l 1) (by omega) hfit]
            rw [take2 l (by omega), ← hd, hoct]
          have hlenh : (headerOctets h d).length = 8 + 8 * byteAt l 1 := by
            rw [hoct]; simp only [List.length_append, List.length_cons, List.length_nil, hclen]
            omega
          have hnames : namesOf h = byteAt l 0 := by
            by_cases h0 : nh = nhHopByHop <;> simp [namesOf, h, h0, hu0]
          have hkind : kindOf h = nh := by
            by_cases h0 : nh = nhHopByHop
            · simp only [kindOf, h, h0, ↓reduceIte]; rw [nhHopByHop_val]
            · simp only [kindOf, h, h0, ↓reduceIte]
              have c3' := c3
              rw [nhHopByHop_val, nhDestination_val, nhRouting_val] at c3'
              have h0' : nh ≠ 0 := by rw [nhHopByHop_val] at h0; exact h0
              have c4' : nh ≠ 43 := by rw [nhRouting_val] at c4; exact c4
              omega
          have hshh : Shaped h d := by
            by_cases h0 : nh = nhHopByHop <;> simp only [Shaped, h, h0, ↓reduceIte, hclen] <;> omega
          refine ⟨(h, d) :: hs', body, ?_, ⟨hkind, by rw [hnames]; exact hlink⟩, ?_,
            ⟨hkind, hshh, ?_, ?_⟩, ?_⟩
          · simp only [chainOctets, List.append_assoc]
            conv_lhs => rw [hfull]
            rw [hdrop]
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hshh
            · exact hshape x hx
          · by_cases h0 : nh = nhHopByHop
            · simp only [HeaderOk, h, h0, ↓reduceIte]
              refine ⟨?_, ?_⟩
              · by_contra hf; exact c2 ⟨h0, hf⟩
              · simpa [h0] using hst
            · simp only [HeaderOk, h, h0, ↓reduceIte]
              simpa [h0] using hst
          · have hfd : fragData h = false := by
              by_cases h0 : nh = nhHopByHop <;> simp [fragData, h, h0]
            simp only [hfd, Bool.false_eq_true, ↓reduceIte]
            rw [hnames, hlenh]
            exact hok
          · rw [hoff]; simp only [chainOctets, List.length_append, hlenh]; omega
    · rw [dif_f hfit] at hres; simp at hres
  rw [if_f c3] at hres hfr
  by_cases c5 : nh = nhFragment
  · rw [if_t c5] at hres hfr
    by_cases hpl : pl > 65535
    · rw [if_t hpl] at hres; simp at hres
    rw [if_f hpl] at hres hfr
    by_cases hl8 : l.length < 8
    · rw [dif_t hl8] at hres; simp at hres
    rw [dif_f hl8] at hres hfr
    have hb16 : be16 l 2 < 65536 := Witness.be16_lt l 2
    by_cases c6 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
    · rw [if_t c6] at hres; simp at hres
    rw [if_f c6] at hres hfr
    let h : ip.Extension := .Fragment (u8 (byteAt l 0)) ⟨BitVec.ofNat 16 (be16 l 2 / 8)⟩
      (decide (be16 l 2 % 2 = 1)) ⟨BitVec.ofNat 32 (be32 l 4)⟩
    have hov : (⟨BitVec.ofNat 16 (be16 l 2 / 8)⟩ : U16).val = be16 l 2 / 8 := by
      show (BitVec.ofNat 16 _).toNat = _
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hiv : (⟨BitVec.ofNat 32 (be32 l 4)⟩ : U32).val = (BitVec.ofNat 32 (be32 l 4)).toNat := rfl
    -- with its reserved fields zero, its octets are the ones the encoder writes
    have hoctOf : byteAt l 1 = 0 → (be16 l 2 / 2) % 4 = 0 → headerOctets h [] = l.take 8 := by
      intro hr1 hr2
      rw [fragment_octets_of l (by omega) hr1 hr2]
      simp only [headerOctets, h, hu0, hov, hiv]
    have hlenh : (headerOctets h []).length = 8 := by
      simp [headerOctets, h, FictionetSpec.Ip.Host.Witness.natBytes_length]
    have hshh : Shaped h [] := by
      simp only [Shaped, h, hov]; exact ⟨by omega, trivial⟩
    have hkind : kindOf h = nh := by simp only [kindOf, h]; rw [c5, nhFragment_val]
    have hnames : namesOf h = byteAt l 0 := by simp [namesOf, h, hu0]
    have hn0 : ¬ ((⟨BitVec.ofNat 16 (be16 l 2 / 8)⟩ : U16).val = 0 ∧ (u8 (byteAt l 0)).val = 0) := by
      rw [hov, hu0]; rw [nhHopByHop_val] at c6; exact c6
    by_cases c7 : be16 l 2 / 8 = 0 ∧ ¬ (be16 l 2 % 2 = 1)
    · -- an atomic fragment: the walk goes on
      rw [if_t c7] at hres hfr
      simp only at hres hfr
      obtain ⟨hr1, hr2⟩ := hfr _ (List.mem_cons_self) _ _ _ rfl
      simp only [Nat.sub_self, Nat.zero_add] at hr1 hr2
      obtain ⟨hs', body, hdrop, hlink, hshape, hok, hoff⟩ :=
        next 8 (byteAt l 0) (by omega) (by omega) hres
          (fun e he => hfr e (List.mem_cons_of_mem _ he))
      have hfd : fragData h = false := by
        simp only [fragData, h, hov]
        have : decide (be16 l 2 % 2 = 1) = false := by simp [c7.2]
        rw [this, c7.1]; rfl
      refine ⟨(h, []) :: hs', body, ?_, ⟨hkind, by rw [hnames]; exact hlink⟩, ?_,
        ⟨hkind, hshh, ?_, ?_⟩, ?_⟩
      · simp only [chainOctets, List.append_assoc]
        rw [hoctOf hr1 hr2, ← hdrop, List.take_append_drop]
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hshh
        · exact hshape x hx
      · simp only [HeaderOk, h]
        refine ⟨by omega, hn0, fun hna => absurd ?_ hna⟩
        rw [hov]; exact ⟨c7.1, by simp [c7.2]⟩
      · simp only [hfd, Bool.false_eq_true, ↓reduceIte]
        rw [hnames, hlenh]
        exact hok
      · rw [hoff]; simp only [chainOctets, List.length_append, hlenh]; omega
    · -- a fragment whose data follows: the walk ends here
      rw [if_f c7] at hres hfr
      by_cases hmis : be16 l 2 % 2 = 1 ∧ (l.length - 8) % 8 ≠ 0
      · rw [if_t hmis] at hres; simp at hres
      rw [if_f hmis] at hres hfr
      by_cases hlong : pos - 40 + 8 * (be16 l 2 / 8) + (l.length - 8) > 65535
      · rw [if_t hlong] at hres; simp at hres
      rw [if_f hlong] at hres hfr
      rw [if_t (show ([] : List Ipv6Error) ++ [] = [] from rfl)] at hres hfr
      simp only [Except.ok.injEq] at hres
      subst hres
      obtain ⟨hr1, hr2⟩ := hfr _ (List.mem_singleton_self _) _ _ _ rfl
      simp only [Nat.sub_self, Nat.zero_add] at hr1 hr2
      have hfd : fragData h = true := by
        simp only [fragData, h, hov]
        by_cases ho : be16 l 2 / 8 = 0
        · have hm : be16 l 2 % 2 = 1 := by
            by_contra hm; exact c7 ⟨ho, hm⟩
          simp [ho, hm]
        · simp [ho]
      refine ⟨[(h, [])], l.drop 8, ?_, ⟨hkind, trivial⟩, ?_, ⟨hkind, hshh, ?_, ?_⟩, ?_⟩
      · simp only [chainOctets, List.append_nil]
        rw [hoctOf hr1 hr2, List.take_append_drop]
      · intro x hx
        simp only [List.mem_singleton] at hx
        subst hx; exact hshh
      · simp only [HeaderOk, h]
        refine ⟨by omega, hn0, fun _ => ⟨rfl, ?_, ?_⟩⟩
        · intro hc
          apply hmis
          refine ⟨by simpa using hc.1, ?_⟩
          have := hc.2
          simp only [List.length_drop] at this
          exact this
        · rw [hov, List.length_drop]; omega
      · simp [hfd]
      · simp only [Ipv6Tail.offset, chainOctets, List.append_nil, hlenh]
  rw [if_f c5] at hres hfr
  rw [if_f (withIpsec_known cfg nh)] at hres
  -- the walk ends here: AH, ESP or an upper-layer header
  have c3' : nh ≠ 0 ∧ nh ≠ 60 ∧ nh ≠ 43 := by
    unfold nhHopByHop nhDestination nhRouting at c3; omega
  have c5' : nh ≠ 44 := by unfold nhFragment at c5; exact c5
  have c1' : nh ≠ 59 := by unfold nhNoNext at c1; exact c1
  refine ⟨[], l, by simp [chainOctets], trivial, by simp, ?_, ?_⟩
  · simp only [ChainOk, TailOk]
    refine ⟨c3'.1, c3'.2.2, c5', c3'.2.1, ?_⟩
    by_cases c8 : nh = nhAuth
    · rw [if_t c8] at hres
      split at hres
      · rename_i ha
        simp only [Except.ok.injEq] at hres
        subst hres
        rw [nhAuth_val] at c8
        subst c8
        exact Or.inr (Or.inl ⟨rfl, ha, rfl⟩)
      · simp at hres
    rw [if_f c8] at hres
    by_cases c9 : nh = 50
    · rw [if_t c9] at hres
      split at hres
      · rename_i he
        simp only [Except.ok.injEq] at hres
        subst hres
        subst c9
        exact Or.inr (Or.inr (Or.inl ⟨rfl, he, rfl⟩))
      · simp at hres
    rw [if_f c9] at hres
    split at hres
    · rename_i hu
      simp only [Except.ok.injEq] at hres
      subst hres
      have c8' : nh ≠ 51 := by unfold nhAuth at c8; exact c8
      rw [nhIcmpv6_val, withIpsec_upper cfg c8' c9] at hu
      exact Or.inr (Or.inr (Or.inr ⟨c1', c8', c9, hu, rfl⟩))
    · simp at hres
  · simp only [chainOctets, List.length_nil, Nat.add_zero]
    by_cases c8 : nh = nhAuth
    · rw [if_t c8] at hres
      split at hres
      · simp only [Except.ok.injEq] at hres; subst hres; rfl
      · simp at hres
    rw [if_f c8] at hres
    by_cases c9 : nh = 50
    · rw [if_t c9] at hres
      split at hres
      · simp only [Except.ok.injEq] at hres; subst hres; rfl
      · simp at hres
    rw [if_f c9] at hres
    split at hres
    · simp only [Except.ok.injEq] at hres; subst hres; rfl
    · simp at hres

end Ipv6EncodeInvert
