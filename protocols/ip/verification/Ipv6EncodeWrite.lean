import Ipv6EncodeDefs
import Ipv6Write
import Ipv6EncodeBytes
import Ipv6EncodePut

/-! # The writing half of `ipv6::encode`, against the spec

The shape of an extension header (`ipv6::shape`, `ipv6::sized`), the chain's
size (`ipv6::chain_size`), the Next Header checks (`ipv6::kind`,
`ipv6::names`, `ipv6::linked`, `ipv6::after_chain`), and the octets the
writes put (`ipv6::put_fields`, `ipv6::put_chain`). Each statement is the
spec's reading of the translated function, as stated in the task. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip
open Ipv6EncodeDefs
open Ipv6EncodeBytes

set_option autoImplicit false

namespace Ipv6EncodeWrite

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-! ## Sizes: `ipv6::sized`, `ipv6::shape` -/

theorem sized_spec (data : fictionet_codec.parse.Span) (fixed backing : Usize) (hf : fixed.val ≤ 8) :
    ipv6.sized data fixed backing ⦃ o =>
      (o.isSome = true ↔ (data.start.val ≤ data.end.val ∧ data.end.val ≤ backing.val ∧
        (fixed.val + (data.end.val - data.start.val)) % 8 = 0 ∧
        fixed.val + (data.end.val - data.start.val) ≤ 2048)) ∧
      ∀ s, o = some s → s.size.val = fixed.val + (data.end.val - data.start.val) ∧
        s.fixed = fixed ∧ s.data = data ⦄ := by
  have hE : ipv6.EXTENSION_MAX = 2048#usize := by unfold ipv6.EXTENSION_MAX; rfl
  unfold ipv6.sized
  split
  · rename_i hgt
    have hn : ¬ data.start.val ≤ data.end.val := by scalar_tac
    simp [WP.spec_ok, hn]
  · rename_i hle
    have hle' : data.start.val ≤ data.end.val := by scalar_tac
    split
    · rename_i hgt2
      have hn : ¬ data.end.val ≤ backing.val := by scalar_tac
      simp [WP.spec_ok, hn]
    · rename_i hle2
      have hle2' : data.end.val ≤ backing.val := by scalar_tac
      step as ⟨length, hlen⟩
      rw [hE]
      step as ⟨i, hi⟩
      split
      · rename_i hgt3
        have h3 : i.val < length.val := by scalar_tac
        have hn : ¬ (fixed.val + (data.end.val - data.start.val) ≤ 2048) := by omega
        simp [WP.spec_ok, hn]
      · rename_i hle3
        have h3 : length.val ≤ i.val := by scalar_tac
        step as ⟨size, hsize⟩
        step as ⟨b, hb⟩
        split
        · rename_i hb1
          have hm : size.val % 8 = 0 := by
            have := hb
            rw [hb1] at this
            simpa using this.symm
          have hsz' : size.val = fixed.val + (data.end.val - data.start.val) := by
            rw [hsize, hlen]
          have hmod : (fixed.val + (data.end.val - data.start.val)) % 8 = 0 := by
            rw [← hsz']; exact hm
          have hcap : fixed.val + (data.end.val - data.start.val) ≤ 2048 := by omega
          simp only [WP.spec_ok, Option.isSome_some, true_iff]
          refine ⟨⟨hle', hle2', hmod, hcap⟩, ?_⟩
          intro s hs
          obtain rfl := Option.some.inj hs
          exact ⟨by omega, rfl, rfl⟩
        · rename_i hb1
          have hm : ¬ size.val % 8 = 0 := by
            have := hb
            rw [Bool.not_eq_true] at hb1
            rw [hb1] at this
            simpa using this
          have hmod : ¬ (fixed.val + (data.end.val - data.start.val)) % 8 = 0 := by omega
          simp [WP.spec_ok, hmod]

#print axioms Ipv6EncodeWrite.sized_spec

theorem hop_fits (nh : U8) (sp : fictionet_codec.parse.Span) (l : Bytes) :
    HeaderFits (.HopByHop nh sp) l ↔ (sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ l.length ∧
      (2 + (sp.end.val - sp.start.val)) % 8 = 0 ∧ 2 + (sp.end.val - sp.start.val) ≤ 2048) := by
  unfold HeaderFits
  simp only [spanOfHeader, Shaped]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rw [spanOf_length sp l h1 h2] at h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_⟩
    rw [spanOf_length sp l h1 h2]
    exact ⟨h3, h4⟩

theorem dest_fits (nh : U8) (sp : fictionet_codec.parse.Span) (l : Bytes) :
    HeaderFits (.DestinationOptions nh sp) l ↔ (sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ l.length ∧
      (2 + (sp.end.val - sp.start.val)) % 8 = 0 ∧ 2 + (sp.end.val - sp.start.val) ≤ 2048) := by
  unfold HeaderFits
  simp only [spanOfHeader, Shaped]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rw [spanOf_length sp l h1 h2] at h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_⟩
    rw [spanOf_length sp l h1 h2]
    exact ⟨h3, h4⟩

theorem route_fits (nh rt sl : U8) (sp : fictionet_codec.parse.Span) (l : Bytes) :
    HeaderFits (.Routing nh rt sl sp) l ↔ (sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ l.length ∧
      (4 + (sp.end.val - sp.start.val)) % 8 = 0 ∧ 4 + (sp.end.val - sp.start.val) ≤ 2048) := by
  unfold HeaderFits
  simp only [spanOfHeader, Shaped]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rw [spanOf_length sp l h1 h2] at h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_⟩
    rw [spanOf_length sp l h1 h2]
    exact ⟨h3, h4⟩

/-- The layout `ipv6::sized` gives a header whose fixed octets are `fixed`
and whose data is the span `sp`, when the spec's `HeaderFits` says so. -/
theorem shape_of_sized (h : ip.Extension) (sp : fictionet_codec.parse.Span) (fixed : Usize)
    (hf : fixed.val ≤ 8) (backing : Slice U8)
    (hsp : spanOfHeader h = sp) (hfx : fixedOf h = fixed.val)
    (hfit : HeaderFits h (wire backing.val) ↔ (sp.start.val ≤ sp.end.val ∧
      sp.end.val ≤ (wire backing.val).length ∧
      (fixed.val + (sp.end.val - sp.start.val)) % 8 = 0 ∧
      fixed.val + (sp.end.val - sp.start.val) ≤ 2048))
    (hlen : ∀ d : Bytes, (headerOctets h d).length = fixed.val + d.length) :
    ipv6.sized sp fixed (Slice.len backing) ⦃ o =>
      (o.isSome = true ↔ HeaderFits h (wire backing.val)) ∧
      ∀ s, o = some s → s.data = spanOfHeader h ∧ s.fixed.val = fixedOf h ∧
        s.size.val = (headerOctets h (spanOf (spanOfHeader h) (wire backing.val))).length ⦄ := by
  have hb : (Slice.len backing).val = (wire backing.val).length := by
    rw [Slice.len_val]; simp [Slice.length]
  have hs := sized_spec sp fixed (Slice.len backing) hf
  rw [hb] at hs
  refine WP.spec_mono hs ?_
  rintro o ⟨ho1, ho2⟩
  refine ⟨?_, ?_⟩
  · rw [ho1, hfit]
  · intro s hs'
    have hi : o.isSome = true := by rw [hs']; rfl
    have hf2 := ho1.mp hi
    obtain ⟨h1, h2, h3⟩ := ho2 s hs'
    refine ⟨?_, ?_, ?_⟩
    · rw [h3, hsp]
    · rw [h2, hfx]
    · rw [hsp, hlen, spanOf_length sp _ hf2.1 hf2.2.1, h1]

theorem shape_spec (h : ip.Extension) (backing : Slice U8) :
    ipv6.shape h (Slice.len backing) ⦃ o =>
      (o.isSome = true ↔ HeaderFits h (wire backing.val)) ∧
      ∀ s, o = some s → s.data = spanOfHeader h ∧ s.fixed.val = fixedOf h ∧
        s.size.val = (headerOctets h (spanOf (spanOfHeader h) (wire backing.val))).length ⦄ := by
  cases h with
  | HopByHop nh sp =>
    unfold ipv6.shape
    exact shape_of_sized (.HopByHop nh sp) sp 2#usize (by decide) backing rfl rfl
      (hop_fits nh sp _) (fun d => by show (headerOctets _ d).length = 2 + d.length; simp [headerOctets]; omega)
  | DestinationOptions nh sp =>
    unfold ipv6.shape
    exact shape_of_sized (.DestinationOptions nh sp) sp 2#usize (by decide) backing rfl rfl
      (dest_fits nh sp _) (fun d => by show (headerOctets _ d).length = 2 + d.length; simp [headerOctets]; omega)
  | Routing nh rt sl sp =>
    unfold ipv6.shape
    exact shape_of_sized (.Routing nh rt sl sp) sp 4#usize (by decide) backing rfl rfl
      (route_fits nh rt sl sp _) (fun d => by show (headerOctets _ d).length = 4 + d.length; simp [headerOctets]; omega)
  | Fragment nh o m i =>
    unfold ipv6.shape
    dsimp only
    split
    · rename_i ho
      have hn : ¬ (o.val < 8192) := by scalar_tac
      simp [WP.spec_ok, HeaderFits, Shaped, spanOfHeader, spanOf, hn]
    · rename_i ho
      have hy : o.val < 8192 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨?_, ?_⟩
      · simp [HeaderFits, Shaped, spanOfHeader, spanOf, hy]
      · intro s hs
        simp only [Option.some.injEq] at hs
        subst hs
        simp [spanOfHeader, fixedOf, headerOctets, natBytes_length]
  | Authentication nh a b s =>
    unfold ipv6.shape
    simp [WP.spec_ok, HeaderFits, Shaped]

#print axioms Ipv6EncodeWrite.shape_spec

/-! ## The chain's size: `ipv6::chain_size` -/

/-- The size loop: from `i` on, the headers `headers.val.drop i` are laid out
and their sizes add to `total`, which stays within the payload limit. -/
theorem chain_size_loop_spec (headers : Slice ip.Extension) (backing : Slice U8) :
    ∀ (n : Nat) (total i : Usize), headers.length - i.val ≤ n → i.val ≤ headers.length →
      total.val ≤ 4294967295 →
      ipv6.chain_size_loop headers (Slice.len backing) total i ⦃ o =>
        (∀ c, o = some c →
          (∀ h ∈ headers.val.drop i.val, HeaderFits h (wire backing.val)) ∧
          c.val = total.val + (chainOctets (pairs (headers.val.drop i.val) (wire backing.val))).length ∧
          c.val ≤ 4294967295) ∧
        (o = none →
          (¬ ∀ h ∈ headers.val.drop i.val, HeaderFits h (wire backing.val)) ∨
          4294967295 < total.val + (chainOctets (pairs (headers.val.drop i.val) (wire backing.val))).length) ⦄ := by
  have hM : ipv6.PACKET_PAYLOAD_MAX = 4294967295#usize := by
    unfold ipv6.PACKET_PAYLOAD_MAX; rfl
  have hlen : (Slice.len headers).val = headers.length := Slice.len_val headers
  have sh := slen headers
  intro n
  induction n with
  | zero =>
    intro total i hn hi htot
    rw [ipv6.chain_size_loop]
    have hnlt : ¬ (i < Slice.len headers) := by
      rw [UScalar.lt_equiv, hlen]; omega
    simp only [hnlt, ↓reduceIte]
    have hdrop : headers.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp only [WP.spec_ok, hdrop, pairs, chainOctets, List.length_nil, List.map_nil, List.not_mem_nil,
      false_implies, implies_true, true_and, Nat.add_zero]
    refine ⟨fun c hc => ?_, fun hc => absurd hc (by simp)⟩
    obtain rfl := Option.some.inj hc
    exact ⟨rfl, htot⟩
  | succ n ih =>
    intro total i hn hi htot
    rw [ipv6.chain_size_loop]
    split
    · rename_i hlt
      have hlt' : i.val < headers.length := by
        rw [UScalar.lt_equiv, hlen] at hlt; exact hlt
      step as ⟨e, he⟩
      step with shape_spec e backing as ⟨o, ho1, ho2⟩
      have hdrop : headers.val.drop i.val = e :: headers.val.drop (i.val + 1) := by
        rw [he]; exact List.drop_eq_getElem_cons hlt'
      have hpairs : pairs (headers.val.drop i.val) (wire backing.val) =
          (e, spanOf (spanOfHeader e) (wire backing.val)) ::
            pairs (headers.val.drop (i.val + 1)) (wire backing.val) := by
        rw [hdrop]; simp [pairs]
      cases o with
      | none =>
        dsimp only
        simp only [WP.spec_ok]
        refine ⟨fun c hc => by simp at hc, fun _ => Or.inl ?_⟩
        intro hall
        have hmem : e ∈ headers.val.drop i.val := by rw [hdrop]; simp
        have := ho1.mpr (hall e hmem)
        simp at this
      | some layout =>
        dsimp only
        obtain ⟨hd, hfx, hsz⟩ := ho2 layout rfl
        have hfit : HeaderFits e (wire backing.val) := ho1.mp rfl
        have hL : (chainOctets (pairs (headers.val.drop i.val) (wire backing.val))).length =
            layout.size.val + (chainOctets (pairs (headers.val.drop (i.val + 1)) (wire backing.val))).length := by
          rw [hpairs, hsz]
          simp [chainOctets]
        rw [hM]
        step as ⟨i2, hi2⟩
        split
        · rename_i hgt
          have h3 : i2.val < layout.size.val := by scalar_tac
          simp only [WP.spec_ok]
          refine ⟨fun c hc => by simp at hc, fun _ => Or.inr ?_⟩
          rw [hL]
          omega
        · rename_i hle
          have h3 : layout.size.val ≤ i2.val := by scalar_tac
          step as ⟨total1, ht1⟩
          step as ⟨i3, hi3⟩
          refine WP.spec_mono (ih total1 i3 (by omega) (by omega) (by omega)) ?_
          rintro o' ⟨hA, hB⟩
          refine ⟨fun c hc => ?_, fun hc => ?_⟩
          · obtain ⟨hf1, hc1, hc2⟩ := hA c hc
            rw [hi3] at hf1 hc1
            refine ⟨?_, ?_, hc2⟩
            · intro h hm
              rw [hdrop] at hm
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hfit
              · exact hf1 h hm'
            · rw [hL]; omega
          · rcases hB hc with hnot | hbig
            · left
              intro hall
              apply hnot
              intro h' hm'
              apply hall h'
              rw [hdrop]
              exact List.mem_cons_of_mem _ (by rw [hi3] at hm'; exact hm')
            · right
              rw [hi3] at hbig
              rw [hL]
              omega
    · rename_i hnlt
      have hnlt' : ¬ (i.val < headers.length) := by
        rw [UScalar.lt_equiv, hlen] at hnlt; exact hnlt
      have hI : i.val = headers.length := by omega
      have hdrop : headers.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp only [WP.spec_ok, hdrop, pairs, chainOctets, List.length_nil, List.map_nil, List.not_mem_nil,
        false_implies, implies_true, true_and, Nat.add_zero]
      refine ⟨fun c hc => ?_, fun hc => absurd hc (by simp)⟩
      obtain rfl := Option.some.inj hc
      exact ⟨rfl, htot⟩

/-- `ipv6::chain_size` gives the octets the chain takes, when each header
has a layout and they fit a payload. -/
theorem chain_size_spec (headers : Slice ip.Extension) (backing : Slice U8) :
    ipv6.chain_size headers (Slice.len backing) ⦃ o =>
      (∀ c, o = some c →
        (∀ h ∈ headers.val, HeaderFits h (wire backing.val)) ∧
        c.val = (chainOctets (pairs headers.val (wire backing.val))).length ∧ c.val ≤ 4294967295) ∧
      (o = none →
        (¬ ∀ h ∈ headers.val, HeaderFits h (wire backing.val)) ∨
        4294967295 < (chainOctets (pairs headers.val (wire backing.val))).length) ⦄ := by
  unfold ipv6.chain_size
  have h0 : (0#usize).val = 0 := rfl
  refine WP.spec_mono (chain_size_loop_spec headers backing (headers.length) 0#usize 0#usize
    (by simp) (by simp) (by simp)) ?_
  intro o ho
  simpa [h0] using ho

#print axioms Ipv6EncodeWrite.chain_size_spec

/-! ## Next Header checks: `ipv6::kind`, `ipv6::names`, `ipv6::linked`, `ipv6::after_chain` -/

theorem kind_spec (h : ip.Extension) : ipv6.kind h ⦃ k => k.val = kindOf h ⦄ := by
  have c0 : ipv6.HOP_BY_HOP.val = 0 := by unfold ipv6.HOP_BY_HOP; rfl
  have c43 : ipv6.ROUTING.val = 43 := by unfold ipv6.ROUTING; rfl
  have c44 : ipv6.FRAGMENT.val = 44 := by unfold ipv6.FRAGMENT; rfl
  have c51 : ipv6.AH.val = 51 := by unfold ipv6.AH; rfl
  have c60 : ipv6.DESTINATION.val = 60 := by unfold ipv6.DESTINATION; rfl
  unfold ipv6.kind
  cases h <;> simp [WP.spec_ok, kindOf, c0, c43, c44, c51, c60]

#print axioms Ipv6EncodeWrite.kind_spec

theorem names_spec (h : ip.Extension) : ipv6.names h ⦃ k => k.val = namesOf h ⦄ := by
  unfold ipv6.names
  cases h <;> simp [WP.spec_ok, namesOf]

#print axioms Ipv6EncodeWrite.names_spec

/-! ## `ipv6::linked` and `ipv6::after_chain`: loops over the headers -/

theorem linked_loop_spec (headers : Slice ip.Extension) (backing : Bytes) :
    ∀ (n : Nat) (naming : U8) (i : Usize), headers.length - i.val ≤ n → i.val ≤ headers.length →
      ipv6.linked_loop headers naming i ⦃ b =>
        (b = true ↔ Linked naming.val (pairs (headers.val.drop i.val) backing)) ⦄ := by
  have hlen : (Slice.len headers).val = headers.length := Slice.len_val headers
  have sh := slen headers
  intro n
  induction n with
  | zero =>
    intro naming i hn hi
    rw [ipv6.linked_loop]
    have hnlt : ¬ (i < Slice.len headers) := by
      rw [UScalar.lt_equiv, hlen]; omega
    simp only [hnlt, ↓reduceIte]
    have hdrop : headers.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [WP.spec_ok, hdrop, pairs, Linked]
  | succ n ih =>
    intro naming i hn hi
    rw [ipv6.linked_loop]
    split
    · rename_i hlt
      have hlt' : i.val < headers.length := by
        rw [UScalar.lt_equiv, hlen] at hlt; exact hlt
      step as ⟨e, he⟩
      step with kind_spec e as ⟨k, hk⟩
      have hdrop : headers.val.drop i.val = e :: headers.val.drop (i.val + 1) := by
        rw [he]; exact List.drop_eq_getElem_cons hlt'
      split
      · rename_i hne
        have hkn : k ≠ naming := by simpa using hne
        have hkv : kindOf e ≠ naming.val := fun eq =>
          hkn (UScalar.eq_of_val_eq (by rw [hk]; exact eq))
        simp [WP.spec_ok, hdrop, pairs, Linked, hkv]
      · rename_i heq
        have hkv : kindOf e = naming.val := by rw [← hk]; simpa using heq
        step with names_spec e as ⟨nm, hnm⟩
        step as ⟨i2, hi2⟩
        refine WP.spec_mono (ih nm i2 (by omega) (by omega)) ?_
        intro b hb
        have hL : Linked naming.val (pairs (headers.val.drop i.val) backing) ↔
            Linked nm.val (pairs (headers.val.drop i2.val) backing) := by
          rw [hdrop, hi2]
          simp [pairs, Linked, hnm, hkv]
        exact hb.trans hL.symm
    · rename_i hnlt
      have hnlt' : ¬ (i.val < headers.length) := by
        rw [UScalar.lt_equiv, hlen] at hnlt; exact hnlt
      have hdrop : headers.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [WP.spec_ok, hdrop, pairs, Linked]

theorem linked_spec (next : U8) (headers : Slice ip.Extension) (backing : Bytes) :
    ipv6.linked next headers ⦃ b => (b = true ↔ Linked next.val (pairs headers.val backing)) ⦄ := by
  unfold ipv6.linked
  have h0 : (0#usize).val = 0 := rfl
  refine WP.spec_mono (linked_loop_spec headers backing headers.length next 0#usize (by simp) (by simp)) ?_
  intro b hb
  simpa [h0] using hb

#print axioms Ipv6EncodeWrite.linked_spec

theorem after_chain_loop_spec (headers : Slice ip.Extension) (backing : Bytes) :
    ∀ (n : Nat) (naming : U8) (i : Usize), headers.length - i.val ≤ n → i.val ≤ headers.length →
      ipv6.after_chain_loop headers naming i ⦃ k =>
        k.val = after naming.val (pairs (headers.val.drop i.val) backing) ⦄ := by
  have hlen : (Slice.len headers).val = headers.length := Slice.len_val headers
  have sh := slen headers
  intro n
  induction n with
  | zero =>
    intro naming i hn hi
    rw [ipv6.after_chain_loop]
    have hnlt : ¬ (i < Slice.len headers) := by
      rw [UScalar.lt_equiv, hlen]; omega
    simp only [hnlt, ↓reduceIte]
    have hdrop : headers.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [WP.spec_ok, hdrop, pairs, after]
  | succ n ih =>
    intro naming i hn hi
    rw [ipv6.after_chain_loop]
    split
    · rename_i hlt
      have hlt' : i.val < headers.length := by
        rw [UScalar.lt_equiv, hlen] at hlt; exact hlt
      step as ⟨e, he⟩
      step with names_spec e as ⟨nm, hnm⟩
      step as ⟨i2, hi2⟩
      have hdrop : headers.val.drop i.val = e :: headers.val.drop (i.val + 1) := by
        rw [he]; exact List.drop_eq_getElem_cons hlt'
      refine WP.spec_mono (ih nm i2 (by omega) (by omega)) ?_
      intro k hk
      rw [hk, hdrop, hi2]
      simp [pairs, after, hnm]
    · rename_i hnlt
      have hnlt' : ¬ (i.val < headers.length) := by
        rw [UScalar.lt_equiv, hlen] at hnlt; exact hnlt
      have hdrop : headers.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [WP.spec_ok, hdrop, pairs, after]

theorem after_chain_spec (next : U8) (headers : Slice ip.Extension) (backing : Bytes) :
    ipv6.after_chain next headers ⦃ k => k.val = after next.val (pairs headers.val backing) ⦄ := by
  unfold ipv6.after_chain
  have h0 : (0#usize).val = 0 := rfl
  refine WP.spec_mono (after_chain_loop_spec headers backing headers.length next 0#usize (by simp) (by simp)) ?_
  intro k hk
  simpa [h0] using hk

#print axioms Ipv6EncodeWrite.after_chain_spec

theorem put_fields_spec (out : Slice U8) (at' : Usize) (h : ip.Extension) (size : Usize) (d : Bytes)
    (hs : Shaped h d) (hsize : size.val = (headerOctets h d).length)
    (hfit : at'.val + fixedOf h ≤ out.length) :
    ipv6.put_fields out at' h size ⦃ r =>
      r.length = out.length ∧
      (wire r.val) = (wire out.val).take at'.val ++ (headerOctets h d).take (fixedOf h) ++
        (wire out.val).drop (at'.val + fixedOf h) ⦄ := by
  have sl0 := slen out
  refine WP.spec_mono (put_fields_wr out at' h size d hs hsize hfit) ?_
  rintro r ⟨W, hr, hW⟩
  have hWl : W.length = fixedOf h := by
    have := congrArg List.length hW
    simp only [List.length_map] at this
    rw [this, take_fixed_length h d hs]
  refine ⟨?_, ?_⟩
  · show r.val.length = out.val.length
    rw [hr, Ipv4Write.wr_length out.val at'.val W (by omega)]
  · rw [hr, wire_wr, hW]
    unfold ovw
    rw [take_fixed_length h d hs]

#print axioms Ipv6EncodeWrite.put_fields_spec

/-! ## The octets `ipv6::put_chain` writes -/

theorem put_chain_loop_spec (headers : Slice ip.Extension) (backing : Slice U8)
    (hfits : ∀ h ∈ headers.val, HeaderFits h (wire backing.val)) :
    ∀ (n : Nat) (out : Slice U8) (at' i : Usize), headers.length - i.val ≤ n →
      i.val ≤ headers.length →
      at'.val + (chainOctets (pairs (headers.val.drop i.val) (wire backing.val))).length ≤
        out.length →
      ipv6.put_chain_loop out headers backing at' i ⦃ r =>
        r.length = out.length ∧
        (wire r.val) = ovw (wire out.val) at'.val
          (chainOctets (pairs (headers.val.drop i.val) (wire backing.val))) ⦄ := by
  have hlen : (Slice.len headers).val = headers.length := Slice.len_val headers
  have sh := slen headers
  intro n
  induction n with
  | zero =>
    intro out at' i hn hi hfl
    have so := slen out
    rw [ipv6.put_chain_loop]
    dsimp only
    have hnlt : ¬ (i < Slice.len headers) := by rw [UScalar.lt_equiv, hlen]; omega
    simp only [hnlt, ↓reduceIte]
    have hdrop : headers.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [WP.spec_ok, hdrop, pairs, chainOctets, ovw]
  | succ n ih =>
    intro out at' i hn hi hfl
    have so := slen out
    rw [ipv6.put_chain_loop]
    dsimp only
    split
    · rename_i hlt
      have hlt' : i.val < headers.length := by
        rw [UScalar.lt_equiv, hlen] at hlt; exact hlt
      step as ⟨header, he⟩
      have hdrop : headers.val.drop i.val = header :: headers.val.drop (i.val + 1) := by
        rw [he]; exact List.drop_eq_getElem_cons hlt'
      have hmem : header ∈ headers.val := by rw [he]; exact List.getElem_mem _
      have hfh := hfits header hmem
      step with shape_spec header backing as ⟨o, ho1, ho2⟩
      cases o with
      | none => exact absurd (ho1.mpr hfh) (by simp)
      | some layout =>
        obtain ⟨hd, hfx, hsz⟩ := ho2 layout rfl
        have hs : Shaped header (spanOf (spanOfHeader header) (wire backing.val)) := hfh.2.2
        have hHl := headerOctets_length header (spanOf (spanOfHeader header) (wire backing.val)) hs
        have hDl : (spanOf (spanOfHeader header) (wire backing.val)).length =
            (spanOfHeader header).end.val - (spanOfHeader header).start.val :=
          spanOf_length _ _ hfh.1 hfh.2.1
        have hsizeEq : layout.size.val =
            fixedOf header + (spanOf (spanOfHeader header) (wire backing.val)).length := by
          rw [hsz, hHl]
        have hchain : chainOctets (pairs (headers.val.drop i.val) (wire backing.val)) =
            headerOctets header (spanOf (spanOfHeader header) (wire backing.val)) ++
              chainOctets (pairs (headers.val.drop (i.val + 1)) (wire backing.val)) := by
          rw [hdrop]; simp [pairs, chainOctets]
        have hL : (chainOctets (pairs (headers.val.drop i.val) (wire backing.val))).length =
            layout.size.val +
              (chainOctets (pairs (headers.val.drop (i.val + 1)) (wire backing.val))).length := by
          rw [hchain, List.length_append, hsz]
        have hfl' : at'.val + fixedOf header ≤ out.length := by omega
        step with put_fields_spec out at' header layout.size
          (spanOf (spanOfHeader header) (wire backing.val)) hs hsz hfl' as ⟨out2, hout2l, hout2v⟩
        have hout2o : (wire out2.val) = ovw (wire out.val) at'.val
            ((headerOctets header (spanOf (spanOfHeader header) (wire backing.val))).take
              (fixedOf header)) := by
          rw [hout2v]
          unfold ovw
          rw [take_fixed_length header _ hs]
        have hd1 : layout.data.start.val ≤ layout.data.end.val := by
          rw [hd]; exact hfh.1
        have hd2 : layout.data.end.val ≤ backing.length := by
          rw [hd]; have := hfh.2.1; simpa using this
        step as ⟨c3, hc3⟩
        step as ⟨c4, hc4⟩
        have hIM := core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
          ({ start := c3, «end» := c4 } : core.ops.range.Range Usize) out2
          (by scalar_tac) (by scalar_tac)
        apply WP.spec_bind hIM
        rintro ⟨s, back⟩ ⟨hs1, hsl1, hback⟩
        step as ⟨s1, hs1v, hsl1'⟩
        have hs1len : s1.length = (spanOf (spanOfHeader header) (wire backing.val)).length := by
          rw [hsl1', hDl, hd]
        have hcl : c3.val + (spanOf (spanOfHeader header) (wire backing.val)).length = c4.val := by
          rw [hc3, hc4, hfx, hsizeEq]
          omega
        have hbound : c3.val + s1.length ≤ out2.length := by
          rw [hs1len, hcl, hout2l]
          omega
        step with core.slice.Slice.copy_from_slice.step_spec _ s s1
          (by rw [hs1len]; scalar_tac) as ⟨s2, hs2⟩
        have hout3v : (back s2).val = Ipv4Write.wr out2.val c3.val s1.val := by
          rw [hback, hs2, Slice.setSlice!_val, Ipv4Write.setSlice_wr _ _ _ hbound]
        have hw1 : (wire s1.val) = spanOf (spanOfHeader header) (wire backing.val) := by
          rw [hs1v, wire_slice, hd]
          rfl
        have hwl : (wire out.val).length = out.length := by
          simp [Slice.length]
        have hc3' : c3.val = at'.val +
            ((headerOctets header (spanOf (spanOfHeader header) (wire backing.val))).take
              (fixedOf header)).length := by
          rw [take_fixed_length header _ hs, hc3, hfx]
        have hw3 : (wire (back s2).val) = ovw (wire out.val) at'.val
            (headerOctets header (spanOf (spanOfHeader header) (wire backing.val))) := by
          rw [hout3v, wire_wr, hout2o, hc3', hw1]
          rw [ovw_ovw (wire out.val)
            ((headerOctets header (spanOf (spanOfHeader header) (wire backing.val))).take
              (fixedOf header))
            (spanOf (spanOfHeader header) (wire backing.val)) at'.val
            (by rw [hwl, take_fixed_length header _ hs]; omega)]
          rw [take_fixed_append header _ hs]
        step as ⟨inext, hinext⟩
        have hout3l : (back s2).length = out.length := by
          show (back s2).val.length = out.val.length
          rw [hout3v, Ipv4Write.wr_length _ _ _ hbound]
          exact hout2l
        have hbnd : c4.val + (chainOctets (pairs (headers.val.drop inext.val) (wire backing.val))).length
            ≤ (back s2).length := by
          rw [hout3l, hinext]
          omega
        refine WP.spec_mono (ih (back s2) c4 inext (by omega) (by omega) hbnd) ?_
        rintro r ⟨hA, hB⟩
        refine ⟨hA.trans hout3l, ?_⟩
        rw [hB, hw3, hc4, hsz, hinext]
        rw [ovw_ovw (wire out.val)
          (headerOctets header (spanOf (spanOfHeader header) (wire backing.val)))
          (chainOctets (pairs (headers.val.drop (i.val + 1)) (wire backing.val))) at'.val
          (by rw [hwl]; omega)]
        rw [hchain]
    · rename_i hnlt
      have hnlt' : ¬ (i.val < headers.length) := by
        rw [UScalar.lt_equiv, hlen] at hnlt; exact hnlt
      have hdrop : headers.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [WP.spec_ok, hdrop, pairs, chainOctets, ovw]

/-- `ipv6::put_chain` writes the chain's octets after the fixed header. -/
theorem put_chain_spec (out : Slice U8) (headers : Slice ip.Extension) (backing : Slice U8)
    (hfits : ∀ h ∈ headers.val, HeaderFits h (wire backing.val))
    (hlen : 40 + (chainOctets (pairs headers.val (wire backing.val))).length ≤ out.length) :
    ipv6.put_chain out headers backing ⦃ r =>
      r.length = out.length ∧
      (wire r.val) = (wire out.val).take 40 ++ chainOctets (pairs headers.val (wire backing.val)) ++
        (wire out.val).drop (40 + (chainOctets (pairs headers.val (wire backing.val))).length) ⦄ := by
  unfold ipv6.put_chain
  have hH : ipv6.HEADER = 40#usize := by unfold ipv6.HEADER; rfl
  rw [hH]
  have h0 : (0#usize).val = 0 := rfl
  refine WP.spec_mono (put_chain_loop_spec headers backing hfits headers.length out 40#usize 0#usize
    (by simp) (by simp) (by simpa [h0] using hlen)) ?_
  rintro r ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [h2]
  simp [ovw, h0]

#print axioms Ipv6EncodeWrite.put_chain_spec

end Ipv6EncodeWrite
