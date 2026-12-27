import Ipv6Walk
import Ipv6Write
import Ip.Facts.EncodeUnique

/-! # The key of an IPv6 fragment, as the decoder reads it

RFC 8200 4.5 reassembles the fragments that have "the same Source Address,
Destination Address, and Fragment Identification" (`SameIpv6Packet`). A
fragment record bound to its packet (`Ipv6FragmentOf`) takes its addresses
from the packet's header and its Identification from the Fragment header the
walk over the packet's headers ended at. `ipv6::decode` gives the addresses
and where that Fragment header is (`Tail::Fragment`); `ipv6::fragment_at`
reads its Identification there. `ipv6_fragment_key` states that every record
bound to the packet has the key those two read, and
`same_ipv6_packet` that two such records are of the same packet exactly
when the keys the decoder read agree.

The walk lemma `walkChain_fragment_ident` is about the spec alone: every
Fragment header the walk records carries the Identification of the octets at
its position. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6Fragment

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

theorem if_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split <;> [rfl; exact absurd h ‹_›]

theorem if_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by split <;> [exact absurd ‹_› h; rfl]

theorem dif_t {α : Sort _} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    (if hc : c then a hc else b hc) = a h := by split <;> [rfl; exact absurd h ‹_›]

theorem dif_f {α : Sort _} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    (if hc : c then a hc else b hc) = b h := by split <;> [exact absurd ‹_› h; rfl]

theorem bytes_strong_rec {P : Bytes → Prop}
    (step : ∀ l : Bytes, (∀ l', l'.length < l.length → P l') → P l) (l : Bytes) : P l := by
  have h : ∀ n (l : Bytes), l.length ≤ n → P l := by
    intro n; induction n with
    | zero => intro l hl; exact step l (fun l' hlt => by omega)
    | succ n ih => intro l hl; exact step l (fun l' hlt => ih l' (by omega))
  exact h l.length l (le_refl _)

theorem drop_drop' (l : Bytes) (a b c : Nat) (h : a + b = c) : (l.drop a).drop b = l.drop c := by
  subst h
  rw [List.drop_drop]

/-- What a Fragment header the walk records says: it lies within the octets
walked, and its Identification is the four octets at its offset 4. -/
def FragAt (pos : Nat) (l : Bytes) (e : Ipv6ExtEntry) : Prop :=
  ∀ o m i, e.ext = .fragment o m i →
    pos ≤ e.pos ∧ e.pos + 8 ≤ pos + l.length ∧ i = BitVec.ofNat 32 (be32 (l.drop (e.pos - pos)) 4)

/-- RFC 8200 4.5: every Fragment header the walk records carries the
Identification of the octets at its position. -/
theorem walkChain_fragment_ident (cfg : Ipv6Config) (pl basePl : Nat) :
    ∀ (l : Bytes) (nh nhPos pos : Nat) (fromHdr : Bool) (e : Ipv6ExtEntry),
      e ∈ (walkChain cfg pl nh nhPos fromHdr pos l basePl).exts → FragAt pos l e := by
  intro l
  refine bytes_strong_rec (P := fun l => ∀ nh nhPos pos fromHdr e,
      e ∈ (walkChain cfg pl nh nhPos fromHdr pos l basePl).exts → FragAt pos l e)
    (fun l ih => ?_) l
  intro nh nhPos pos fromHdr e he
  -- the recorded tail of a walk that goes on from `pos + size` over `l.drop size`
  have tail : ∀ size, 0 < size → size ≤ l.length → ∀ nh' nhPos',
      e ∈ (walkChain cfg pl nh' nhPos' false (pos + size) (l.drop size) basePl).exts →
      FragAt pos l e := by
    intro size hs hsl nh' nhPos' hm o m i hext
    obtain ⟨h1, h2, h3⟩ := ih (l.drop size) (by simp [List.length_drop]; omega) nh' nhPos'
      (pos + size) false e hm o m i hext
    simp only [List.length_drop] at h2
    refine ⟨by omega, by omega, ?_⟩
    rw [h3, drop_drop' l size (e.pos - (pos + size)) (e.pos - pos) (by omega)]
  -- the entry recorded at `pos` itself
  have here : ∀ o m (i : BitVec 32) n, 8 ≤ l.length → e = ⟨pos, .fragment o m (BitVec.ofNat 32 (be32 l 4)), n⟩ →
      FragAt pos l e := by
    intro o m i n h8 he' o' m' i' hext
    subst he'
    simp only [Ipv6Ext.fragment.injEq] at hext
    refine ⟨le_refl _, by simp only; omega, ?_⟩
    simp only [Nat.sub_self, List.drop_zero]
    exact hext.2.2.symm
  rw [walkChain.eq_def] at he
  by_cases c1 : nh = nhNoNext
  · rw [if_t c1] at he; simp at he
  rw [if_f c1] at he
  by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr = true
  · rw [if_t c2] at he; simp at he
  rw [if_f c2] at he
  by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · rw [if_t c3] at he
    by_cases hl2 : l.length < 2
    · rw [if_t hl2] at he; simp at he
    rw [if_f hl2] at he
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [dif_t hfit] at he; dsimp only at he
      by_cases h43 : nh = nhRouting
      · rw [if_t h43] at he
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [if_t hsl] at he; simp at he
        · rw [if_f hsl] at he
          simp only [List.mem_cons] at he
          rcases he with rfl | hm
          · intro o m i hext; simp at hext
          · exact tail _ (by omega) hfit _ _ hm
      · rw [if_f h43] at he
        cases hws : (walkOptions cfg (decide (nh = nhHopByHop)) pos basePl (pos + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
        | some _ => rw [hws] at he; simp at he
        | none =>
          rw [hws] at he
          simp only [List.mem_cons] at he
          rcases he with rfl | hm
          · intro o m i hext
            dsimp only at hext
            split at hext <;> simp at hext
          · exact tail _ (by omega) hfit _ _ hm
    · rw [dif_f hfit] at he; simp at he
  rw [if_f c3] at he
  by_cases c4 : nh = nhFragment
  · rw [if_t c4] at he
    by_cases hpl : pl > 65535
    · rw [if_t hpl] at he; simp at he
    rw [if_f hpl] at he
    by_cases hl8 : l.length < 8
    · rw [dif_t hl8] at he; simp at he
    rw [dif_f hl8] at he
    dsimp only at he
    by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
    · rw [if_t h00] at he; simp at he
    rw [if_f h00] at he
    by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
    · rw [if_t hatom] at he
      simp only [List.mem_cons] at he
      rcases he with he' | hm
      · exact here _ _ 0 _ (by omega) he'
      · exact tail 8 (by omega) (by omega) _ _ hm
    · rw [if_f hatom] at he
      split_ifs at he <;> simp at he <;> exact here _ _ 0 _ (by omega) he
  rw [if_f c4] at he
  by_cases c5' : (nh = nhAuth ∨ nh = 50) ∧ ¬ cfg.recognizesUpper nh = true
  · rw [if_t c5'] at he; simp at he
  rw [if_f c5'] at he
  by_cases c5 : nh = nhAuth
  · rw [if_t c5] at he; split at he <;> simp at he
  rw [if_f c5] at he
  by_cases c6 : nh = 50
  · rw [if_t c6] at he; split at he <;> simp at he
  rw [if_f c6] at he
  split at he <;> simp at he

/-- The octets of a list cut at `n`, read before `n`. -/
theorem be32_take (b : Bytes) (k n : Nat) (h : k + 4 ≤ n) : be32 (b.take n) k = be32 b k := by
  unfold be32 beNat
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, byteAt, List.getElem?_take]
  have h0 : k < n := by omega
  have h1 : k + 1 < n := by omega
  have h2 : k + 2 < n := by omega
  have h3 : k + 3 < n := by omega
  simp [h0, h1, h2, h3]

/-- RFC 8200 4.5: every Fragment header the walk over a packet's headers
records carries the Identification of the packet's octets at its position. -/
theorem ipv6Walk_fragment_ident (cfg : Ipv6Config) (B : Bytes) (e : Ipv6ExtEntry)
    (he : e ∈ (ipv6Walk cfg B).exts) (o : Nat) (m : Bool) (i : BitVec 32)
    (hext : e.ext = .fragment o m i) :
    40 ≤ e.pos ∧ i = BitVec.ofNat 32 (be32 (B.drop e.pos) 4) := by
  unfold ipv6Walk at he
  split at he
  · split at he
    · simp at he
    · split at he
      · simp at he
      · dsimp only at he
        split at he <;> simp at he
  · obtain ⟨h1, h2, h3⟩ := walkChain_fragment_ident cfg _ _ _ _ _ _ _ e he o m i hext
    refine ⟨h1, ?_⟩
    rw [h3]
    have hb : be32 ((v6Payload B).drop (e.pos - 40)) 4 = be32 (B.drop e.pos) 4 := by
      unfold v6Payload slice at h2 ⊢
      rw [List.drop_take, drop_drop' B 40 (e.pos - 40) e.pos (by omega)]
      rw [List.length_take, List.length_drop] at h2
      exact be32_take _ 4 _ (by omega)
    rw [hb]

/-- RFC 8200 4.5, the key of a fragment: for every packet `ipv6::decode`
accepts as a fragment (`Tail::Fragment`), every fragment record bound to the
packet (`Ipv6FragmentOf`) has the Source and Destination Address the decoder
read and the Identification `ipv6::fragment_at` reads at that Fragment
header. -/
theorem ipv6_fragment_key (p : Slice U8) :
    ipv6.decode ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p ⦃ r => ∀ k a, r = .Ok k → k.tail = .Fragment a →
      ipv6.fragment_at p a ⦃ o => ∀ fr f, o = some fr →
        Ipv6FragmentOf ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) f →
        f.src.toNat = k.source.val ∧ f.dst.toNat = k.destination.val ∧
        f.ident.toNat = fr.identification.val ⦄ ⦄ := by
  apply WP.spec_mono (Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p)
  intro r hr k a hk ht
  subst hk
  obtain ⟨hres, h40, hfit, v6, -, hs, hd, -, -⟩ := hr
  apply WP.spec_mono (Ipv6Write.ipv6_fragment_read p a)
  intro o ho fr f hfr hf
  subst hfr
  obtain ⟨-, -, -, -, hid⟩ := ho
  change Ipv6FragmentOf Ipv6Walk.C _ f at hf
  obtain ⟨-, q, e, hq, he, hext, htail, hsrc, hdst, -⟩ := hf
  have hc : (wire p.val).length ≥ 40 ∧ (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) ∧
      v6Version (wire p.val) = 6 := ⟨h40, hfit, v6⟩
  unfold ipv6Meaning at hq
  simp only [hc, and_self, ↓reduceIte] at hq
  rw [hres] at hq
  simp only [Option.some.injEq] at hq
  subst hq
  rw [ht] at htail
  simp only [Ipv6Walk.tailSpec, Ipv6Tail.fragmentData.injEq] at htail
  obtain ⟨-, hi⟩ := ipv6Walk_fragment_ident Ipv6Walk.C _ e he _ _ _ hext
  have hsl : k.source.val < 2 ^ 128 := by scalar_tac
  have hdl : k.destination.val < 2 ^ 128 := by scalar_tac
  have hil : be32 ((wire p.val).drop a.val) 4 < 2 ^ 32 := FictionetSpec.Ip.Witness.be32_lt _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hsrc]; simp only [BitVec.toNat_ofNat]; rw [← hs]; exact Nat.mod_eq_of_lt hsl
  · rw [hdst]; simp only [BitVec.toNat_ofNat]; rw [← hd]; exact Nat.mod_eq_of_lt hdl
  · rw [hi, hid, show e.pos = a.val by omega]
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hil

/-- RFC 8200 4.5: "fragments that match this packet (i.e., the same IPv6
Source Address, IPv6 Destination Address, and Fragment Identification)".
For two packets `ipv6::decode` accepts as fragments, two fragment records
bound to them are of the same original packet (`SameIpv6Packet`) exactly
when the addresses the decoder read and the Identifications
`ipv6::fragment_at` reads agree. -/
theorem same_ipv6_packet (p q : Slice U8) :
    ipv6.decode ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p ⦃ r => ipv6.decode ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes q ⦃ r' => ∀ k k' a a', r = .Ok k → r' = .Ok k' →
      k.tail = .Fragment a → k'.tail = .Fragment a' →
      ipv6.fragment_at p a ⦃ o => ipv6.fragment_at q a' ⦃ o' => ∀ fr fr' f g,
        o = some fr → o' = some fr' →
        Ipv6FragmentOf ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) f →
        Ipv6FragmentOf ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire q.val) g →
        (SameIpv6Packet f g ↔ k.source = k'.source ∧ k.destination = k'.destination ∧
          fr.identification = fr'.identification) ⦄ ⦄ ⦄ ⦄ := by
  apply WP.spec_mono (ipv6_fragment_key p)
  intro r hr
  apply WP.spec_mono (ipv6_fragment_key q)
  intro r' hr' k k' a a' hk hk' ht ht'
  apply WP.spec_mono (hr k a hk ht)
  intro o ho
  apply WP.spec_mono (hr' k' a' hk' ht')
  intro o' ho' fr fr' f g hfr hfr' hf hg
  obtain ⟨s1, d1, i1⟩ := ho fr f hfr hf
  obtain ⟨s2, d2, i2⟩ := ho' fr' g hfr' hg
  unfold SameIpv6Packet
  constructor
  · rintro ⟨e1, e2, e3⟩
    refine ⟨UScalar.eq_of_val_eq ?_, UScalar.eq_of_val_eq ?_, UScalar.eq_of_val_eq ?_⟩
    · rw [← s1, ← s2, e1]
    · rw [← d1, ← d2, e2]
    · rw [← i1, ← i2, e3]
  · rintro ⟨e1, e2, e3⟩
    refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
    · rw [s1, s2, e1]
    · rw [d1, d2, e2]
    · rw [i1, i2, e3]

end Ipv6Fragment
