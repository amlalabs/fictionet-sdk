import Ipv6Fragment
import Ipv6FragmentCfg
import Ipv6DecodeField
import Ipv6DecodeStep
import Ipv6Valid

/-! # A received fragment's reassembly record, as the decoder reads it

RFC 8200 4.5 binds a reassembly record to the fragment packet it came from
(`Ipv6FragmentOf`): its addresses and Identification, the octets before the
Fragment header, the field that named the Fragment header, the Fragment
header's Next Header, offset and M flag, and the fragment's data.
`ipv6_fragment_of`: for every node `cfg`, a record is bound to a packet
`ipv6::decode` accepts as a fragment exactly when its fields are the ones
the decoder (`Packet.source`, `destination`, `field`, `end`) and
`ipv6::fragment_at` read. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6FragmentOf

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- What a Fragment header the walk records says: it lies within the octets
walked, and its Next Header, offset, M flag and Identification are the
octets at its position. -/
def FragFields (pos : Nat) (l : Bytes) (e : Ipv6ExtEntry) : Prop :=
  ∀ o m i, e.ext = .fragment o m i →
    pos ≤ e.pos ∧ e.pos + 8 ≤ pos + l.length ∧
    e.nextHeader = byteAt (l.drop (e.pos - pos)) 0 ∧
    o = be16 (l.drop (e.pos - pos)) 2 / 8 ∧
    m = decide (be16 (l.drop (e.pos - pos)) 2 % 2 = 1) ∧
    i = BitVec.ofNat 32 (be32 (l.drop (e.pos - pos)) 4)

/-- RFC 8200 4.5: every Fragment header the walk records carries the fields
of the octets at its position. -/
theorem walkChain_fragment_fields (cfg : Ipv6Config) (pl basePl : Nat) :
    ∀ (l : Bytes) (nh nhPos pos : Nat) (fromHdr : Bool) (e : Ipv6ExtEntry),
      e ∈ (walkChain cfg pl nh nhPos fromHdr pos l basePl).exts → FragFields pos l e := by
  intro l
  refine Ipv6Fragment.bytes_strong_rec (P := fun l => ∀ nh nhPos pos fromHdr e,
      e ∈ (walkChain cfg pl nh nhPos fromHdr pos l basePl).exts → FragFields pos l e)
    (fun l ih => ?_) l
  intro nh nhPos pos fromHdr e he
  -- the recorded tail of a walk that goes on from `pos + size` over `l.drop size`
  have tail : ∀ size, 0 < size → size ≤ l.length → ∀ nh' nhPos',
      e ∈ (walkChain cfg pl nh' nhPos' false (pos + size) (l.drop size) basePl).exts →
      FragFields pos l e := by
    intro size hs hsl nh' nhPos' hm o m i hext
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (l.drop size) (by simp [List.length_drop]; omega) nh' nhPos'
      (pos + size) false e hm o m i hext
    simp only [List.length_drop] at h2
    rw [Ipv6Fragment.drop_drop' l size (e.pos - (pos + size)) (e.pos - pos) (by omega)] at h3 h4 h5 h6
    exact ⟨by omega, by omega, h3, h4, h5, h6⟩
  -- the entry recorded at `pos` itself
  have here : 8 ≤ l.length → e = ⟨pos, .fragment (be16 l 2 / 8) (decide (be16 l 2 % 2 = 1))
      (BitVec.ofNat 32 (be32 l 4)), byteAt l 0⟩ → FragFields pos l e := by
    intro h8 he' o' m' i' hext
    subst he'
    simp only [Ipv6Ext.fragment.injEq] at hext
    obtain ⟨e1, e2, e3⟩ := hext
    refine ⟨le_refl _, by simp only; omega, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Nat.sub_self, List.drop_zero] <;> simp_all
  rw [walkChain.eq_def] at he
  by_cases c1 : nh = nhNoNext
  · rw [Ipv6Fragment.if_t c1] at he; simp at he
  rw [Ipv6Fragment.if_f c1] at he
  by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr = true
  · rw [Ipv6Fragment.if_t c2] at he; simp at he
  rw [Ipv6Fragment.if_f c2] at he
  by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · rw [Ipv6Fragment.if_t c3] at he
    by_cases hl2 : l.length < 2
    · rw [Ipv6Fragment.if_t hl2] at he; simp at he
    rw [Ipv6Fragment.if_f hl2] at he
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [Ipv6Fragment.dif_t hfit] at he; dsimp only at he
      by_cases h43 : nh = nhRouting
      · rw [Ipv6Fragment.if_t h43] at he
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [Ipv6Fragment.if_t hsl] at he; simp at he
        · rw [Ipv6Fragment.if_f hsl] at he
          simp only [List.mem_cons] at he
          rcases he with rfl | hm
          · intro o m i hext; simp at hext
          · exact tail _ (by omega) hfit _ _ hm
      · rw [Ipv6Fragment.if_f h43] at he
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
    · rw [Ipv6Fragment.dif_f hfit] at he; simp at he
  rw [Ipv6Fragment.if_f c3] at he
  by_cases c4 : nh = nhFragment
  · rw [Ipv6Fragment.if_t c4] at he
    by_cases hpl : pl > 65535
    · rw [Ipv6Fragment.if_t hpl] at he; simp at he
    rw [Ipv6Fragment.if_f hpl] at he
    by_cases hl8 : l.length < 8
    · rw [Ipv6Fragment.dif_t hl8] at he; simp at he
    rw [Ipv6Fragment.dif_f hl8] at he
    dsimp only at he
    by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
    · rw [Ipv6Fragment.if_t h00] at he; simp at he
    rw [Ipv6Fragment.if_f h00] at he
    by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
    · rw [Ipv6Fragment.if_t hatom] at he
      simp only [List.mem_cons] at he
      rcases he with he' | hm
      · exact here (by omega) he'
      · exact tail 8 (by omega) (by omega) _ _ hm
    · rw [Ipv6Fragment.if_f hatom] at he
      split_ifs at he <;> simp at he <;> exact here (by omega) he
  rw [Ipv6Fragment.if_f c4] at he
  by_cases c5 : nh = nhAuth
  · rw [Ipv6Fragment.if_t c5] at he; split_ifs at he <;> simp at he
  rw [Ipv6Fragment.if_f c5] at he
  by_cases c6 : nh = 50
  · rw [Ipv6Fragment.if_t c6] at he; split_ifs at he <;> simp at he
  rw [Ipv6Fragment.if_f c6] at he
  split_ifs at he <;> simp at he

open Ipv6Fragment (if_t if_f dif_t dif_f) in
/-- A walk that ends at a fragment's data recorded that Fragment header. -/
theorem walkChain_frag_end (cfg : Ipv6Config) (pl basePl q : Nat) :
    ∀ (l : Bytes) (nh nhPos pos : Nat) (fromHdr : Bool),
      (walkChain cfg pl nh nhPos fromHdr pos l basePl).result = .ok (.fragmentData q) →
      ∃ e ∈ (walkChain cfg pl nh nhPos fromHdr pos l basePl).exts,
        (∃ o m i, e.ext = .fragment o m i) ∧ e.pos + 8 = q := by
  intro l
  refine Ipv6Fragment.bytes_strong_rec (P := fun l => ∀ nh nhPos pos fromHdr,
      (walkChain cfg pl nh nhPos fromHdr pos l basePl).result = .ok (.fragmentData q) →
      ∃ e ∈ (walkChain cfg pl nh nhPos fromHdr pos l basePl).exts,
        (∃ o m i, e.ext = .fragment o m i) ∧ e.pos + 8 = q) (fun l ih => ?_) l
  intro nh nhPos pos fromHdr hres
  have tail : ∀ size, 0 < size → size ≤ l.length → ∀ nh' (x : Ipv6ExtEntry),
      (walkChain cfg pl nh' pos false (pos + size) (l.drop size) basePl).result = .ok (.fragmentData q) →
      ∃ e ∈ x :: (walkChain cfg pl nh' pos false (pos + size) (l.drop size) basePl).exts,
        (∃ o m i, e.ext = .fragment o m i) ∧ e.pos + 8 = q := by
    intro size hs hsl nh' x hr
    obtain ⟨e, he, hf⟩ := ih (l.drop size) (by simp [List.length_drop]; omega) nh' pos (pos + size)
      false hr
    exact ⟨e, List.mem_cons_of_mem _ he, hf⟩
  rw [walkChain.eq_def] at hres ⊢
  by_cases c1 : nh = nhNoNext
  · rw [if_t c1] at hres; simp at hres
  rw [if_f c1] at hres ⊢
  by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr = true
  · rw [if_t c2] at hres; simp at hres
  rw [if_f c2] at hres ⊢
  by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · rw [if_t c3] at hres ⊢
    by_cases hl2 : l.length < 2
    · rw [if_t hl2] at hres; simp at hres
    rw [if_f hl2] at hres ⊢
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [dif_t hfit] at hres ⊢; dsimp only at hres ⊢
      by_cases h43 : nh = nhRouting
      · rw [if_t h43] at hres ⊢
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [if_t hsl] at hres; simp at hres
        · rw [if_f hsl] at hres ⊢
          exact tail _ (by omega) hfit _ _ hres
      · rw [if_f h43] at hres ⊢
        cases hws : (walkOptions cfg (decide (nh = nhHopByHop)) pos basePl (pos + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
        | some _ => rw [hws] at hres; simp at hres
        | none =>
          rw [hws] at hres
          simp only at hres ⊢
          exact tail _ (by omega) hfit _ _ hres
    · rw [dif_f hfit] at hres; simp at hres
  rw [if_f c3] at hres ⊢
  by_cases c4 : nh = nhFragment
  · rw [if_t c4] at hres ⊢
    by_cases hpl : pl > 65535
    · rw [if_t hpl] at hres; simp at hres
    rw [if_f hpl] at hres ⊢
    by_cases hl8 : l.length < 8
    · rw [dif_t hl8] at hres; simp at hres
    rw [dif_f hl8] at hres ⊢
    dsimp only at hres ⊢
    by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
    · rw [if_t h00] at hres; simp at hres
    rw [if_f h00] at hres ⊢
    by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
    · rw [if_t hatom] at hres ⊢
      exact tail 8 (by omega) (by omega) _ _ hres
    · rw [if_f hatom] at hres ⊢
      by_cases hmis : be16 l 2 % 2 = 1 ∧ (l.length - 8) % 8 ≠ 0
      · rw [if_t hmis] at hres; simp at hres
      rw [if_f hmis] at hres ⊢
      by_cases hlong : pos - 40 + 8 * (be16 l 2 / 8) + (l.length - 8) > 65535
      · rw [if_t hlong] at hres; simp at hres
      rw [if_f hlong] at hres ⊢
      rw [if_t (show ([] : List Ipv6Error) ++ [] = [] from rfl)] at hres ⊢
      simp only [Except.ok.injEq, Ipv6Tail.fragmentData.injEq] at hres
      exact ⟨_, List.mem_singleton_self _, ⟨_, _, _, rfl⟩, by simp only; omega⟩
  rw [if_f c4] at hres
  by_cases c5 : nh = nhAuth
  · rw [if_t c5] at hres; split_ifs at hres; simp at hres
  rw [if_f c5] at hres
  by_cases c6 : nh = 50
  · rw [if_t c6] at hres; split_ifs at hres; simp at hres
  rw [if_f c6] at hres
  split_ifs at hres; simp at hres

theorem take_drop_bytes (B : Bytes) (pl k n : Nat) (_h : k + n ≤ pl) :
    ((B.drop 40).take pl).drop k = ((B.drop (40 + k)).take (pl - k)) := by
  rw [List.drop_take, List.drop_drop]

theorem byteAt_take'' (b : Bytes) (n i : Nat) (h : i < n) : byteAt (b.take n) i = byteAt b i := by
  simp [byteAt, h]

theorem be16_take' (b : Bytes) (n : Nat) (h : 4 ≤ n) : be16 (b.take n) 2 = be16 b 2 := by
  rw [Ipv6Walk.be16_eq, Ipv6Walk.be16_eq, byteAt_take'' _ _ _ (by omega),
    byteAt_take'' _ _ _ (by omega)]

/-- Every Fragment header the walk over a packet records carries the fields
of the packet's octets at its position, within the packet's payload. -/
theorem ipv6Walk_fragment_fields (cfg : Ipv6Config) (B : Bytes) (e : Ipv6ExtEntry)
    (he : e ∈ (ipv6Walk cfg B).exts) (o : Nat) (m : Bool) (i : BitVec 32)
    (hext : e.ext = .fragment o m i) :
    40 ≤ e.pos ∧ e.pos + 8 ≤ 40 + v6PacketPayloadLength B ∧
    e.nextHeader = byteAt (B.drop e.pos) 0 ∧ o = be16 (B.drop e.pos) 2 / 8 ∧
    m = decide (be16 (B.drop e.pos) 2 % 2 = 1) ∧
    i = BitVec.ofNat 32 (be32 (B.drop e.pos) 4) := by
  unfold ipv6Walk at he
  split at he
  · split at he
    · simp at he
    · split at he
      · simp at he
      · dsimp only at he
        split at he <;> simp at he
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := walkChain_fragment_fields cfg _ _ _ _ _ _ _ e he o m i hext
    have hlen : (v6Payload B).length ≤ v6PacketPayloadLength B := by
      unfold v6Payload slice; simp
    have hpl : e.pos - 40 + 8 ≤ v6PacketPayloadLength B := by omega
    have hd : (v6Payload B).drop (e.pos - 40) =
        (B.drop e.pos).take (v6PacketPayloadLength B - (e.pos - 40)) := by
      unfold v6Payload slice
      rw [take_drop_bytes B _ (e.pos - 40) 8 hpl, show 40 + (e.pos - 40) = e.pos by omega]
    have hn : 8 ≤ (v6PacketPayloadLength B - (e.pos - 40)) := by omega
    rw [hd] at h3 h4 h5 h6
    rw [byteAt_take'' _ _ _ (by omega)] at h3
    rw [be16_take' _ _ (by omega)] at h4 h5
    rw [Ipv6Fragment.be32_take _ 4 _ (by omega)] at h6
    exact ⟨h1, by omega, h3, h4, h5, h6⟩

/-- A packet whose walk ends at a fragment's data recorded that Fragment
header. -/
theorem ipv6Walk_frag_end (cfg : Ipv6Config) (B : Bytes) (q : Nat)
    (h : (ipv6Walk cfg B).result = .ok (.fragmentData q)) :
    ∃ e ∈ (ipv6Walk cfg B).exts, (∃ o m i, e.ext = .fragment o m i) ∧ e.pos + 8 = q := by
  unfold ipv6Walk at h ⊢
  split at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · dsimp only at h
        split at h <;> simp at h
  · rename_i hc
    rw [Ipv6Fragment.if_f hc]
    exact walkChain_frag_end cfg _ _ q _ _ _ _ _ h

/-- **RFC 8200 4.5, the reassembly record of a fragment.** For every node
`cfg` and every packet `ipv6::decode` accepts as a fragment (`Tail::Fragment`),
`ipv6::fragment_at` reads its Fragment header, and a record is bound to the
packet (`Ipv6FragmentOf`) exactly when its addresses are the ones the
decoder read, its Identification, offset, M flag and Next Header are the
ones `fragment_at` read, its octets before the Fragment header and its
fragment data are the packet's, and the field that named the Fragment
header is the decoder's `field`. -/
theorem ipv6_fragment_of (cfg : Ipv6Config) (p : Slice U8) :
    ipv6.decode ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p ⦃ r => ∀ k a, r = .Ok k → k.tail = .Fragment a →
      ipv6.fragment_at p a ⦃ o => ∃ fr, o = some fr ∧ ∀ f : Ipv6Fragment,
        (Ipv6FragmentOf cfg (wire p.val) f ↔
          (f.src.toNat = k.source.val ∧ f.dst.toNat = k.destination.val ∧
           f.ident.toNat = fr.identification.val ∧ f.offset = fr.offset.val ∧ f.more = fr.more ∧
           f.nextHeader = fr.next_header.val ∧ f.perFragment = (wire p.val).take a.val ∧
           f.nhField = k.field.val ∧
           f.data = slice (wire p.val) (a.val + 8) (k.end.val - (a.val + 8)))) ⦄ ⦄ := by
  apply WP.spec_mono (Ipv6DecodeStep.spec_and (Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p)
    (Ipv6DecodeField.decode_field_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p))
  intro r ⟨hr, hfld⟩ k a hk ht
  have hfl := hfld k a hk ht
  subst hk
  obtain ⟨hres, h40, hfit, v6, hend, hs, hd, hearly, -⟩ := hr
  rw [ht] at hres
  simp only [Ipv6Walk.tailSpec] at hres
  obtain ⟨hcfg, hnr⟩ := Ipv6FragmentCfg.fragment_packet_cfg cfg (wire p.val) (a.val + 8) h40 hfit v6
    hres hearly
  obtain ⟨-, -, hfield⟩ := hfl
  obtain ⟨eF, heF, ⟨oF, mF, iF, hextF⟩, hposF⟩ := ipv6Walk_frag_end Ipv6Walk.C _ _ hres
  obtain ⟨h40F, h8F, hnF, hoF, hmF, hiF⟩ :=
    ipv6Walk_fragment_fields Ipv6Walk.C _ eF heF oF mF iF hextF
  have hposa : eF.pos = a.val := by omega
  rw [hposa] at hnF hoF hmF hiF
  -- the meaning of the packet
  have hq0 : ipv6Meaning Ipv6Walk.C (wire p.val) = some
      { header :=
          { trafficClass := BitVec.ofNat 8 (v6TrafficClass (wire p.val))
            flowLabel := BitVec.ofNat 20 (v6FlowLabel (wire p.val))
            payloadLength := BitVec.ofNat 16 (v6PayloadLength (wire p.val))
            nextHeader := BitVec.ofNat 8 (v6NextHeader (wire p.val))
            hopLimit := BitVec.ofNat 8 (v6HopLimit (wire p.val))
            src := BitVec.ofNat 128 (v6Src (wire p.val))
            dst := BitVec.ofNat 128 (v6Dst (wire p.val)) }
        exts := (ipv6Walk Ipv6Walk.C (wire p.val)).exts
        tail := .fragmentData (a.val + 8)
        body := slice (wire p.val) (a.val + 8)
          (40 + v6PacketPayloadLength (wire p.val) - (a.val + 8)) } := by
    unfold ipv6Meaning
    rw [Ipv6Fragment.if_t ⟨h40, hfit, v6⟩, hres]
    rfl
  apply WP.spec_mono (Ipv6Write.ipv6_fragment_read p a)
  intro o ho
  cases o with
  | none =>
    have : (wire p.val).length = p.length := by simp [Slice.length]
    omega
  | some fr =>
    obtain ⟨-, hfn, hfo, hfm, hfi⟩ := ho
    refine ⟨fr, rfl, fun f => ⟨fun hf => ?_, fun hf => ?_⟩⟩
    · obtain ⟨-, q, e, hq, he, hext, htail, hsrc, hdst, hpf, hnh, hdata, hnhf⟩ := hf
      rw [hcfg, hq0, Option.some.injEq] at hq
      subst hq
      simp only [Ipv6Tail.fragmentData.injEq] at htail
      obtain ⟨-, -, hne, hoe, hme, hie⟩ :=
        ipv6Walk_fragment_fields Ipv6Walk.C _ e he _ _ _ hext
      rw [← show e.pos = a.val by omega] at hfn hfo hfm hfi
      have hsl : k.source.val < 2 ^ 128 := by scalar_tac
      have hdl : k.destination.val < 2 ^ 128 := by scalar_tac
      have hil : be32 ((wire p.val).drop e.pos) 4 < 2 ^ 32 := FictionetSpec.Ip.Witness.be32_lt _ _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsrc]; simp only [BitVec.toNat_ofNat]; rw [← hs]; exact Nat.mod_eq_of_lt hsl
      · rw [hdst]; simp only [BitVec.toNat_ofNat]; rw [← hd]; exact Nat.mod_eq_of_lt hdl
      · rw [hie, hfi]; simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hil
      · rw [hoe, hfo]
      · rw [hme, hfm]
      · rw [hnh, hne, hfn]
      · rw [hpf, show e.pos = a.val by omega]
      · have hep : e.pos = a.val := by omega
        rw [hnhf, hfield]
        simp only [hep]
        rfl
      · rw [hdata, hend]
    · obtain ⟨hsrc, hdst, hid, hoff, hmore, hnh, hpf, hnhf, hdata⟩ := hf
      have hsl : k.source.val < 2 ^ 128 := by scalar_tac
      have hdl : k.destination.val < 2 ^ 128 := by scalar_tac
      have hil : be32 ((wire p.val).drop a.val) 4 < 2 ^ 32 := FictionetSpec.Ip.Witness.be32_lt _ _
      refine ⟨hnr, _, eF, by rw [hcfg, hq0], heF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hextF, hoF, hmF, hiF, hoff, hmore, ← hfo, ← hfm]
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [hid, hfi, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hil
      · simp only; rw [hposa]
      · apply BitVec.eq_of_toNat_eq
        rw [hsrc, BitVec.toNat_ofNat, ← hs]; exact (Nat.mod_eq_of_lt hsl).symm
      · apply BitVec.eq_of_toNat_eq
        rw [hdst, BitVec.toNat_ofNat, ← hd]; exact (Nat.mod_eq_of_lt hdl).symm
      · rw [hpf, hposa]
      · rw [hnh, hnF, hfn]
      · rw [hdata, hend]
      · rw [hnhf, hfield]
        simp only [hposa]
        rfl

end Ipv6FragmentOf
