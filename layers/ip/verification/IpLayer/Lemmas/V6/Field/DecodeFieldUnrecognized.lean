import IpLayer.Lemmas.V6.Field.ExtNextField
import Ipv6Walk
import Ipv6Walk.Constants

/-! # IP layer proofs: V6 Field

This file: `decode_field_unrecognized`, `decode_walk_ok`, `firstHeaderEnd_isSome_eq_chainComplete`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6
open scoped Classical

section
open fictionet_proto_ip

/-- What a successful `ipv6.decode` of `p` into `h` shows: the fixed header is sound, the
walk from its bounds gives `h`, and `Ipv6Walk.WalkShows` says how it came to the tail and the field. -/
structure DecodeWalkOk (p : Slice U8) (h : ipv6.Packet) : Prop where
  length_ge_40 : (wire p.val).length ≥ 40
  length_ge_payload : (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val)
  version : v6Version (wire p.val) = 6
  no_missing_jumbo : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none)
  bounds : ∃ bd : ipv6.Bounds, bd.end = h.end ∧ bd.end.val ≤ p.length ∧
      bd.end.val = 40 + bd.payload.val ∧ bd.payload.val = v6PacketPayloadLength (wire p.val) ∧
      bd.base.val = v6PayloadLength (wire p.val) ∧
      ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd = ok (.Ok (h.tail, h.field)) ∧
      Ipv6Walk.WalkShows Ipv6Walk.C p bd h.tail h.field

theorem decode_walk_ok (p : Slice U8) (h : ipv6.Packet)
    (hdec : ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h)) :
    DecodeWalkOk p h := by
  have shown := Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p
  rw [hdec, WP.spec_ok] at shown
  obtain ⟨-, len, fits, version, -⟩ := shown
  have walked := Ipv6Walk.decode_shows Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p hdec
  exact
    { length_ge_40 := len
      length_ge_payload := fits
      version := version
      no_missing_jumbo := walked.no_missing_jumbo
      bounds := walked.bounds }

/-- When `ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h)` with `h.tail = .Upper pr at_` and `pr ≠ 58`,
then `h.field.val < h.end.val` and in the config `cfg'` where `pr` is no longer
recognized as an upper protocol, `Ipv6HasError cfg' (wire p.val) (.nextHeaderUnrecognized h.field.val)`. -/
theorem decode_field_unrecognized (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (p : Slice U8) (h : ipv6.Packet) (pr : U8) (at_ : Usize)
    (hdec : ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h)) (htail : h.tail = .Upper pr at_) (hpr58 : pr.val ≠ 58) :
    h.field.val < h.end.val ∧
      let cfg' : HostConfig :=
        { hostOf c e4 e6 g4 g6 with upper6 := fun n => decide (n ≠ pr.val) && (hostOf c e4 e6 g4 g6).upper6 n }
      Ipv6HasError (protocolConfig6 cfg') (wire p.val) (.nextHeaderUnrecognized h.field.val) := by
  have sound := decode_walk_ok p h hdec
  obtain ⟨bd, bd_end, hE, hend, hpay, hbase, -, nx, m, b, last, first, way, shown⟩ := sound.bounds
  rw [htail] at shown
  obtain ⟨rfl, rfl, not_esp, not_ah⟩ := shown
  refine ⟨?_, ?_⟩
  · have := (way.bounds (by show 40 ≤ bd.end.val; omega)).2
    rw [← bd_end]
    rcases this with ⟨inside, at6 | ⟨_, before⟩⟩
    · rw [at6]; show 6 < bd.end.val; omega
    · omega
  intro cfg'
  have start (cfg : Ipv6Config) : Ipv6Walk.WC cfg p bd nx.val (6#usize : Usize).val true (40#usize : Usize).val =
      ipv6Walk cfg (wire p.val) := by
    rw [first]; exact Ipv6Walk.walk_in_bounds hend hpay hbase sound.no_missing_jumbo
  have accepted := Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p
  rw [hdec, WP.spec_ok] at accepted
  have ends : (ipv6Walk Ipv6Walk.C (wire p.val)).result = .ok (.upper pr.val at_.val) := by
    have := accepted.1
    rw [htail] at this
    exact this
  rw [← start, (way.walk hE).1] at ends
  have refused : (ipv6Walk (protocolConfig6 cfg') (wire p.val)).result = .error [.nextHeaderUnrecognized h.field.val] := by
    rw [← start, ((passes_other_config (cfg := Ipv6Walk.C) (cfg' := protocolConfig6 cfg') (fun _ => rfl) way).walk hE).1]
    exact walkChain_unrecognized_of_upper _ _ hpr58 not_esp not_ah (by simp [protocolConfig6, cfg']) _ _ _ _ _ _ _ ends
  exact ⟨sound.length_ge_40, sound.version, Or.inr ⟨sound.length_ge_payload, Or.inr ⟨_, refused, List.mem_singleton_self _⟩⟩⟩

theorem firstHeaderEnd_isSome_eq_chainComplete (cfg : HostConfig) (p : Bytes) (limit : Nat)
    (hfit : limit ≤ p.length)
    (hu : ∀ n, cfg.upperHeader n = if n = 58 then 4 else if n = 17 then 8 else if n = 6 then 20 else 0) :
    ∀ fuel nh pos, pos ≤ limit → limit - pos < fuel →
      (firstHeaderEnd cfg p limit fuel nh pos).isSome =
        chainComplete Ipv6Walk.C nh (Ipv6Walk.seg p pos limit) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; omega
  | succ f ih =>
    intro nh pos hle hf
    rw [firstHeaderEnd, chainComplete, chainHeaderSize.eq_def]
    have hsl : (Ipv6Walk.seg p pos limit).length = limit - pos := Ipv6Walk.seg_length p pos limit hfit
    have hsb : ∀ k, pos + k < limit → byteAt (Ipv6Walk.seg p pos limit) k = byteAt p (pos + k) :=
      fun k hk => by rw [Ipv6Walk.byteAt_seg p pos limit k]; simp [hk]
    rw [v6_if_f (by omega : ¬ pos > limit)]
    by_cases h59 : nh = 59
    · have h59' : nh = nhNoNext := h59
      rw [v6_if_t h59, v6_if_t h59']; rfl
    · have h59' : nh ≠ nhNoNext := h59
      rw [v6_if_f h59, v6_if_f h59']
      by_cases hext : nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 44 ∨ nh = 51
      · have hext' : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth := hext
        rw [v6_if_t hext, v6_if_t hext']
        by_cases hl2 : limit < pos + 2
        · have hl2' : (Ipv6Walk.seg p pos limit).length < 2 := by omega
          rw [v6_if_t (Or.inl (by omega : pos + 2 > limit)), v6_if_t hl2']
        · have hl2' : ¬ (Ipv6Walk.seg p pos limit).length < 2 := by omega
          have hb1 := hsb 1 (by omega)
          have hb0 := hsb 0 (by omega); simp only [Nat.add_zero] at hb0
          have hsz_eq : (if nh = 44 then 8 else if nh = 51 then 4 * (byteAt p (pos + 1) + 2) else 8 * (byteAt p (pos + 1) + 1)) =
              extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) := by
            rw [hb1]; unfold extSize nhFragment nhAuth; split_ifs <;> omega
          rw [v6_if_f hl2', hsz_eq]
          by_cases hfit_s : extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) ≤ (Ipv6Walk.seg p pos limit).length
          · have hn_ov : ¬ (pos + 2 > limit ∨ pos + extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) > limit) := by omega
            rw [v6_if_f hn_ov]
            by_cases hah : nh = 51 ∧ (extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) < 12 ∨ extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) % 8 ≠ 0)
            · have hah' : nh = nhAuth ∧ (extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) < 12 ∨ extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) % 8 ≠ 0) := hah
              rw [v6_if_t hah, v6_if_t hah']
            · have hah' : ¬ (nh = nhAuth ∧ (extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) < 12 ∨ extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) % 8 ≠ 0)) := hah
              rw [v6_if_f hah, v6_if_f hah', v6_dif_t hfit_s, Option.isSome_map]
              have hpos_sz := extSize_pos nh (byteAt (Ipv6Walk.seg p pos limit) 1)
              have hdrop : (Ipv6Walk.seg p pos limit).drop (extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1)) =
                  Ipv6Walk.seg p (pos + extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1)) limit :=
                Ipv6Walk.seg_drop p pos limit (extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1))
              rw [hdrop, hb0]
              exact ih (byteAt p pos) (pos + extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1)) (by omega) (by omega)
          · have hov : pos + 2 > limit ∨ pos + extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) > limit := Or.inr (by omega)
            rw [v6_if_t hov]
            by_cases hah : nh = nhAuth ∧ (extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) < 12 ∨ extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) % 8 ≠ 0)
            · rw [v6_if_t hah]
            · rw [v6_if_f hah, v6_dif_f hfit_s]
      · have hext' : ¬ (nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth) := hext
        rw [v6_if_f hext, v6_if_f hext']
        have hseg_sl : slice p pos (limit - pos) = Ipv6Walk.seg p pos limit := by rw [Ipv6Walk.slice_seg]; congr 1; omega
        rw [hseg_sl]
        have hu_eq : upperHeaderSize (protocolConfig6 cfg) nh (Ipv6Walk.seg p pos limit) =
            upperHeaderSize Ipv6Walk.C nh (Ipv6Walk.seg p pos limit) := by
          unfold upperHeaderSize protocolConfig6 Ipv6Walk.C
          split_ifs <;> simp_all
        rw [hu_eq]
        by_cases hle_u : upperHeaderSize Ipv6Walk.C nh (Ipv6Walk.seg p pos limit) ≤ (Ipv6Walk.seg p pos limit).length
        · rw [v6_if_t (by omega : pos + upperHeaderSize Ipv6Walk.C nh (Ipv6Walk.seg p pos limit) ≤ limit), v6_if_t hle_u]; rfl
        · rw [v6_if_f (by omega : ¬ pos + upperHeaderSize Ipv6Walk.C nh (Ipv6Walk.seg p pos limit) ≤ limit), v6_if_f hle_u]

/-- The upper-layer search goes on past an atomic Fragment header. -/
theorem chainUpperBy_past_atomic {p : Slice U8} {bd : ipv6.Bounds} {a a' : Usize} {n' : U8}
    (hE : bd.end.val ≤ p.length) (atom : Ipv6Walk.FragAtomProps p bd n' a a') :
    chainUpperBy true nhFragment a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) =
      chainUpperBy true n'.val a'.val (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) := by
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [wire_length]; exact hE
  have hseglen : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length = bd.end.val - a.val :=
    Ipv6Walk.seg_length _ _ _ hE'
  have ha8 := atom.header_fits
  have ha'eq := atom.next_at
  have hbe2_s := Ipv6Walk.be16_segk (wire p.val) a.val bd.end.val 2 (by omega)
  have hb0_s : byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 0 = n'.val :=
    (Ipv6Walk.byteAt_segk (wire p.val) a.val bd.end.val 0 (by omega)).trans atom.next_eq.symm
  have hdrop8 : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).drop 8 = Ipv6Walk.seg (wire p.val) a'.val bd.end.val := by
    rw [Ipv6Walk.seg_drop, ha'eq]
  rw [chainUpperBy.eq_def]
  have hsz8 : extSize nhFragment (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) = 8 := rfl
  have hbe2_0 : be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 = 0 := by rw [hbe2_s]; exact atom.offset_zero
  rw [v6_if_f (by decide : ¬ (nhFragment = nhNoNext ∨ nhFragment = 50)),
    v6_if_t (by simp : nhFragment = nhHopByHop ∨ nhFragment = nhRouting ∨ nhFragment = nhDestination ∨ nhFragment = nhFragment ∨ nhFragment = nhAuth),
    v6_if_f (by omega : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 2),
    v6_if_f (fun h : nhFragment = nhFragment ∧ be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 ≠ 0 => h.2 hbe2_0),
    v6_if_f (fun h : true = false ∧ nhFragment = nhAuth ∧ (extSize nhFragment (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) < 12 ∨ extSize nhFragment (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) % 8 ≠ 0) => by cases h.1),
    hsz8,
    v6_dif_t (by omega : 8 ≤ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length),
    hb0_s, hdrop8, ← ha'eq]

end

end IpLayerV6
