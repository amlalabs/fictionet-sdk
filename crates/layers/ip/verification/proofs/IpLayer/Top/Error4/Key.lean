import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Lemmas.SpecFields.WireFacts
import IpLayer.Top.Error4.Whole

/-! # The path of an ICMPv4 error, and the reply it is

A frame that carries an error, whole or cut, has the path key of the whole one (`key4_of_carriesCut`), and is a reply
the rules allow within the limit of its path (`carries4Reply_of_carriesCut`). So has every frame of a reply
(`key4_of_carries4Reply`). -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

/-- The IPv4 path key read from wire bytes carrying `d` equals `key4Datagram d`. -/
theorem key4_of_carries4 {d : Ipv4Datagram} {f : StackBoundary.Frame}
    (h : Whole.Carries4 d f) :
    Whole.key4 f.bytes = Whole.key4Datagram d := by
  have hm := h.1.2.2.2.2
  unfold ipv4Meaning at hm
  dsimp only at hm
  split at hm
  · rename_i hcond
    cases hopt : interpretAll (frameIpv4Options 20 (slice f.bytes 20 (v4HeaderLen f.bytes - 20))).items true true with
    | error _ => rw [hopt] at hm; cases hm
    | ok opts =>
      rw [hopt] at hm
      have hd := Option.some.inj hm
      subst hd
      have h20 : 20 ≤ f.bytes.length := hcond.1
      have hsrc : source4 f.bytes = natBytes 4 (BitVec.ofNat 32 (v4Src f.bytes)).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold v4Src; exact beNat_lt f.bytes 12 4)]
        exact IpLayerWireFacts.slice_natBytes f.bytes 12 4 (by omega)
      have hdst : destination4 f.bytes = natBytes 4 (BitVec.ofNat 32 (v4Dst f.bytes)).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold v4Dst; exact beNat_lt f.bytes 16 4)]
        exact IpLayerWireFacts.slice_natBytes f.bytes 16 4 (by omega)
      have htos : v4Tos f.bytes = (BitVec.ofNat 8 (v4Tos f.bytes)).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold v4Tos byteAt; cases f.bytes[1]? <;> simp; exact UInt8.toNat_lt _)]
      unfold Whole.key4 Whole.key4Datagram
      dsimp only
      rw [hsrc, hdst]
      congr 1
  · cases hm

/-- The IPv4 path key of a frame that carries the error `full`, whole or cut, is that of `full`. -/
theorem key4_of_carriesCut {mtu : Nat} {quote : Slice U8} {full : Ipv4Datagram} {f : StackBoundary.Frame}
    (sent : CarriesCut mtu quote full f) : Whole.key4 f.bytes = Whole.key4Datagram full := by
  obtain ⟨_, carries, same⟩ := sent.key
  rw [key4_of_carries4 carries, same]

/-- A frame that carries the error `full` is the reply the rules allow within the host's limit. -/
theorem carries4Reply_of_carriesCut {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} {quote : Slice U8} {full : Ipv4Datagram} {f : StackBoundary.Frame}
    {orig : List UInt8} (paths : HostPaths) (sent : CarriesCut c.mtu.val quote full f)
    (quoted : Quotes c.mtu.val orig quote) (fits : f.bytes.length ≤ c.mtu.val) :
    let limit := min (hostOf c e4 e6 g4 g6).mtu4
      (paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram full))
    ∃ out, (out = full ∨ QuoteCut limit orig full out) ∧ Carries4Reply limit out [f] := by
  have limit : min (hostOf c e4 e6 g4 g6).mtu4
      (paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram full)) = c.mtu.val := by
    rw [sendLimit_hostOf]
    simp only [show (key4Datagram full).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte,
      hostOf, RfcFormIpReading.ipHostOf, min_self]
  dsimp only
  rw [limit]
  exact sent.reply quoted fits

/-- Every frame of a reply without a type of service goes from the reply's source to its destination. -/
theorem key4_of_carries4Reply {limit : Nat} {out : Ipv4Datagram} {frames : List StackBoundary.Frame}
    (carries : Carries4Reply limit out frames) {f : StackBoundary.Frame} (inside : f ∈ frames) (tos : f.tos = 0) :
    Whole.key4 f.bytes = ⟨false, natBytes 4 out.header.src.toNat, natBytes 4 out.header.dst.toNat, 0⟩ := by
  obtain ⟨d, carried, src, dst⟩ : ∃ d, Carries4 d f ∧ d.header.src = out.header.src ∧ d.header.dst = out.header.dst := by
    rcases carries with ⟨_, rfl, carried, _⟩ | ⟨_, pieces, fragments, length, each⟩
    · simp only [List.mem_singleton] at inside; subst inside; exact ⟨out, carried, rfl, rfl⟩
    · obtain ⟨j, low, rfl⟩ := List.getElem_of_mem inside
      have low' : j < pieces.length := by omega
      have pair : (pieces[j]'low', frames[j]'low) ∈ pieces.zip frames := by
        have both : j < (pieces.zip frames).length := by simp [List.length_zip, length]; omega
        rw [← List.getElem_zip (l := pieces) (l' := frames) (i := j) (h := both)]
        exact List.getElem_mem both
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, src, dst, _⟩ :=
        fragments.2.2.2.2.2 j (pieces[j]'low') (List.getElem?_eq_getElem low')
      exact ⟨pieces[j]'low', (each _ pair).1, src, dst⟩
  rw [key4_of_carries4 carried]; unfold Whole.key4Datagram
  rw [src, dst, show d.header.tos.toNat = 0 by rw [← carried.2, tos]]

end IpLayerTop
