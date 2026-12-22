import UdpLayer.Effect.FitsFamily
import FictionetLayerUdp
import Udp.Facts.HostSpec
import UdpLayer.Record.Clause.Host
import UdpLayer.Effect.Header

/-! # What the UDP layer may send, against `rfc/udp`

`prepare` sends a queued datagram only if `sendable` holds, and drops it
otherwise. `fits_family_rfc`: the size half of `sendable` is `rfc/udp`'s
`SendFits` (RFC 768 Fields; RFC 791 3.1; RFC 8200 3; RFC 1122 3.3.3) for a
send with no IP options, from a host that does not fragment, whose `MMS_S`
is the layer's `size4_max` or `size6_max` for the destination's family. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSend

/-- RFC 768 Fields, RFC 791 3.1, RFC 8200 3 and RFC 1122 3.3.3: the layer
finds that a queued datagram of `len` data octets to `remote` fits exactly
when `rfc/udp`'s `SendFits` holds for a send of those data octets to that
family, with no IP options, from a host that does not fragment and whose
`MMS_S` is the layer's for that family. -/
theorem fits_family_rfc (remote : fictionet_core.addresses.Address) (len size4 size6 : Usize)
    (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest)
    (hfam : req.destination.isV4 =
      (match remote with
        | .V4 _ => true
        | .V6 _ => false))
    (hlen : req.data.length = len.val) (hopt : req.options = []) (hroute : f.route = [])
    (hsrc : req.srcPort < 65536) (hdst : req.dstPort < 65536)
    (hfrag : f.localFragmentation = false)
    (hmms : f.mmsS =
      (match remote with
        | .V4 _ => size4.val
        | .V6 _ => size6.val)) :
    ∃ b, fits_family remote len size4 size6 = ok b ∧ (b = true ↔ Udp.Host.SendFits f req) := by
  have hol : Udp.Host.effectiveOptionLen f req = 0 := by
    simp [Udp.Host.effectiveOptionLen, Udp.Host.paddedOptionLen, Udp.Host.routingHeaderLen, hopt,
      hroute]
  rw [UdpClause.sendFits_iff]
  cases remote with
  | V4 a =>
    simp only at hfam hmms
    obtain ⟨b, hb, hbv⟩ := fits_family_v4 a len size4 size6
    refine ⟨b, hb, ?_⟩
    rw [hbv]
    constructor
    · rintro ⟨h1, h2⟩
      exact {
        datagram := ⟨hsrc, hdst, by simp only [Udp.headerLen, Udp.maxLength, hlen]; omega⟩
        options := fun _ => by simp [hopt]
        length := by simp only [hol, Udp.Host.lengthLimit, hfam, ite_true, Udp.headerLen, hlen]; omega
        mms := fun _ => by simp only [hol, hmms, Udp.headerLen, hlen]; omega }
    · intro hfit
      have hl := hfit.length
      have hm := hfit.mms (Or.inl hfrag)
      simp only [hol, Udp.Host.lengthLimit, hfam, ite_true, hmms, Udp.headerLen, hlen] at hl hm
      omega
  | V6 a =>
    simp only at hfam hmms
    obtain ⟨b, hb, hbv⟩ := fits_family_v6 a len size4 size6
    refine ⟨b, hb, ?_⟩
    rw [hbv]
    constructor
    · rintro ⟨h1, h2⟩
      exact {
        datagram := ⟨hsrc, hdst, by simp only [Udp.headerLen, Udp.maxLength, hlen]; omega⟩
        options := fun _ => by simp [hopt]
        length := by
          simp only [hol, Udp.Host.lengthLimit, hfam, Bool.false_eq_true, ite_false,
            Udp.headerLen, hlen]
          omega
        mms := fun _ => by simp only [hol, hmms, Udp.headerLen, hlen]; omega }
    · intro hfit
      have hl := hfit.length
      have hm := hfit.mms (Or.inl hfrag)
      simp only [hol, Udp.Host.lengthLimit, hfam, Bool.false_eq_true, ite_false, hmms,
        Udp.headerLen, hlen] at hl hm
      omega

#print axioms fits_family_rfc

end UdpLayerSend
