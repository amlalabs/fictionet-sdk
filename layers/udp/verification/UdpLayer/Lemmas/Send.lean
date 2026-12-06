import FictionetLayerUdp
import Udp.Facts.HostSpec
import UdpLayer.Record.Clause.Host

/-! # What the UDP layer may send, against `rfc/udp`

`prepare` sends a queued datagram only if `sendable` holds, and drops it
otherwise. `fits_family_rfc`: the size half of `sendable` is `rfc/udp`'s
`SendFits` (RFC 768 Fields; RFC 791 3.1; RFC 8200 3; RFC 1122 3.3.3) for a
send with no IP options, from a host that does not fragment, whose `MMS_S`
is the layer's `size4_max` or `size6_max` for the destination's family. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSend

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem header_val : HEADER.val = 8 := by unfold HEADER; rfl
theorem length4_val : LENGTH4_MAX.val = 65515 := by unfold LENGTH4_MAX; rfl
theorem length6_val : LENGTH6_MAX.val = 65535 := by unfold LENGTH6_MAX; rfl

theorem fits_spec (len lm sm : Usize) (h8 : 8 ≤ lm.val) :
    ∃ b, fits len lm sm = ok b ∧ (b = true ↔ len.val + 8 ≤ lm.val ∧ len.val + 8 ≤ sm.val) := by
  unfold fits
  have hH : HEADER.val = 8 := header_val
  obtain ⟨i, hi, hiv⟩ : ∃ i : Usize, lm - HEADER = ok i ∧ i.val = lm.val - 8 := by
    have := Usize.sub_spec (x := lm) (y := HEADER) (by rw [hH]; exact h8)
    obtain ⟨i, hi, hv⟩ := ok_of_spec this
    exact ⟨i, hi, by rw [hv.1, hH]⟩
  rw [hi, bind_ok]
  by_cases hg : len > i
  · refine ⟨false, by simp [hg], ?_⟩
    have : i.val < len.val := hg
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro h
    omega
  · have hle : len.val ≤ lm.val - 8 := by
      have : ¬ i.val < len.val := hg
      omega
    have hb : len.val + 8 ≤ Usize.max := by
      have := lm.hBounds
      scalar_tac
    obtain ⟨j, hj, hjv⟩ : ∃ j : Usize, HEADER + len = ok j ∧ j.val = len.val + 8 := by
      have := Usize.add_spec (x := HEADER) (y := len) (by rw [hH]; omega)
      obtain ⟨j, hj, hv⟩ := ok_of_spec this
      exact ⟨j, hj, by rw [hv, hH]; omega⟩
    refine ⟨decide (j ≤ sm), by simp [hg, hj], ?_⟩
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      have : j.val ≤ sm.val := h
      omega
    · intro ⟨_, h⟩
      show j.val ≤ sm.val
      omega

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
  unfold fits_family
  cases remote with
  | V4 a =>
    simp only at hfam hmms
    obtain ⟨b, hb, hbv⟩ := fits_spec len LENGTH4_MAX size4 (by rw [length4_val]; omega)
    refine ⟨b, hb, ?_⟩
    have h4 : LENGTH4_MAX.val = 65515 := length4_val
    rw [hbv, h4]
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
    obtain ⟨b, hb, hbv⟩ := fits_spec len LENGTH6_MAX size6 (by rw [length6_val]; omega)
    refine ⟨b, hb, ?_⟩
    have h6 : LENGTH6_MAX.val = 65535 := length6_val
    rw [hbv, h6]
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
