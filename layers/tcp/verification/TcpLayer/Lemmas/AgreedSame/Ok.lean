import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.AgreedSame.Base

/-! # `AgreedOk` of another `Agreed` on a crossed log whose options are not settled

RFC 7323 sections 2.2 and 3.2: with crossed initial SYNs, window scaling and
Timestamps are enabled only by bilateral offers, and an absent offer is final
only once the option exchange is settled (`crossingOptionsSettled`). Until
then `AgreedOk` leaves the values open that no offer fixed.

`agreedOk_swap`: `AgreedOk` carries from `a` to `a'` on a log `p` where both
read it the same (`TcpLayerTopAgreedSameBase.Same`), they agree on SendMSS,
and, once both sides sent a SYN, the SYNs crossed and the exchange is not
settled.
-/

open TcpProtoSpec TcpLayerTopAgreedSameBase

set_option autoImplicit false

namespace TcpLayerTopAgreedSameOk

theorem agreedOk_swap {v : IpVersion} {r : Nat} {p : List Event} {a a' : Agreed}
    (h : AgreedOk v r p a) (hsame : Same a a' p)
    (hcross : handshakeSeen p = true → crossingSyns p = true ∧ crossingOptionsSettled p = false) :
    AgreedOk v r p a' := by
  simp only [AgreedOk] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun ps hps => hsame.mss ▸ h1 ps hps, fun hs => ?_⟩
  obtain ⟨hc, hset⟩ := hcross hs
  obtain ⟨hw, ht⟩ := h2 hs
  simp only [hc, hset, ↓reduceIte, Bool.false_eq_true] at hw ht ⊢
  refine ⟨?_, ?_⟩
  · split
    · rename_i hws
      simp only [hws, ↓reduceIte] at hw
      rcases hsame.ws with ⟨e1, e2⟩ | h0
      · rw [← e1, ← e2]; exact hw
      · rw [windowScaleSeen_false h0] at hws; cases hws
    · trivial
  · split
    · rename_i htt
      simp only [htt, ↓reduceIte] at ht
      rcases hsame.ts with e | h0
      · rw [← e]; exact ht
      · rw [h0, Bool.false_and] at htt; cases htt
    · trivial

#print axioms agreedOk_swap

end TcpLayerTopAgreedSameOk
