import TcpProtoSpec.Endpoint
import FictionetLayerTcp
import RfcRefines
import TcpSerialEquivalence
import TcpSegment
import Pool
import TcpProtoSpec.SackRecovery
import RttProofs
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult

/-! # An ICMP error on a connection, against rfc/tcp

`Conn::icmp_error` is what a connection does with an ICMP or ICMPv6 error
IP passed up for it (RFC 9293 section 3.9.2.2). The error crosses as IP's
`IcmpMessage` (its Type, its Code, the four octets after the checksum) and
whether it came in ICMPv6; `rfc/tcp` reads the same error as the shared
record `IcmpError` (`StackBoundary.TransportError`), whose Type and Code are
the message's first two octets (`IcmpError.type`, `IcmpError.code`) and
whose `ipv6` says it came in ICMPv6. With the error read so, the effect
meets rfc/tcp's rules:

* "TCP implementations MUST silently discard any received ICMP Source
  Quench messages (MUST-55)" (`IcmpError.sourceQuench`): the connection is
  left exactly as it was, so nothing follows the error (`IcmpOk`'s first
  clause).
* The connection is aborted only for a hard error (`IcmpError.hard`), the
  one ICMP cause of an abort `AbortCloseOk` allows ("These are hard error
  conditions, so TCP implementations SHOULD abort the connection
  (SHLD-26)").
* For a soft error (`IcmpError.soft`), "a TCP implementation MUST NOT abort
  the connection (MUST-56)" (`IcmpOk`'s third clause).

Not covered here: `IcmpOk`'s second clause, the report of a soft error to
the application (MUST-47, SHLD-25). The connection keeps the error
(`soft_error`) and nothing hands it to the application yet. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerIcmp

open TcpLayerArrive (bind_ok_inv ok_inj)

section conn
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem reading_quench (m : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (hv : v6 = false) (hk : m.kind = 4#u8) : icmp.reading m v6 = ok .Quench := by
  subst hv
  unfold icmp.reading
  simp [hk]

theorem reading_hard (m : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (h : icmp.reading m v6 = ok .Hard) :
    (v6 = false ∧ m.kind = 3#u8 ∧ (m.code = 2#u8 ∨ m.code = 3#u8)) ∨
    (v6 = true ∧ m.kind = 1#u8 ∧ (m.code = 1#u8 ∨ m.code = 4#u8)) := by
  unfold icmp.reading at h
  split at h
  · rename_i hv
    split at h
    · iterate 14 obtain ⟨_, _, h⟩ := bind_ok_inv h
      exact absurd (ok_inj h) (by simp)
    · split at h
      · rename_i hk
        split at h
        · rename_i hc
          exact Or.inr ⟨hv, hk, by simpa using hc⟩
        · exact absurd (ok_inj h) (by simp)
      · exact absurd (ok_inj h) (by simp)
  · rename_i hv
    split at h
    · exact absurd (ok_inj h) (by simp)
    · split at h
      · rename_i hk
        split at h
        · iterate 6 obtain ⟨_, _, h⟩ := bind_ok_inv h
          exact absurd (ok_inj h) (by simp)
        · split at h
          · rename_i hc
            exact Or.inl ⟨by simpa using hv, hk, by simpa using hc⟩
          · exact absurd (ok_inj h) (by simp)
      · exact absurd (ok_inj h) (by simp)

/-- What the translated `icmp_error` does, in the message's own terms: it
aborts only on a hard error (ICMPv4 Destination Unreachable codes 2 and 3, or
ICMPv6 Destination Unreachable codes 1 and 4), and leaves the connection as it
was on an ICMP Source Quench. -/
theorem icmp_error_facts (c c' : conn.Conn B E) (m : fictionet_interface_datagrams.IcmpMessage)
    (v6 : Bool) (q : U32) (eff : icmp.Effect)
    (h : icmp.Conn.icmp_error iR iM eR eM c m v6 q = ok (eff, c')) :
    (eff = .Abort →
      (v6 = false ∧ m.kind = 3#u8 ∧ (m.code = 2#u8 ∨ m.code = 3#u8)) ∨
      (v6 = true ∧ m.kind = 1#u8 ∧ (m.code = 1#u8 ∨ m.code = 4#u8))) ∧
    (v6 = false → m.kind = 4#u8 → eff = .Kept ∧ c' = c) := by
  unfold icmp.Conn.icmp_error icmp.Conn.icmp_error_with_quote at h
  obtain ⟨said, hs, h⟩ := bind_ok_inv h
  refine ⟨?_, ?_⟩
  · intro ha
    subst ha
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    have key : said = .Hard := by
      split at h
      · simp at h
      · rename_i notQuench
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · simp at h
        · split at h
          · simp at h
          · cases said with
            | Quench => exact False.elim (notQuench (ok_inj hb).symm)
            | TooBig mtu =>
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              split at h
              · obtain ⟨_, _, h⟩ := bind_ok_inv h
                split at h
                · iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
                  simp at h
                · simp at h
              · simp at h
            | Hard => rfl
            | Soft =>
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
              simp at h
    subst key
    exact reading_hard m v6 hs
  · intro hv hk
    rw [reading_quench m v6 hv hk] at hs
    have e := ok_inj hs
    subst e
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    cases b
    · simp at hb
    · split at h
      · obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
        exact ⟨e1.symm, e2.symm⟩
      · rename_i hf; simp at hf

/-- RFC 9293 section 3.9.2.2 as rfc/tcp states it, for the error `e` the
message `m` (an ICMPv6 one when `v6`) is read as: a Source Quench leaves the
connection as it was (MUST-55); the connection is aborted only for a hard
error (`AbortCloseOk`, SHLD-26); a soft error never aborts it (MUST-56). -/
theorem icmp_rfc {Message : Type} (c c' : conn.Conn B E)
    (m : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (q : U32) (eff : icmp.Effect)
    (e : TcpProtoSpec.IcmpError Message)
    (hv : e.ipv6 = v6) (ht : e.type = m.kind.val) (hc : e.code = m.code.val)
    (h : icmp.Conn.icmp_error iR iM eR eM c m v6 q = ok (eff, c')) :
    (e.sourceQuench = true → eff = .Kept ∧ c' = c) ∧
    (eff = .Abort → e.hard = true) ∧
    (e.soft = true → eff = .Kept) := by
  obtain ⟨habort, hquench⟩ := icmp_error_facts iR iM eR eM c c' m v6 q eff h
  have hard : eff = .Abort → e.hard = true := by
    intro ha
    rcases habort ha with ⟨h6, hk, hcd⟩ | ⟨h6, hk, hcd⟩
    · have k3 : e.type = 3 := by rw [ht, hk]; rfl
      have v : e.ipv6 = false := by rw [hv, h6]
      have c23 : e.code = 2 ∨ e.code = 3 := by
        rcases hcd with x | x
        · left; rw [hc, x]; rfl
        · right; rw [hc, x]; rfl
      unfold TcpProtoSpec.IcmpError.hard
      rw [v, k3]
      rcases c23 with x | x <;> rw [x] <;> rfl
    · have k1 : e.type = 1 := by rw [ht, hk]; rfl
      have v : e.ipv6 = true := by rw [hv, h6]
      have c14 : e.code = 1 ∨ e.code = 4 := by
        rcases hcd with x | x
        · left; rw [hc, x]; rfl
        · right; rw [hc, x]; rfl
      unfold TcpProtoSpec.IcmpError.hard
      rw [v, k1]
      rcases c14 with x | x <;> rw [x] <;> rfl
  refine ⟨?_, hard, ?_⟩
  · intro hq
    unfold TcpProtoSpec.IcmpError.sourceQuench at hq
    rw [hv, ht] at hq
    cases v6
    · have k : m.kind.val = 4 := by simpa using hq
      exact hquench rfl (UScalar.eq_of_val_eq (by rw [k]; rfl))
    · simp at hq
  · intro hs
    cases eff with
    | Kept => rfl
    | Abort =>
      exfalso
      rcases habort rfl with ⟨h6, hk, hcd⟩ | ⟨h6, hk, hcd⟩
      · have k3 : e.type = 3 := by rw [ht, hk]; rfl
        have v : e.ipv6 = false := by rw [hv, h6]
        have c23 : e.code = 2 ∨ e.code = 3 := by
          rcases hcd with x | x
          · left; rw [hc, x]; rfl
          · right; rw [hc, x]; rfl
        unfold TcpProtoSpec.IcmpError.soft at hs
        rw [v, k3] at hs
        rcases c23 with x | x <;> rw [x] at hs <;> simp at hs
      · have k1 : e.type = 1 := by rw [ht, hk]; rfl
        have v : e.ipv6 = true := by rw [hv, h6]
        have c14 : e.code = 1 ∨ e.code = 4 := by
          rcases hcd with x | x
          · left; rw [hc, x]; rfl
          · right; rw [hc, x]; rfl
        unfold TcpProtoSpec.IcmpError.soft at hs
        rw [v, k1] at hs
        rcases c14 with x | x <;> rw [x] at hs <;> simp at hs

end conn

#print axioms icmp_rfc

end TcpLayerIcmp
