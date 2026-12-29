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
import TcpLayer.Effect.Icmp.IcmpErrorWithQuote
import TcpLayer.Effect.Icmp.Reading

/-! # An ICMP error on a connection, against rfc/tcp

`Conn::icmp_error_with_quote` is what a connection does with an ICMP or ICMPv6 error
IP passed up for it (RFC 9293 section 3.9.2.2). The error crosses as IP's
`IcmpMessage` (its Type, its Code, the four octets after the checksum) and
whether it came in ICMPv6; `rfc/tcp` reads the same error as its typed
record `IcmpError`, whose Type and Code are the message's
(`IcmpError.type`, `IcmpError.code`) and whose `ipv6` says it came in
ICMPv6. With the error read so, the effect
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

open Library (ok_inj)

section conn
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem reading_quench (m : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (hv : v6 = false) (hk : m.kind = 4#u8) : icmp.reading m v6 = ok .Quench := by
  subst hv
  exact (TcpEffect.reading_effect m false .Quench).mpr (.quench (kind := hk))

theorem reading_hard (m : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (h : icmp.reading m v6 = ok .Hard) :
    (v6 = false ∧ m.kind = 3#u8 ∧ (m.code = 2#u8 ∨ m.code = 3#u8)) ∨
    (v6 = true ∧ m.kind = 1#u8 ∧ (m.code = 1#u8 ∨ m.code = 4#u8)) := by
  match (TcpEffect.reading_effect m v6 .Hard).mp h with
  | .hardV4 (kind := kind) (code := code) => exact .inl ⟨rfl, kind, code⟩
  | .hardV6 (kind := kind) (code := code) => exact .inr ⟨rfl, kind, code⟩

theorem reading_tooBig (m : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) {mtu : U32}
    (h : icmp.reading m v6 = ok (.TooBig mtu)) :
    (v6 = false ∧ m.kind = 3#u8 ∧ m.code = 4#u8) ∨ (v6 = true ∧ m.kind = 2#u8) := by
  cases (TcpEffect.reading_effect m v6 _).mp h with
  | tooBigV4 kind code => exact .inl ⟨rfl, kind, code⟩
  | tooBigV6 kind => exact .inr ⟨rfl, kind⟩

/-- What the translated `icmp_error_with_quote` does, in the message's own terms: it
aborts only on a hard error (ICMPv4 Destination Unreachable codes 2 and 3, or
ICMPv6 Destination Unreachable codes 1 and 4), advises the network layer only on
a reported MTU (ICMPv4 Destination Unreachable code 4, or ICMPv6 Packet Too
Big), and leaves the connection as it was on an ICMP Source Quench. -/
theorem icmp_error_facts (c c' : conn.Conn B E) (m : fictionet_interface_datagrams.IcmpMessage)
    (v6 : Bool) (q : U32) (total ihl : U16) (eff : icmp.Effect)
    (h : icmp.Conn.icmp_error_with_quote iR iM eR eM c m v6 q total ihl = ok (eff, c')) :
    (eff = .Abort →
      (v6 = false ∧ m.kind = 3#u8 ∧ (m.code = 2#u8 ∨ m.code = 3#u8)) ∨
      (v6 = true ∧ m.kind = 1#u8 ∧ (m.code = 1#u8 ∨ m.code = 4#u8))) ∧
    (eff = .Advise → (v6 = false ∧ m.kind = 3#u8 ∧ m.code = 4#u8) ∨ (v6 = true ∧ m.kind = 2#u8)) ∧
    (v6 = false → m.kind = 4#u8 → eff = .Kept ∧ c' = c) := by
  generalize result : (eff, c') = res at h
  cases (TcpEffect.icmp_error_with_quote_effect iR iM eR eM c m v6 q total ihl res).mp h with
  | quench _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj result
    exact ⟨nofun, nofun, fun _ _ => ⟨rfl, rfl⟩⟩
  | outside _ _ _ _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj result
    exact ⟨nofun, nofun, fun _ _ => ⟨rfl, rfl⟩⟩
  | tooBig reading _ _ _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj result
    refine ⟨nofun, nofun, fun hv hk => ?_⟩
    rw [reading_quench m v6 hv hk] at reading
    cases ok_inj reading
  | tooBigRetry reading _ _ _ _ _ _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj result
    refine ⟨(absurd · TcpEffect.icmpRetryEffect_ne_abort), fun _ => reading_tooBig m v6 reading, fun hv hk => ?_⟩
    rw [reading_quench m v6 hv hk] at reading
    cases ok_inj reading
  | ordinary reading ordinary _ _ =>
    rename_i said _
    refine ⟨fun aborted => ?_, fun advised => ?_, fun hv hk => ?_⟩
    · rcases ordinary with rfl | rfl
      · exact reading_hard m v6 reading
      · have effect := congrArg Prod.fst result
        simp only [TcpEffect.icmpDisposition] at effect
        rw [aborted] at effect
        cases effect
    · have effect := (congrArg Prod.fst result).symm.trans advised
      rcases ordinary with rfl | rfl <;> simp only [TcpEffect.icmpDisposition] at effect
      · split at effect <;> cases effect
      · cases effect
    · rw [reading_quench m v6 hv hk] at reading
      rcases ordinary with rfl | rfl <;> cases ok_inj reading

/-- RFC 9293 section 3.9.2.2 as rfc/tcp states it, for the error `e` the
message `m` (an ICMPv6 one when `v6`) is read as: a Source Quench leaves the
connection as it was (MUST-55); the connection is aborted only for a hard
error (`AbortCloseOk`, SHLD-26); a soft error never aborts it (MUST-56). -/
theorem icmp_rfc {Message : Type} (c c' : conn.Conn B E)
    (m : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (q : U32) (total ihl : U16)
    (eff : icmp.Effect) (e : TcpProtoSpec.IcmpError Message)
    (hv : e.ipv6 = v6) (ht : e.type = m.kind.val) (hc : e.code = m.code.val)
    (h : icmp.Conn.icmp_error_with_quote iR iM eR eM c m v6 q total ihl = ok (eff, c')) :
    (e.sourceQuench = true → eff = .Kept ∧ c' = c) ∧
    (eff = .Abort → e.hard = true) ∧
    (e.soft = true → eff = .Kept) := by
  obtain ⟨habort, hadvise, hquench⟩ := icmp_error_facts iR iM eR eM c c' m v6 q total ihl eff h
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
    unfold TcpProtoSpec.IcmpError.soft at hs
    rw [hv, ht, hc] at hs
    cases eff with
    | Kept => rfl
    | Abort => rcases habort rfl with ⟨rfl, hk, hcd | hcd⟩ | ⟨rfl, hk, hcd | hcd⟩ <;> simp [hk, hcd] at hs
    | Advise => rcases hadvise rfl with ⟨rfl, hk, hcd⟩ | ⟨rfl, hk⟩ <;> simp [*] at hs

end conn

#print axioms icmp_rfc

end TcpLayerIcmp
