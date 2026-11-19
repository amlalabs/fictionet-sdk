import TlsHistory

/-!
# The service laws of `Supported`: negative checks

`Supported` asks the entropy source for exactly the octets requested
(`FreshOk`, RFC 8446 section 4.1.2 and Appendix C.1), a private key share of
at most `privateKeyLimit` octets (`GroupServicesOk`) and a certificate key no
longer than its entry (`CertificateServicesOk`). This file shows each law
excludes the services that break it, and that without `FreshOk` an initial
ClientHello can be impossible: its random is the draw, and the grammar needs
32 octets.
-/

namespace TlsEngine

/-- A service whose draw is not as long as asked is not supported. -/
theorem not_supported_of_fresh {w : Codec} {k : Crypto} {cfg : Config} {draw length : Nat}
    (short : (k.fresh draw length).length ≠ length) : ¬ Supported w k cfg :=
  fun supported => short (supported.freshOk draw length)

/-- A service with a private share over the limit, for a configured group,
is not supported. -/
theorem not_supported_of_privateKey {w : Codec} {k : Crypto} {cfg : Config} {group : UInt16}
    (member : group ∈ cfg.groups) {seed : Bytes}
    (long : privateKeyLimit < (k.privateKey group seed).length) : ¬ Supported w k cfg := by
  intro supported
  have := (supported.groupServices group member).2.2.2 seed
  omega

/-- A service whose certificate key is longer than the entry is not supported. -/
theorem not_supported_of_certKey {w : Codec} {k : Crypto} {cfg : Config} {bytes : Bytes}
    (long : bytes.length < (k.certKey bytes).length) : ¬ Supported w k cfg := by
  intro supported
  have := supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2 bytes
  omega

/-- RFC 8446 section 4.1.2: an initial ClientHello's random is the draw, and
the grammar needs 32 octets, so a first hello exists only where the draw has
32 octets. -/
theorem first_hello_needs_draw {w : Codec} {k : Crypto} {cfg : Config} {now : Nat}
    {c : State} {ch : ClientHello} (first : c.firstHello = none)
    (sent : SentHello w k cfg now c ch) (enc : w.encodable (.clientHello ch)) :
    (k.fresh c.randomCounter 32).length = 32 := by
  have eq := sent.2.1 first
  have len : ch.random.length = 32 := enc.1.1
  rw [← eq]
  exact len

/-- Under `Supported` the draw of a first hello has its 32 octets. -/
theorem Supported.first_hello_draw {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) (c : State) :
    (k.fresh c.randomCounter 32).length = 32 :=
  supported.freshOk _ _

namespace HandshakeExample

/-- The example services with an entropy source that returns nothing. -/
noncomputable def shortDraw : Crypto := { crypto with fresh := fun _ _ => [] }

/-- `shortDraw` is not supported (review 20261118-1834, must-fix 2). -/
theorem shortDraw_not_supported : ¬ Supported codec shortDraw config :=
  not_supported_of_fresh (draw := 0) (length := 32) (by simp [shortDraw])

/-- With `shortDraw` no initial ClientHello is sent: its random would be
empty. -/
theorem shortDraw_no_first_hello {now : Nat} {c : State} {ch : ClientHello}
    (first : c.firstHello = none) (sent : SentHello codec shortDraw config now c ch) :
    ¬ codec.encodable (.clientHello ch) := fun enc => by
  have := first_hello_needs_draw first sent enc
  simp [shortDraw] at this

/-- The example services with a private value as long as its seed. -/
noncomputable def longShare : Crypto := { crypto with privateKey := fun _ seed => seed }

theorem longShare_not_supported : ¬ Supported codec longShare config :=
  not_supported_of_privateKey (group := 29) (seed := List.replicate (privateKeyLimit + 1) 0)
    (by decide) (by simp [longShare])

/-- The example services with a certificate key one octet longer than its entry. -/
noncomputable def longCertKey : Crypto := { crypto with certKey := fun bytes => 0 :: bytes }

theorem longCertKey_not_supported : ¬ Supported codec longCertKey config :=
  not_supported_of_certKey (bytes := []) (by simp [longCertKey])

end HandshakeExample

#print axioms not_supported_of_fresh
#print axioms not_supported_of_privateKey
#print axioms not_supported_of_certKey
#print axioms first_hello_needs_draw
#print axioms HandshakeExample.shortDraw_not_supported
#print axioms HandshakeExample.shortDraw_no_first_hello
#print axioms HandshakeExample.longShare_not_supported
#print axioms HandshakeExample.longCertKey_not_supported

end TlsEngine
