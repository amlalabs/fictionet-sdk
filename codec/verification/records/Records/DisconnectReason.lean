module

public import FictionetProtoSsh

@[expose] public section

/-! # The SSH disconnect reason

`protocols/ssh/src/ssh.rs` reads the reason code of an `SSH_MSG_DISCONNECT`
(RFC 4253 section 11.1) as a big-endian `uint32` (`ssh::uint32`, through the
`fictionet-pz` struct `Uint32`, whose read is proved in
`FictionetProtoSshPz`), then names it with `DisconnectReason::of`:

```
1 => HostNotAllowedToConnect, 2 => ProtocolError, 3 => KeyExchangeFailed,
5 => MacError, 6 => CompressionError, 7 => ServiceNotAvailable,
8 => ProtocolVersionNotSupported, 9 => HostKeyNotVerifiable,
10 => ConnectionLost, 11 => ByApplication, 12 => TooManyConnections,
13 => AuthCancelledByUser, 14 => NoMoreAuthMethodsAvailable,
15 => IllegalUserName, _ => Other(code)
```

`disconnect_reason_reads` says each code names its reason and any other
code `Other`, which keeps the code; `code_of` says writing the reason gives
back the code that was read. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace CodecMeaning.DisconnectReason

/-- The reason the code `n` names (RFC 4253 section 11.1); `t` is the code
as read, kept by `Other`. -/
def reasonOf (n : Nat) (t : U32) : ssh.DisconnectReason :=
  match n with
  | 1 => .HostNotAllowedToConnect
  | 2 => .ProtocolError
  | 3 => .KeyExchangeFailed
  | 5 => .MacError
  | 6 => .CompressionError
  | 7 => .ServiceNotAvailable
  | 8 => .ProtocolVersionNotSupported
  | 9 => .HostKeyNotVerifiable
  | 10 => .ConnectionLost
  | 11 => .ByApplication
  | 12 => .TooManyConnections
  | 13 => .AuthCancelledByUser
  | 14 => .NoMoreAuthMethodsAvailable
  | 15 => .IllegalUserName
  | _ => .Other t

/-- The reason the code `t` names. -/
def reason (t : U32) : ssh.DisconnectReason := reasonOf t.val t

/-- Each listed code names its reason; any other code is `Other`, holding
the code. -/
theorem disconnect_reason_reads (t : U32) :
    ssh.DisconnectReason.of t = ok (reason t) := by
  obtain ⟨bv⟩ := t
  unfold ssh.DisconnectReason.of
  split
  case h_15 =>
    unfold reason reasonOf
    split <;> first
      | rfl
      | (exfalso
         simp only [UScalar.mk.injEq, UScalar.val, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
           UScalarTy.numBits, imp_false, Nat.reducePow, Nat.reduceMod] at *
         omega)
  all_goals (rename_i heq; simp only [UScalar.mk.injEq] at heq; subst heq; rfl)

/-- The reason read from a code writes that code back. -/
theorem code_of (t : U32) :
    (do let r ← ssh.DisconnectReason.of t; ssh.DisconnectReason.code r) = ok t := by
  obtain ⟨bv⟩ := t
  unfold ssh.DisconnectReason.of
  split <;> simp_all [ssh.DisconnectReason.code] <;> rfl

#print axioms disconnect_reason_reads
#print axioms code_of

end CodecMeaning.DisconnectReason
