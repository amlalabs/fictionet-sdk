import FictionetLayerTcp.Groups.arrive_Conn_ack_before_syn_ack
import Library

/-! # `Conn::ack_before_syn_ack`, the one place proofs read it

`Conn::ack_before_syn_ack self ack` handles an ACK in SYN-RECEIVED before this
end's SYN,ACK has been sent (RFC 9293 section 3.10.7.4, RFC 5961 section 5.2):

- `zero`: `ack = 0` -> `(Reply.Reset 0, self)`.
- `nonzero`: `ack ≠ 0` -> `(Reply.None, self)` with `incarnation.ack_owed` and
  `owes` set to `true`.

`ack_before_syn_ack_effect` states a run as `AckBeforeSynAckRun`. This is the
only file that unfolds `arrive.Conn.ack_before_syn_ack`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `arrive.Conn.ack_before_syn_ack` answers. -/
inductive AckBeforeSynAckRun (self : conn.Conn B E) (ack : U32) :
    arrive.Reply × conn.Conn B E → Prop
  /-- `ack = 0`: sends `<SEQ=0><CTL=RST>` and leaves `self` unchanged. -/
  | zero (is_zero : ack = 0#u32) :
      AckBeforeSynAckRun self ack (arrive.Reply.Reset 0#u32, self)
  /-- `ack ≠ 0`: owes an ACK and returns `Reply.None`. -/
  | nonzero (not_zero : ack ≠ 0#u32) :
      AckBeforeSynAckRun self ack
        (arrive.Reply.None,
          { self with
            incarnation := { self.incarnation with ack_owed := true },
            owes := true })

/-- Every run of `arrive.Conn.ack_before_syn_ack` produces the same result. -/
theorem AckBeforeSynAckRun.det {self : conn.Conn B E} {ack : U32}
    {r1 r2 : arrive.Reply × conn.Conn B E}
    (h1 : AckBeforeSynAckRun self ack r1) (h2 : AckBeforeSynAckRun self ack r2) : r1 = r2 := by
  match h1 with
  | .zero (is_zero := hz1) =>
    match h2 with
    | .zero .. => rfl
    | .nonzero (not_zero := hnz2) => exact absurd hz1 hnz2
  | .nonzero (not_zero := hnz1) =>
    match h2 with
    | .zero (is_zero := hz2) => exact absurd hz2 hnz1
    | .nonzero .. => rfl

/-- `arrive.Conn.ack_before_syn_ack` succeeds with `out` iff `AckBeforeSynAckRun` holds. -/
theorem ack_before_syn_ack_effect (self : conn.Conn B E) (ack : U32)
    (out : arrive.Reply × conn.Conn B E) :
    arrive.Conn.ack_before_syn_ack iR iM eR eM self ack = ok out ↔
      AckBeforeSynAckRun self ack out := by
  constructor
  · intro h
    unfold arrive.Conn.ack_before_syn_ack at h
    by_cases hzero : ack = 0#u32
    · simp only [hzero, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .zero hzero
    · simp only [hzero, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .nonzero hzero
  · intro h
    unfold arrive.Conn.ack_before_syn_ack
    match h with
    | .zero (is_zero := hzero) =>
      simp only [hzero, ↓reduceIte]
    | .nonzero (not_zero := hnz) =>
      simp only [hnz, ↓reduceIte]

/-- On `ack = 0`, `arrive.Conn.ack_before_syn_ack` replies with `Reply.Reset 0` and
leaves `self` unchanged. -/
theorem ack_before_syn_ack_zero_eq (self : conn.Conn B E) {ack : U32}
    (is_zero : ack = 0#u32) :
    arrive.Conn.ack_before_syn_ack iR iM eR eM self ack = ok (arrive.Reply.Reset 0#u32, self) :=
  (ack_before_syn_ack_effect iR iM eR eM self ack
    (arrive.Reply.Reset 0#u32, self)).mpr (.zero is_zero)

/-- On `ack ≠ 0`, `arrive.Conn.ack_before_syn_ack` marks `ack_owed` and `owes`
and replies with `Reply.None`. -/
theorem ack_before_syn_ack_nonzero_eq (self : conn.Conn B E) {ack : U32}
    (not_zero : ack ≠ 0#u32) :
    arrive.Conn.ack_before_syn_ack iR iM eR eM self ack =
      ok (arrive.Reply.None,
        { self with
          incarnation := { self.incarnation with ack_owed := true },
          owes := true }) :=
  (ack_before_syn_ack_effect iR iM eR eM self ack
    (arrive.Reply.None,
      { self with
        incarnation := { self.incarnation with ack_owed := true },
        owes := true })).mpr (.nonzero not_zero)

end TcpEffect
