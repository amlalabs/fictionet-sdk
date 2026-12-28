import FictionetLayerTcp

/-! # `Conn::syn_unsent`, the one place proofs read it

A row whose initial send sequence number is not seated yet, in SYN-SENT or
SYN-RECEIVED, with nothing sent past the ISS, still owes its first SYN.

`syn_unsent_eq` states the answer as `synUnsent`. It is the only proof that
unfolds `user.Conn.syn_unsent`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether the row's SYN is still unsent. -/
def synUnsent (self : conn.Conn B E) : Bool :=
  match self.incarnation.isn with
  | .Due =>
    match self.incarnation.state with
    | .SynSent | .SynReceived => self.incarnation.send.max = self.incarnation.send.iss
    | _ => false
  | .Seated => false

theorem syn_unsent_eq (self : conn.Conn B E) :
    user.Conn.syn_unsent iR iM eR eM self = ok (synUnsent self) := by
  unfold user.Conn.syn_unsent synUnsent
  cases self.incarnation.isn <;> cases self.incarnation.state <;> simp

open Classical in
/-- The SYN is unsent exactly when the ISN is due, the row is in SYN-SENT or
SYN-RECEIVED, and nothing past the ISS was sent. -/
theorem synUnsent_eq_decide (self : conn.Conn B E) :
    synUnsent self = decide (self.incarnation.isn = conn.Isn.Due ∧
      (self.incarnation.state = conn.State.SynSent ∨ self.incarnation.state = conn.State.SynReceived) ∧
      self.incarnation.send.max = self.incarnation.send.iss) := by
  unfold synUnsent
  cases hi : self.incarnation.isn <;> cases hs : self.incarnation.state <;> simp

open Classical in
/-- The SYN is unsent exactly when the ISN is due, the row is in SYN-SENT or
SYN-RECEIVED, and nothing past the ISS was sent. -/
theorem synUnsent_true (self : conn.Conn B E) :
    synUnsent self = true ↔ self.incarnation.isn = conn.Isn.Due ∧
      (self.incarnation.state = conn.State.SynSent ∨ self.incarnation.state = conn.State.SynReceived) ∧
      self.incarnation.send.max = self.incarnation.send.iss := by
  rw [synUnsent_eq_decide, decide_eq_true_iff]

theorem synUnsent_listen {self : conn.Conn B E} (listens : self.incarnation.state = .Listen) : synUnsent self = false := by
  simp [synUnsent_eq_decide, listens]

end TcpEffect
