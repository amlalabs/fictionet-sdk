import DhcpEngine.Lemmas.Server.Lib

/-! # `notice::Server::owns`, the one place proofs read it

`owns request interface address`: whether the client holds `address`: a
live binding of it in the client's row (`client_row`, `live_binding`), else
an offer of it to the client (`offered_to`).

Form: branching (two outcomes). `OwnsRun` has one constructor per outcome
and `owns_effect` is the iff; `owns_live` builds a run, and `owns_offered`
states the second outcome as an equation with `offered_to`'s answer. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerOwns

variable {M B O D Pl J : Type}

/-- A run of `owns`, one constructor per outcome. -/
inductive OwnsRun (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (r : server.request.Request) (iface a : U32) : Bool → Prop
  /-- The client's row holds a live binding of the address. -/
  | live {row : Option Usize} {b : server.Binding}
      (clientRow : server.notice.Server.client_row inst s r iface = ok row)
      (bound : server.acknowledge.Server.live_binding inst s row a = ok (some b)) :
      OwnsRun inst s r iface a true
  /-- No live binding of it: whether it is offered to the client. -/
  | offered {row : Option Usize} {v : Bool}
      (clientRow : server.notice.Server.client_row inst s r iface = ok row)
      (unbound : server.acknowledge.Server.live_binding inst s row a = ok none)
      (offer : server.notice.Server.offered_to inst s r iface a = ok v) :
      OwnsRun inst s r iface a v

/-- `owns` when the client's row holds no live binding of the address:
`offered_to`. -/
theorem owns_offered (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (r : server.request.Request) (iface a : U32) (row : Option Usize)
    (hrow : server.notice.Server.client_row inst s r iface = ok row)
    (hlb : server.acknowledge.Server.live_binding inst s row a = ok none) :
    server.notice.Server.owns inst s r iface a =
      server.notice.Server.offered_to inst s r iface a := by
  unfold server.notice.Server.owns
  rw [hrow, bind_ok, hlb, bind_ok]

/-- The effect lemma of `notice::Server::owns`. -/
theorem owns_effect (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (r : server.request.Request) (iface a : U32) (v : Bool) :
    server.notice.Server.owns inst s r iface a = ok v ↔ OwnsRun inst s r iface a v := by
  constructor
  · intro h
    have h' := h
    unfold server.notice.Server.owns at h'
    obtain ⟨row, hrow, h'⟩ := bind_ok_iff.1 h'
    obtain ⟨o, hlb, h'⟩ := bind_ok_iff.1 h'
    cases o with
    | none => rw [owns_offered inst s r iface a row hrow hlb] at h; exact .offered hrow hlb h
    | some b => cases ok_inj h'; exact .live hrow hlb
  · intro hr
    cases hr with
    | live hrow hlb =>
      unfold server.notice.Server.owns
      rw [hrow, bind_ok, hlb, bind_ok]
    | offered hrow hlb ho => rw [owns_offered inst s r iface a _ hrow hlb, ho]

/-- `owns` when the client's row holds a live binding of the address. -/
theorem owns_live (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (r : server.request.Request) (iface a : U32) (row : Option Usize) (b : server.Binding)
    (hrow : server.notice.Server.client_row inst s r iface = ok row)
    (hlb : server.acknowledge.Server.live_binding inst s row a = ok (some b)) :
    server.notice.Server.owns inst s r iface a = ok true :=
  (owns_effect inst s r iface a true).mpr (.live hrow hlb)

end DhcpServerOwns
