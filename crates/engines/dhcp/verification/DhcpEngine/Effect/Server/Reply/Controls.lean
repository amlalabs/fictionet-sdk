import DhcpEngine.Lemmas.Server.Select.Items
import DhcpEngine.Lemmas.Server.Lib

/-! # `reply::controls`, the one place proofs read it

`controls draft answer own`: the message type (option 53, `type_octet`),
then, when it fits, the server identifier (option 54, `word_octets own`),
each through `Draft::push`.

Form: branching (two outcomes). `ControlsRun` has one constructor per
outcome and `controls_effect` is the iff; `controls_full` builds a run, and
`controls_room` states the second outcome as an equation with the second
push. `type_octet_spec` is the equation lemma of `reply::type_octet`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerDraft

/-- The message type octet of an answer (RFC 2132 section 9.6). -/
def typeOctet : server.reply.Answer → U8
  | .Offer => 2#u8
  | .Ack => 5#u8
  | .Inform => 5#u8
  | .Nak => 6#u8

theorem type_octet_spec (a : server.reply.Answer) :
    server.reply.type_octet a = ok (typeOctet a) := by
  cases a <;> rfl

/-- A run of `controls`, one constructor per outcome. -/
inductive ControlsRun (d : server.select.Draft) (answer : server.reply.Answer) (own : U32) :
    Bool × server.select.Draft → Prop
  /-- The message type does not fit: nothing more. -/
  | full {d1 : server.select.Draft}
      (typed : server.select.Draft.push d 53#u8
        (Array.to_slice (Array.make 1#usize [typeOctet answer])) = ok (false, d1)) :
      ControlsRun d answer own (false, d1)
  /-- The message type fits: the server identifier's push. -/
  | room {d1 : server.select.Draft} {w : Array U8 4#usize} {r : Bool × server.select.Draft}
      (typed : server.select.Draft.push d 53#u8
        (Array.to_slice (Array.make 1#usize [typeOctet answer])) = ok (true, d1))
      (word : server.reply.word_octets own = ok w)
      (named : server.select.Draft.push d1 54#u8 (Array.to_slice w) = ok r) :
      ControlsRun d answer own r

/-- `controls` when the message type fits: the server identifier's push. -/
theorem controls_room (d d1 : server.select.Draft) (answer : server.reply.Answer) (own : U32)
    (w : Array U8 4#usize)
    (hp : server.select.Draft.push d 53#u8
      (Array.to_slice (Array.make 1#usize [typeOctet answer])) = ok (true, d1))
    (hw : server.reply.word_octets own = ok w) :
    server.reply.controls d answer own = server.select.Draft.push d1 54#u8 (Array.to_slice w) := by
  unfold server.reply.controls
  simp only [type_octet_spec, bind_ok, lift]
  rw [hp, bind_ok₂]
  simp [hw]

/-- The effect lemma of `reply::controls`. -/
theorem controls_effect (d : server.select.Draft) (answer : server.reply.Answer) (own : U32)
    (r : Bool × server.select.Draft) :
    server.reply.controls d answer own = ok r ↔ ControlsRun d answer own r := by
  constructor
  · intro h
    have h' := h
    unfold server.reply.controls at h'
    simp only [type_octet_spec, bind_ok, lift] at h'
    obtain ⟨⟨b, d1⟩, hp, h'⟩ := bind_ok_iff.1 h'
    cases b with
    | false => cases ok_inj h'; exact .full hp
    | true =>
      obtain ⟨w, hw, -⟩ := bind_ok_iff.1 h'
      rw [controls_room d d1 answer own w hp hw] at h
      exact .room hp hw h
  · intro hr
    cases hr with
    | full hp =>
      unfold server.reply.controls
      simp only [type_octet_spec, bind_ok, lift]
      rw [hp, bind_ok₂]
      rfl
    | room hp hw hn => rw [controls_room d _ answer own _ hp hw, hn]

/-- `controls` when the message type does not fit: nothing more. -/
theorem controls_full (d d1 : server.select.Draft) (answer : server.reply.Answer) (own : U32)
    (hp : server.select.Draft.push d 53#u8
      (Array.to_slice (Array.make 1#usize [typeOctet answer])) = ok (false, d1)) :
    server.reply.controls d answer own = ok (false, d1) :=
  (controls_effect d answer own _).mpr (.full hp)

end DhcpServerDraft
