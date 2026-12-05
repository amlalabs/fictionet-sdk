import DhcpEngine.Lemmas.Server.Select.Items
import DhcpEngine.Lemmas.Server.Lib

/-! # `reply::closing`, the one place proofs read it

`closing draft request joined answer`: the client identifier, unaltered,
when the request carries one (option 61, `Octets::value`, RFC 6842 section
3), then the message (option 56): "NAK" in a DHCPNAK, "OK" otherwise (RFC
2131 Table 3), each through `Draft::push`.

Form: branching (three outcomes). `ClosingRun` has one constructor per
outcome and `closing_effect` is the iff; `closing_absent`, `closing_full`
and `closing_present` state the outcomes as equations (the first and last
with the message's push). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerDraft

/-- The 'message' option's value as `closing` builds it. -/
def msgSlice : server.reply.Answer → Slice U8
  | .Nak => Array.to_slice (Array.make 3#usize [78#u8, 65#u8, 75#u8])
  | _ => Array.to_slice (Array.make 2#usize [79#u8, 75#u8])

/-- A run of `closing`, one constructor per outcome. -/
inductive ClosingRun (d : server.select.Draft) (r : server.request.Request) (j : Slice U8)
    (answer : server.reply.Answer) : Bool × server.select.Draft → Prop
  /-- No client identifier: the message's push. -/
  | absent {res : Bool × server.select.Draft} (noId : r.client_id.present = false)
      (message : server.select.Draft.push d 56#u8 (msgSlice answer) = ok res) :
      ClosingRun d r j answer res
  /-- The client identifier does not fit: nothing more. -/
  | full {s : Slice U8} {d1 : server.select.Draft} (hasId : r.client_id.present = true)
      (value : server.request.Octets.value r.client_id j = ok s)
      (id : server.select.Draft.push d 61#u8 s = ok (false, d1)) :
      ClosingRun d r j answer (false, d1)
  /-- The client identifier fits: then the message's push. -/
  | present {s : Slice U8} {d1 : server.select.Draft} {res : Bool × server.select.Draft}
      (hasId : r.client_id.present = true)
      (value : server.request.Octets.value r.client_id j = ok s)
      (id : server.select.Draft.push d 61#u8 s = ok (true, d1))
      (message : server.select.Draft.push d1 56#u8 (msgSlice answer) = ok res) :
      ClosingRun d r j answer res

/-- `closing` when the request carries no client identifier: the message. -/
theorem closing_absent (d : server.select.Draft) (r : server.request.Request) (j : Slice U8)
    (answer : server.reply.Answer) (hpr : r.client_id.present = false) :
    server.reply.closing d r j answer = server.select.Draft.push d 56#u8 (msgSlice answer) := by
  unfold server.reply.closing
  cases answer <;> simp [hpr, lift, msgSlice]

/-- `closing` when the client identifier fits: the message's push. -/
theorem closing_present (d d1 : server.select.Draft) (r : server.request.Request) (j s : Slice U8)
    (answer : server.reply.Answer) (hpr : r.client_id.present = true)
    (hv : server.request.Octets.value r.client_id j = ok s)
    (hp : server.select.Draft.push d 61#u8 s = ok (true, d1)) :
    server.reply.closing d r j answer = server.select.Draft.push d1 56#u8 (msgSlice answer) := by
  unfold server.reply.closing
  cases answer <;> simp [hpr, hv, hp, lift, msgSlice]

/-- `closing` when the client identifier does not fit: nothing more. -/
theorem closing_full (d d1 : server.select.Draft) (r : server.request.Request) (j s : Slice U8)
    (answer : server.reply.Answer) (hpr : r.client_id.present = true)
    (hv : server.request.Octets.value r.client_id j = ok s)
    (hp : server.select.Draft.push d 61#u8 s = ok (false, d1)) :
    server.reply.closing d r j answer = ok (false, d1) := by
  unfold server.reply.closing
  simp [hpr, hv, hp]

/-- The effect lemma of `reply::closing`. -/
theorem closing_effect (d : server.select.Draft) (r : server.request.Request) (j : Slice U8)
    (answer : server.reply.Answer) (res : Bool × server.select.Draft) :
    server.reply.closing d r j answer = ok res ↔ ClosingRun d r j answer res := by
  constructor
  · intro h
    cases hpr : r.client_id.present with
    | false => rw [closing_absent d r j answer hpr] at h; exact .absent hpr h
    | true =>
      have h' := h
      unfold server.reply.closing at h'
      simp only [hpr, ↓reduceIte] at h'
      obtain ⟨s, hv, h'⟩ := bind_ok_iff.1 h'
      obtain ⟨⟨b, d1⟩, hp, -⟩ := bind_ok_iff.1 h'
      cases b with
      | false =>
        rw [closing_full d d1 r j s answer hpr hv hp] at h
        cases ok_inj h; exact .full hpr hv hp
      | true => rw [closing_present d d1 r j s answer hpr hv hp] at h; exact .present hpr hv hp h
  · intro hr
    cases hr with
    | absent hpr hm => rw [closing_absent d r j answer hpr, hm]
    | full hpr hv hp => exact closing_full d _ r j _ answer hpr hv hp
    | present hpr hv hp hm => rw [closing_present d _ r j _ answer hpr hv hp, hm]

end DhcpServerDraft
