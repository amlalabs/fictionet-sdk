import FictionetLayerTcp.Groups.output_Conn_fin_unsent
import TcpLayer.Effect.Conn.Unsent
import TcpLayer.Effect.Output.FinUnsent
import Library
import FictionetLayerTcp.Groups.output_Conn_waits

/-! # `Conn::waits`, the one place proofs read it

`waits` answers whether something is still to go from SND.NXT on: text, or
the FIN. `waits_effect` states a run by the unsent octets it read
(`WaitsRun`). This is the only file that unfolds `output.Conn.waits`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The octets held past SND.NXT, as `Conn::unsent` answers them. -/
abbrev unsentOf (self : conn.Conn B E) : U64 :=
  core.num.U64.saturating_sub (UScalar.cast .U64 self.send_buffer.len)
    (core.num.U64.saturating_sub self.incarnation.send.next self.incarnation.send.una)

/-- What a run of `waits` answers. -/
inductive WaitsRun (self : conn.Conn B E) : Bool → Prop
  | mk {unsent : U64}
      (unsent_ok : conn.Conn.unsent iR iM eR eM self = ok unsent) :
      WaitsRun self (waitsWith self unsent)

/-- The effect lemma of `waits`, the only proof that unfolds it. -/
theorem waits_effect (self : conn.Conn B E) (out : Bool) :
    output.Conn.waits iR iM eR eM self = ok out ↔ WaitsRun iR iM eR eM self out := by
  unfold output.Conn.waits
  constructor
  · intro h
    obtain ⟨unsent, hunsent, h⟩ := Library.bind_ok_inv h
    rw [waits_step_eq, Result.ok.injEq] at h
    subst h
    exact .mk hunsent
  · rintro ⟨hunsent⟩
    rw [hunsent, bind_ok, waits_step_eq]

/-- `waits` when the unsent octets are known. -/
theorem waits_of_unsent {self : conn.Conn B E} {unsent : U64}
    (h : conn.Conn.unsent iR iM eR eM self = ok unsent) :
    output.Conn.waits iR iM eR eM self = ok (waitsWith self unsent) :=
  (waits_effect iR iM eR eM self _).mpr (.mk h)

/-- `waits` always answers. -/
theorem waits_eq (self : conn.Conn B E) :
    output.Conn.waits iR iM eR eM self = ok (waitsWith self (unsentOf self)) :=
  waits_of_unsent iR iM eR eM (conn.Conn.unsent_eq iR iM eR eM self)

end TcpEffect
