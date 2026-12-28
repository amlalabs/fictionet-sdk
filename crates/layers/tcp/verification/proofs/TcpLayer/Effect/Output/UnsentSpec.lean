import TcpLayer.Effect.Conn.Unsent

/-! # What `Conn::unsent` answers

The text of a row not yet sent: the octets held past SND.NXT, the buffer's
length less SND.NXT - SND.UNA, stopped at zero. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopCloseSpec

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The text of row `c` not yet sent: `Conn::unsent`. -/
def unsentNat (c : conn.Conn B E) : Nat :=
  c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val)

/-- `Conn::unsent`. -/
theorem unsent_spec (c : conn.Conn B E) :
    ∃ u : U64, conn.Conn.unsent iR iM eR eM c = ok u ∧ u.val = unsentNat c :=
  ⟨_, conn.Conn.unsent_eq iR iM eR eM c, TcpEffect.unsent_val c⟩

end TcpLayerTopCloseSpec
