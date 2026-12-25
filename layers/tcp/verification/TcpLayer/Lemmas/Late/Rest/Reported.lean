import TcpLayer.Effect.Icmp.IcmpErrorWithQuote
import TcpLayer.Lemmas.Late.Rest.Arrive

/-! # An ICMP error keeps the time of text that rests

An error counts only when it quotes something in flight. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect

set_option autoImplicit false

namespace TcpLayerLate

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row next last : conn.Conn B E}

theorem Received.of_reported {message v6 quoted total ihl effect}
    (run : icmp.Conn.icmp_error_with_quote iR iM eR eM row message v6 quoted total ihl = ok (effect, next))
    (kept : effect = .Kept → last = next) : Received row last := by
  have flying {pos : U64} (inside : row.incarnation.send.una ≤ pos ∧ pos < row.incarnation.send.max) :
      Received row last := .of_not fun stands => (stands.una ▸ inside.1.trans_lt inside.2).false
  cases (icmp_error_with_quote_effect iR iM eR eM row message v6 quoted total ihl _).mp run with
  | quench | outside => exact .of_held (by rw [kept rfl]; exact ⟨rfl, .refl row⟩)
  | tooBig _ _ inside | tooBigRetry _ _ inside | ordinary _ _ _ inside => exact flying inside

end TcpLayerLate
