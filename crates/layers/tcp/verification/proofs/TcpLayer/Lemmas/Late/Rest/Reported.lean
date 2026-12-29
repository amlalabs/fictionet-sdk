import TcpLayer.Effect.Icmp.IcmpErrorWithQuote
import TcpLayer.Effect.Icmp.PathMtu
import TcpLayer.Lemmas.Late.Rest.Arrive
import TcpLayer.Lemmas.Late.Rest.Resting

/-! # An ICMP error keeps the time of text that rests

An error counts only when it quotes something in flight. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect

set_option autoImplicit false

namespace TcpLayerLate

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {law : PoolProofs.Lawful eR eM} {row next last : conn.Conn B E}

theorem Received.of_reported {message v6 quoted total ihl effect}
    (run : icmp.Conn.icmp_error_with_quote iR iM eR eM row message v6 quoted total ihl = ok (effect, next))
    (kept : effect ≠ .Abort → last = next) : Received law row last := by
  have flying {pos : U64} (inside : row.incarnation.send.una ≤ pos ∧ pos < row.incarnation.send.max) :
      Received law row last := .of_not fun stands => (stands.una ▸ inside.1.trans_lt inside.2).false
  cases (icmp_error_with_quote_effect iR iM eR eM row message v6 quoted total ihl _).mp run with
  | quench | outside => exact .of_held (by rw [kept nofun]; exact ⟨rfl, .refl row⟩)
  | tooBig _ _ inside | tooBigRetry _ _ inside | ordinary _ _ _ inside => exact flying inside

/-- So the text of a row that stays rests after the error only when it rested before it. -/
theorem Resting.of_reported {message v6 quoted total ihl effect}
    (run : icmp.Conn.icmp_error_with_quote iR iM eR eM row message v6 quoted total ihl = ok (effect, next))
    (kept : effect ≠ .Abort → last = next) (gone : effect = .Abort → ¬ Opened last.incarnation.state) :
    Resting row last := by
  by_cases aborted : effect = .Abort
  · exact .of_not (gone aborted)
  · rw [kept aborted]
    have flying {pos : U64} (inside : row.incarnation.send.una ≤ pos ∧ pos < row.incarnation.send.max)
        (send : next.incarnation.send = row.incarnation.send) : Resting row next := fun rests =>
      (((send ▸ rests.una) ▸ inside.1).trans_lt inside.2).false.elim
    have path {mtu} {reduced : conn.Conn B E} (run : icmp.Conn.path_mtu iR iM eR eM row mtu total ihl = ok reduced) :
        reduced.incarnation.send = row.incarnation.send := by
      cases (path_mtu_effect iR iM eR eM row mtu total ihl reduced).mp run <;> rfl
    generalize answered : (effect, next) = answer at run
    cases (icmp_error_with_quote_effect iR iM eR eM row message v6 quoted total ihl _).mp run with
    | quench | outside => cases answered; exact .refl _
    | tooBig _ _ inside reduced _ | tooBigRetry _ _ inside reduced _ _ _ => cases answered; exact flying inside (path reduced :)
    | ordinary _ _ _ inside => exact flying inside (congrArg (·.2.incarnation.send) answered)

end TcpLayerLate
