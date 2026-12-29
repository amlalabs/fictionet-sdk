import TcpLayer.Effect.Icmp.IcmpErrorWithQuote
import TcpLayer.Effect.Icmp.HardIcmpClose
import TcpLayer.Effect.Icmp.PathMtu
import TcpLayer.Effect.Output.TickWaiter

/-! Incoming ICMP may write path information or close an opening TCP row.
The local resolution waiter still refers to the same record. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem path_mtu_waiter {row next : conn.Conn B E} {mtu : U32} {total ihl : U16}
    (run : icmp.Conn.path_mtu iR iM eR eM row mtu total ihl = ok next) :
    Keeps next row := by
  cases (path_mtu_effect iR iM eR eM row mtu total ihl next).mp run <;> keeps_row

theorem icmp_error_with_quote_waiter {row next : conn.Conn B E}
    {message : fictionet_interface_datagrams.IcmpMessage} {v6 : Bool}
    {quoted : U32} {total ihl : U16} {effect : icmp.Effect}
    (run : icmp.Conn.icmp_error_with_quote iR iM eR eM row message v6 quoted total ihl =
      ok (effect, next)) : Keeps next row := by
  cases (icmp_error_with_quote_effect iR iM eR eM row message v6 quoted total ihl _).mp run with
  | quench | outside | ordinary => keeps_row
  | tooBig _ _ _ mtu _ => exact path_mtu_waiter mtu
  | tooBigRetry _ _ _ mtu _ _ _ =>
    have kept := path_mtu_waiter mtu
    exact kept

/-- An error that aborts finds the row in SYN-SENT or SYN-RECEIVED. -/
theorem icmp_abort_opening {row next : conn.Conn B E}
    {message : fictionet_interface_datagrams.IcmpMessage} {v6 : Bool}
    {quoted : U32} {total ihl : U16}
    (run : icmp.Conn.icmp_error_with_quote iR iM eR eM row message v6 quoted total ihl =
      ok (.Abort, next)) : next.incarnation.state = .SynSent ∨ next.incarnation.state = .SynReceived := by
  generalize answered : (icmp.Effect.Abort, next) = answer at run
  cases (icmp_error_with_quote_effect iR iM eR eM row message v6 quoted total ihl _).mp run with
  | quench | outside | tooBig => cases answered
  | tooBigRetry => exact absurd (congrArg Prod.fst answered).symm icmpRetryEffect_ne_abort
  | @ordinary said =>
    unfold icmpDisposition at answered
    have same := congrArg (·.2.incarnation.state) answered
    cases state : row.incarnation.state <;> first
      | exact .inl (same.trans state)
      | exact .inr (same.trans state)
      | (rw [state] at answered; cases said <;> cases answered)

theorem hard_icmp_close_waiter {row next : conn.Conn B E}
    (run : icmp.Conn.hard_icmp_close iR iM eR eM row = ok next)
    (opening : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived) : Keeps next row := by
  cases TcpLayerHardIcmpClose.hard_icmp_close_to_run iR iM eR eM run with
  | listen back listen refresh =>
    exact (refresh_cold_mask_waiter refresh).trans (passive_back_to_listen_waiter listen back opening)
  | close _ closed _ _ refresh =>
    rw [close_row_eq] at closed
    obtain rfl := Library.ok_inj closed
    exact (refresh_cold_mask_waiter refresh).trans (Keeps.of_closed rfl rfl rfl rfl id)

#print axioms icmp_error_with_quote_waiter
#print axioms hard_icmp_close_waiter

end TcpEffect
