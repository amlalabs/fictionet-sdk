import FictionetLayerTcp.Groups.tcp_report_of

/-! # `tcp_report_of`, the one place proofs read it

Converts an internal [`Report`] into the shared boundary [`TcpReport`].

`tcp_report_of_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.tcp_report_of`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `tcp_report_of` as the translation writes it. -/
theorem tcp_report_of_eq
    (r : conn.Report) :
    fictionet_layer_tcp.tcp_report_of r =
      ((do
      match r with
      | conn.Report.ClosedNormally =>
        ok fictionet_interface_streams.tcp.TcpReport.ClosedNormally
      | conn.Report.Aborted => ok fictionet_interface_streams.tcp.TcpReport.Aborted
      | conn.Report.Refused => ok fictionet_interface_streams.tcp.TcpReport.Refused
      | conn.Report.UserTimeout =>
        ok fictionet_interface_streams.tcp.TcpReport.UserTimeout
      | conn.Report.Closing => ok fictionet_interface_streams.tcp.TcpReport.Closing
      | conn.Report.Icmp ipv6 kind code =>
        ok (fictionet_interface_streams.tcp.TcpReport.Icmp ipv6 kind code)
      | conn.Report.ExcessiveRetransmission =>
        ok fictionet_interface_streams.tcp.TcpReport.ExcessiveRetransmission
      | conn.Report.Urgent remaining =>
        ok (fictionet_interface_streams.tcp.TcpReport.Urgent remaining)
      | conn.Report.Abandoned octets =>
        ok (fictionet_interface_streams.tcp.TcpReport.Abandoned octets)
      ) : Result fictionet_interface_streams.tcp.TcpReport) := rfl

end TcpEffect
