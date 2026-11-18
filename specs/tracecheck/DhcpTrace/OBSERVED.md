# BusyBox udhcpd 1.37.0.git

The server omitted DHCP option 61 from its OFFER, the ACK to the selecting
request, and the ACK to the renewal request. BusyBox udhcpc 1.36.1 sent the
same identifier, `01:02:00:00:00:00:02`, in all three requests. RFC 6842 §3
requires the server to return the identifier unchanged. The separate
INIT-REBOOT probe omitted option 61, so the server was required to omit it
from the NAK. [RFC 6842 §3](https://www.rfc-editor.org/rfc/rfc6842.html#section-3)

`BusyBox/Packets.lean` contains the captured UDP payloads, and
`BusyBox/Format.lean` proves the option values in `captured_identifiers`.
The lease is rejected by `captured_lease_rejected`. The separate
`lease_with_echo_conforms` example uses a counterfactual that adds the missing
option to those three replies. The packet trace came from veth endpoints in
unprivileged network namespaces. The raw capture SHA-256 is
`d25c48e681139827afe7ac1f806a1609a8d30578a7e83328d7a1ec9e487f417d`.
