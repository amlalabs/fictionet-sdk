import FictionetProtoDhcp.Groups.dhcp_MAX_MESSAGE
import FictionetProtoDhcp.Groups.dhcp_MIN_MESSAGE

/-! # `dhcp::MAX_MESSAGE` and `dhcp::MIN_MESSAGE`, the one place proofs read them

Form: one equation lemma per constant (`max_message_val`, `min_message_val`).

The longest message the codec handles (a 65507-octet UDP payload) and the
fixed part every message has (240 octets: the BOOTP header and the magic
cookie). The only proofs that unfold the two constants. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpEffect

theorem max_message_val : dhcp.MAX_MESSAGE.val = 65507 := by simp [dhcp.MAX_MESSAGE]

theorem min_message_val : dhcp.MIN_MESSAGE.val = 240 := by simp [dhcp.MIN_MESSAGE]

end DhcpEffect
