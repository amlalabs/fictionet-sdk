import TcpLayer.Lemmas.Cookie.ConfirmQuiet
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Flags

/-!
# `ConfirmQuiet` from the segment's flags, at any key

The confirm hook seats only a segment with ACK set and SYN and RST clear
(RFC 4987 §3.6). A segment with SYN, with RST, or without ACK is never a
confirmation, whatever the key (`confirmBits_ne_of_syn`, `_of_rst`,
`_of_no_ack`); here read from the header flags `Flags.ofNat`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookieQuiet

variable {M Bf Rn Rw Ow : Type}

/-- A segment with SYN is no confirmation. -/
theorem quiet_of_syn {s : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn} {sg : arrive.Seg}
    (syn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true) : ConfirmQuiet s row sg := by
  refine Or.inr (Or.inr (TcpLayerCookieListenSplit.confirmBits_ne_of_syn ?_))
  have test := TcpLayerArrive.has_syn sg.flags
  rw [TcpLayerHas.has_eq] at test
  rw [Result.ok_injective test]
  exact syn

/-- A segment with RST is no confirmation. -/
theorem quiet_of_rst {s : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn} {sg : arrive.Seg}
    (rst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true) : ConfirmQuiet s row sg := by
  refine Or.inr (Or.inr (TcpLayerCookieListenSplit.confirmBits_ne_of_rst ?_))
  have test := TcpLayerArrive.has_rst sg.flags
  rw [TcpLayerHas.has_eq] at test
  rw [← Result.ok_injective test] at rst
  exact bne_iff_ne.mp rst

/-- A segment without ACK is no confirmation. -/
theorem quiet_of_no_ack {s : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn} {sg : arrive.Seg}
    (ack : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = false) : ConfirmQuiet s row sg := by
  refine Or.inr (Or.inr (TcpLayerCookieListenSplit.confirmBits_ne_of_no_ack ?_))
  have test := TcpLayerArrive.has_ack sg.flags
  rw [TcpLayerHas.has_eq] at test
  rw [← Result.ok_injective test] at ack
  exact Classical.byContradiction fun set => by rw [bne_iff_ne.mpr set] at ack; cases ack

end TcpLayerCookieQuiet
