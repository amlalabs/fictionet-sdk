import FictionetLayerTcp
import TcpProtoSpec.WireRoundTrip

/-! # The options of an owed control segment

`Tcp::write_reset` writes the first owed item with a Timestamps option when
it carries one, else with the MSS option of a cookie `<SYN,ACK>` (`syn_mss`
not zero, RFC 4987 3.6), else with none (`owedOptions`). A reset
(`syn_mss` zero) has no MSS option (`owedOptions_reset`).
-/

open Aeneas Aeneas.Std
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

/-- The options `Tcp::write_reset` writes for the owed item `o`. -/
def owedOptions (o : Owed) : List TcpProtoSpec.TcpOption :=
  if o.ts_present then
    [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]
  else if o.syn_mss != 0#u16 then [TcpProtoSpec.TcpOption.mss (UInt16.ofNat o.syn_mss.val)]
  else []

/-- A reset (`syn_mss` zero) carries Timestamps or nothing. -/
theorem owedOptions_reset {o : Owed} (reset : o.syn_mss = 0#u16) :
    owedOptions o = (if o.ts_present then
      [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]
    else []) := by
  unfold owedOptions
  simp [reset]

/-- A cookie `<SYN,ACK>` (`syn_mss` not zero) without Timestamps carries the
MSS option only. -/
theorem owedOptions_cookie {o : Owed} (plain : o.ts_present = false) (cookie : o.syn_mss ≠ 0#u16) :
    owedOptions o = [TcpProtoSpec.TcpOption.mss (UInt16.ofNat o.syn_mss.val)] := by
  unfold owedOptions
  simp [plain, cookie]

end TcpLayerTopInv
