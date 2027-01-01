import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.LayerPrepare

/-! # The state `prepare` answers a segment in is the one `choose_len` left

`prepare_choose_len`: when `prepare` answers a header, it reads the segment
`choose_len` chose (the owed head or a row's) and changes nothing more: its
state is the one `choose_len` answered `some len` in. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem prepare_choose_len {s s₁ : Tcp M Bf Rn Rw Ow} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁)) :
    ∃ len, Tcp.choose_len mem s now = ok (some len, s₁) := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now =
    ok (some hd, s₁) at hprep
  exact ⟨_, ((TcpEffect.Tcp.prepare_effect mem s now _ _).mp hprep).offered⟩

end TcpLayerNoHangs
