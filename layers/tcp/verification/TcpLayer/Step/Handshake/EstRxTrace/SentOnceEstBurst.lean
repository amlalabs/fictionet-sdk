import TcpProtoSpec.SendStream
import RfcFormTcpHost
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeTickTrace
open TcpLayerTopHandshakePreEstRxTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeEstRxTrace

theorem sentOnce_estBurst {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat)
    {i : Nat} (hi : i < tr.length) (s : Tx) :
    sentOnce a (tr ++ estBurst M x m rtt cg urg) i s ↔ sentOnce a tr i s := by
  have hmisc := estBurst_not_mem_misc (M := M) x m rtt cg urg
  unfold sentOnce
  constructor
  · intro h j hj hne z n hzj hss y hocc hout
    exact h j (by rw [List.length_append]; omega) hne z n (by rwa [getElem?_append_lt hj])
      (by rwa [take_append_le tr _ (by omega)]) y hocc
      (fun l hl1 hl2 => by rw [take_append_le tr _ (by omega)]; exact hout l hl1 hl2)
  · intro h j _ hne z n hzj hss y hocc hout
    have hjlt := lt_of_getElem?_append_not_mem hzj (hmisc.1 z n)
    rw [getElem?_append_lt hjlt] at hzj
    rw [take_append_le tr _ (by omega)] at hss
    exact h j hjlt hne z n hzj hss y hocc (fun l hl1 hl2 => by
      have := hout l hl1 hl2
      rwa [take_append_le tr _ (by omega)] at this)

end TcpLayerTopHandshakeEstRxTrace
