import RfcFormTcpReading
import TcpLayer.Lemmas.Handshake.DeviceMms

/-! # MMS_S of a connection at the layer's device MTU

* `pathLimit_le_initial`: path MTU events only lower MMS_S below the limit IP
  gave at OPEN.
* `pathLimit_le_deviceMss`: for a connection on `network`, MMS_S is at most
  the device MSS plus the TCP header (RFC 9293 section 3.7.1).
-/

open Aeneas Aeneas.Std
open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentMms

theorem pathLimit_le_initial (cfg : LocalConfig) (p : List Event) :
    pathLimit cfg p ≤ cfg.initialPathLimit := by
  unfold pathLimit
  generalize cfg.initialPathLimit = initial
  suffices bound : ∀ (xs : List Event) (acc : Nat), acc ≤ initial →
      List.foldl (fun limit e => match e with
        | .pathMtuReduced _ n => min limit n
        | .pathMtuConfirmed _ n => min initial n
        | _ => limit) acc xs ≤ initial from bound p initial (le_refl _)
  intro xs
  induction xs with
  | nil => exact fun _ h => h
  | cons e tail ih =>
    intro acc h
    rw [List.foldl_cons]
    apply ih
    cases e <;> dsimp only
    all_goals first | exact h | exact (Nat.min_le_left _ _).trans h | exact Nat.min_le_left _ _

theorem pathLimit_le_deviceMss (rb : Usize) (mtu : U32) (key : Std.Array U8 32#usize)
    (network : fictionet_proto_tcp.segment.Network) (p : List Event) :
    pathLimit ((tcpLocalConfigOf rb mtu key).pathVersion (TcpLayerDeviceMms.nativeVersion network)) p ≤
      (TcpEffect.deviceMss network mtu).val + 20 := by
  refine (pathLimit_le_initial _ _).trans (le_of_eq ?_)
  rw [TcpLayerDeviceMms.deviceMss_add_twenty]
  cases network <;> rfl

end TcpLayerTopHandshakeSynSentMms
