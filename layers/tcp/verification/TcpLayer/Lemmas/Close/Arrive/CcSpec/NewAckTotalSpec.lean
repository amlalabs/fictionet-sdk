import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Effect.Congestion.NewAck

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerAcceptable (ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveCcSpec

theorem new_ack_total_spec (c : congestion.Congestion) (bytes una ack next : U64) :
    ∃ c', congestion.new_ack c bytes una ack next = ok c' ∧
      c'.mss = c.mss ∧ c'.recover = c.recover ∧ c'.repair = c.repair ∧
      c'.ssthresh = c.ssthresh ∧ c'.duplicate_acks = 0#u64 := by
  cases hrec : c.recovery with
  | Fast =>
    obtain ⟨c', hc', h1, h2, h3, h4, _, h5, _, _⟩ := recovery_ack_total_spec c bytes ack
    exact ⟨c', (TcpEffect.Congestion.new_ack_effect _ _ _ _ _ _).mpr (.fast hrec hc'),
      h1, h2, h3, h4, h5⟩
  | None | Timeout =>
    have hnf : c.recovery ≠ .Fast := by rw [hrec]; intro h; cases h
    obtain ⟨c', hc', h1, h2, h3, h4, h5, _⟩ := open_ack_total_spec c bytes una next
    exact ⟨c', (TcpEffect.Congestion.new_ack_effect _ _ _ _ _ _).mpr (.openAck hnf hc'),
      h1, h2, h3, h4, h5⟩

#print axioms TcpLayerTopCloseArriveCcSpec.new_ack_total_spec
end TcpLayerTopCloseArriveCcSpec
