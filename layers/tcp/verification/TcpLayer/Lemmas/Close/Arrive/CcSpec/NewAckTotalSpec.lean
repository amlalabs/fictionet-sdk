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
  unfold congestion.new_ack
  cases hrec : c.recovery with
  | Fast =>
    have he : { c with recovery := congestion.Recovery.Fast } = c := by rw [← hrec]
    obtain ⟨c', hc', h1, h2, h3, h4, _, h5, _, _⟩ := recovery_ack_total_spec c bytes ack
    exact ⟨c', by simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, he, hc'], h1, h2, h3, h4, h5⟩
  | None | Timeout =>
    have he : { c with recovery := c.recovery } = c := rfl
    obtain ⟨c', hc', h1, h2, h3, h4, h5, _⟩ := open_ack_total_spec c bytes una next
    refine ⟨c', ?_, h1, h2, h3, h4, h5⟩
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [← hrec, he, hc']

#print axioms TcpLayerTopCloseArriveCcSpec.new_ack_total_spec
end TcpLayerTopCloseArriveCcSpec
