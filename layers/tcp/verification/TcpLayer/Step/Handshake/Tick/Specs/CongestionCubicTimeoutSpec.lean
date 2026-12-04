import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Timers.Rto.Specs

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeTickSpecs

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## `congestion.timeout` and `congestion.cubic_timeout` -/

theorem congestion_timeout_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight next : U64) (resent : Bool)
    (hmss : c.mss.val ≤ 65535)
    (hnext_lo : seq.CYCLE.val < next.val) (hnext_hi : next.val < seq.LIMIT.val) :
    ∃ c' : congestion.Congestion,
      congestion.timeout c flight next resent = ok c' ∧
      CongestionWf c' cb ∧
      c'.mss = c.mss ∧ c'.cwnd = c.mss ∧ c'.duplicate_acks = 0#u64 ∧
      c'.recovery = congestion.Recovery.Timeout ∧
      c'.recover.val = next.val - 1 := by
  obtain ⟨c1, run, cwnd, mss, dup, recovery, recover, _⟩ :=
    TcpLayerTopTimersTickRto.congestion_timeout_spec c flight next resent hmss
  refine ⟨c1, run, ⟨by simpa only [mss] using hmss, by omega, by omega⟩, mss, cwnd, dup, recovery, recover⟩

theorem congestion_cubic_timeout_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight next : U64) (resent : Bool)
    (hmss : c.mss.val ≤ 65535)
    (hnext_lo : seq.CYCLE.val < next.val) (hnext_hi : next.val < seq.LIMIT.val) :
    ∃ (c' : congestion.Congestion) (cb' : congestion.Cubic),
      congestion.cubic_timeout c cb flight next resent = ok (c', cb') ∧
      CongestionWf c' cb' ∧
      c'.mss = c.mss ∧ c'.cwnd = c.mss ∧ c'.duplicate_acks = 0#u64 ∧
      c'.recovery = congestion.Recovery.Timeout ∧
      c'.recover.val = next.val - 1 := by
  obtain ⟨c1, cb1, run, cwnd, mss, dup, recovery, recover, _⟩ :=
    TcpLayerTopTimersTickRto.congestion_cubic_timeout_spec c cb flight next resent hmss
  refine ⟨c1, cb1, run, ⟨by simpa only [mss] using hmss, by omega, by omega⟩, mss, cwnd, dup, recovery, recover⟩

end TcpLayerTopHandshakeTickSpecs
