import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Scoreboard

/-! # The zero-window probe clock of an idle row

`IdleProbeFar`: a row with a four-tuple and nothing outstanding (SND.UNA = SND.MAX), facing a
zero send window with no first hand-off pending, or with our SYN unacknowledged, has its probe
clock off (`probe_since = seq.FAR`). Every open and accept (`start_sending`), the SYN being
acknowledged (`syn_acked`) and every processed ACK that leaves the window zero (`zwp_acked`)
write `seq.FAR`. A send that starts the clock (`sent_zwp`) puts data outstanding, and the only
write on an idle row, `arm_deferred_first`, marks the hand-off `Deferred` and starts the clock
only past our SYN (SND.UNA ≠ ISS). -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- The probe clock of an idle row facing a zero window with no hand-off pending, or with our
SYN unacknowledged, is off. -/
def IdleProbeFar {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → row.send.una = row.send.max →
    ((row.send.window = 0#u64 ∧ row.retrans.first_handoff = .None) ∨
      row.send.una = row.send.iss) →
    row.retrans.probe_since = seq.FAR

/-- **The frame.** A step that keeps the fields the fact reads keeps it. -/
theorem IdleProbeFar.of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (h : IdleProbeFar row)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (iss : row'.send.iss = row.send.iss) (window : row'.send.window = row.send.window)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (probe : row'.retrans.probe_since = row.retrans.probe_since) : IdleProbeFar row' := by
  intro hf hidle hcase
  rw [una, smax] at hidle; rw [window, handoff, una, iss] at hcase; rw [probe]
  exact h (four hf) hidle hcase

/-- The frame for a step that keeps the send record. -/
theorem IdleProbeFar.of_send {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (h : IdleProbeFar row)
    (four : HasFourTuple row'.state → HasFourTuple row.state) (send : row'.send = row.send)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (probe : row'.retrans.probe_since = row.retrans.probe_since) : IdleProbeFar row' :=
  h.of_same four (by rw [send]) (by rw [send]) (by rw [send]) (by rw [send]) handoff probe

/-- A row with its probe clock off. -/
theorem IdleProbeFar.of_far {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.retrans.probe_since = seq.FAR) : IdleProbeFar row := fun _ _ _ => h

/-- A row with data outstanding. -/
theorem IdleProbeFar.of_flight {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.send.una.val < row.send.max.val) : IdleProbeFar row := fun _ idle => by
  rw [idle] at h; exact absurd h (Nat.lt_irrefl _)

end TcpLayerTopRowRecovery
