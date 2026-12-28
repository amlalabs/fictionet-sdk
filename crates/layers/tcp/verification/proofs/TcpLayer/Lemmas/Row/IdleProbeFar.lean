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

/-! # The probe clock before our SYN is acknowledged

`IdleProbeFar`: a row with a four-tuple and nothing outstanding (SND.UNA = SND.MAX), our SYN
unacknowledged (SND.UNA = ISS), has its probe clock off (`probe_since = seq.FAR`). Every open and
accept (`start_sending`) writes `seq.FAR`, and each write that starts the clock is past our SYN:
`sent_zwp`, the empty window probe of `sent_probe`, and `arm_deferred_first`. Past our SYN an idle
row's clock may run: the window probe starts it with nothing outstanding. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- The probe clock of an idle row with our SYN unacknowledged is off. -/
def IdleProbeFar {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → row.send.una = row.send.max → row.send.una = row.send.iss →
    row.retrans.probe_since = seq.FAR

/-- **The frame.** A step that keeps the fields the fact reads keeps it. -/
theorem IdleProbeFar.of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (h : IdleProbeFar row)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (iss : row'.send.iss = row.send.iss)
    (probe : row'.retrans.probe_since = row.retrans.probe_since) : IdleProbeFar row' := by
  intro hf hidle atIss
  rw [una, smax] at hidle; rw [una, iss] at atIss; rw [probe]
  exact h (four hf) hidle atIss

/-- The frame for a step that keeps the send record. -/
theorem IdleProbeFar.of_send {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (h : IdleProbeFar row)
    (four : HasFourTuple row'.state → HasFourTuple row.state) (send : row'.send = row.send)
    (probe : row'.retrans.probe_since = row.retrans.probe_since) : IdleProbeFar row' :=
  h.of_same four (by rw [send]) (by rw [send]) (by rw [send]) probe

/-- A row with its probe clock off. -/
theorem IdleProbeFar.of_far {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.retrans.probe_since = seq.FAR) : IdleProbeFar row := fun _ _ _ => h

/-- A row with data outstanding. -/
theorem IdleProbeFar.of_flight {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.send.una.val < row.send.max.val) : IdleProbeFar row := fun _ idle => by
  rw [idle] at h; exact absurd h (Nat.lt_irrefl _)

end TcpLayerTopRowRecovery
