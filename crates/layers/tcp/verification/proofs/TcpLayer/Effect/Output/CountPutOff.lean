import FictionetLayerTcp.Groups.output_Conn_count_put_off
import TcpLayer.Effect.Alive.Rearmed
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Output.Shut

/-! # `Conn::count_put_off`, the one place proofs read it

The count to R1 and R2 of what the layer below put off starts at `now`. With the window closed `now` is also when its
probes start, and the persist timer stops: the retransmission timer alone runs for them. The idle timer is armed again.
`count_put_off_eq` is the only proof that unfolds `output.Conn.count_put_off`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerRetransmitTimeout (zeroWindow)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The persist timer `count_put_off` leaves. -/
def putOffPersist (self : conn.Conn B E) : U64 :=
  if zeroWindow self then seq.FAR else self.incarnation.timers.persist

/-- The row `count_put_off` leaves. -/
def putOffCounted (self : conn.Conn B E) (now : U64) : conn.Conn B E :=
  rearmed { self with incarnation := { self.incarnation with
    timers := { self.incarnation.timers with
      persist := putOffPersist self
      wake := wakeOf { self.incarnation.timers with persist := putOffPersist self } }
    retrans := { self.incarnation.retrans with
      probe_since := if zeroWindow self then now else self.incarnation.retrans.probe_since
      retransmissions := 0#u8
      r1_advised := false } } }

/-- The effect lemma of `Conn::count_put_off`. -/
theorem count_put_off_eq (self : conn.Conn B E) (now : U64) :
    output.Conn.count_put_off iR iM eR eM self now = ok (putOffCounted self now) := by
  unfold output.Conn.count_put_off putOffCounted putOffPersist
  rw [shut_eq, bind_ok, show zeroWindow { self with incarnation := { self.incarnation with
    retrans := { self.incarnation.retrans with retransmissions := 0#u8, r1_advised := false } } } = zeroWindow self from rfl]
  split_ifs <;>
    simp only [settle_eq, TcpLayerIdleOn.idle_on_eq, rearm_eq, bind_ok, uncurry_apply_pair]

end TcpEffect
