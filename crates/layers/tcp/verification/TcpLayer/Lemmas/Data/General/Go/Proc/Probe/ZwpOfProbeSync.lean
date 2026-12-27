import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopInv
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoProcAlive

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoProcProbe

/-! # The zero-window probe record of a processed arrival (`TcpLayerTopDataGeneralGoProcProbe`)

`ProbeSync row inc` ties the row's native probe marks to the log
(RFC 9293 section 3.8.6.1, MUST-37): `retrans.probe_seen` is set exactly
when an effective zero-window probe (`isEffProbe`: one octet at SND.UNA
while the effective window is zero) is on the log of the incarnation, and
the probes are marked answered only after one was seen. It is the body of
the carried row read `probe_sync`.

For a `.process` arrival with an ACK, followed by `cwndReduced` events only:

* `effProbeSent_proc`: the receive and its reaction send no probe;
* `probeSync_proc`: the record holds of the row the arrival leaves when the
  ACK stage kept `probe_seen` and either kept `probe_answered` or marked it
  answered after a probe was seen;
* `zwp_of_probeSync`: `alive_sync_proc`'s premise `hzwp`, from the old
  row's record, the ACK stage's zero-window answer (`zwp_acked`: a window
  that is zero after the ACK marks a seen probe answered) and the new row's
  effective window read against the log.
-/

/-- The native zero-window probe marks of `row` against the log of `inc`. -/
def ProbeSync {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state →
    (row.retrans.probe_seen = true ↔ effProbeSent inc.agreed inc.proto = true) ∧
    (row.probe_answered = conn.Answered.Yes → row.retrans.probe_seen = true)

variable {Bf Rn : Type}

/-- **`alive_sync_proc`'s `hzwp` from the probe record.** The old row's
record, the run keeping `probe_seen` or marking a seen probe answered
(`hans`), the ACK stage answering a seen probe when the window after it is
zero (`hzero`), and the row's window after the run read against the log
with the receive appended (`hwnd`: the effective window is zero exactly
when the row's is). -/
theorem zwp_of_probeSync {c c' : conn.Conn Bf Rn} {inc : Inc Msg} {x : Rx}
    (hold : ProbeSync c inc) (hft : HasFourTuple c.state)
    (hans : c'.probe_answered = c.probe_answered ∨
      (c'.probe_answered = .Yes ∧ c.retrans.probe_seen = true))
    (hzero : c'.send.window = 0#u64 → c.retrans.probe_seen = true →
      c'.probe_answered = .Yes)
    (hwnd : adoptedZero inc.agreed (inc.proto ++ [.received x]) = true ↔
      c'.send.window = 0#u64) :
    c'.state ≠ .TimeWait →
      ((c'.send.window = 0#u64 ∧ c'.probe_answered = .Yes) ↔
        (adoptedZero inc.agreed (inc.proto ++ [.received x]) &&
          effProbeSent inc.agreed inc.proto) = true) := by
  intro _
  obtain ⟨iff0, ans0⟩ := hold hft
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨w0, hy⟩
    refine ⟨hwnd.mpr w0, iff0.mp ?_⟩
    rcases hans with same | ⟨_, seen⟩
    · exact ans0 (same ▸ hy)
    · exact seen
  · rintro ⟨az, sent⟩
    have w0 := hwnd.mp az
    exact ⟨w0, hzero w0 (iff0.mpr sent)⟩

#print axioms zwp_of_probeSync

end TcpLayerTopDataGeneralGoProcProbe
