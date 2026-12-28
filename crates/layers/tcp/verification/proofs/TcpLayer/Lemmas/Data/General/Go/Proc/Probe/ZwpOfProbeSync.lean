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

`ProbeSync row inc` (`TcpLayer.Lemmas.Row.Reads.ProbeSync`, the row read
`probe_sync`) ties the row's native probe marks to the log.

* `zwp_of_probeSync`: `alive_sync_proc`'s premise `hzwp`, from the old
  row's record, the ACK stage's zero-window answer (`zwp_acked`: a window
  that is zero after the ACK marks a seen probe answered) and the new row's
  effective window read against the log.
-/

variable {Bf Rn : Type}

/-- **`alive_sync_proc`'s `hzwp` from the probe record.** The old row's
record, an answer after the run that was set before it or follows a seen probe
(`hans`; the ACK may also clear both when it opens the window), the ACK stage answering a seen probe when the window after it is
zero (`hzero`), and the row's window after the run read against the log with the
receive appended (`hwnd`: the effective window is zero exactly when the
row's is). -/
theorem zwp_of_probeSync {c c' : conn.Conn Bf Rn} {inc : Inc Msg} {x : Rx}
    (hold : ProbeSync c inc) (hft : HasFourTuple c.state) (hlive : c.state ≠ .TimeWait)
    (hans : c'.probe_answered = .Yes → c.probe_answered = .Yes ∨ c.retrans.probe_seen = true)
    (hzero : c'.send.window = 0#u64 → c.retrans.probe_seen = true →
      c'.probe_answered = .Yes)
    (hwnd : adoptedZero inc.agreed (inc.proto ++ [.received x]) = true ↔
      c'.send.window = 0#u64) :
    c'.state ≠ .TimeWait →
      ((c'.send.window = 0#u64 ∧ c'.probe_answered = .Yes) ↔
        (adoptedZero inc.agreed (inc.proto ++ [.received x]) &&
          effProbeSent inc.agreed inc.proto) = true) := by
  intro _
  obtain ⟨iff0, ans0⟩ := hold hft hlive
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨w0, hy⟩
    refine ⟨hwnd.mpr w0, iff0.mp ?_⟩
    rcases hans hy with yes | seen
    · exact ans0 yes
    · exact seen
  · rintro ⟨az, sent⟩
    have w0 := hwnd.mp az
    exact ⟨w0, hzero w0 (iff0.mpr sent)⟩

#print axioms zwp_of_probeSync

end TcpLayerTopDataGeneralGoProcProbe
