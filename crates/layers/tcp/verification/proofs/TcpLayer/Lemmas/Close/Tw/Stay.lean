import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Arrive.TimeWait.SlotWfTwStay
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 3 (close): the `time_wait_stay` field of `CloseArrivalInputs`

A segment that leaves a TIME-WAIT row in TIME-WAIT (`TwStayRel`) needs the four
facts of `TwStayOpen`. Two come from the stay summary and the row's invariant:

* `ce_ignored`: `arrive_open_general_with` sets ECN-Echo only for CE on a
  segment it accepts (RFC 3168 section 6.1.3), so a CE mark the log does not
  honor leaves ECN-Echo as the row had it, and `ecn_sync` gives that value in
  the log. A processed CWR on a row without ECN clears the log's ECN-Echo but
  not the row's, so that case needs the row to owe none.
* `zero_window_ack`: every processed segment outside the window owes an ACK
  (RFC 9293 section 3.10.7.4), zero-length ones included.

The other two are facts about the row before the arrival that no invariant
clause carries yet; `time_wait_stay` takes them as `TwRowFacts`:

* a row whose idle state is Off has no unanswered keep-alive probes
  (`heard` returns early on such a row, while the log's count drops to zero);
* a row without ECN owes no ECN-Echo.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveTwClassify TcpLayerTopCloseArriveTimeWait
open TcpLayerTopCloseArrivalRoute

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseTwStay

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The row facts `TwStayOpen` needs that the invariant does not carry yet, for every
selected TIME-WAIT row and its history. -/
structure TwRowFacts
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (b : Bl) : Prop where
  idle_off_probes : ∀ i row hasFin, SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row hasFin →
    row.state = .TimeWait → row.idle = conn.Idle.Off → row.probes_unanswered = 0#u8
  ecn_off_quiet : ∀ i row hasFin, SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row hasFin →
    row.state = .TimeWait → row.agreed.ecn = conn.Ecn.Off → row.ecn.ece_owed = false

variable {M Bf Rn Rw Ow : Type}

/-- A CE mark the log does not honor turns no ECN-Echo on: the row's ECN-Echo after
the arrival is its old one, which `ecn_sync` ties to the log, unless a processed CWR
cleared it. -/
theorem ce_ignored_of_stay
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row after : conn.Conn Bf Rn} {inc : Inc Msg} {clock : U64} {rx : Rx}
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (state : row.state = .TimeWait)
    (stay : TwStayRel deviceMtu row after clock inc rx)
    (quiet : row.agreed.ecn = conn.Ecn.Off → row.ecn.ece_owed = false) :
    rx.d.ceHonored = false → after.ecn.ece_owed = true → eceOn (inc.proto ++ [.received rx]) = true := by
  intro unmarked echo
  have four : HasFourTuple row.state := by rw [state]; trivial
  have sync := (active.2.2.2.ecn_sync four).2.2.2.1
  rw [TcpLayerTopCloseArriveTwRfc.eceOn_snoc_received, unmarked]
  rcases stay.ecn_ece with ⟨marked, -⟩ | ⟨-, -, -, -, cleared⟩ | ⟨-, notCleared, same⟩
  · rw [unmarked] at marked; cases marked
  · rw [cleared] at echo; cases echo
  · have old : row.ecn.ece_owed = true := same ▸ echo
    have cwr : (rx.seg.header.flags.cwr && rx.d.action == .process) = false := by
      cases hc : rx.seg.header.flags.cwr <;> cases ha : (rx.d.action == .process) <;> try rfl
      exfalso
      have process : rx.d.action = .process := beq_iff_eq.mp ha
      cases hecn : row.agreed.ecn
      · rw [quiet hecn] at old; cases old
      · exact notCleared ⟨process, hc, hecn⟩
    simp only [Bool.false_eq_true, ↓reduceIte, cwr]
    have on : row.agreed.ecn = .On := by
      cases enabled : row.agreed.ecn with
      | Off => rw [quiet enabled] at old; cases old
      | On => rfl
    exact (sync (.inl on)).mpr old

/-- The `time_wait_stay` field of `CloseArrivalInputs`, from the stay summary, the row's
invariant and the two row facts. -/
theorem time_wait_stay
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {now : U64} {b : Bl}
    (facts : TwRowFacts mem laws config key cookieKey deviceMtu s l b) :
    ∀ i row hasFin, SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row hasFin →
      row.state = .TimeWait → ¬ TimeWaitArrivalDue s row now →
      ∀ cs inc (after : conn.Conn Bf Rn) (rx : Rx) (clock : U64),
        ActiveRowInc deviceMtu mem laws s cs l i row inc → TwStayRel deviceMtu row after clock inc rx →
          TwStayOpen row after inc rx := by
  intro i row hasFin selected state _ cs inc after rx clock active stay
  have quiet := facts.ecn_off_quiet i row hasFin selected state
  exact
    { probes_idle_off := fun _ off => facts.idle_off_probes i row hasFin selected state off
      ce_ignored := fun unmarked _ echo => ce_ignored_of_stay active state stay quiet unmarked echo
      zero_window_ack := fun process outside _ => stay.ack_owed_outside process outside
      ece_ecn_off := fun _ off => quiet off }

end TcpLayerTopCloseTwStay

#print axioms TcpLayerTopCloseTwStay.time_wait_stay
