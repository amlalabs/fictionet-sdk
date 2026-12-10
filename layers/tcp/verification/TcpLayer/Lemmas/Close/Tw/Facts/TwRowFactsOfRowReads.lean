import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Tw.Facts.TimeWaitChallengeOfRowReads
import TcpLayer.Lemmas.Close.Tw.Stay
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.EcnStateOff
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopStart
open TcpLayerTopCloseTwStay TcpLayerTopCloseArrivalRoute
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeStatusSet
open TcpLayerTopHandshakeConnSpecs TcpLayerTopHandshakeConnOps
open TcpLayerTopTimersEmitSent TcpLayerTopTimersTickRto
open TcpLayerTopDataRfcRx (challengeCountSince)
open TcpLayerTopRowReads (RowReads)

set_option autoImplicit false

namespace TcpLayerTopCloseTwFacts

variable {cookieKey : Option TcpCookieKey}

open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

variable {M Bf Rn Rw Ow : Type}

/-- Build `TcpLayerTopCloseTwStay.TwRowFacts` directly from `HostTwFacts` on the
selected TIME-WAIT row. -/
theorem twRowFacts_of_hostTwFacts
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {b : Bl}
    (host : HostTwFacts mem s) :
    TwRowFacts mem laws config key cookieKey s l b where
  idle_off_probes := fun i row _ selected state _ => by
    obtain ⟨_, _, _, _, _, _, slot, _, _, _⟩ := selected.active
    exact (host i row slot).tw_probes state
  ecn_off_quiet := fun i row _ selected state off => by
    obtain ⟨_, _, _, _, _, _, slot, _, _, _⟩ := selected.active
    exact (host i row slot).ecn_off_quiet (by rw [state]; trivial) off

/-- Build `TcpLayerTopCloseTwStay.TwRowFacts` directly from `RowReads` on the
selected TIME-WAIT row. -/
theorem twRowFacts_of_rowReads
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {b : Bl}
    (reads : ∀ i row cs inc, ActiveRowInc mem laws s cs l i row inc → RowReads row inc) :
    TwRowFacts mem laws config key cookieKey s l b where
  idle_off_probes := fun i row _ selected state _ => by
    obtain ⟨cs, inc, _, _, _, _, active⟩ := selected.active
    exact (reads i row cs inc active).tw_probes_zero state
  ecn_off_quiet := fun i row _ selected state off => by
    obtain ⟨cs, inc, _, _, _, _, active⟩ := selected.active
    exact (reads i row cs inc active).ecn_off_quiet (by rw [state]; trivial) off

#print axioms twRowFacts_of_hostTwFacts
#print axioms twRowFacts_of_rowReads
end TcpLayerTopCloseTwFacts
