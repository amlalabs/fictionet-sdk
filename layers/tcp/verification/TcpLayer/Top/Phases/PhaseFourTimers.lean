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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Data.Recv.CallReceive
import TcpLayer.Lemmas.Data.Send.CallSend
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Phases.PrepareStep
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Wake.Step.WakeStep
import TcpLayer.Step.Close.Arrival.Route.PhaseThreeClose
import TcpLayer.Step.Handshake.StatusSet.Set
import TcpLayer.Step.Handshake.StatusSet.Status
import TcpLayer.Step.Timers.Burst.Host.ProgressStepOfOffers
import TcpLayer.Top.Assembly.TcpMeetsRfcOfPhases
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopStart TcpLayerTopAssembly

set_option autoImplicit false

namespace TcpLayerTopPhases

variable {cookieKey : Option TcpCookieKey}

section Phases

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Transport arrivals of the handshake phase. -/
def HandshakeTransport (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) : Prop :=
  ∀ {s l h} (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8)),
    TcpTopRel mem laws config key cookieKey s l h →
    IsPhase1Arrival mem s (.Upward (.Transport proto dg)) →
    ArriveObl mem laws config key cookieKey s l h now (.Upward (.Transport proto dg))

/-- The `OpenActive` call. -/
def OpenActive (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) : Prop :=
  ∀ {s l h} (now : U64) (row : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data : Slice U8),
    TcpTopRel mem laws config key cookieKey s l h →
    CallObl mem laws config key cookieKey s l h now (.OpenActive row la lp ra rp, data)

/-- The `OpenPassive` call. -/
def OpenPassive (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) : Prop :=
  ∀ {s l h} (now : U64) (row : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (data : Slice U8),
    TcpTopRel mem laws config key cookieKey s l h →
    CallObl mem laws config key cookieKey s l h now (.OpenPassive row lp bound, data)

/-- Phase 1 from its ICMP arrivals, its transport arrivals and the two open
calls. `ProbeDue`, `Status` and `Set` come from their checked producers. -/
theorem phase_one_handshake
    (icmpArrive : IcmpArrive mem laws config key cookieKey)
    (handshakeTransport : HandshakeTransport mem laws config key cookieKey)
    (openActive : OpenActive mem laws config key cookieKey)
    (openPassive : OpenPassive mem laws config key cookieKey)
    [noCookie : NoCookieKey cookieKey] :
    Phase1Handshake mem laws config key cookieKey where
  arrive_handshake := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (fun {_ _ _} now b rel phase => by
    cases b with
    | ProbeDue p notice => exact TcpLayerTopHandshakeRowSpecs.arrive_probe_due now p notice rel
    | Upward up =>
      cases up with
      | Error p e => exact icmpArrive now p e rel
      | Transport proto dg => exact handshakeTransport now proto dg rel phase
  call_open_active := openActive
  call_open_passive := openPassive
  call_status := fun now nm data rel =>
    TcpLayerTopHandshakeStatusSet.call_status_impl now nm data rel
  call_set := fun now nm setting data rel =>
    TcpLayerTopHandshakeStatusSet.call_set_impl now nm setting data rel)

/-- Phase 2 from its arrivals. `Send` and `Receive` come from their checked
producers. -/
theorem phase_two_data (dataArrive : DataArrive mem laws config key cookieKey) :
    Phase2Data mem laws config key cookieKey where
  arrive_data := dataArrive
  call_send := TcpLayerTopDataSend.call_send
  call_receive := TcpLayerTopDataRecv.call_receive

/-! ## Phase 3 -/

/-- The receive continuations of every close-phase arrival. -/
def CloseInputs (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) : Prop :=
  ∀ {s l h} (now : U64) (b : Bl),
    TcpTopRel mem laws config key cookieKey s l h →
    IsPhase3Arrival mem s b →
    TcpLayerTopCloseArrivalRoute.CloseArrivalInputs mem laws config key cookieKey s l h now b

/-- Phase 3 from its receive continuations. -/
theorem phase_three_close (closeInputs : CloseInputs mem laws config key cookieKey) :
    Phase3Close mem laws config key cookieKey :=
  TcpLayerTopCloseArrivalRoute.phase_three_close closeInputs

/-- Phase 4 from `Layer.prepare`. `unblocked` and `wake` come from their
checked producers; `progress` uses the relation half of `prepare`. -/
theorem phase_four_timers (prepare : PrepareStep mem laws config key cookieKey)
    [noCookie : NoCookieKey cookieKey] :
    Phase4Timers mem laws config key cookieKey where
  prepare_step := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (prepare
  unblocked_step := TcpLayerTopTimersDeferred.unblocked_step
  wake_step := TcpLayerTopTimersWakeStep.wake_step
  progress_step :=
    TcpLayerTopTimersProgressWrap.progress_step_of_prepare_step mem laws config key
      (fun now rel => by
        obtain ⟨o, s', es, run, kept, _⟩ := prepare now rel
        exact ⟨o, s', es, run, kept⟩))

end Phases

#print axioms phase_one_handshake
#print axioms phase_two_data
#print axioms phase_three_close
#print axioms phase_four_timers

end TcpLayerTopPhases
