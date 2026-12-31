import TcpLayer.Lemmas.Handshake.Arrive.Base.CeRoute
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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Data.Arrive.Prep.TcpTopRelClockStepCore
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Take.Predicted
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTakeWithCe
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Lemmas.Flow.WithFlows
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Tcp.TransportNetwork

open Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataGeneralDefs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

/-! # The selected-row transport arrival, with the unicast fact

`arrive_selected_of_general_step_unicast` is
`TcpLayerTopDataPhase.arrive_selected_of_general_step` with one more fact
handed to the step: the datagram is not a broadcast or group arrival (the
group case is answered here before the step runs). Steps that read the RFC
dispatch (`Lookup.Dispatch` needs `discardsIngress = false`) need it. It
imports only the take route, not the Phase 2 receive proofs.
-/

namespace TcpLayerTopDataPhaseSelect

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The consumed result of a selected general take with the ingress facts available. -/
abbrev SelectedGeneralTake (deviceMtu : Aeneas.Std.U32)
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop :=
  ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective,
      let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      let t := r.clock l now
      let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)).localGroup) = false →
      syns_of dg = ok sy → TcpEffect.dgCe dg = ce →
      (if ce then base = s ∧ effective = now
       else TcpObsEq mem base (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
         effective = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock)) →
      TcpTopRel mem laws config key cookieKey deviceMtu base (l ++ prelude) h →
      r.clock (l ++ prelude) effective = t →
      TargetsRow mem base b at_ row hasFin →
      ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
        TcpTopRel mem laws config key cookieKey deviceMtu after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r (l ++ prelude) es t t

/-- A consumed general take yields a consumed public arrival on either native
transport route. The folded route preserves the general result's row
observations and the relation after its event suffix. -/
theorem arrive_selected_of_general_step_unicast_taken
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (target : TargetsRow mem s b at_ row hasFin)
    (step : SelectedGeneralTake deviceMtu (mem := mem) (laws := laws) (config := config) (key := key) (cookieKey := cookieKey)
      (at_ := at_) (row := row) (hasFin := hasFin) s l h now b)
    (route : TcpLayerArriveSynMtu.CeRoute mem s now b) :
    TcpLayerTopHandshakeSynSentDue.TakenArriveObl mem laws config key cookieKey deviceMtu s l h now b := by
  have selected := target
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addr, network, datagram, decode,
    syns, _, _, _, _⟩ := selected
  obtain ⟨src', dst', net', bytes', _, marked, input, addr', network', datagram',
    _, readCe, inputBytes, inputLocal, broadcast, _, pairNet, below, clockOnly, _⟩ :=
      TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
  rw [addr] at addr'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addr')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [datagram] at datagram'
  obtain rfl := Result.ok_injective datagram'
  by_cases group : input.facts.broadcastDestination = true
  · obtain ⟨eff, clock, effVal, _, _⟩ := TcpLayerStepClock.step_clock_spec mem s now
    have hostTime : ∀ event ∈ toHostLog l, ∀ time, event.time = some time →
        time ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      intro event member time recorded
      have before := rel.clock_inv.host_time_le event member time recorded
      rw [rel.clock_inv.clock_eq] at before
      exact Nat.le_trans before (Nat.le_max_right _ _)
    obtain ⟨seg, wire, _⟩ := TcpLayerCalls.decode_received_rfc_detailed net bytes (.Ok decoded) decode
    have received : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept seg) := by
      cases net <;> exact wire
    obtain ⟨_, reads, rows, notBefore, due⟩ := rel.witness
    exact (TcpLayerTopHandshakeArriveBase.arrive_transport_group_with now eff proto dg src dst net
      bytes input seg rel effVal hostTime (clockOnly s now eff group clock) group
      inputBytes inputLocal pairNet below received reads rows notBefore due).mono
        fun _ _ _ kept => kept.1
  have unicast := broadcast.symm.trans (Bool.eq_false_iff.mpr group)
  have done : ∀ {i ce after es}, TcpEffect.dgCe dg = ce →
      Tcp.take_with_ce mem s net bytes sy ce now = ok (.Row i, after) →
      TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ es) (h ++ [.below (.Upward (.Transport proto dg))]) →
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es →
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) →
      TcpLayerTopHandshakeSynSentDue.TakenArriveObl mem laws config key cookieKey deviceMtu s l h now
        (.Upward (.Transport proto dg)) := by
    intro i ce after es hce ht hrel hat htime
    have harr := TcpLayerArriveSynMtu.arrive_ready_of_ceRoute route addr network datagram syns hce ht
      unicast
    exact ⟨after, es, harr, hrel, hat, htime⟩
  cases marked
  case true =>
    have ce := readCe
    obtain ⟨i, after, es, take, post, atTime, onTime⟩ :=
      step proto dg src dst net bytes sy true s now rfl addr network datagram unicast syns ce
        ⟨rfl, rfl⟩ (by simpa only [↓reduceIte, List.append_nil] using rel)
        (by simp only [↓reduceIte, List.append_nil]) target
    exact done ce (by simpa only [TcpLayerTakeWithCe.take_with_ce_eq, ↓reduceIte] using take)
      (by simpa only [↓reduceIte, List.append_nil] using post) atTime
      (by simpa only [↓reduceIte, List.append_nil] using onTime)
  case false =>
    have ce := readCe
    obtain ⟨_, _, rows, notBefore, _⟩ := rel.witness
    obtain ⟨base, baseObs, fold⟩ := TcpLayerTopDataTakePredicted.take_route rows notBefore rel.host_queue
      net bytes sy now decoded decode
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let clockEvents : List (CallsEv Msg) := [.clockTick t]
    let effective := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
    obtain ⟨clockRel, clockAt, clockOnTime⟩ :=
      TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core now [] (by simp [tookBelow])
        (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
    have baseRel : TcpTopRel mem laws config key cookieKey deviceMtu base (l ++ clockEvents) h :=
      tcpTopRel_of_obsEq baseObs (by simpa only [List.append_nil, TcpLayerStepClock.stepped] using clockRel)
    have baseTarget : TargetsRow mem base (.Upward (.Transport proto dg)) at_ row hasFin := by
      have sameRows : (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s).rows = s.rows := by
        split <;> rfl
      have sameCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count base.rows =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by
        simpa only [sameRows] using baseObs.2.1
      have sameRow (j : Usize) : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row base.rows j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
        simpa only [sameRows] using baseObs.2.2 j
      obtain ⟨p, d, a, z, n, bs, decoded, sy', hb, haddr, hnet, hbytes,
        hdecode, hsyns, hign, hfind, hslot, hfin⟩ := target
      refine ⟨p, d, a, z, n, bs, decoded, sy', hb, haddr, hnet, hbytes,
        hdecode, hsyns, hign, ?_, ?_, hfin⟩
      · exact TcpLayerTopDataTake.find_for_congr mem s base n _ _ sameCount sameRow _ hfind
      · simpa only [SlotSome, sameCount, sameRow] using hslot
    have effectiveTime : effective.val = t := by
      change (TcpLayerStepClock.effNow s now).val = max (callTime now) (r.latest l)
      rw [TcpLayerStepClock.effNow_val, rel.clock_inv.clock_eq]
    have baseClock : r.clock (l ++ clockEvents) effective = t := by
      have latestClock : r.latest (l ++ clockEvents) = t :=
        TcpLayerTopDataKept.latest_snoc_at
          (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now) rfl
      change max (callTime effective) (r.latest (l ++ clockEvents)) = t
      rw [latestClock]
      exact Nat.max_eq_right (effectiveTime ▸ TcpLayerStepClock.callTime_le effective)
    obtain ⟨i, after, es, take, post, atTime, onTime⟩ :=
      step proto dg src dst net bytes sy false base effective
        rfl addr network datagram unicast syns ce ⟨baseObs, rfl⟩ baseRel baseClock baseTarget
    obtain ⟨folded, takeFolded, obs⟩ := fold (.Row i) after take
    refine done (es := clockEvents ++ es) ce
      (by simpa only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true, ↓reduceIte] using takeFolded)
      (by simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
        TcpLayerTopInv.TcpTopInv.with_flows (tcpTopRel_of_obsEq obs post) folded.flows) ?_ ?_
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact clockAt event inClock at' time
      · exact atTime event inStep at' time
    · intro recover
      simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
        onTime (clockOnTime recover)

theorem arrive_selected_of_general_step_unicast
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (target : TargetsRow mem s b at_ row hasFin)
    (step : SelectedGeneralTake deviceMtu (mem := mem) (laws := laws) (config := config) (key := key) (cookieKey := cookieKey)
      (at_ := at_) (row := row) (hasFin := hasFin) s l h now b)
    (route : TcpLayerArriveSynMtu.CeRoute mem s now b) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b :=
  (arrive_selected_of_general_step_unicast_taken rel target step route).toArriveObl

#print axioms arrive_selected_of_general_step_unicast

end TcpLayerTopDataPhaseSelect
