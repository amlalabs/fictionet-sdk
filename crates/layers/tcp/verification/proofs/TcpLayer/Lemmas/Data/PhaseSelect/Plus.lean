import TcpLayer.Lemmas.Handshake.Arrive.Base.CeRoute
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
import TcpLayer.Lemmas.Data.PhaseSelect
import TcpLayer.Lemmas.Data.Take.Predicted
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Host.Specs.StepHostNonConnEventWith
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ObserveListenerIgnoredSegmentWith
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Lemmas.Flow.WithFlows
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Tcp.TransportNetwork

open Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataGeneralDefs TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

/-! # The selected-row transport arrival over the carried relation

`arrive_selected_of_general_step_unicast_plus` is
`TcpLayerTopDataPhaseSelect.arrive_selected_of_general_step_unicast` with the carried
relation `TcpTopInvPlus` in place of `TcpTopRel`: the step receives the carried relation
of the state it starts from (the host itself, or the host after the clock tick read
through `TcpObsEq`), so a step can read the row records of its witness. The rows do not
change before the step, so the records do not either.

`arrive_selected_of_general_step_unicast_records` is the same arrival at a named witness
`cs` (`ArriveOblRecords`): the step receives the reads, rows and timer invariants of the
state it starts from at that same witness (the clock tick keeps the witness), the
records of `s` carried to that state, and gives the records step from it.
-/

namespace TcpLayerTopDataPhaseSelectPlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Array U8 32#usize}

/-- The carried relation of the state a general step starts from: the host itself
(`ce`), or the host after the clock tick, read through `TcpObsEq`. -/
theorem tcpTopInvPlus_prelude {s base : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now effective : U64} {ce : Bool}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hbase : if ce then base = s ∧ effective = now
      else TcpObsEq mem base (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
        effective = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock)) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu base
      (l ++ (if ce then [] else [.clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)]))
      h := by
  cases ce with
  | true =>
    simp only [↓reduceIte] at hbase
    obtain ⟨rfl, -⟩ := hbase
    simpa only [↓reduceIte, List.append_nil] using H
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hbase ⊢
    obtain ⟨obs, -⟩ := hbase
    obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
    obtain ⟨clockRel, -, -, clockReads, clockRows, clockNb, clockDue⟩ :=
      TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with now [] (by simp [tookBelow])
        (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) H.toRel reads rows notBefore due
    have clockRel' := clockRel
    rw [List.append_nil] at clockRel'
    have sameRows : (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s).rows = s.rows := by
      split <;> rfl
    obtain ⟨baseRel, baseRows, baseNb, baseDue⟩ :=
      TcpLayerTopRowsInvPlusSteps.tcpTopRel_of_obsEq_with_records_plus obs clockRel' clockReads
        ⟨clockRows, recordsInv_of_rows_eq records sameRows⟩ clockNb clockDue
    exact ⟨baseRel.kept, baseRel.clock_inv, baseRel.host_queue,
      ⟨cs, clockReads, baseRows, baseNb, baseDue⟩, baseRel.only_logged, baseRel.opened⟩

/-- **The carried selected-row arrival.** `arrive_selected_of_general_step_unicast` whose
step receives the carried relation of the state it starts from. -/
theorem arrive_selected_of_general_step_unicast_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (target : TargetsRow mem s b at_ row hasFin)
    (step : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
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
      TcpTopInvPlus mem laws config key cookieKey deviceMtu base (l ++ prelude) h →
      r.clock (l ++ prelude) effective = t →
      TargetsRow mem base b at_ row hasFin →
      ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
        TcpTopRel mem laws config key cookieKey deviceMtu after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r (l ++ prelude) es t t)
    (route : TcpLayerArriveSynMtu.CeRoute mem s now b) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b :=
  TcpLayerTopDataPhaseSelect.arrive_selected_of_general_step_unicast H.toRel target
    (fun proto dg src dst net bytes sy ce base effective hb addresses network datagram unicast
      syns hce hbase _ clock baseTarget =>
    step proto dg src dst net bytes sy ce base effective hb addresses network datagram unicast
      syns hce hbase (tcpTopInvPlus_prelude H hbase) clock baseTarget)
    route

/-- **The selected-row arrival at a named witness.**
`TcpLayerTopDataPhaseSelect.arrive_selected_of_general_step_unicast` with the obligation
at the witness `cs` of `s` (`ArriveOblRecords`): the step receives the reads, rows and
timer invariants of the state it starts from at `cs` (after the clock tick, read through
`TcpObsEq`, the same witness), the records of `s` carried to that state (its rows are
`s`'s), and gives the records step from it. -/
theorem arrive_selected_of_general_step_unicast_frame
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    {Frame : Tcp M Bf Rn Rw Ow → Prop}
    (sameFrame : ∀ after, after.rows = s.rows → Frame after)
    (readFrame : ∀ actual observed, (∀ j,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row actual.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row observed.rows j) →
      Frame observed → Frame actual)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (due : DueInv deviceMtu mem laws s cs l)
    (target : TargetsRow mem s b at_ row hasFin)
    (step : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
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
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ prelude)) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu base cs (l ++ prelude) →
      NotBeforeInv deviceMtu mem laws base cs (l ++ prelude) → DueInv deviceMtu mem laws base cs (l ++ prelude) →
      (RecordsInv deviceMtu laws s cs → RecordsInv deviceMtu laws base cs) →
      r.clock (l ++ prelude) effective = t →
      TargetsRow mem base b at_ row hasFin →
      ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
        TcpTopRel mem laws config key cookieKey deviceMtu after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r (l ++ prelude) es t t ∧
        RecordsStep mem laws config key cookieKey deviceMtu base cs after ((l ++ prelude) ++ es) ∧
        Frame after)
    (route : TcpLayerArriveSynMtu.CeRoute mem s now b) :
    TcpLayerTopArriveOver.TakenOver mem config key cookieKey deviceMtu
      (fun next after crossed => (TcpTopRel mem laws config key cookieKey deviceMtu next after crossed ∧
        RecordsStep mem laws config key cookieKey deviceMtu s cs next after) ∧ Frame next) s l h now b := by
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
    have arrived := clockOnly s now eff group clock
    obtain ⟨actual, es, run, kept, atTime, onTime⟩ :=
      TcpLayerTopRowsInvPlusArrive.arrive_transport_group_records now eff proto dg src dst net
        bytes input seg rel effVal hostTime arrived group inputBytes inputLocal pairNet below received
        reads rows notBefore due
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (run.symm.trans arrived))
    exact ⟨_, es, run, ⟨kept, sameFrame _ rfl⟩, atTime, onTime⟩
  have unicast := broadcast.symm.trans (Bool.eq_false_iff.mpr group)
  have done : ∀ {i ce after es}, TcpEffect.dgCe dg = ce →
      Tcp.take_with_ce mem s net bytes sy ce now = ok (.Row i, after) →
      TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ es) (h ++ [.below (.Upward (.Transport proto dg))]) →
      RecordsStep mem laws config key cookieKey deviceMtu s cs after (l ++ es) →
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es →
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) →
      Frame after →
      TcpLayerTopArriveOver.TakenOver mem config key cookieKey deviceMtu
        (fun next after crossed => (TcpTopRel mem laws config key cookieKey deviceMtu next after crossed ∧
          RecordsStep mem laws config key cookieKey deviceMtu s cs next after) ∧ Frame next)
        s l h now (.Upward (.Transport proto dg)) := by
    intro i ce after es hce ht hrel hstep hat htime frame
    have harr := TcpLayerArriveSynMtu.arrive_ready_of_ceRoute route
      addr network datagram syns hce ht unicast
    exact ⟨after, es, harr, ⟨⟨hrel, hstep⟩, frame⟩, hat, htime⟩
  cases marked
  case true =>
    have ce := readCe
    obtain ⟨i, after, es, take, post, atTime, onTime, records, frame⟩ :=
      step proto dg src dst net bytes sy true s now rfl addr network datagram unicast syns ce
        ⟨rfl, rfl⟩ (by simpa only [↓reduceIte, List.append_nil] using rel)
        (by simpa only [↓reduceIte, List.append_nil] using reads)
        (by simpa only [↓reduceIte, List.append_nil] using rows)
        (by simpa only [↓reduceIte, List.append_nil] using notBefore)
        (by simpa only [↓reduceIte, List.append_nil] using due) id
        (by simp only [↓reduceIte, List.append_nil]) target
    exact done ce (by simpa only [TcpLayerTakeWithCe.take_with_ce_eq, ↓reduceIte] using take)
      (by simpa only [↓reduceIte, List.append_nil] using post)
      (by simpa only [↓reduceIte, List.append_nil] using records) atTime
      (by simpa only [↓reduceIte, List.append_nil] using onTime) frame
  case false =>
    have ce := readCe
    obtain ⟨base, baseObs, fold⟩ := TcpLayerTopDataTakePredicted.take_route rows notBefore rel.host_queue
      net bytes sy now decoded decode
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let clockEvents : List (CallsEv Msg) := [.clockTick t]
    let effective := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
    obtain ⟨clockRel, clockAt, clockOnTime, clockReads, clockRows, clockNb, clockDue⟩ :=
      TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with now [] (by simp [tookBelow])
        (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel reads rows notBefore due
    have clockRel' := clockRel
    rw [List.append_nil] at clockRel'
    obtain ⟨baseRel, baseRows, baseNb, baseDue⟩ :=
      TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq_with_records baseObs clockRel' clockReads
        clockRows clockNb clockDue
    have sameRows : (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s).rows = s.rows := by
      split <;> rfl
    have baseRecords : RecordsInv deviceMtu laws s cs → RecordsInv deviceMtu laws base cs := fun records =>
      recordsInv_of_rows (recordsInv_of_rows_eq records sameRows) baseObs.2.1 baseObs.2.2
    have baseTarget : TargetsRow mem base (.Upward (.Transport proto dg)) at_ row hasFin := by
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
    obtain ⟨i, after, es, take, post, atTime, onTime, records, frame⟩ :=
      step proto dg src dst net bytes sy false base effective
        rfl addr network datagram unicast syns ce ⟨baseObs, rfl⟩ baseRel clockReads baseRows
        baseNb baseDue baseRecords baseClock baseTarget
    obtain ⟨folded, takeFolded, obs⟩ := fold (.Row i) after take
    obtain ⟨cs', reads', rows', notBefore', due', carry⟩ := records
    obtain ⟨foldedRel, foldedRows, foldedNb, foldedDue⟩ :=
      TcpLayerTopInv.relRecords_of_flows (a := folded)
        (TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq_with_records obs post reads' rows' notBefore'
        due')
    refine done (es := clockEvents ++ es) ce
      (by simpa only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true, ↓reduceIte] using takeFolded)
      (by simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
        foldedRel) ?_ ?_ ?_ (readFrame folded after obs.2.2 frame)
    · refine ⟨cs', ?_, ?_, ?_, ?_, fun hold =>
        recordsInv_of_rows (carry (baseRecords hold)) obs.2.1 obs.2.2⟩
      · simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
          reads'
      · simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
          foldedRows
      · simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
          foldedNb
      · simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
          foldedDue
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact clockAt event inClock at' time
      · exact atTime event inStep at' time
    · intro recover
      simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
        onTime (clockOnTime recover)

end

#print axioms tcpTopInvPlus_prelude
#print axioms arrive_selected_of_general_step_unicast_plus
#print axioms arrive_selected_of_general_step_unicast_frame

end TcpLayerTopDataPhaseSelectPlus

/-! ## Taken arrivals over the carried relation

`TakenArriveOblPlus` (the taken branch of `ArriveOblPlus`) and its selected-row producer,
here below the `SYN-SENT` arrival modules so the `<SYN,ACK>` leaves can conclude it. -/

namespace TcpLayerTopRowsInvPlusArriveSynSent

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Aeneas.Std.Array U8 32#usize}

open TcpProtoSpec.Lookup
open TcpLayerTopHandshakeArriveBase (netOf received_swap)

/-- A taken arrival (`Or.inl` of `ArriveOblPlus`) carrying `TcpTopInvPlus`. -/
def TakenArriveOblPlus (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Aeneas.Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop :=
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  ∃ s' es, Tcp.arrive_ready mem s now b = ok (.Done, s') ∧
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [.below b]) ∧
    r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)

/-- Any `TakenArriveOblPlus` yields `ArriveOblPlus` via its taken branch. -/
theorem arriveOblPlus_of_takenArriveOblPlus {s : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (ht : TakenArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b) :
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b := by
  obtain ⟨s', es, harr, H', hat, hot⟩ := ht
  exact ⟨.Done, s', harr, trivial,
    Or.inl ⟨es, H', hat, hot, (fun hc => by cases hc), (fun _ hc => by cases hc)⟩⟩

/-- Selected-row unicast arrival producing `TakenArriveOblPlus` directly from a
general `RecordsStep` on the selected row (handling both `ce = true` and the
folded `ce = false` clock-tick path). -/
theorem arrive_selected_of_general_step_unicast_taken_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (target : TargetsRow mem s b at_ row hasFin)
    (step : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective cs,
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
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ prelude)) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu base cs (l ++ prelude) →
      NotBeforeInv deviceMtu mem laws base cs (l ++ prelude) → DueInv deviceMtu mem laws base cs (l ++ prelude) →
      RecordsInv deviceMtu laws base cs →
      r.clock (l ++ prelude) effective = t →
      TargetsRow mem base b at_ row hasFin →
      ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
        TcpTopRel mem laws config key cookieKey deviceMtu after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r (l ++ prelude) es t t ∧
        RecordsStep mem laws config key cookieKey deviceMtu base cs after ((l ++ prelude) ++ es))
    (route : TcpLayerArriveSynMtu.CeRoute mem s now b) :
    TakenArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  have rel := H.toRel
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
    let arriving : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, seg⟩
    let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
    let event : HostEv Msg := .ignored t arriving
    have accepted : arriving.Accepted :=
      ⟨TcpLayerTopHandshakeArriveBase.netSwap (netOf net), pairNet _ _,
        by rw [inputBytes]; exact received_swap _ _ _ received⟩
    obtain ⟨nextRel, timing, onTime, hreads', hrows', hnb', hdue'⟩ :=
      TcpLayerTopHandshakeHostSpecs.step_host_non_conn_event_with
      (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff event rel effVal hostTime
      (fun _ _ hc => by simp [event] at hc) rfl rfl
      (fun _ cs0 _ => HostForm.evOk_ignored_group (mmsS := (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsSAtOpen) cs0 (toHostLog l) t arriving inputLocal accepted group)
      (fun _ _ _ hc => by simp [event] at hc)
      (by simp [event, arriving, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, below])
      (by simp [event, CallsEv.above, HostEv.above, tookAbove, answer])
      (by simp [event, CallsEv.up, HostEv.up, ups, answer])
      (by simp [event, CallsEv.down, HostEv.down, downs, answer])
      reads rows notBefore due
    have hPlus' : TcpTopInvPlus mem laws config key cookieKey deviceMtu { s with clock := eff } (l ++ [.host event])
        (h ++ [.below (.Upward (.Transport proto dg))]) := by
      have nextRel' : TcpTopRel mem laws config key cookieKey deviceMtu { s with clock := eff } (l ++ [.host event])
          (h ++ [.below (.Upward (.Transport proto dg))]) := by
        simpa only [answer, List.append_nil] using nextRel
      exact ⟨nextRel'.kept, nextRel'.clock_inv, nextRel'.host_queue,
        ⟨cs, hreads', ⟨hrows', recordsInv_of_rows_eq records rfl⟩, hnb', hdue'⟩,
        nextRel'.only_logged, nextRel'.opened⟩
    exact ⟨{ s with clock := eff }, [.host event], clockOnly s now eff group clock, hPlus', timing, onTime⟩
  have unicast := broadcast.symm.trans (Bool.eq_false_iff.mpr group)
  cases marked
  case true =>
    have ce := readCe
    obtain ⟨i, after, es, take, post, atTime, onTime, recStep⟩ :=
      step proto dg src dst net bytes sy true s now cs rfl addr network datagram unicast syns ce
        ⟨rfl, rfl⟩ (by simpa only [↓reduceIte, List.append_nil] using rel)
        (by simpa only [↓reduceIte, List.append_nil] using reads)
        (by simpa only [↓reduceIte, List.append_nil] using rows)
        (by simpa only [↓reduceIte, List.append_nil] using notBefore)
        (by simpa only [↓reduceIte, List.append_nil] using due) records
        (by simp only [↓reduceIte, List.append_nil]) target
    have harr := TcpLayerArriveSynMtu.arrive_ready_of_ceRoute route
      addr network datagram syns ce
      (by simpa only [TcpLayerTakeWithCe.take_with_ce_eq, ↓reduceIte] using take) unicast
    exact ⟨after, es, harr,
      TcpTopInvPlus.of_step (by simpa only [↓reduceIte, List.append_nil] using post)
        (by simpa only [↓reduceIte, List.append_nil] using recStep) records,
      atTime, by simpa only [↓reduceIte, List.append_nil] using onTime⟩
  case false =>
    have ce := readCe
    obtain ⟨base, baseObs, fold⟩ := TcpLayerTopDataTakePredicted.take_route rows notBefore rel.host_queue
      net bytes sy now decoded decode
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let clockEvents : List (CallsEv Msg) := [.clockTick t]
    let effective := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
    obtain ⟨clockRel, clockAt, clockOnTime, clockReads, clockRows, clockNb, clockDue⟩ :=
      TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with now [] (by simp [tookBelow])
        (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel reads rows notBefore due
    have clockRel' := clockRel
    rw [List.append_nil] at clockRel'
    obtain ⟨baseRel, baseRows, baseNb, baseDue⟩ :=
      TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq_with_records baseObs clockRel' clockReads
        clockRows clockNb clockDue
    have sameRows : (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s).rows = s.rows := by
      split <;> rfl
    have baseRecords : RecordsInv deviceMtu laws base cs :=
      recordsInv_of_rows (recordsInv_of_rows_eq records sameRows) baseObs.2.1 baseObs.2.2
    have baseTarget : TargetsRow mem base (.Upward (.Transport proto dg)) at_ row hasFin := by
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
    obtain ⟨i, after, es, take, post, atTime, onTime, recStep⟩ :=
      step proto dg src dst net bytes sy false base effective cs
        rfl addr network datagram unicast syns ce ⟨baseObs, rfl⟩ baseRel clockReads baseRows
        baseNb baseDue baseRecords baseClock baseTarget
    obtain ⟨folded, takeFolded, obs⟩ := fold (.Row i) after take
    obtain ⟨cs', reads', rows', notBefore', due', carry⟩ := recStep
    obtain ⟨foldedRel, foldedRows, foldedNb, foldedDue⟩ :=
      TcpLayerTopInv.relRecords_of_flows (a := folded)
        (TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq_with_records obs post reads' rows' notBefore'
        due')
    have harr := TcpLayerArriveSynMtu.arrive_ready_of_ceRoute route
      addr network datagram syns ce
      (by simpa only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true, ↓reduceIte] using takeFolded) unicast
    have foldedPlus : TcpTopInvPlus mem laws config key cookieKey deviceMtu folded (l ++ (clockEvents ++ es))
        (h ++ [.below (.Upward (.Transport proto dg))]) := by
      refine ⟨?_, ?_, ?_, ⟨cs', ?_, ⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
      · simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
          foldedRel.kept
      · simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
          foldedRel.clock_inv
      · simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
          foldedRel.host_queue
      · simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
          reads'
      · simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
          foldedRows
      · exact recordsInv_of_rows (carry baseRecords) obs.2.1 obs.2.2
      · simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
          foldedNb
      · simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
          foldedDue
      · simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
          foldedRel.only_logged
      · simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
          foldedRel.opened
    refine ⟨folded, clockEvents ++ es, harr, foldedPlus, ?_, ?_⟩
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact clockAt event inClock at' time
      · exact atTime event inStep at' time
    · intro recover
      simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
        onTime (clockOnTime recover)


/-- `take_general` steps the host clock first, so it runs the same from the host
already stepped to the arrival's clock. -/
theorem take_general_of_stepped (s : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (ce : Bool)
    (now : U64) :
    Tcp.take_general mem s net bytes sy ce now =
      Tcp.take_general mem (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) net bytes sy ce
        (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) := by
  have step := TcpLayerTakeGeneral.take_general_step mem s net bytes sy ce now
  rw [← TcpLayerStepClock.stepped_eq] at step
  exact step

/-- A general step that always starts from the host stepped to the arrival's clock
(a `clockTick` prelude for both `ce` values) gives the general step
`arrive_selected_of_general_step_unicast_taken_plus` takes: for `ce = true` the
`clockTick` goes first in the step's own events. -/
theorem general_step_of_ticked
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (stepT : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective cs,
      let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      let t := r.clock l now
      let prelude : List (CallsEv Msg) := [.clockTick t]
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)).localGroup) = false →
      syns_of dg = ok sy → TcpEffect.dgCe dg = ce →
      (TcpObsEq mem base (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
         effective = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock)) →
      TcpTopRel mem laws config key cookieKey deviceMtu base (l ++ prelude) h →
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ prelude)) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu base cs (l ++ prelude) →
      NotBeforeInv deviceMtu mem laws base cs (l ++ prelude) → DueInv deviceMtu mem laws base cs (l ++ prelude) →
      RecordsInv deviceMtu laws base cs →
      r.clock (l ++ prelude) effective = t →
      TargetsRow mem base b at_ row hasFin →
      ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
        TcpTopRel mem laws config key cookieKey deviceMtu after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r (l ++ prelude) es t t ∧
        RecordsStep mem laws config key cookieKey deviceMtu base cs after ((l ++ prelude) ++ es)) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective cs,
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
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ prelude)) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu base cs (l ++ prelude) →
      NotBeforeInv deviceMtu mem laws base cs (l ++ prelude) → DueInv deviceMtu mem laws base cs (l ++ prelude) →
      RecordsInv deviceMtu laws base cs →
      r.clock (l ++ prelude) effective = t →
      TargetsRow mem base b at_ row hasFin →
      ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
        TcpTopRel mem laws config key cookieKey deviceMtu after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r (l ++ prelude) es t t ∧
        RecordsStep mem laws config key cookieKey deviceMtu base cs after ((l ++ prelude) ++ es) := by
  intro proto dg src dst net bytes sy ce base effective cs r t prelude hb addr network datagram
    unicast syns ceRead route rel reads rows notBefore due records clock target
  cases ce with
  | false =>
    simp only [prelude, Bool.false_eq_true, ↓reduceIte] at route rel reads rows notBefore due clock ⊢
    exact stepT proto dg src dst net bytes sy false base effective cs hb addr network datagram
      unicast syns ceRead route rel reads rows notBefore due records clock target
  | true =>
    simp only [↓reduceIte] at route
    have hb1 : s = base := route.1.symm
    have he1 : now = effective := route.2.symm
    subst hb1 he1
    simp only [prelude, ↓reduceIte, List.append_nil] at rel reads rows notBefore due clock
    let s1 := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
    let eff1 := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
    obtain ⟨clockRel, clockAt, clockOnTime, clockReads, clockRows, clockNb, clockDue⟩ :=
      TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with now [] (by simp [tookBelow])
        (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel reads rows notBefore due
    rw [List.append_nil] at clockRel
    have sameRows : s1.rows = s.rows := by dsimp only [s1]; split <;> rfl
    have records1 : RecordsInv deviceMtu laws s1 cs := recordsInv_of_rows_eq records sameRows
    have target1 : TargetsRow mem s1 b at_ row hasFin := by
      obtain ⟨p, d, a, z, n, bs, decoded, sy', hb', haddr, hnet, hbytes,
        hdecode, hsyns, hign, hfind, hslot, hfin⟩ := target
      refine ⟨p, d, a, z, n, bs, decoded, sy', hb', haddr, hnet, hbytes,
        hdecode, hsyns, hign, ?_, ?_, hfin⟩
      · exact TcpLayerTopDataTake.find_for_congr mem s s1 n _ _ (by rw [sameRows])
          (fun j => by rw [sameRows]) _ hfind
      · simpa only [SlotSome, sameRows] using hslot
    have effectiveTime : eff1.val = t := by
      change eff1.val = max (callTime now) (r.latest l)
      rw [← rel.clock_inv.clock_eq]
      dsimp only [eff1]
      split
      · rename_i earlier
        have h0 : s.clock.val < (TcpLayerStepClock.clockAt now).val := earlier
        have := TcpLayerStepClock.clockAt_val now; omega
      · rename_i later
        have h0 : ¬ s.clock.val < (TcpLayerStepClock.clockAt now).val := later
        have := TcpLayerStepClock.clockAt_val now; omega
    have clock1 : r.clock (l ++ [.clockTick t]) eff1 = t := by
      have latestClock : r.latest (l ++ [.clockTick t]) = t :=
        TcpLayerTopDataKept.latest_snoc_at
          (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now) rfl
      change max (Machines.callTime eff1) (r.latest (l ++ [.clockTick t])) = t
      have := TcpLayerStepClock.callTime_le eff1
      rw [latestClock]; omega
    obtain ⟨i, after, es, take, post, atTime, onTime, recStep⟩ :=
      stepT proto dg src dst net bytes sy true s1 eff1 cs hb addr network datagram unicast syns ceRead
        ⟨TcpObsEq.refl mem s1, rfl⟩ clockRel clockReads clockRows clockNb clockDue records1 clock1 target1
    obtain ⟨cs', reads', rows', notBefore', due', carry⟩ := recStep
    refine ⟨i, after, .clockTick t :: es, ?_, ?_, ?_, ?_, ?_⟩
    · rw [take_general_of_stepped]; exact take
    · simpa only [prelude, ↓reduceIte, List.append_nil, List.append_assoc, List.singleton_append] using post
    · intro event member at' time
      rcases List.mem_cons.mp member with inClock | inStep
      · exact clockAt event (by rw [inClock]; exact List.mem_singleton_self _) at' time
      · exact atTime event inStep at' time
    · intro recover
      have recover' : r.Recoverable l t := by
        simpa only [prelude, ↓reduceIte, List.append_nil] using recover
      simpa only [prelude, ↓reduceIte, List.append_nil, List.append_assoc, List.singleton_append] using
        onTime (clockOnTime recover')
    · refine ⟨cs', ?_, ?_, ?_, ?_, fun old => carry (recordsInv_of_rows_eq old sameRows)⟩
      · simpa only [prelude, ↓reduceIte, List.append_nil, List.append_assoc, List.singleton_append] using reads'
      · simpa only [prelude, ↓reduceIte, List.append_nil, List.append_assoc, List.singleton_append] using rows'
      · simpa only [prelude, ↓reduceIte, List.append_nil, List.append_assoc, List.singleton_append] using notBefore'
      · simpa only [prelude, ↓reduceIte, List.append_nil, List.append_assoc, List.singleton_append] using due'

end

end TcpLayerTopRowsInvPlusArriveSynSent

#print axioms TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_takenArriveOblPlus
#print axioms TcpLayerTopRowsInvPlusArriveSynSent.arrive_selected_of_general_step_unicast_taken_plus
