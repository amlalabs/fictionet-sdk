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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrival.Inputs.TimeWaitDueListener
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Due.ArriveTimeWaitDueRoom
import TcpLayer.Lemmas.Close.Arrive.Due.ArriveTimeWaitDueRst
import TcpLayer.Lemmas.Close.Arrive.Reopen.ReopenRowSettings
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.TimeWait.SlotWfTwStay
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveTwClassify
open TcpLayerTopCloseArriveTimeWait TcpLayerTopCloseArriveSpec
open TcpLayerTopHandshakeArriveBase TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArrivalRoute

set_option autoImplicit false

namespace TcpLayerTopCloseArrivalInputs

variable {cookieKey : Option TcpCookieKey}

/-- The RST test of a decoded segment reads the header's RST bit. -/
private theorem seg_rst {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg) :
    ((seg.flags &&& arrive.RST) != 0#u8) = (TcpSegmentRfc.hdrOf decoded.fields).flags.rst := by
  obtain ⟨_, _, _, h4do, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts decode
  obtain ⟨seg', read, _, _, flags, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes h4do
  rw [segment] at read
  obtain rfl := Result.ok_injective read
  have bit := TcpLayerArrive.has_rst seg.flags
  rw [TcpLayerHas.has_eq] at bit
  rw [Result.ok_injective bit, flags]
  rfl

/-- Two decodings of the same bytes agree on RST. -/
private theorem seg_rst_same {net net' : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded decoded' : fictionet_proto_tcp.segment.Decoded} {seg seg' : arrive.Seg}
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (decode' : fictionet_proto_tcp.segment.decode_received net' bytes = ok (.Ok decoded'))
    (segment' : arrive.seg_of decoded' (Slice.len bytes) = ok seg') :
    ((seg.flags &&& arrive.RST) != 0#u8) = ((seg'.flags &&& arrive.RST) != 0#u8) := by
  rw [seg_rst decode segment, seg_rst decode' segment']
  obtain ⟨_, _, _, _, header⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts decode
  obtain ⟨_, _, _, _, header'⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts decode'
  rw [header, header']

/-- The RST test of an arrival is the same for every decoding of its bytes. -/
private theorem rst_cases (b : Bl) :
    (∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false) ∨
    (∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = true) := by
  by_cases none : ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false
  · exact .inl none
  · right
    simp only [not_forall] at none
    obtain ⟨proto, dg, net, bytes, decoded, seg, input, data, decode, segment, set⟩ := none
    intro proto' dg' net' bytes' decoded' seg' input' data' decode' segment'
    rw [input] at input'
    injection input' with upward
    injection upward with _ same
    subst dg'
    rw [data] at data'
    obtain rfl := Result.ok_injective data'
    rw [← seg_rst_same decode segment decode' segment']
    exact Bool.eq_true_of_not_eq_false set

variable {M Bf Rn Rw Ow : Type}

/-- A TIME-WAIT arrival past its deadline: the actual timeout, then the CLOSED
port path, the consumed reset or the offered segment, or a listener. -/
theorem time_wait_due
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (rel : TcpTopRel mem laws config key cookieKey s l h)
    (prepare : 0 < s.owed_len.val → Machines.Calls.OwesPrepare (tcpTakes mem) s now)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key cookieKey s l b i row hasFin)
    (state : row.state = .TimeWait) (due : TimeWaitArrivalDue s row now)
    (listener : TimeWaitDueListener mem laws config key cookieKey s l h now i →
      ArriveObl mem laws config key cookieKey s l h now b)
    [noCookie : NoCookieKey cookieKey] :
    ArriveObl mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have phase : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (by rw [state]; trivial)⟩
  refine arrive_close_transport now b rel phase fun unicast => ?_
  have deadline : TcpLayerTopCloseSpec.isTimeWaitDue row
      (TcpLayerStepClock.effNow s now) = true := due
  by_cases full : s.owed_len = Slice.len ((owedLaw laws).view s.owed)
  · rcases rst_cases b with noReset | isReset
    · rcases TcpLayerTopCloseArriveDue.arrive_time_wait_due_full_queue now b rel selected.target
          deadline unicast full prepare noReset with done | other
      · exact done
      · exact listener other
    · rcases TcpLayerTopCloseArriveDue.arrive_time_wait_due_rst now b rel selected.target
          deadline unicast isReset with done | other
      · exact done
      · exact listener other
  · have room : s.owed_len.val < ((owedLaw laws).view s.owed).length := by
      have le := rel.clock_inv.owed_len_le
      have ne : s.owed_len.val ≠ ((owedLaw laws).view s.owed).length := by
        intro same
        apply full
        apply UScalar.eq_of_val_eq
        rw [Slice.len_val]
        exact same
      omega
    rcases TcpLayerTopCloseArriveDue.arrive_time_wait_due_room now b rel selected.target
        deadline unicast room with done | other
    · exact done
    · exact listener other

#print axioms time_wait_due

/-- The fields of `CloseArrivalInputs` with no producer yet, and the listener
continuation of `time_wait_due`. Each other field has the type of the field of
the same name. -/
structure CloseArrivalLeaves
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop where
  time_wait_due_listener : ∀ i row hasFin,
    SelectedCloseArrival mem laws config key cookieKey s l b i row hasFin →
    row.state = .TimeWait → TimeWaitArrivalDue s row now →
    TimeWaitDueListener mem laws config key cookieKey s l h now i → ArriveObl mem laws config key cookieKey s l h now b
  time_wait_stay : ∀ i row hasFin, SelectedCloseArrival mem laws config key cookieKey s l b i row hasFin →
    row.state = .TimeWait → ¬ TimeWaitArrivalDue s row now →
    ∀ cs inc (after : conn.Conn Bf Rn) (rx : Rx) (clock : U64),
      ActiveRowInc mem laws s cs l i row inc → TwStayRel row after clock inc rx → TwStayOpen row after inc rx
  time_wait_retransmit : ∀ i row hasFin, SelectedCloseArrival mem laws config key cookieKey s l b i row hasFin →
    row.state = .TimeWait → row.incarnation.timers.retransmit = seq.FAR
  time_wait_timestamp : ∀ i row hasFin, SelectedCloseArrival mem laws config key cookieKey s l b i row hasFin →
    row.state = .TimeWait → ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened
  time_wait_challenge : ∀ i row hasFin, SelectedCloseArrival mem laws config key cookieKey s l b i row hasFin →
    row.state = .TimeWait → ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val
  closing : ∀ i row hasFin, SelectedCloseArrival mem laws config key cookieKey s l b i row hasFin →
    row.state = .Closing → ArriveObl mem laws config key cookieKey s l h now b
  last_ack : ∀ i row hasFin, SelectedCloseArrival mem laws config key cookieKey s l b i row hasFin →
    row.state = .LastAck → ArriveObl mem laws config key cookieKey s l h now b
  peer_fin : ∀ i row, SelectedCloseArrival mem laws config key cookieKey s l b i row true →
    IsOpenDataState row.state → ArriveObl mem laws config key cookieKey s l h now b

/-- `CloseArrivalInputs` from the checked `prepare_owed` and `time_wait_due`
and the remaining leaves. -/
theorem close_arrival_inputs
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key cookieKey s l h)
    (total : PrepareTotal mem laws config key cookieKey)
    (leaves : CloseArrivalLeaves mem laws config key cookieKey s l h now b)
    [noCookie : NoCookieKey cookieKey] :
    CloseArrivalInputs mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact {
    time_wait_due := fun i row hasFin selected state due =>
      time_wait_due rel (prepare_owed total now rel) selected state due
        (leaves.time_wait_due_listener i row hasFin selected state due)
    time_wait_stay := leaves.time_wait_stay
    time_wait_retransmit := leaves.time_wait_retransmit
    time_wait_timestamp := leaves.time_wait_timestamp
    time_wait_challenge := fun i row hasFin selected state =>
      let ⟨cs, hR, hRows, hNb, hDue⟩ := rel.witness
      ⟨cs, hR, hRows, hNb, hDue, leaves.time_wait_challenge i row hasFin selected state cs⟩
    prepare_owed := prepare_owed total now rel
    closing := leaves.closing
    last_ack := leaves.last_ack
    peer_fin := leaves.peer_fin
 }

/-- `TcpLayerTopPhases.CloseInputs` from the remaining leaves. -/
theorem close_inputs
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    (total : PrepareTotal mem laws config key cookieKey)
    (leaves : ∀ {s l h} (now : U64) (b : Bl),
      TcpTopRel mem laws config key cookieKey s l h →
      IsPhase3Arrival mem s b → CloseArrivalLeaves mem laws config key cookieKey s l h now b)
    [noCookie : NoCookieKey cookieKey] :
    ∀ {s l h} (now : U64) (b : Bl),
      TcpTopRel mem laws config key cookieKey s l h →
      IsPhase3Arrival mem s b → CloseArrivalInputs mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (fun now b rel phase => close_arrival_inputs now b rel total (leaves now b rel phase))

#print axioms close_arrival_inputs
#print axioms close_inputs

end TcpLayerTopCloseArrivalInputs
