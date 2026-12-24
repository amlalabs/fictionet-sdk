import StackProofs.Top.Glue.PollPublicRoutedUdpReadyHistory
import StackProofs.Top.Glue.PollUdpColdWildcardManyAppendReady

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

abbrev PublicUdpQuestion := Sum UdpPullCall Udp.Host.SendRequest
abbrev PublicUdpAnswer := Sum UdpPullAnswer (Udp.Host.SendRequest × Option Udp.Host.Address)
abbrev PublicUdpHistoryItem :=
  Ev Bl Ab layer.NoUnit Ur Rd Rf PublicUdpQuestion PublicUdpAnswer Nr

private def readFacadeTold : Told Ab PublicUdpAnswer Nr → Option (Told Ab UdpPullAnswer Nr)
  | .record record => some (.record record)
  | .answer (.inl answer) => some (.answer answer)
  | .answer (.inr _) => none
  | .never refusal => some (.never refusal)

/-- Interpret a native UDP layer history through its existing reading. The
public send has its own observed request and accepted source; its full DF mode
is preserved by the typed request. -/
def publicUdpReading :
    Reading (Sum (Udp.Host.FromIp Msg) Udp.Host.ResolutionInput)
      (Sum (Udp.Host.Up Msg) Bool) (Sum Udp.Host.Call Unit) Udp.Host.ToIp
      (Took Bl Nr) (Told Ab PublicUdpAnswer Nr) (Asked layer.NoUnit Ur PublicUdpQuestion)
      (Item Rd Rf) where
  below := udpPullReading.below
  above past
    | .unit rq _ => nomatch rq
    | .request rq => nomatch rq
    | .call (.inl q) => udpPullReading.above (past.filterMap readFacadeTold) (.call q)
    | .call (.inr request) => .inl (.send request)
    | .refusal why => udpPullReading.above (past.filterMap readFacadeTold) (.refusal why)
  up heard model :=
    match heard with
    | .answer (.inr (request, source)) => model = .inl (.taken request source)
    | other =>
      match readFacadeTold other with
      | some ordinary => udpPullReading.up ordinary model
      | none => False
  down := udpPullReading.down
  deferred := udpPullReading.deferred
  failed := udpPullReading.failed
  waiting := udpPullReading.waiting
  released := udpPullReading.released

private def embedFacadeTold : Told Ab UdpPullAnswer Nr → Told Ab PublicUdpAnswer Nr
  | .record record => .record record
  | .answer answer => .answer (.inl answer)
  | .never refusal => .never refusal

/-- The original UDP events embed in the public reading with no change to
their inputs, answers, or chronological order. -/
def PublicUdpHistoryItem.layerEvent : UdpPullHistoryItem → PublicUdpHistoryItem
  | .below record => .below record
  | .up report => .up (embedFacadeTold report)
  | .above (.call q) => .above (.call (.inl q))
  | .above (.refusal why) => .above (.refusal why)
  | .above (.unit q _) | .above (.request q) => nomatch q
  | .down item => .down item
  | .unsent why => .unsent why
  | .lost report => .lost (embedFacadeTold report)
  | .released => .released
  | .deferred now => .deferred now
  | .waiting token => .waiting token
  | .resolving token => .resolving token
  | .failed token => .failed token
  | .failedUp token => .failedUp token
  | .offered record => .offered record

private theorem facade_ups_layer (events : List UdpPullHistoryItem) :
    ups (events.map PublicUdpHistoryItem.layerEvent) = (ups events).map embedFacadeTold := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    have first : ups [PublicUdpHistoryItem.layerEvent e] = (ups [e]).map embedFacadeTold := by
      cases e <;> try rfl
      rename_i asked
      cases asked with
      | unit q _ => cases q
      | request q => cases q
      | call _ | refusal _ => rfl
    rw [show e :: rest = [e] ++ rest from rfl, List.map_append, ups_append,
      ups_append, List.map_append, ih]
    exact congrArg (· ++ (ups rest).map embedFacadeTold) first

private theorem facade_downs_layer (events : List UdpPullHistoryItem) :
    downs (events.map PublicUdpHistoryItem.layerEvent) = downs events := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    have first : downs [PublicUdpHistoryItem.layerEvent e] = downs [e] := by
      cases e <;> try rfl
      rename_i asked
      cases asked with
      | unit q _ => cases q
      | request q => cases q
      | call _ | refusal _ => rfl
    rw [show e :: rest = [e] ++ rest from rfl, List.map_append, downs_append, downs_append, ih]
    exact congrArg (· ++ downs rest) first

private theorem facade_read_layer_told (heard : List (Told Ab UdpPullAnswer Nr)) :
    (heard.map embedFacadeTold).filterMap readFacadeTold = heard := by
  induction heard with
  | nil => rfl
  | cons first rest ih => cases first <;> simp [embedFacadeTold, readFacadeTold, ih]

private theorem facade_tookBelow_layer (done history : List UdpPullHistoryItem) :
    tookBelow publicUdpReading (done.map PublicUdpHistoryItem.layerEvent)
      (history.map PublicUdpHistoryItem.layerEvent) = tookBelow udpPullReading done history := by
  induction history generalizing done with
  | nil => rfl
  | cons e rest ih =>
    rw [show e :: rest = [e] ++ rest from rfl, List.map_append,
      tookBelow_append, tookBelow_append, ← List.map_append, ih]
    have first : tookBelow publicUdpReading (done.map PublicUdpHistoryItem.layerEvent)
        [PublicUdpHistoryItem.layerEvent e] = tookBelow udpPullReading done [e] := by
      cases e <;> try rfl
      case above asked =>
        cases asked with
        | unit q _ => cases q
        | request q => cases q
        | call _ | refusal _ => rfl
    exact congrArg (· ++ tookBelow udpPullReading (done ++ [e]) rest) first

private theorem facade_tookAbove_layer (done history : List UdpPullHistoryItem) :
    tookAbove publicUdpReading (done.map PublicUdpHistoryItem.layerEvent)
      (history.map PublicUdpHistoryItem.layerEvent) = tookAbove udpPullReading done history := by
  induction history generalizing done with
  | nil => rfl
  | cons e rest ih =>
    rw [show e :: rest = [e] ++ rest from rfl, List.map_append,
      tookAbove_append, tookAbove_append, ← List.map_append, ih]
    have first : tookAbove publicUdpReading (done.map PublicUdpHistoryItem.layerEvent)
        [PublicUdpHistoryItem.layerEvent e] = tookAbove udpPullReading done [e] := by
      cases e <;> try rfl
      rename_i asked
      cases asked with
      | unit q _ => cases q
      | request q => cases q
      | call q =>
        change [udpPullReading.above ((ups (done.map PublicUdpHistoryItem.layerEvent)).filterMap readFacadeTold)
          (.call q)] = [udpPullReading.above (ups done) (.call q)]
        rw [facade_ups_layer, facade_read_layer_told]
      | refusal why =>
        change [udpPullReading.above ((ups (done.map PublicUdpHistoryItem.layerEvent)).filterMap readFacadeTold)
          (.refusal why)] = [udpPullReading.above (ups done) (.refusal why)]
        rw [facade_ups_layer, facade_read_layer_told]
    exact congrArg (· ++ tookAbove udpPullReading (done ++ [e]) rest) first

private theorem facade_up_layer {heard : List (Told Ab UdpPullAnswer Nr)}
    {made : List (Sum (Udp.Host.Up Msg) Bool)}
    (aligned : List.Forall₂ udpPullReading.up heard made) :
    List.Forall₂ publicUdpReading.up (heard.map embedFacadeTold) made := by
  induction aligned with
  | nil => exact .nil
  | @cons told output _ _ read _ ih =>
    refine .cons ?_ ih
    cases told <;> exact read

/-- An existing layer-only history has the same interpretation at the
public boundary, before the first recorded facade send. -/
theorem publicUdpReading_keep_layer {facts : Udp.Host.Facts} {cfg : Cfg}
    {events : List RetainedUdpEvent} {history : List UdpPullHistoryItem}
    (kept : Kept (retainedUdpForm facts cfg) udpPullReading events history) :
    Kept (retainedUdpForm facts cfg) publicUdpReading events
      (history.map PublicUdpHistoryItem.layerEvent) := by
  refine ⟨kept.allowed, ?_, ?_, ?_, ?_⟩
  · rw [show ([] : List PublicUdpHistoryItem) = ([] : List UdpPullHistoryItem).map
      PublicUdpHistoryItem.layerEvent from rfl, facade_tookBelow_layer]
    exact kept.below
  · rw [show ([] : List PublicUdpHistoryItem) = ([] : List UdpPullHistoryItem).map
      PublicUdpHistoryItem.layerEvent from rfl, facade_tookAbove_layer]
    exact kept.above
  · rw [facade_ups_layer]
    exact facade_up_layer kept.up
  · rw [facade_downs_layer]
    exact kept.down

/-- The model reads precisely the request and result of one public ready
send. The native call evidence is carried separately at the facade boundary. -/
def publicUdpReadySendItems (packet : Udp.Host.PendingSend) : List PublicUdpHistoryItem :=
  [.above (.call (.inr packet.request)), .up (.answer (.inr (packet.request, packet.reportedSource)))]

/-- The exact ready facade event extends the model history for every
native DF choice. The projected SEND is an RFC call. -/
theorem publicUdpReading_keep_ready_send
    {facts : Udp.Host.Facts} {cfg : Cfg} {q next : RunWithConfig}
    {packet : Udp.Host.PendingSend} {events : List RetainedUdpEvent} {history : List PublicUdpHistoryItem}
    (kept : Kept (retainedUdpForm facts cfg) publicUdpReading events history)
    (run : Rfc.Runs (udpConfiguredInit facts) (RetainedUdpEvent.step facts cfg) events q)
    (take : RetainedUdpEvent.step facts cfg q (nativeReadyTake facts cfg q packet) next) :
    Kept (retainedUdpForm facts cfg) publicUdpReading
      (events ++ [nativeReadyTake facts cfg q packet]) (history ++ publicUdpReadySendItems packet) := by
  constructor
  · exact ⟨next, run.snoc take⟩
  · rw [List.flatMap_append, tookBelow_append, kept.below]
    rfl
  · rw [List.flatMap_append, tookAbove_append, kept.above]
    rfl
  · change List.Forall₂ publicUdpReading.up (ups (history ++ publicUdpReadySendItems packet))
      ((events ++ [nativeReadyTake facts cfg q packet]).flatMap (retainedUdpForm facts cfg).up)
    rw [ups_append, List.flatMap_append]
    exact UdpLayerTop.forall₂_append kept.up (.cons (by rfl) .nil)
  · have nothing : [nativeReadyTake facts cfg q packet].flatMap (retainedUdpForm facts cfg).down = [] := rfl
    rw [downs_append, show downs (publicUdpReadySendItems packet) = [] from rfl, List.append_nil]
    change List.Forall₂ publicUdpReading.down (downs history)
      ((events ++ [nativeReadyTake facts cfg q packet]).flatMap (retainedUdpForm facts cfg).down)
    rw [List.flatMap_append, nothing, List.append_nil]
    exact kept.down

/-- The addressed UDP port history comes from the same primitive answers.
The public Taken observation changes no address binding. -/
def publicUdpPortHistory (history : List PublicUdpHistoryItem) : List Up' :=
  ups (projectUdpHistory ((ups history).filterMap readFacadeTold |>.map Ev.up))

private theorem publicUdpPortHistory_ready_send (history : List PublicUdpHistoryItem)
    (packet : Udp.Host.PendingSend) :
    publicUdpPortHistory (history ++ publicUdpReadySendItems packet) = publicUdpPortHistory history := by
  unfold publicUdpPortHistory
  rw [ups_append, List.filterMap_append,
    show (ups (publicUdpReadySendItems packet)).filterMap readFacadeTold = [] from rfl, List.append_nil]

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The actual native ordinary enqueue extends the typed model history on
any number of indexed wildcard occurrences. It preserves their physical
positions and the separate wildcard report slot. -/
theorem public_udp_many_send_slice_ready_history
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {cfg : Cfg} {facts : Udp.Host.Facts} (sendFacts : facts.sendFacts = sendFactsOf cfg)
    {us us' : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {q : RunWithConfig} {n slot : Usize} {history : List PublicUdpHistoryItem} {events : List RetainedUdpEvent}
    {tagged : List (Usize × Udp.Host.PendingSend)} {packet : Udp.Host.PendingSend}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {row : Socket U P} {entry : sockets.UdpEntry} {loc : addresses.Address} {sc : SourceCheck}
    (body : ColdWildcardManyBody (udpMemOf udp) (cfgWithLive cfg q.live) us.udp q.res
      (publicUdpPortHistory history) n tagged tracked refusal)
    (handles : UdpSocketTableInv udp us) (tag : handle.tag ≠ 0#u64)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (read : UdpReadySendInput udp us st handle data to_ slot row entry loc sc)
    (ready : OrdinaryReadySend (cfgWithLive cfg q.live) q.res.udp.host.ports q.res.udp.host.bootstrap
      row to_ entry loc sc data packet)
    (requested : packet.request.source = to_.local.map toAddress)
    (nonzero : (toAddress loc).zero = false)
    (localAddress : toAddress loc ∈ hostAddressesOf (cfgWithLive cfg q.live))
    (source : Udp.Host.sendSource
      (sendFactsOf (cfgWithLive cfg q.live) q.res.udp.host.ports q.res.udp.host.bootstrap packet.request)
      packet.request = some (toAddress loc))
    (fits : Udp.Host.SendFits
      (sendFactsOf (cfgWithLive cfg q.live) q.res.udp.host.ports q.res.udp.host.bootstrap packet.request)
      packet.request)
    (kept : Kept (retainedUdpForm facts cfg) publicUdpReading events history)
    (run : Rfc.Runs (udpConfiguredInit facts) (RetainedUdpEvent.step facts cfg) events q)
    (native : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Ok (), us')) :
    UdpSocketTableInv udp us' ∧
    ColdWildcardManyBody (udpMemOf udp) (cfgWithLive cfg q.live) us'.udp (readyEnqueued q packet).res
      (publicUdpPortHistory (history ++ publicUdpReadySendItems packet)) n
      (tagged ++ [(slot, packet)]) tracked refusal ∧
    Rfc.Runs (udpConfiguredInit facts) (RetainedUdpEvent.step facts cfg)
      (events ++ [nativeReadyTake facts cfg q packet]) (readyEnqueued q packet) ∧
    Kept (retainedUdpForm facts cfg) publicUdpReading
      (events ++ [nativeReadyTake facts cfg q packet]) (history ++ publicUdpReadySendItems packet) ∧
    packet.request.source = to_.local.map toAddress ∧ packet.reportedSource = some (toAddress loc) ∧
    packet.request.dfMode = Udp.Host.udpDfMode entry.df_mode := by
  obtain ⟨fresh, allowed⟩ :=
    ready.sendOf.current_ordinary_acceptance nonzero localAddress source fits
  have atCurrent : ∃ out, Udp.Host.SendAllowed ((effectiveConfigFacts facts cfg q.live).sendFacts
      q.res.udp.host.ports q.res.udp.host.bootstrap packet.request)
      packet.request (.sent out packet.reportedSource) := by
    rw [effectiveConfigFacts_sendFacts q.live sendFacts]
    exact allowed
  have step := nativeReadyTake_step body.agrees ready.resolution fresh atCurrent
  obtain ⟨_, _, _, _, _, _, _, _, writeback, _, next⟩ :=
    body.send_slice_ready_queued storage entries handles tag read ready native
  obtain ⟨queuedEntry, outbound, _, _, _, df, _⟩ := ready.sendOf.outbound
  have dfExact : queuedEntry.df = entry.df_mode := (Entry.Outbound.inj outbound).2.2.2.2.symm
  exact ⟨writeback.table, by rwa [publicUdpPortHistory_ready_send], run.snoc step,
    publicUdpReading_keep_ready_send kept run step, requested, ready.sendOf.reported,
    df.symm.trans (congrArg Udp.Host.udpDfMode dfExact)⟩

#print axioms public_udp_many_send_slice_ready_history
#print axioms publicUdpReading_keep_layer
#print axioms publicUdpReading_keep_ready_send

end StackGlue.Poll
