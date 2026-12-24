import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationSendReady
import StackProofs.Top.Glue.PollPublicUdpFacadeHistory

/-! # The UDP boundary record of an accepted public ordinary send

The history of the waiting stage reads the upper boundary by `udpPullReading`,
whose only SEND is the layer's `Send` with a one-bit Don't Fragment flag.
- An entry queued with DF mode `Dont` or `Do` has such a record.
- The socket default `Want` has none, for any items. The same native step is
  stated for it by `publicUdpReading`, which keeps the whole request. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The record of one SEND the layer's `Send` can ask for. -/
theorem OrdinaryReadySend.boundary_history {U P : Type} {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {row : Socket U P} {to_ : sockets.udp.UdpTo}
    {entry : sockets.UdpEntry} {loc : addresses.Address} {sc : SourceCheck} {data : Slice U8}
    {packet : Udp.Host.PendingSend} (h : List UdpPullHistoryItem)
    (ready : OrdinaryReadySend c ports boots row to_ entry loc sc data packet)
    (asked : packet.request.source = to_.local.map toAddress) (plain : packet.request.requireChecksum = false)
    (flag : entry.df_mode ≠ .Want) :
    ∃ hs, ∀ (facts₀ : Udp.Host.Facts) (c₀ : Cfg) (q : RunWithConfig), OrdinaryReadyHistory facts₀ c₀ q packet h
        hs := by
  obtain ⟨o, out, srcPort, tos, ttl, df, _⟩ := ready.sendOf.outbound
  obtain ⟨srcPort₀, _, tos₀, ttl₀, df₀⟩ := Entry.Outbound.inj out
  rw [← srcPort₀] at srcPort
  rw [← tos₀] at tos
  rw [← ttl₀] at ttl
  rw [← df₀] at df
  -- The request's TOS is none or zero, and both can be asked for.
  obtain ⟨tos', sameTos⟩ : ∃ tos' : Option U8, tos'.map (fun t => (⟨t.bv⟩ : UInt8)) = packet.request.tos := by
    cases packet.request.tos with
    | none => exact ⟨none, rfl⟩
    | some t => exact ⟨some ⟨t.toBitVec⟩, rfl⟩
  have bytes : octs data.val = packet.request.data := by
    have := ready.sendOf.data
    rwa [show octetsOf data.val (udpReadySendMeta row to_ entry loc sc data 0#usize) = data.val by
      simp [octetsOf, udpReadySendMeta, UdpBuild.queueMeta]] at this
  let asked_ : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8) :=
    { src_port := row.port, source := to_.local, destination := to_.remote.address, dst_port := to_.remote.port
      data := data, options := Slice.new U8, ttl := entry.hop_limit, tos := tos'
      dont_fragment := (match entry.df_mode with | .Do => true | _ => false)
      checksum_off := packet.request.checksumOff }
  have same_ : UdpLayerSim.sendOf asked_ = packet.request := by
    have destination := ready.sendOf.destination
    have dstPort := ready.sendOf.dst_port
    have plainOptions := ready.sendOf.no_options
    have mode : StackBoundary.DfMode.ofBool (match entry.df_mode with | .Do => true | _ => false) =
        packet.request.dfMode := by
      rw [← df]
      cases mode_ : entry.df_mode with
      | Want => exact (flag mode_).elim
      | Dont | Do => rfl
    cases request : packet.request
    rw [request] at asked plain srcPort ttl sameTos bytes destination dstPort plainOptions mode
    simp only [UdpLayerSim.sendOf, asked_, request]
    simp only at asked plain srcPort ttl sameTos bytes destination dstPort plainOptions mode
    obtain ⟨rfl, rfl⟩ := plainOptions
    subst plain
    rw [srcPort, ← asked, sameTos, bytes, mode]
    simp only [← ttl, ← destination, ← dstPort]
    rfl
  let told : fictionet_interface_datagrams.IpSend Unit Unit :=
    { source := loc, destination := to_.remote.address, protocol := 17#u8, tos := 0#u8, hop_limit := entry.hop_limit
      df_mode := entry.df_mode, options := (), payload := (), receiver_limit := none, initializing := false }
  refine ⟨[.above (.call (.inl (.Send asked_, data))),
    .up (.answer (.inl (some (.Sent (.Sent told (some loc))), data)))], fun _ _ _ => ⟨rfl, ?_, ?_, .nil⟩⟩
  · change [Sum.inl (Udp.Host.Call.send packet.request)] =
      [udpPullReading.above (ups h) (.call (.inl (.Send asked_, data)))]
    rw [udpPullReading_above_call_inl, ← same_]
    rfl
  · change List.Forall₂ udpPullReading.up [.answer (.inl (some (.Sent (.Sent told (some loc))), data))]
      [.inl (.taken packet.request packet.reportedSource)]
    refine .cons ((udpReading_up_iff (.answer (some (.Sent (.Sent told (some loc))), data))
      (.taken packet.request packet.reportedSource)).2
      ⟨packet.request, ?_, ready.sendOf.destination, tos, ?_, df⟩) .nil
    · rw [show packet.reportedSource = some (toAddress loc) from ready.sendOf.reported]; rfl
    · rw [← ttl]
      change entry.hop_limit.map (·.val) = _
      cases entry.hop_limit <;> rfl

/-- Every input from above is the reading of one item. -/
private theorem asked_of_tookAbove {B U W D Bl Ab Rq Ur Rd Rf Q A N : Type}
    {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)} (idle : rd.released = none)
    {items : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {w : W} :
    ∀ {done}, w ∈ tookAbove rd done items → ∃ past asked, w = rd.above past asked := by
  induction items with
  | nil => intro _ member; cases member
  | cons item rest ih =>
    intro done member
    rcases List.mem_append.mp member with here | later
    · cases item with
      | above asked => exact ⟨_, asked, List.mem_singleton.mp here⟩
      | released => rw [idle] at here; cases here
      | _ => cases here
    · exact ih later

/-- No items of this boundary stand for a SEND with DF mode `Want`. -/
theorem OrdinaryReadyHistory.not_want {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {q : RunWithConfig}
    {packet : Udp.Host.PendingSend} {h hs : List UdpPullHistoryItem}
    (history : OrdinaryReadyHistory facts₀ c₀ q packet h hs) : packet.request.dfMode ≠ .Want := by
  intro want
  have member : Sum.inl (Udp.Host.Call.send packet.request) ∈ tookAbove udpPullReading h hs := by
    rw [← history.above]; exact List.mem_singleton.mpr rfl
  obtain ⟨past, asked, eq⟩ := asked_of_tookAbove rfl member
  cases asked with
  | unit rq _ => exact nomatch rq
  | request rq => exact nomatch rq
  | refusal _ => cases eq
  | call request =>
    cases request with
    | inr _ => cases eq
    | inl request =>
      obtain ⟨request, out⟩ := request
      cases request with
      | Send r =>
        have same_ := congrArg Udp.Host.SendRequest.dfMode (Udp.Host.Call.send.inj (Sum.inl.inj eq))
        rw [want] at same_
        cases flag : r.dont_fragment <;> (simp only [flag] at same_; cases same_)
      | Query query => cases query <;> cases eq
      | Bind _ | Close _ | Receive _ | PermitBootstrap _ | EndBootstrap _ => cases eq

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The same native send, for every DF mode, with the boundary read by
`publicUdpReading`. The lookups are the ones before. -/
theorem ColdWildcardManyResolvingBody.public_send_ready {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {cfg : Cfg} {facts : Udp.Host.Facts} {us us' : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8}
    {to_ : sockets.udp.UdpTo} {q : RunWithConfig} {n slot : Usize} {record : List PublicUdpHistoryItem}
    {events : List RetainedUdpEvent} {tagged : List (Usize × Udp.Host.PendingSend)}
    {packet : Udp.Host.PendingSend} {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {row : Socket U P} {entry : sockets.UdpEntry} {loc : addresses.Address} {sc : SourceCheck}
    (body : ColdWildcardManyResolvingBody (udpMemOf udp) (cfgWithLive cfg q.live) us.udp q.res
      (publicUdpPortHistory record) n tagged tracked lookups refusal)
    (table : UdpSocketTableInv udp us) (tag : handle.tag ≠ 0#u64)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (input : UdpReadySendInput udp us st handle data to_ slot row entry loc sc)
    (ready : OrdinaryReadySend (cfgWithLive cfg q.live) q.res.udp.host.ports q.res.udp.host.bootstrap
      row to_ entry loc sc data packet)
    (fresh : packet.ended = false)
    (allowed : ∃ out, Udp.Host.SendAllowed ((effectiveConfigFacts facts cfg q.live).sendFacts
      q.res.udp.host.ports q.res.udp.host.bootstrap packet.request) packet.request
        (.sent out packet.reportedSource))
    (kept : Kept (retainedUdpForm facts cfg) publicUdpReading events record)
    (run : Rfc.Runs (udpConfiguredInit facts) (RetainedUdpEvent.step facts cfg) events q)
    (ran : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Ok (), us')) :
    ColdWildcardManyResolvingBody (udpMemOf udp) (cfgWithLive cfg q.live) us'.udp (readyEnqueued q packet).res
      (publicUdpPortHistory (record ++ publicUdpReadySendItems packet)) n (tagged ++ [(slot, packet)]) tracked
      lookups refusal ∧
    Rfc.Runs (udpConfiguredInit facts) (RetainedUdpEvent.step facts cfg)
      (events ++ [nativeReadyTake facts cfg q packet]) (readyEnqueued q packet) ∧
    Kept (retainedUdpForm facts cfg) publicUdpReading (events ++ [nativeReadyTake facts cfg q packet])
      (record ++ publicUdpReadySendItems packet) ∧
    (∀ t ∈ tracked, t.KeptAhead (udpMemOf udp) us.udp.rows us'.udp.rows) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ahead, next⟩ :=
    body.send_slice_ready_queued storage entriesLaw table tag input ready ran
  have step := nativeReadyTake_step body.agrees ready.resolution fresh allowed
  have ports : publicUdpPortHistory (record ++ publicUdpReadySendItems packet) = publicUdpPortHistory record := by
    unfold publicUdpPortHistory
    rw [ups_append, List.filterMap_append]
    exact congrArg (fun told => ups (projectUdpHistory (told.map Ev.up))) (List.append_nil _)
  exact ⟨by rw [ports]; exact next, run.snoc step, publicUdpReading_keep_ready_send kept run step, ahead⟩

#print axioms OrdinaryReadySend.boundary_history
#print axioms OrdinaryReadyHistory.not_want
#print axioms ColdWildcardManyResolvingBody.public_send_ready

end StackGlue.Poll
