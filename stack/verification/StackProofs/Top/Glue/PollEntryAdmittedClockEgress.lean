import StackProofs.Top.Glue.PollEntryAdmittedClockClosing
import StackProofs.Top.Glue.PollLowerStepReplay
import StackProofs.Top.Glue.PollEgressNetworkHistory
import StackProofs.Top.Glue.PollUdpRetryNetwork

/-! # Admitted-clock egress, lower-step, and post-deferred-retry transfers

Provides the admitted-clock counterparts of the fixed-tick egress and lower-step
transfers at `T = stack.last_now` (`T.val < U64.max`, `s.ip.host.now.val ≤ T.val`):
1. `ip_admitted_wrap_length`: exact native `Ip.wrap` length and clock-ceiling
   preservation from `IpAdmittedClockSpec`.
2. Arbitrary-`okT` network history transfers:
   `LowerCall.keeps_network_history_of_prepare_eq_at`,
   `LowerCall.keeps_network_history_at`,
   `TransportRetryNetworkWrite.keeps_network_history_at`, and
   `udp_retry_network_of_chain_inv_at` (all three retry arms).
3. `lower_live_ip_refused_to_call_at`, `lower_live_ip_deferred_to_call_at`,
   `lower_step_replay_by_rows_at`, and `lower_step_replay_of_network_history_at`:
   full native `InterfaceOf.lower_step` replay for `IpAdmittedClockSpec` /
   `AdmittedClockJoinedBundle` keeping `IpRelAtCeiling Rel₂ T`.
4. Local single-step `OuterChainInvAtIpCeiling bundle T` transfers for
   `scheduled_transport_offer_sized_of_admitted_live`,
   `scheduled_upper_send_of_admitted_ceiling`, `scheduledUpperSend`,
   `scheduledUpperReserve`, `scheduledUpperRetry`, `chain_lower_prepare_none`,
   `tcp.prepare = none`, and `udp.prepare = none`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (chainPrepare ifacePrepare ifaceEmit ipLayer ipTakes linkTakes
  networkTakes transportsTakes)
open StackEffect.Tx (linkMem ipMem)
open StackHeadlineJoin (ipUpRouted ipUpRouted_total)
open StackIpTold (ipLessonCall ipLessonAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

section AdmittedEgressTransfers

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Admitted-clock IP `wrap` execution at `T` (`T.val < U64.max`, `s.host.now.val ≤ T.val`):
produces the exact wrapped slice with preserved buffer length, clock ceiling
`s'.host.now.val ≤ T.val`, and updated `Rel₂`. -/
theorem ip_admitted_wrap_length
    {E₂ B₂ U₂ W₂ D₂ : Type}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
    {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
    {bk₂ : fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
    {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    {sz₂ : IpSend U32 Unit → Nat → Prop} {sz₁ : Frame U32 → Nat → Prop}
    {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    (spec : IpAdmittedClockSpec R MB r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂ ev₂)
    {s prepared : StackDriven.IpState R MB} {l : List E₂} {h : List PollIpEv}
    {T : U64} {rq : IpSend U32 Unit} {hd : layer.Header (Frame U32)} {buf : Slice U8}
    (hCap : T.val < U64.max) (hclk : s.host.now.val ≤ T.val)
    (rel : Rel₂ s l h)
    (hhdr : (ipLayer R MB).header s rq = ok (.Now hd, prepared))
    (hfits : hd.len.val ≤ buf.length) (hsz : sz₂ rq (buf.length - hd.len.val)) :
    ∃ s' out e',
      (ipLayer R MB).wrap prepared T rq buf = ok (s', out) ∧
      out.length = buf.length ∧
      s'.host.now.val ≤ T.val ∧
      Rel₂ s' (l ++ e') (h ++ [.above (.unit rq (buf.val.drop hd.len.val)),
        .down (.unit hd.requested (pad hd.least.val out.val))]) := by
  have hT : callTime T = T.val := callTime_eq_val_of_lt_max hCap
  have hprepEq : prepared = s := ip_header_keeps_ip hhdr
  obtain ⟨s', out, e', hwrap, hlen, _, _, hrel', _, _⟩ :=
    spec.wrap_at rel hhdr T (by rw [hprepEq, hT]; exact hclk) buf hfits hsz
  have hclk' : s'.host.now.val ≤ T.val :=
    ip_wrap_clock_le (hprepEq ▸ hwrap) hclk le_rfl
  exact ⟨s', out, e', hwrap, hlen, hclk', hrel'⟩

/-- Arbitrary-`okT` counterpart of `LowerCall.keeps_network_history_of_prepare_eq`. -/
theorem LowerCall.keeps_network_history_of_prepare_eq_at
    {headerEvidence : Option (Network R MB → Prop)}
    {Q A : Type} {api : Api (Network R MB) Q A}
    {bound back backUp networkInv sized sizedDown okT inside arrival}
    (laws : Lawful (networkTakes R MB) api bound back backUp networkInv sized sizedDown
      okT inside arrival headerEvidence)
    {before after : Point} {went : iface.Went} {frame : Option (Slice U8)} {history : _}
    {source : Network R MB}
    (timeOk : okT before.concrete.ifaceState.stack.last_now)
    (live : networkInv source history)
    (prepareEq : chainPrepare R MB before.joined.lower before.concrete.ifaceState.stack.last_now =
      chainPrepare R MB source before.concrete.ifaceState.stack.last_now)
    (call : LowerCall driver now Tcp Udp before went frame after) :
    ∃ history', networkInv after.joined.lower history' := by
  let tick := before.concrete.ifaceState.stack.last_now
  obtain ⟨offer, preparedLower, h, preparedSource, _, livePrepared, mayEmit⟩ :=
    laws.prepare tick timeOk live
  have preparedActual : chainPrepare R MB before.joined.lower tick = ok (offer, preparedLower) :=
    prepareEq.trans preparedSource
  cases call with
  | idle _ prepared _ _ _ =>
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (preparedActual.symm.trans prepared)
    exact ⟨h, livePrepared⟩
  | denied _ prepared _ _ _ _ _ =>
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (preparedActual.symm.trans prepared)
    exact ⟨h, livePrepared⟩
  | @sent _ staged header len buf bytes back _ prepared joinedPrepare size _ grant emitted _ =>
    obtain ⟨offered, stagedLower⟩ := Library.ok_pair_inj (preparedActual.symm.trans prepared)
    have sizeOk : buf.length = header.len.val := congrArg UScalar.val (grant.trans size.symm)
    obtain ⟨written, actualBytes, nativeEmit, _, liveWritten⟩ := (mayEmit header offered).2.2.1 buf sizeOk
    have expected : ifacePrepare Tcp Udp R MB before.joined tick =
        ok (some header, { before.joined with lower := staged.lower, pending := .Lower }) := by
      unfold ifacePrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare
        layer.prepare_through layer.prepare_lower
      have lowerPrepare := prepared
      unfold chainPrepare at lowerPrepare
      simp only [tick, lowerPrepare, bind_ok, uncurry_apply_pair]
    have pending : staged.pending = .Lower :=
      congrArg (fun s : Layers => s.pending) (Library.ok_pair_inj (joinedPrepare.symm.trans expected)).2
    unfold ifaceEmit layer.Chain.Insts.Fictionet_coreLayerLayer.emit layer.emit_through at emitted
    rw [pending, ← stagedLower, nativeEmit] at emitted
    simp only [bind_ok, Std.bind_assoc, uncurry_apply_pair] at emitted
    obtain ⟨_, _, emitted⟩ := Library.bind_ok_inv emitted
    have same : written = after.joined.lower :=
      congrArg (fun s : Layers => s.lower) (Library.ok_pair_inj emitted).1
    exact ⟨_, same ▸ liveWritten⟩

/-- Arbitrary-`okT` counterpart of `LowerCall.keeps_network_history`. -/
theorem LowerCall.keeps_network_history_at
    {headerEvidence : Option (Network R MB → Prop)}
    {Q A : Type} {api : Api (Network R MB) Q A}
    {bound back backUp networkInv sized sizedDown okT inside arrival}
    (laws : Lawful (networkTakes R MB) api bound back backUp networkInv sized sizedDown
      okT inside arrival headerEvidence)
    {before after : Point} {went : iface.Went} {frame : Option (Slice U8)} {history : _}
    (timeOk : okT before.concrete.ifaceState.stack.last_now)
    (live : networkInv before.joined.lower history)
    (call : LowerCall driver now Tcp Udp before went frame after) :
    ∃ history', networkInv after.joined.lower history' :=
  call.keeps_network_history_of_prepare_eq_at laws timeOk live rfl

/-- Arbitrary-`okT` counterpart of `TransportRetryNetworkWrite.keeps_network_history`. -/
theorem TransportRetryNetworkWrite.keeps_network_history_at
    {LQ LA IQ IA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {linkBound ipBound linkBack ipBack pairBack linkInv ipInv
      ipSized linkSized wireSized okT linkInside ipInside}
    {linkArrival ipArrival : _ → Prop}
    (linkLaws : Lawful linkTakes linkApi linkBound linkBack ipBack linkInv linkSized wireSized
      okT linkInside linkArrival)
    (ipLaws : Lawful (ipTakes R MB) ipApi ipBound ipBack pairBack ipInv ipSized linkSized
      okT ipInside ipArrival)
    {before after : Stack R MB} {pending pendingAfter : _} {history : _}
    (timeOk : okT before.last_now)
    (write : TransportRetryNetworkWrite before after)
    (live : ChainInv linkTakes (ipTakes R MB) linkInv ipInv ⟨before.link, before.ip, pending⟩ history) :
    ChainInv linkTakes (ipTakes R MB) linkInv ipInv ⟨after.link, after.ip, pendingAfter⟩ history := by
  obtain ⟨h₁, h₂, linkLive, ipLive, frame⟩ := live
  cases write with
  | unchanged link ip =>
    exact ⟨h₁, h₂, link.symm ▸ linkLive, ip.symm ▸ ipLive, frame⟩
  | ipWant request link want =>
    obtain ⟨written, ran, kept⟩ := ipLaws.want before.last_now timeOk request ipLive
    change (ipLayer R MB).want before.ip before.last_now request = ok written at ran
    have same := Library.ok_inj (ran.symm.trans want)
    exact ⟨h₁, h₂, link.symm ▸ linkLive, same ▸ kept, frame⟩
  | linkWant request ip want =>
    obtain ⟨_, ran, kept⟩ := linkLaws.want before.last_now timeOk request linkLive
    have same := Library.ok_inj (ran.symm.trans want)
    exact ⟨h₁, h₂, same ▸ kept, ip.symm ▸ ipLive, frame⟩

/-- Arbitrary-`okT` counterpart of `udp_retry_network_of_chain_inv`, covering all
three retry arms (`start`, `ipWant`, `linkWant`) at `okT ready.ifaceState.stack.last_now`. -/
theorem udp_retry_network_of_chain_inv_at
    {LQ LA IQ IA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {linkBound ipBound linkBack ipBack pairBack linkInv ipInv
      ipSized linkSized wireSized okT linkInside ipInside networkInside}
    {linkArrival ipArrival : _ → Prop}
    (linkLaws : Lawful linkTakes linkApi linkBound linkBack ipBack linkInv linkSized wireSized
      okT linkInside linkArrival)
    (ipLaws : Lawful (ipTakes R MB) ipApi ipBound ipBack pairBack ipInv ipSized linkSized
      okT ipInside ipArrival)
    (lowerLaws : Lawful (networkTakes R MB) (chainApi ipApi) (linkBound + ipBound)
      linkBack pairBack (ChainInv linkTakes (ipTakes R MB) linkInv ipInv) ipSized wireSized
      okT networkInside linkArrival)
    {ready after : State} {pending : layer.Pending (Frame U32)} {history : _}
    (timeOk : okT ready.ifaceState.stack.last_now)
    (start : ChainInv linkTakes (ipTakes R MB) linkInv ipInv
      ⟨ready.ifaceState.stack.link, ready.ifaceState.stack.ip, pending⟩ history) :
    UdpRetryNetwork ready after pending := by
  have prepare {network : Network R MB}
      (live : ChainInv linkTakes (ipTakes R MB) linkInv ipInv network history) :
      UdpRetryPrepare network ready.ifaceState.stack.last_now := by
    obtain ⟨offer, written, _, run, _⟩ :=
      lowerLaws.prepare ready.ifaceState.stack.last_now timeOk live
    exact ⟨offer, written, run⟩
  refine ⟨prepare start, ?_, ?_⟩
  · intro request waiting _ wanted
    obtain ⟨h₁, h₂, linkLive, ipLive, frame⟩ := start
    obtain ⟨written, actual, kept⟩ :=
      ipLaws.want ready.ifaceState.stack.last_now timeOk request ipLive
    change (ipLayer R MB).want ready.ifaceState.stack.ip ready.ifaceState.stack.last_now request =
      ok written at actual
    rw [wanted] at actual
    cases Library.ok_inj actual
    exact prepare ⟨h₁, h₂, linkLive, kept, frame⟩
  · intro request wanted ipKept
    obtain ⟨h₁, h₂, linkLive, ipLive, frame⟩ := start
    obtain ⟨written, actual, kept⟩ :=
      linkLaws.want ready.ifaceState.stack.last_now timeOk request linkLive
    change linkTakes.LayerInst.want ready.ifaceState.stack.link ready.ifaceState.stack.last_now request =
      ok written at actual
    rw [wanted] at actual
    cases Library.ok_inj actual
    rw [ipKept]
    exact prepare ⟨h₁, h₂, kept, ipLive, frame⟩

private theorem link_retry_after_want_at
    {s waiting : StackDriven.LinkState} {tick : U64}
    {request : Frame U32} {wake : U64}
    (want : linkTakes.LayerInst.want s tick request = ok waiting)
    (wakes : linkTakes.LayerInst.wake waiting = ok wake) :
    ∃ retry, linkTakes.LayerInst.want_retry s tick request = ok (some retry, waiting) := by
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want linkMem s tick request = _ at want
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake linkMem waiting = _ at wakes
  change ∃ retry, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
    linkMem s tick request = ok (some retry, waiting)
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
  rw [want, Std.bind_ok, wakes, Std.bind_ok]
  split
  · split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- Admitted-clock counterpart of `lower_live_ip_refused_to_call` at
`tick = before.concrete.ifaceState.stack.last_now` (`tick.val < U64.max`). -/
theorem lower_live_ip_refused_to_call_at
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {before : Point} {out : Stack R MB} {deviceOut : D} {answer : iface.Went}
    {link headed : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    {unit : layer.Header (Frame U32)} {why : fictionet_interface_datagrams.SendRefusal}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown linkLogs linkHistory}
    {IE IF IU IW IN : Type} {ipRfc : Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipLogs ipHistory ipWait ipArrival}
    (linkSpec : MeetsRfc linkTakes linkApi linkRfc
      linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown)
    (ipSpec : IpAdmittedClockSpec R MB ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival headerGuard)
    (tickCap : before.concrete.ifaceState.stack.last_now.val < U64.max)
    (linkLive : linkRel before.concrete.ifaceState.stack.link linkLogs linkHistory)
    (ipLive : ipRel before.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (related : Related before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (cache : before.concrete.ifaceState.stack.link_due.val =
      min before.concrete.ifaceState.stack.link.due.val before.concrete.ifaceState.stack.link.arp_due.val)
    (linkClock : before.concrete.ifaceState.stack.link.now.val ≤ before.concrete.ifaceState.stack.last_now.val)
    (ipClock : before.concrete.ifaceState.stack.ip.host.now.val ≤ before.concrete.ifaceState.stack.last_now.val)
    (empty : linkTakes.LayerInst.prepare before.concrete.ifaceState.stack.link
      before.concrete.ifaceState.stack.last_now = ok (none, link))
    (prepared : (ipLayer R MB).prepare before.concrete.ifaceState.stack.ip
      before.concrete.ifaceState.stack.last_now = ok (some unit, ip))
    (refusal : linkTakes.LayerInst.header link unit.requested = ok (.Never why, headed))
    (deviceSize : DeviceTransmitExact driver before.concrete.dev now)
    (returned : iface.egress.InterfaceOf.lower_step driver before.concrete.ifaceState.stack now
      before.concrete.dev = ok (answer, out, deviceOut)) :
    ∃ control joined frame,
      let next : Point := ⟨{ before.concrete with
        ifaceState := { before.concrete.ifaceState with stack := out }, dev := deviceOut }, control, joined⟩
      LowerCall driver now Tcp Udp before answer frame next ∧
      Related next.concrete.ifaceState next.concrete.sockets next.control next.joined := by
  let tick := before.concrete.ifaceState.stack.last_now
  have hT : callTime tick = tick.val := callTime_eq_val_of_lt_max tickCap
  obtain ⟨linkOffer, idleLink, _, linkPrep, idleLive, _⟩ := linkSpec.prepare tick linkLive
  obtain ⟨rfl, sameLink⟩ := Prod.mk.inj (Library.ok_inj (linkPrep.symm.trans empty))
  subst idleLink
  obtain ⟨ipOffer, preparedIp, _, ipPrep, _, _, ipOffers, _⟩ :=
    ipSpec.prepareAt tick ipLive (hT ▸ ipClock)
  obtain ⟨rfl, sameIp⟩ := Prod.mk.inj (Library.ok_inj (ipPrep.symm.trans prepared))
  subst preparedIp
  obtain ⟨nextIp, _, unsent, _⟩ := (ipOffers unit rfl).2.2.2.2.1 why
  have read := LinkEffect.header_answer_of_ok linkMem link headed unit.requested (.Never why) refusal
  have unchanged := LinkEffect.header_without_destination linkMem link unit.requested (.Never why)
    ((LinkEffect.header_effect linkMem link unit.requested (.Never why)).mp read)
    (fun _ impossible => by cases impossible)
  obtain ⟨offer, nextLink, _, second, _, _, linkOffers, _⟩ := linkSpec.prepare tick idleLive
  obtain ⟨native, chain⟩ := prepare_lower_ip_refused_any before.concrete.ifaceState.stack link nextLink
    ip nextIp unit why offer before.control.networkPending cache linkClock ipClock
    empty prepared unchanged unsent second
  refine lower_reprepare_to_call related native chain rfl rfl ?_ ?_ deviceSize returned
  · intro header selected; cases selected; exact link_prepare_least_zero link nextLink tick header second
  · intro header selected buffer len
    obtain ⟨sent, bytes, _, wrote, preserved, _⟩ := (linkOffers header selected).2.2.2.1 buffer len
    exact ⟨sent, bytes, wrote, preserved⟩

/-- Admitted-clock counterpart of `lower_live_ip_deferred_to_call` at
`tick = before.concrete.ifaceState.stack.last_now` (`tick.val < U64.max`). -/
theorem lower_live_ip_deferred_to_call_at
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {before : Point} {out : Stack R MB} {deviceOut : D} {answer : iface.Went}
    {link headed : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    {unit : layer.Header (Frame U32)}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown linkLogs linkHistory}
    {IE IF IU IW IN : Type} {ipRfc : Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipLogs ipHistory ipWait ipArrival}
    (linkSpec : MeetsRfc linkTakes linkApi linkRfc
      linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown)
    (ipSpec : IpAdmittedClockSpec R MB ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival headerGuard)
    (retryCalls : JoinCalls linkTakes.LayerInst (ipLayer R MB)
      (fun state history => ∃ log, ipRel state log history))
    (tickCap : before.concrete.ifaceState.stack.last_now.val < U64.max)
    (linkLive : linkRel before.concrete.ifaceState.stack.link linkLogs linkHistory)
    (ipLive : ipRel before.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (related : Related before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (cache : before.concrete.ifaceState.stack.link_due.val =
      min before.concrete.ifaceState.stack.link.due.val before.concrete.ifaceState.stack.link.arp_due.val)
    (linkClock : before.concrete.ifaceState.stack.link.now.val ≤ before.concrete.ifaceState.stack.last_now.val)
    (ipClock : before.concrete.ifaceState.stack.ip.host.now.val ≤ before.concrete.ifaceState.stack.last_now.val)
    (empty : linkTakes.LayerInst.prepare before.concrete.ifaceState.stack.link
      before.concrete.ifaceState.stack.last_now = ok (none, link))
    (prepared : (ipLayer R MB).prepare before.concrete.ifaceState.stack.ip
      before.concrete.ifaceState.stack.last_now = ok (some unit, ip))
    (later : linkTakes.LayerInst.header link unit.requested = ok (.Later, headed))
    (deviceSize : DeviceTransmitExact driver before.concrete.dev now)
    (returned : iface.egress.InterfaceOf.lower_step driver before.concrete.ifaceState.stack now
      before.concrete.dev = ok (answer, out, deviceOut)) :
    ∃ control joined frame,
      let next : Point := ⟨{ before.concrete with
        ifaceState := { before.concrete.ifaceState with stack := out }, dev := deviceOut }, control, joined⟩
      LowerCall driver now Tcp Udp before answer frame next ∧
      Related next.concrete.ifaceState next.concrete.sockets next.control next.joined := by
  let tick := before.concrete.ifaceState.stack.last_now
  have hT : callTime tick = tick.val := callTime_eq_val_of_lt_max tickCap
  obtain ⟨linkOffer, idleLink, _, linkPrep, idleLive, _⟩ := linkSpec.prepare tick linkLive
  obtain ⟨rfl, sameLink⟩ := Prod.mk.inj (Library.ok_inj (linkPrep.symm.trans empty))
  subst idleLink
  obtain ⟨ipOffer, preparedIp, _, ipPrep, _, _, ipOffers, _⟩ :=
    ipSpec.prepareAt tick ipLive (hT ▸ ipClock)
  obtain ⟨rfl, sameIp⟩ := Prod.mk.inj (Library.ok_inj (ipPrep.symm.trans prepared))
  subst preparedIp
  have read := LinkEffect.header_answer_of_ok linkMem link headed unit.requested .Later later
  have unchanged := LinkEffect.header_without_destination linkMem link unit.requested .Later
    ((LinkEffect.header_effect linkMem link unit.requested .Later).mp read)
    (fun _ impossible => by cases impossible)
  obtain ⟨waiting, _, want, waitingLive, _⟩ := linkSpec.want tick unit.requested idleLive
  obtain ⟨firstWake, wakes, _⟩ := linkSpec.wake waitingLive
  obtain ⟨retry, requested⟩ := link_retry_after_want_at want wakes
  obtain ⟨token, resolving, _⟩ := LinkEffect.resolving_v6_read waiting unit.requested
  obtain ⟨offer, nextLink, _, second, nextLive, _, linkOffers, _⟩ := linkSpec.prepare tick waitingLive
  obtain ⟨wake, finalWake, _⟩ := linkSpec.wake nextLive
  obtain ⟨deferredIp, _, deferred, deferredRel, _⟩ := (ipOffers unit rfl).2.2.2.2.2
  obtain ⟨nextIp, deferredFor, _⟩ := retryCalls.defer deferred ⟨_, deferredRel.1⟩
    (lowerRetryAfterPrepare offer retry tick wake)
  obtain ⟨native, chain⟩ := prepare_lower_ip_deferred_any before.concrete.ifaceState.stack link waiting nextLink
    ip nextIp unit offer before.control.networkPending retry wake cache linkClock ipClock
    empty prepared unchanged requested token resolving second finalWake deferredFor
  refine lower_reprepare_to_call related native chain rfl rfl ?_ ?_ deviceSize returned
  · intro header selected; cases selected; exact link_prepare_least_zero waiting nextLink tick header second
  · intro header selected buffer len
    obtain ⟨sent, bytes, _, wrote, preserved, _⟩ := (linkOffers header selected).2.2.2.1 buffer len
    exact ⟨sent, bytes, wrote, preserved⟩

/-- Full admitted-clock replay of `InterfaceOf.lower_step` under `RelatedByRows`
at `tick = point.concrete.ifaceState.stack.last_now` (`tick.val < U64.max`). -/
theorem lower_step_replay_by_rows_at
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {point : Point} {stack : Stack R MB} {dev : D} {answer : iface.Went}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown linkLogs linkHistory}
    {IE IF IU IW IN : Type} {ipRfc : Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipLogs ipHistory ipWait ipArrival}
    (linkSpec : MeetsRfc linkTakes linkApi linkRfc
      linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown)
    (ipSpec : IpAdmittedClockSpec R MB ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival headerGuard)
    (retryCalls : JoinCalls linkTakes.LayerInst (ipLayer R MB)
      (fun state history => ∃ log, ipRel state log history))
    (tickCap : point.concrete.ifaceState.stack.last_now.val < U64.max)
    (linkLive : linkRel point.concrete.ifaceState.stack.link linkLogs linkHistory)
    (ipLive : ipRel point.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (related : RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (ready : LowerStackReady point.concrete.ifaceState.stack)
    (ipSizeBound : HEADER.val + ipBound ≤ Usize.max)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (returned : iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
      point.concrete.dev = ok (answer, stack, dev)) :
    ∃ control joined output,
      let concrete := { point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev }
      let next : Point := ⟨concrete, control, joined⟩
      LowerCall driver now Tcp Udp point answer output next ∧
      RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined := by
  let sockets : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr :=
    { point.concrete.sockets with tcp := { point.concrete.sockets.tcp with
      host := { point.concrete.sockets.tcp.host with rows := point.joined.upper.first.rows } } }
  let view : Point := { point with concrete := { point.concrete with sockets } }
  have hexact : ∃ control joined frame,
      let next : Point := ⟨{ view.concrete with
        ifaceState := { view.concrete.ifaceState with stack }, dev }, control, joined⟩
      LowerCall driver now Tcp Udp view answer frame next ∧
      Related next.concrete.ifaceState next.concrete.sockets next.control next.joined := by
    let tick := view.concrete.ifaceState.stack.last_now
    have hT : callTime tick = tick.val := callTime_eq_val_of_lt_max tickCap
    obtain ⟨linkOffer, nextLink, _, linkPrep, nextLive, _⟩ := linkSpec.prepare tick linkLive
    cases linkOffer with
    | some offer =>
      exact lower_live_link_ready_to_call (before := view) linkSpec linkLive related.2
        ready.linkDue ready.linkClock linkPrep deviceExact returned
    | none =>
      obtain ⟨ipOffer, nextIp, _, ipPrep, _, _, ipOffers, _⟩ :=
        ipSpec.prepareAt tick ipLive (hT ▸ ready.ipClock)
      cases ipOffer with
      | none =>
        obtain ⟨control, joined, step, kept⟩ :=
          lower_both_idle_to_call (before := view) related.2 ready.linkDue ready.linkClock ready.ipClock
            linkPrep ipPrep returned
        exact ⟨control, joined, none, step, kept⟩
      | some unit =>
        obtain ⟨decision, headed, header, _, _, _, _⟩ := linkSpec.header unit.requested nextLive
        cases decision with
        | Now offer =>
          have linkFits := link_header_len_le_header header
          have ipFits := (ipOffers unit rfl).1
          obtain ⟨total, added, _⟩ := Library.ok_of_spec
            (Usize.add_spec (x := offer.len) (y := unit.len) (by omega))
          exact lower_ip_ready_to_call (before := view) related.2 ready.linkDue ready.linkClock ready.ipClock
            linkPrep ipPrep header added deviceExact returned
        | Never why =>
          exact lower_live_ip_refused_to_call_at (before := view) linkSpec ipSpec tickCap linkLive ipLive
            related.2 ready.linkDue ready.linkClock ready.ipClock linkPrep ipPrep header deviceExact returned
        | Later =>
          exact lower_live_ip_deferred_to_call_at (before := view) linkSpec ipSpec retryCalls tickCap
            linkLive ipLive related.2 ready.linkDue ready.linkClock ready.ipClock
            linkPrep ipPrep header deviceExact returned
  obtain ⟨control, joined, output, call, kept⟩ := hexact
  have layout := call.withSockets point.concrete.sockets
  have written : joined.upper.first.rows = point.joined.upper.first.rows :=
    congrArg (fun state => state.upper.first.rows) kept
  have call' : LowerCall driver now Tcp Udp point answer output
      ⟨{ point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev }, control, joined⟩ := by
    cases point; exact layout
  exact ⟨control, joined, output, call', ⟨by rw [written]; exact related.1, by rw [written]; exact kept⟩⟩

end AdmittedEgressTransfers

/-! ## Section 2: `AdmittedClockJoinedBundle` lower replay and local scheduled egress steps -/

section AdmittedLocalSteps

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
variable {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃}
variable {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {initial : Joined R MB TM UM B G C O U P Rows Addr}

local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "BundleAt" => fun (guard : Option (StackDriven.IpState R MB → Prop)) =>
  AdmittedClockJoinedBundle R MB tcp udp a₃ a₄
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial guard
local notation "Bundle" => BundleAt none

/-- Replay a native `InterfaceOf.lower_step` and carry the ceiling Link/IP
`ChainInv` (`IpRelAtCeiling Rel₂ T`) to its exact output at `T = stack.last_now`. -/
theorem lower_step_replay_of_network_history_at
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundle : BundleAt headerGuard} {point : Point} {answer : iface.Went} {stack : Stack R MB} {dev : D}
    {history : _}
    (tickCap : point.concrete.ifaceState.stack.last_now.val < U64.max)
    (network : ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ log, Rel₁ s log h)
      (IpRelAtCeiling Rel₂ point.concrete.ifaceState.stack.last_now) point.joined.lower history)
    (related : RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets
      point.control point.joined)
    (ready : LowerStackReady point.concrete.ifaceState.stack)
    (sizeBound : HEADER.val + b₂ ≤ Usize.max)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (step : iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
      point.concrete.dev = ok (answer, stack, dev)) :
    ∃ control joined output,
      let next : Point := ⟨{ point.concrete with
        ifaceState := { point.concrete.ifaceState with stack }, dev }, control, joined⟩
      LowerCall driver now Tcp Udp point answer output next ∧
      RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
      ∃ history', ChainInv linkTakes (ipTakes R MB) (fun s h => ∃ log, Rel₁ s log h)
        (IpRelAtCeiling Rel₂ point.concrete.ifaceState.stack.last_now) next.joined.lower history' := by
  have ⟨h₁, h₂, ⟨g₁, linkLive⟩, ⟨⟨g₂, ipLive⟩, _⟩, _⟩ := network
  rw [congrArg (fun state : Layers => state.lower.lower) related.2] at linkLive
  rw [congrArg (fun state : Layers => state.lower.upper) related.2] at ipLive
  obtain ⟨control, joined, output, call, kept⟩ :=
    lower_step_replay_by_rows_at bundle.m₁ bundle.m₂ bundle.insideRetry tickCap
      linkLive ipLive related ready sizeBound deviceExact step
  exact ⟨control, joined, output, call, kept,
    call.keeps_network_history_at (bundle.networkLawfulAtWithoutHeader _ tickCap) rfl network⟩

/-- Transport prepare at an `AdmittedLayerStatesLive` state supplies the IP
payload size `sz₂ unit.requested unit.len.val`. -/
theorem scheduled_transport_offer_sized_of_admitted_live
    {bundle : Bundle} {before : Layers} {tick : U64}
    {ready : TransportPair TM UM B G C O U P Rows Addr}
    {unit : layer.Header (IpSend U32 Unit)}
    (live : AdmittedLayerStatesLive bundle before)
    (prepared : (transportsTakes Tcp Udp).LayerInst.prepare before.upper tick =
      ok (some unit, ready)) :
    sz₂ unit.requested unit.len.val := by
  have transportLaws := pair_lawful (num := ipUpRouted) bundle.m₃.lawful bundle.m₄.lawful
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  obtain ⟨_, _, _, _, upperLive, _⟩ := live.outerInv
  obtain ⟨offer, _, _, ran, _, _, gave⟩ := transportLaws.prepare tick trivial upperLive
  have same := (Library.ok_pair_inj (ran.symm.trans prepared)).1
  subst offer
  exact (gave unit rfl).2.1

/-- Turn a staged emitter result into a `scheduledUpperSend` using
`OuterChainInvAtIpCeiling bundle T` (`T.val < U64.max`) to justify both slice lengths. -/
theorem scheduled_upper_send_of_admitted_ceiling
    {bundle : Bundle} {before after : Layers} {T : U64} {total : Usize}
    {upperPrepared : TransportPair TM UM B G C O U P Rows Addr}
    {lowerPrepared : Network R MB}
    {unit : layer.Header (IpSend U32 Unit)}
    {outer : layer.Header fictionet_interface_frames.Device}
    {input frame : Slice U8}
    (hCap : T.val < U64.max)
    (inv : OuterChainInvAtIpCeiling bundle T before)
    (prepared : (transportsTakes Tcp Udp).LayerInst.prepare before.upper T =
      ok (some unit, upperPrepared))
    (header : (networkTakes R MB).LayerInst.header before.lower unit.requested =
      ok (.Now outer, lowerPrepared))
    (totalLen : total.val = outer.len.val + unit.len.val)
    (inputLen : input.length = max total.val outer.least.val)
    (emitted : ifaceEmit Tcp Udp R MB
      ⟨lowerPrepared, upperPrepared, .Upper outer.len unit.requested total⟩ T input =
        ok (after, frame))
    (settled : after.pending = .Nothing) :
    ∃ room assembled, scheduledUpperSend (networkTakes R MB).LayerInst
      (transportsTakes Tcp Udp).LayerInst before T room assembled =
      ok (some (after, frame.val)) := by
  have networkLaws := bundle.networkLawfulAt T hCap
  have transportLaws := pair_lawful (num := ipUpRouted)
    (Lawful.weaken_okT (okT' := fun now => now = T) (fun _ _ => trivial) bundle.m₃.lawful)
    (Lawful.weaken_okT (okT' := fun now => now = T) (fun _ _ => trivial) bundle.m₄.lawful)
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  obtain ⟨_, hInv⟩ := inv
  obtain ⟨emitLength, wrapLength⟩ := scheduledUpperSend.write_lengths
    networkLaws.unlessoned transportLaws rfl hInv prepared header totalLen
  cases after with
  | mk lower upper pending =>
    cases settled
    exact scheduled_upper_send_of_iface_emit prepared header totalLen inputLen
      emitLength wrapLength emitted

/-- Local single-step `OuterChainInvAtIpCeiling bundle T` preservation across `scheduledUpperSend`. -/
theorem outerChainInvAtIpCeiling_of_scheduledUpperSend
    {bundle : Bundle} {T : U64} (hCap : T.val < U64.max)
    {before after : Layers} {room assembled : Slice U8} {bytes : List U8}
    (inv : OuterChainInvAtIpCeiling bundle T before)
    (send : scheduledUpperSend (networkTakes R MB).LayerInst
      (transportsTakes Tcp Udp).LayerInst before T room assembled = ok (some (after, bytes))) :
    OuterChainInvAtIpCeiling bundle T after := by
  have hP := pair_lawful (num := ipUpRouted)
    (Lawful.weaken_okT (okT' := fun now => now = T) (fun _ _ => trivial) bundle.m₃.lawful)
    (Lawful.weaken_okT (okT' := fun now => now = T) (fun _ _ => trivial) bundle.m₄.lawful)
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  obtain ⟨_, hInv⟩ := inv
  obtain ⟨_, _, _, kept⟩ := scheduledUpperSend.keeps_history
    (bundle.networkLawfulAt T hCap).unlessoned hP rfl hInv send
  exact ⟨_, kept⟩

/-- Local single-step `OuterChainInvAtIpCeiling bundle T` preservation across `scheduledUpperReserve`. -/
theorem outerChainInvAtIpCeiling_of_scheduledUpperReserve
    {bundle : Bundle} {T : U64} (hCap : T.val < U64.max)
    {before after : Layers} {grant : Usize}
    (inv : OuterChainInvAtIpCeiling bundle T before)
    (reserve : scheduledUpperReserve (networkTakes R MB).LayerInst
      (transportsTakes Tcp Udp).LayerInst before T = ok (some (after, grant))) :
    OuterChainInvAtIpCeiling bundle T after := by
  have hP := pair_lawful (num := ipUpRouted)
    (Lawful.weaken_okT (okT' := fun now => now = T) (fun _ _ => trivial) bundle.m₃.lawful)
    (Lawful.weaken_okT (okT' := fun now => now = T) (fun _ _ => trivial) bundle.m₄.lawful)
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  obtain ⟨_, hInv⟩ := inv
  obtain ⟨_, _, kept⟩ := scheduledUpperReserve.keeps_history
    (bundle.networkLawfulAt T hCap).unlessoned hP rfl hInv reserve
  exact ⟨_, kept⟩

/-- Local single-step `OuterChainInvAtIpCeiling bundle T` preservation across `scheduledUpperRetry`. -/
theorem outerChainInvAtIpCeiling_of_scheduledUpperRetry
    {bundle : Bundle} {T : U64} (hCap : T.val < U64.max)
    {before after : Layers}
    (inv : OuterChainInvAtIpCeiling bundle T before)
    (retry : scheduledUpperRetry (networkTakes R MB).LayerInst
      (transportsTakes Tcp Udp).LayerInst before T = ok (some after)) :
    OuterChainInvAtIpCeiling bundle T after := by
  have hP := pair_lawful (num := ipUpRouted)
    (Lawful.weaken_okT (okT' := fun now => now = T) (fun _ _ => trivial) bundle.m₃.lawful)
    (Lawful.weaken_okT (okT' := fun now => now = T) (fun _ _ => trivial) bundle.m₄.lawful)
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  obtain ⟨_, hInv⟩ := inv
  exact scheduledUpperRetry.keeps_history
    (bundle.networkLawfulAt T hCap).unlessoned hP
    ((bundle.outerResAt T).unlessoned ipLessonCall ipLessonAnswer) rfl hInv retry

/-- Local single-step `OuterChainInvAtIpCeiling bundle T` preservation across an idle lower prepare. -/
theorem outerChainInvAtIpCeiling_of_lower_prepare_none
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundle : BundleAt headerGuard} {T : U64} (hCap : T.val < U64.max)
    {before : Layers} {lower : Network R MB}
    (inv : OuterChainInvAtIpCeiling bundle T before)
    (idle : (networkTakes R MB).LayerInst.prepare before.lower T = ok (none, lower)) :
    OuterChainInvAtIpCeiling bundle T { before with lower } := by
  obtain ⟨_, hInv⟩ := inv
  obtain ⟨_, _, kept⟩ := chain_lower_prepare_none (bundle.networkLawfulAtWithoutHeader T hCap).unlessoned rfl hInv idle
  exact ⟨_, kept⟩

/-- Local single-step `OuterChainInvAtIpCeiling bundle T` preservation across an idle TCP prepare. -/
theorem outerChainInvAtIpCeiling_of_tcp_prepare_none
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundle : BundleAt headerGuard} {T tick : U64} {before : Layers} {written : fictionet_layer_tcp.Tcp TM B G C O}
    (inv : OuterChainInvAtIpCeiling bundle T before)
    (idle : (StackHeadlineJoin.tcpTakes Tcp).LayerInst.prepare before.upper.first tick = ok (none, written)) :
    OuterChainInvAtIpCeiling bundle T { before with upper := { before.upper with first := written } } := by
  obtain ⟨_, hInv⟩ := inv
  obtain ⟨_, _, kept⟩ := chain_pair_first_prepare_none bundle.m₃.lawful trivial hInv idle
  exact ⟨_, kept⟩

/-- Local single-step `OuterChainInvAtIpCeiling bundle T` preservation across an idle UDP prepare. -/
theorem outerChainInvAtIpCeiling_of_udp_prepare_none
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundle : BundleAt headerGuard} {T tick : U64} {before : Layers} {written : fictionet_layer_udp.Udp UM U P Rows Addr}
    (inv : OuterChainInvAtIpCeiling bundle T before)
    (idle : (StackHeadlineJoin.udpTakes Udp).LayerInst.prepare before.upper.second tick = ok (none, written)) :
    OuterChainInvAtIpCeiling bundle T { before with upper := { before.upper with second := written } } := by
  obtain ⟨_, hInv⟩ := inv
  obtain ⟨_, _, kept⟩ := chain_pair_second_prepare_none bundle.m₄.lawful trivial hInv idle
  exact ⟨_, kept⟩

end AdmittedLocalSteps

#print axioms ip_admitted_wrap_length
#print axioms LowerCall.keeps_network_history_of_prepare_eq_at
#print axioms LowerCall.keeps_network_history_at
#print axioms TransportRetryNetworkWrite.keeps_network_history_at
#print axioms udp_retry_network_of_chain_inv_at
#print axioms lower_live_ip_refused_to_call_at
#print axioms lower_live_ip_deferred_to_call_at
#print axioms lower_step_replay_by_rows_at
#print axioms lower_step_replay_of_network_history_at
#print axioms scheduled_transport_offer_sized_of_admitted_live
#print axioms scheduled_upper_send_of_admitted_ceiling
#print axioms outerChainInvAtIpCeiling_of_scheduledUpperSend
#print axioms outerChainInvAtIpCeiling_of_scheduledUpperReserve
#print axioms outerChainInvAtIpCeiling_of_scheduledUpperRetry
#print axioms outerChainInvAtIpCeiling_of_lower_prepare_none
#print axioms outerChainInvAtIpCeiling_of_tcp_prepare_none
#print axioms outerChainInvAtIpCeiling_of_udp_prepare_none

end StackGlue.Poll
