import StackProofs.Top.Glue.PollPublicIngressSingleLower
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllTransports
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressNotice
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressFrames

/-! # Standalone `poll_ingress_single` on the public history

Arrivals, the acquisition mark, the closing sweep, the notice loop and the quiet
transport pull are proved here from the native calls. Three inputs stay with the
lanes that own them, each the law of one native call: the slow sync, `failed_v6`,
and a UDP report pull. Nothing is assumed of a delivery or of the whole call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec StackEffect
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

variable (R MB TM UM TE UE B G C O U P Rows Addr) in
/-- The receipts of the three calls whose laws are inputs. -/
structure PublicSourceLocalReceipts where
  Synced : iface.InterfaceOf R MB → PublicSourceHistory → Socks → PublicSourceHistory → Socks → Prop
  Failed : U64 → U64 → PublicSourceHistory → Socks → PublicSourceHistory → Socks → Prop
  Pulled : U64 → PublicSourceHistory → UdpSocks → PublicSourceHistory → UdpSocks → Prop

/-- The laws of those calls, each at one native call from a reached history. -/
structure PublicSourceLocalLaws (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (receipts : PublicSourceLocalReceipts R MB TM UM TE UE B G C O U P Rows Addr) : Prop where
  sync : ∀ {s : iface.InterfaceOf R MB} {history : PublicSourceHistory} {before after : Socks},
    StackUdpSourcesValid s.stack → history.OnRows udp c₀ facts₀ n before →
    iface.InterfaceOf.sync_sockets_slow tcp udp s before = ok after →
    ∃ final, receipts.Synced s history before final after ∧ final.OnRows udp c₀ facts₀ n after ∧ history.Grows final
  failed : PublicSourceFailedLaw tcp udp c₀ facts₀ n receipts.Failed
  /-- Asked only where UDP owes a report or has a row to try. -/
  pulled : ∀ {now : U64} {history : PublicSourceHistory} {before : Socks} {us : UdpSocks} {handed : Bool},
    history.OnRows udp c₀ facts₀ n before →
    (before.udp.udp.send_error ≠ none ∨ sockets.udp.UdpSockets.waiting udp before.udp = ok true) →
    sockets.udp.UdpSockets.pull_all udp before.udp now = ok (handed, us) →
    ∃ final, receipts.Pulled now history before.udp final us ∧
      final.OnRows udp c₀ facts₀ n { before with udp := us } ∧ history.Grows final

/-- The receipt of one call at the sockets. Only these take them. -/
inductive PublicSourceIngressDid (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (receipts : PublicSourceLocalReceipts R MB TM UM TE UE B G C O U P Rows Addr) :
    IngressSingleCall → PublicSourceHistory → State → PublicSourceHistory → State → Prop
  | sync {history final : PublicSourceHistory} {a b : State}
      (synced : receipts.Synced a.ifaceState history a.sockets final b.sockets) :
      PublicSourceIngressDid tcp udp c₀ facts₀ n receipts .sync history a final b
  /-- The TCP table's clock is the stack's, and the rest of the set is as it was. -/
  | clock {history : PublicSourceHistory} {a b : State} {timestamp eff : time.Instant}
      (same_ : b.sockets = clockedSockets a.sockets b.ifaceState.stack.last_now) :
      PublicSourceIngressDid tcp udp c₀ facts₀ n receipts (.clock timestamp eff) history a history b
  | mark {history : PublicSourceHistory} {a b : State} {active : Bool} (same_ : b.sockets.udp = a.sockets.udp) :
      PublicSourceIngressDid tcp udp c₀ facts₀ n receipts (.mark active) history a history b
  | notices {history final : PublicSourceHistory} {a b : State} {link : DrainLink} {ip : DrainIp R MB}
      (steps : PublicSourceNotices tcp udp c₀ facts₀ n receipts.Failed a.ifaceState.stack.last_now
        a.ifaceState.stack.link a.ifaceState.stack.ip history a.sockets link ip final b.sockets)
      (settled : Stack.sync_link_due { a.ifaceState.stack with link := link, ip := ip } = ok b.ifaceState.stack) :
      PublicSourceIngressDid tcp udp c₀ facts₀ n receipts .notices history a final b
  /-- TCP's reports, then UDP's if it was asked. -/
  | transports {history final : PublicSourceHistory} {a b : State}
      {tcpReads : List (TcpNotice × sockets.tcp.TcpSockets TM TE B G C O)}
      {middle : sockets.tcp.TcpSockets TM TE B G C O}
      (reads : TcpPullReportReads tcp a.ifaceState.stack.last_now a.sockets.tcp tcpReads middle)
      (drained : middle.host.reports_owed = false)
      (calls : TransportPullCalls tcp udp a.ifaceState.stack.last_now a.sockets tcpReads middle b.sockets.udp_quiet
        b.sockets)
      (answers : (b.sockets.udp_quiet = true ∧ b.sockets.udp = a.sockets.udp ∧ final = history) ∨
        (b.sockets.udp_quiet = false ∧
          receipts.Pulled a.ifaceState.stack.last_now history a.sockets.udp final b.sockets.udp)) :
      PublicSourceIngressDid tcp udp c₀ facts₀ n receipts .transports history a final b
  /-- The frame changed no send queue, no check of an entry, no lookup and no owed
  refusal. -/
  | deliver {history : PublicSourceHistory} {a b : State} {frame : Slice U8}
      {events : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem}
      {gained : List UdpRxGain}
      (ingress : PublicSourceIngress udp c₀ facts₀ n history a.sockets
        b.sockets events pulls gained) :
      PublicSourceIngressDid tcp udp c₀ facts₀ n receipts (.deliver frame) history a (history.ingress events pulls) b
  | finish {history : PublicSourceHistory} {a b : State} {changed : Bool}
      (same_ : b.sockets.udp = a.sockets.udp) :
      PublicSourceIngressDid tcp udp c₀ facts₀ n receipts (.finish changed) history a history b
  | keep {history : PublicSourceHistory} {a b : State} {changed : Bool} (same_ : b.sockets.udp = a.sockets.udp) :
      PublicSourceIngressDid tcp udp c₀ facts₀ n receipts (.keep changed) history a history b

variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
variable {six : StartSix} {ctor : Whole.State → Prop}
variable {receipts : PublicSourceLocalReceipts R MB TM UM TE UE B G C O U P Rows Addr}

/-- The sweep at the end of a call writes TCP only. -/
private theorem finish_keeps_udp {before after : Socks} {now : U64} {changed : Bool}
    (run : sockets.upper.SocketSet.finish_poll tcp udp before now = ok (changed, after)) :
    after.udp = before.udp := by
  unfold sockets.upper.SocketSet.finish_poll at run
  exact coldWildcard_finish_egress_poll_udp (before := { before with tcp := { before.tcp with now } }) run

/-- The history reads the UDP sockets of a set and nothing else. -/
private theorem on_rows_of_udp {history : PublicSourceHistory} {set set' : Socks} (same_ : set'.udp = set.udp)
    (at_ : history.OnRows udp c₀ facts₀ n set) : history.OnRows udp c₀ facts₀ n set' := by
  unfold PublicSourceHistory.OnRows at *; rw [same_]; exact at_

theorem public_source_ingress_socket_laws
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (layerFacts : LayerFactsOf c₀ facts₀) (local_ : PublicSourceLocalLaws tcp udp c₀ facts₀ n receipts)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h) (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val) :
    IngressSingleSocketLaws driver tcp udp pack laws ipCfg e4 g4 g6 six ctor
      (fun (history : PublicSourceHistory) (set : Socks) => history.OnRows udp c₀ facts₀ n set)
      (fun call history a final b => PublicSourceIngressDid tcp udp c₀ facts₀ n receipts call history a final b ∧
        history.Grows final) := by
  intro call log history a b takes ran live at_
  cases ran with
  | configure | addresses | receive | acquiring | release => cases takes
  | clock =>
    exact ⟨history, ⟨.clock rfl, .refl _⟩, on_rows_of_udp rfl at_⟩
  | sync run =>
    obtain ⟨final, synced, at_', grows⟩ := local_.sync live.sources at_ run
    exact ⟨final, ⟨.sync synced, grows⟩, at_'⟩
  | mark run =>
    have same_ := refresh_ipv4_bootstrap_udp_frame run
    exact ⟨history, ⟨.mark same_, .refl _⟩, on_rows_of_udp same_ at_⟩
  | notices due run =>
    obtain ⟨_, _, final, steps, settled, at_', grows⟩ :=
      publicSource_drain_link_up_steps tcp udp storage entries local_.failed at_ run
    exact ⟨final, ⟨.notices steps settled, grows⟩, at_'⟩
  | @transports _ next run =>
    obtain ⟨tcpReads, middle, reads, drained, _, calls⟩ := socket_pull_transports_calls run
    have whole := calls
    generalize flag : next.udp_quiet = quiet at calls
    cases calls with
    | quiet =>
      exact ⟨history, ⟨.transports reads drained whole (.inl ⟨rfl, rfl, rfl⟩), .refl _⟩, on_rows_of_udp rfl at_⟩
    | drained pulled asked =>
      obtain ⟨final, did, at_', grows⟩ := local_.pulled at_ asked pulled
      exact ⟨final, ⟨.transports reads drained whole (.inr ⟨rfl, did⟩), grows⟩, on_rows_of_udp rfl at_'⟩
  | deliver run =>
    obtain ⟨_, aligned, atClock, _⟩ := live.lower.deliver_at_clock run
    obtain ⟨_, _, _, _, events, pulls, _, _, ingress⟩ := publicSource_deliver_configured_frame tcp udp
      (before := a.sockets) storage entries layerFacts pack hands ipMtu
      aligned.link aligned.ip aligned.clock (on_rows_of_udp rfl at_) atClock
    exact ⟨_, ⟨.deliver ingress, events, _, rfl, rfl⟩, ingress.at_⟩
  | finish run =>
    have same_ := finish_keeps_udp run
    exact ⟨history, ⟨.finish same_, .refl _⟩, on_rows_of_udp same_ at_⟩
  | keep => exact ⟨history, ⟨.keep rfl, .refl _⟩, on_rows_of_udp rfl at_⟩

/-- What one native public `poll_ingress_single` from any reached history did, with
nothing asked of the storage. Without a frame the interface, UDP and the history are
those of the state `ready`, and nothing is delivered or released. `configured`
is asked only of the `routes_due` this call entered. -/
def PublicSourceIngressSingleReturns (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (receipts : PublicSourceLocalReceipts R MB TM UM TE UE B G C O U P Rows Addr)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128)
    (six : StartSix) (ctor : Whole.State → Prop) : Prop :=
  ∀ {start out : State} {timestamp : time.Instant} {answer : iface.PollIngressSingleResult}
    {log : IngressLowerLog E} {history : PublicSourceHistory},
    IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor log start.ifaceState.stack →
    history.OnRows udp c₀ facts₀ n start.sockets →
    (∀ {eff : time.Instant} {timed cfg : iface.InterfaceOf R MB} {log : IngressLowerLog E},
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed) → timed.changed = true →
      iface.InterfaceOf.routes_due timed = ok cfg → IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor log timed.stack →
      ∃ log' linkCrossed ipCrossed, IngressLowerGained [] log log' linkCrossed ipCrossed ∧
        IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor log' cfg.stack) →
    iface.ingress.InterfaceOf.poll_ingress_single driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple) →
    ∃ eff timed cfg acquiring active ready frame entry rest,
    ∃ (first last : IngressLowerLog E × PublicSourceHistory), ∃ linkCrossed ipCrossed,
      IngressSingleRun driver tcp udp timestamp start eff timed cfg acquiring active ready frame answer out ∧
      IngressEntryShape acquiring active entry ∧ IngressReceiveShape eff acquiring active frame rest ∧
      IngressSingleReceipt driver tcp udp
        (IngressSingleLive pack laws ipCfg e4 g4 g6 six ctor fun history set => history.OnRows udp c₀ facts₀ n set)
        (IngressSingleDid tcp udp fun call history a final b =>
          PublicSourceIngressDid tcp udp c₀ facts₀ n receipts call history a final b ∧ history.Grows final)
        (log, history) start
        (.clock timestamp eff :: (if timed.changed then [.configure] else []) ++ entry) first ready ∧
      IngressSingleReceipt driver tcp udp
        (IngressSingleLive pack laws ipCfg e4 g4 g6 six ctor fun history set => history.OnRows udp c₀ facts₀ n set)
        (IngressSingleDid tcp udp fun call history a final b =>
          PublicSourceIngressDid tcp udp c₀ facts₀ n receipts call history a final b ∧ history.Grows final)
        first ready rest last out ∧
      IngressLowerGained frame.toList log last.1 linkCrossed ipCrossed ∧
      IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor last.1 out.ifaceState.stack ∧
      last.2.OnRows udp c₀ facts₀ n out.sockets ∧ history.Grows last.2 ∧
      (frame = none → out.ifaceState = ready.ifaceState ∧ out.sockets.udp = ready.sockets.udp ∧ last.2 = first.2)

private theorem receipt_grows {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
    {h h' : IngressLowerLog E × PublicSourceHistory} {a b : State} {calls : List IngressSingleCall}
    (receipt : IngressSingleReceipt driver tcp udp
      (IngressSingleLive pack laws ipCfg e4 g4 g6 six ctor fun history set => history.OnRows udp c₀ facts₀ n set)
      (IngressSingleDid tcp udp fun call history a final b =>
        PublicSourceIngressDid tcp udp c₀ facts₀ n receipts call history a final b ∧ history.Grows final)
      h a calls h' b) : h.2.Grows h'.2 := by
  induction receipt with
  | done => exact .refl _
  | call _ _ did _ next =>
    refine PublicSourceHistory.Grows.trans ?_ next
    have one := did.sockets
    split at one
    · exact one.2
    · rw [one.1]; exact .refl _

/-- The calls that end the poll leave UDP and the history. -/
private theorem PublicSourceIngressDid.ended {call : IngressSingleCall} {history final : PublicSourceHistory} {a b : State}
    (did : PublicSourceIngressDid tcp udp c₀ facts₀ n receipts call history a final b) :
    match call with
    | .finish _ | .keep _ => b.sockets.udp = a.sockets.udp ∧ final = history
    | _ => True := by
  cases did <;> trivial

theorem public_source_ingress_single
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (layerFacts : LayerFactsOf c₀ facts₀) (local_ : PublicSourceLocalLaws tcp udp c₀ facts₀ n receipts)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h) (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val) :
    PublicSourceIngressSingleReturns driver tcp udp c₀ facts₀ n receipts pack laws ipCfg e4 g4 g6 six ctor := by
  intro start out timestamp answer log history lower initial configured run
  obtain ⟨eff, timed, cfg, acquiring, active, ready, frame, entry, rest, first, last, run, shape, tail, before,
      after⟩ :=
    ingress_single_reached (ingress_single_laws hands ipMtu
      (public_source_ingress_socket_laws storage entries layerFacts local_ pack laws hands ipMtu))
      (h := (log, history)) ⟨lower, initial⟩
      (by
        rintro eff timed cfg ⟨log, history⟩ advance marked routes ⟨lower, at_⟩
        obtain ⟨log', linkCrossed, ipCrossed, gained, lower'⟩ := configured advance marked routes lower
        exact ⟨(log', history), ⟨⟨_, _, gained, nofun⟩, rfl, rfl⟩, lower', at_⟩) run
  have whole := before.append after
  obtain ⟨linkCrossed, ipCrossed, gained⟩ := whole.gained
  refine ⟨eff, timed, cfg, acquiring, active, ready, frame, entry, rest, first, last, linkCrossed, ipCrossed, run,
    shape, tail, before, after, ?_, after.ends.2.1.1, after.ends.2.1.2, receipt_grows whole, fun none_ => ?_⟩
  · have frames : (IngressSingleCall.clock timestamp eff ::
        (if timed.changed then [IngressSingleCall.configure] else []) ++ entry ++ rest).flatMap
        IngressSingleCall.delivered = frame.toList := by
      rw [List.flatMap_append, List.flatMap_append, shape.delivered, tail.delivered]
      cases timed.changed <;> rfl
    rwa [frames] at gained
  · subst none_
    refine ⟨(run.receive.none_iff.2 rfl).1, ?_⟩
    cases tail
    obtain _ | ⟨_, _, received, _ | ⟨_, _, finished, _ | ⟨_, _, kept, _ | _⟩⟩⟩ := after
    obtain ⟨history_, same_⟩ := received.sockets
    obtain ⟨finished, finishedHistory⟩ := finished.sockets.1.ended
    obtain ⟨kept, keptHistory⟩ := kept.sockets.1.ended
    exact ⟨kept.trans (finished.trans (congrArg _ same_)), keptHistory.trans (finishedHistory.trans history_)⟩

#print axioms public_source_ingress_socket_laws
#print axioms public_source_ingress_single

end StackGlue.Poll
