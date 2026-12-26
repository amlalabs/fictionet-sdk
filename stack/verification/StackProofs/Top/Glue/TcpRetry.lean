import StackProofs.Top.Glue.LookupRetry
import StackProofs.Top.Glue.TcpPrepare
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Stack.SyncLinkDue

/-! # TCP preparation when the network cannot send

The joined preparation runs the lower step after a wait or refusal.
The split stack returns Retry at the same transport writeback, before
its separate lower preparation. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (transportsTakes networkTakes ifacePrepare ipLayer ipTakes ipLearns linkTakes linkTold)
open StackEffect.Tx (ipMem linkMem)

variable {R MB : Usize} {T B G C O X U P D A : Type}
variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
variable (udp : fictionet_layer_udp.memory.Memory X U P D A)

/-- The joined wait defers TCP and keeps the lower prepare's entire answer. -/
theorem iface_prepare_tcp_wait_after_lower (s : Stack R MB)
    (t offered marked next : fictionet_layer_tcp.Tcp T B G C O) (u uIdle : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (startNetwork : _) (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit))
    (initial headerState waiting finalNetwork : _) (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (tcpReady : (tcpLayer tcp).prepare t s.last_now = ok (some offer, offered))
    (udpIdle : s.turn = .Second → (udpLayer udp).prepare u s.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare startNetwork s.last_now = ok (none, initial))
    (header : (networkTakes R MB).LayerInst.header initial offer.requested = ok (.Later, headerState))
    (want : (networkTakes R MB).LayerInst.want headerState s.last_now offer.requested = ok waiting)
    (token : Option U128)
    (resolving : (networkTakes R MB).LayerInst.resolving_v6 waiting offer.requested = ok (token, waiting))
    (recorded : (match (generalizing := false) token with
      | none => ok offered
      | some resolution => (tcpLayer tcp).waiting_for_v6 offered resolution) = ok marked)
    (deferred : (tcpLayer tcp).deferred marked s.last_now = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare waiting s.last_now = ok (lowerOffer, finalNetwork)) :
    ifacePrepare tcp udp R MB
      ⟨startNetwork, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨next, fictionet_layer_tcp.PROTOCOL,
        udp_after_preference s.turn u uIdle, fictionet_layer_udp.PROTOCOL, .Second, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
  have selected := pair_prepare_tcp_ready tcp udp t offered u uIdle s.turn holder s.last_now offer tcpReady udpIdle
  have pairWait : (match (generalizing := false) token with
      | none => ok ⟨offered, fictionet_layer_tcp.PROTOCOL, udp_after_preference s.turn u uIdle,
          fictionet_layer_udp.PROTOCOL, .First, holder⟩
      | some resolution => (transportsTakes tcp udp).LayerInst.waiting_for_v6
          ⟨offered, fictionet_layer_tcp.PROTOCOL, udp_after_preference s.turn u uIdle,
            fictionet_layer_udp.PROTOCOL, .First, holder⟩ resolution) =
      ok ⟨marked, fictionet_layer_tcp.PROTOCOL, udp_after_preference s.turn u uIdle,
        fictionet_layer_udp.PROTOCOL, .First, holder⟩ := by
    cases token with
    | none =>
      obtain rfl := (Library.ok_inj recorded).symm
      rfl
    | some token =>
      unfold transportsTakes
      dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
        layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
      unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.waiting_for_v6
      change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6
        tcp offered token = ok marked at recorded
      simp only [recorded, bind_ok]
  have pairDeferred : (transportsTakes tcp udp).LayerInst.deferred
      ⟨marked, fictionet_layer_tcp.PROTOCOL, udp_after_preference s.turn u uIdle,
        fictionet_layer_udp.PROTOCOL, .First, holder⟩ s.last_now =
      ok ⟨next, fictionet_layer_tcp.PROTOCOL, udp_after_preference s.turn u uIdle,
        fictionet_layer_udp.PROTOCOL, .Second, holder⟩ := by
    unfold transportsTakes
    dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
      layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred
    change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
      tcp marked s.last_now = _ at deferred
    simp only [deferred, ↓reduceIte, bind_ok]
  unfold ifacePrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
  rw [quiet, bind_ok, uncurry_apply_pair, selected, bind_ok, uncurry_apply_pair]
  dsimp only
  dsimp only [networkTakes, layer.Chain.Insts.Fictionet_coreLayerTakes,
    layer.Chain.Insts.Fictionet_coreLayerLayer] at header want resolving lower
  dsimp only [transportsTakes,
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
    at pairWait pairDeferred
  simp only [header, want, resolving, layer.prepare_lower, lower, bind_ok, uncurry_apply_pair]
  cases token <;> dsimp only at pairWait ⊢ <;> rw [pairWait, bind_ok, pairDeferred] <;>
    cases lowerOffer <;> simp only [bind_ok, uncurry_apply_pair, Option.elim]

/-- The joined wait defers TCP and keeps the lower prepare's entire answer. -/
theorem iface_prepare_tcp_wait (s : Stack R MB)
    (t offered marked next : fictionet_layer_tcp.Tcp T B G C O) (u uIdle : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner : layer.Pending (Frame U32)) (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit))
    (initial headerState waiting finalNetwork : _) (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (tcpReady : (tcpLayer tcp).prepare t s.last_now = ok (some offer, offered))
    (udpIdle : s.turn = .Second → (udpLayer udp).prepare u s.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, inner⟩ s.last_now = ok (none, initial))
    (header : (networkTakes R MB).LayerInst.header initial offer.requested = ok (.Later, headerState))
    (want : (networkTakes R MB).LayerInst.want headerState s.last_now offer.requested = ok waiting)
    (token : Option U128)
    (resolving : (networkTakes R MB).LayerInst.resolving_v6 waiting offer.requested = ok (token, waiting))
    (recorded : (match (generalizing := false) token with
      | none => ok offered
      | some resolution => (tcpLayer tcp).waiting_for_v6 offered resolution) = ok marked)
    (deferred : (tcpLayer tcp).deferred marked s.last_now = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare waiting s.last_now = ok (lowerOffer, finalNetwork)) :
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨next, fictionet_layer_tcp.PROTOCOL,
        udp_after_preference s.turn u uIdle, fictionet_layer_udp.PROTOCOL, .Second, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) :=
  iface_prepare_tcp_wait_after_lower tcp udp s t offered marked next u uIdle holder ⟨s.link, s.ip, inner⟩ outer
    offer initial headerState waiting finalNetwork lowerOffer tcpReady udpIdle quiet header want token resolving
    recorded deferred lower

/-- IP's wait and its resulting requests are identical on both media.
The fast path leaves the lower preparation for the retry caller. -/
theorem prepare_tcp_ip_wait_after_lower (s : Stack R MB)
    (t offered next : fictionet_layer_tcp.Tcp T B G C O) (u uIdle : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (startNetwork : _) (nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (ip finalNetwork : _)
    (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (tcpReady : (tcpLayer tcp).prepare t s.last_now = ok (some offer, offered))
    (udpIdle : s.turn = .Second → (udpLayer udp).prepare u s.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare startNetwork s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (waiting : (ipLayer R MB).header s.ip offer.requested = ok (.Later, s.ip))
    (want : (ipLayer R MB).want s.ip s.last_now offer.requested = ok ip)
    (noResolution : (networkTakes R MB).LayerInst.resolving_v6 ⟨s.link, ip, nextInner⟩ offer.requested =
      ok (none, ⟨s.link, ip, nextInner⟩))
    (deferred : (tcpLayer tcp).deferred offered s.last_now = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨s.link, ip, nextInner⟩ s.last_now =
      ok (lowerOffer, finalNetwork)) :
    tx.Stack.prepare_tcp_ip tcp s t = ok (.Retry, { s with ip, turn := .Second }, next) ∧
    tx.Stack.prepare_tcp_eth tcp s t = ok (.Retry, { s with ip, turn := .Second }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨startNetwork, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨next, fictionet_layer_tcp.PROTOCOL,
        udp_after_preference s.turn u uIdle, fictionet_layer_udp.PROTOCOL, .Second, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
  have fastHeader := tx_ip_header_nonready_eq s .First offer.requested .Later waiting
    (fun _ impossible => by cases impossible)
  have networkHeader : (networkTakes R MB).LayerInst.header ⟨s.link, s.ip, nextInner⟩ offer.requested =
      ok (.Later, ⟨s.link, s.ip, nextInner⟩) := by
    change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
      linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, nextInner⟩ offer.requested = _
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
    rw [waiting, bind_ok]
    simp only [uncurry_apply_pair, bind_ok]
  have networkWant : (networkTakes R MB).LayerInst.want ⟨s.link, s.ip, nextInner⟩ s.last_now offer.requested =
      ok ⟨s.link, ip, nextInner⟩ := by
    change layer.Chain.Insts.Fictionet_coreLayerLayer.want (ipTakes R MB) (ipLayer R MB)
      linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, nextInner⟩ s.last_now offer.requested = _
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.want
    rw [waiting, bind_ok]
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
      (ipMem R MB) s.ip s.last_now offer.requested = _ at want
    simp only [uncurry_apply_pair, want, bind_ok]
  have joined := iface_prepare_tcp_wait_after_lower tcp udp s t offered offered next u uIdle holder startNetwork outer offer
    _ _ _ _ lowerOffer tcpReady udpIdle quiet networkHeader networkWant none noResolution rfl deferred lower
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    tcp t s.last_now = _ at tcpReady
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
    tcp offered s.last_now = _ at deferred
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
    (ipMem R MB) s.ip s.last_now offer.requested = _ at want
  unfold ipMem at want
  exact ⟨(StackEffect.Tx.PrepareTcpIp.later tcpReady ((StackEffect.Tx.tx_ip_header_turn _ .First _).symm.trans fastHeader) want deferred).run,
    (StackEffect.Tx.PrepareTcpEth.later tcpReady ((StackEffect.Tx.tx_ip_header_turn _ .First _).symm.trans fastHeader) want deferred).run, joined⟩

theorem prepare_tcp_ip_wait_eq (s : Stack R MB)
    (t offered next : fictionet_layer_tcp.Tcp T B G C O) (u uIdle : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (ip finalNetwork : _)
    (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (tcpReady : (tcpLayer tcp).prepare t s.last_now = ok (some offer, offered))
    (udpIdle : s.turn = .Second → (udpLayer udp).prepare u s.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, inner⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (waiting : (ipLayer R MB).header s.ip offer.requested = ok (.Later, s.ip))
    (want : (ipLayer R MB).want s.ip s.last_now offer.requested = ok ip)
    (noResolution : (networkTakes R MB).LayerInst.resolving_v6 ⟨s.link, ip, nextInner⟩ offer.requested =
      ok (none, ⟨s.link, ip, nextInner⟩))
    (deferred : (tcpLayer tcp).deferred offered s.last_now = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨s.link, ip, nextInner⟩ s.last_now =
      ok (lowerOffer, finalNetwork)) :
    tx.Stack.prepare_tcp_ip tcp s t = ok (.Retry, { s with ip, turn := .Second }, next) ∧
    tx.Stack.prepare_tcp_eth tcp s t = ok (.Retry, { s with ip, turn := .Second }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨next, fictionet_layer_tcp.PROTOCOL,
        udp_after_preference s.turn u uIdle, fictionet_layer_udp.PROTOCOL, .Second, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) :=
  prepare_tcp_ip_wait_after_lower tcp udp s t offered next u uIdle holder ⟨s.link, s.ip, inner⟩ nextInner
    outer offer ip finalNetwork lowerOffer tcpReady udpIdle quiet waiting want noResolution deferred lower

/-- The Ethernet wait retains the Link header writeback and then asks that
same Link to resolve the next hop, deferring TCP and passing its turn. -/
theorem prepare_tcp_eth_link_wait_after_lower (s : Stack R MB)
    (t offered marked next : fictionet_layer_tcp.Tcp T B G C O) (u uIdle : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (startNetwork : _) (nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (header : layer.Header (Frame U32))
    (link finalNetwork : _) (asked : Stack R MB) (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (tcpReady : (tcpLayer tcp).prepare t s.last_now = ok (some offer, offered))
    (udpIdle : s.turn = .Second → (udpLayer udp).prepare u s.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare startNetwork s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (carried : Link.supports_family linkMem s.link offer.requested.destination = ok true)
    (ready : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
    (unresolved : Link.prepare_header linkMem s.link header.requested = ok (.Later, link))
    (asks : StackEffect.Tx.ask { s with link := link, turn := .First } s.last_now header.requested = ok asked)
    (token : Option U128)
    (resolving : linkTakes.LayerInst.resolving_v6 asked.link header.requested = ok (token, asked.link))
    (recorded : (match (generalizing := false) token with
      | none => ok offered
      | some resolution => (tcpLayer tcp).waiting_for_v6 offered resolution) = ok marked)
    (deferred : (tcpLayer tcp).deferred marked s.last_now = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨asked.link, s.ip, nextInner⟩ s.last_now =
      ok (lowerOffer, finalNetwork)) :
    tx.Stack.prepare_tcp_eth tcp s t =
      ok (.Retry, lookupWaitState asked .Second, next) ∧
    ((linkTakes.LayerInst.want link s.last_now header.requested = ok asked.link ∧
      asked = { s with link := asked.link, turn := .First } ∧
      ifacePrepare tcp udp R MB
      ⟨startNetwork, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨next, fictionet_layer_tcp.PROTOCOL,
        udp_after_preference s.turn u uIdle, fictionet_layer_udp.PROTOCOL, .Second, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩)) ∨
    (asked = { s with turn := .First, lookups := .PutOff } ∧
      tx.Stack.lookups_next (lookupWaitState asked .Second) =
        ok (true, { lookupWaitState asked .Second with lookups := .Now }))) := by
  obtain ⟨fastLink, joinedLink⟩ := LinkEffect.send_to_header linkMem s.link header.requested .Later link unresolved
  have fastHeader := tx_ip_header_now s offer.requested header carried ready
  change Link.send_to linkMem s.link header.requested = ok (.Later, link) at fastLink
  unfold linkMem at fastLink
  have native : tx.Stack.prepare_tcp_eth tcp s t = ok (.Retry, lookupWaitState asked .Second, next) :=
    (StackEffect.Tx.PrepareTcpEth.unresolved tcpReady
      ((StackEffect.Tx.tx_ip_header_turn _ .First _).symm.trans fastHeader) fastLink
      (.waits asks resolving recorded (StackEffect.sync_link_due_run asked) deferred)).run
  refine ⟨native, ?_⟩
  rcases ask_lookup_wait .Second unresolved asks with askedLink | putOff
  swap
  · exact .inr putOff
  obtain ⟨want, wrote⟩ := askedLink
  have networkHeader : (networkTakes R MB).LayerInst.header ⟨s.link, s.ip, nextInner⟩ offer.requested =
      ok (.Later, ⟨link, s.ip, nextInner⟩) := by
    change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
      linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, nextInner⟩ offer.requested = _
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
    rw [ready, bind_ok]
    change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header linkMem s.link header.requested =
      ok (.Later, link) at joinedLink
    simp only [joinedLink, uncurry_apply_pair, bind_ok]
  have networkWant : (networkTakes R MB).LayerInst.want ⟨link, s.ip, nextInner⟩ s.last_now offer.requested =
      ok ⟨asked.link, s.ip, nextInner⟩ := by
    change layer.Chain.Insts.Fictionet_coreLayerLayer.want (ipTakes R MB) (ipLayer R MB)
      linkTakes linkTold (ipLearns R MB) ⟨link, s.ip, nextInner⟩ s.last_now offer.requested = _
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.want
    rw [ready, bind_ok, uncurry_apply_pair]
    change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      linkMem link s.last_now header.requested = _ at want
    simp only [want, bind_ok]
  have networkResolving :
      layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6 (ipTakes R MB) (ipLayer R MB)
        linkTakes linkTold (ipLearns R MB) ⟨asked.link, s.ip, nextInner⟩ offer.requested =
      ok (token, ⟨asked.link, s.ip, nextInner⟩) := by
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6
    rw [ready, bind_ok]
    change (do
      let (token, link) ← linkTakes.LayerInst.resolving_v6 asked.link header.requested
      ok (token, (⟨link, s.ip, nextInner⟩ : layer.Chain _ _ (IpSend U32 Unit) (Frame U32) SendRefusal))) =
        ok (token, ⟨asked.link, s.ip, nextInner⟩)
    rw [resolving, bind_ok]
    rfl
  exact .inl ⟨want, wrote, iface_prepare_tcp_wait_after_lower tcp udp s t offered marked next u uIdle holder startNetwork
    outer offer _ _ _ _ lowerOffer tcpReady udpIdle quiet networkHeader networkWant token networkResolving recorded deferred lower⟩

theorem prepare_tcp_eth_link_wait_eq (s : Stack R MB)
    (t offered marked next : fictionet_layer_tcp.Tcp T B G C O) (u uIdle : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (header : layer.Header (Frame U32))
    (link finalNetwork : _) (asked : Stack R MB) (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (tcpReady : (tcpLayer tcp).prepare t s.last_now = ok (some offer, offered))
    (udpIdle : s.turn = .Second → (udpLayer udp).prepare u s.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, inner⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (carried : Link.supports_family linkMem s.link offer.requested.destination = ok true)
    (ready : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
    (unresolved : Link.prepare_header linkMem s.link header.requested = ok (.Later, link))
    (asks : StackEffect.Tx.ask { s with link := link, turn := .First } s.last_now header.requested = ok asked)
    (token : Option U128)
    (resolving : linkTakes.LayerInst.resolving_v6 asked.link header.requested = ok (token, asked.link))
    (recorded : (match (generalizing := false) token with
      | none => ok offered
      | some resolution => (tcpLayer tcp).waiting_for_v6 offered resolution) = ok marked)
    (deferred : (tcpLayer tcp).deferred marked s.last_now = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨asked.link, s.ip, nextInner⟩ s.last_now =
      ok (lowerOffer, finalNetwork)) :
    tx.Stack.prepare_tcp_eth tcp s t =
      ok (.Retry, lookupWaitState asked .Second, next) ∧
    ((linkTakes.LayerInst.want link s.last_now header.requested = ok asked.link ∧
      asked = { s with link := asked.link, turn := .First } ∧
      ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨next, fictionet_layer_tcp.PROTOCOL,
        udp_after_preference s.turn u uIdle, fictionet_layer_udp.PROTOCOL, .Second, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩)) ∨
    (asked = { s with turn := .First, lookups := .PutOff } ∧
      tx.Stack.lookups_next (lookupWaitState asked .Second) =
        ok (true, { lookupWaitState asked .Second with lookups := .Now }))) :=
  prepare_tcp_eth_link_wait_after_lower tcp udp s t offered marked next u uIdle holder ⟨s.link, s.ip, inner⟩ nextInner
    outer offer header link finalNetwork asked lowerOffer tcpReady udpIdle quiet carried ready unresolved
    asks token resolving recorded deferred lower

/-- Both Ethernet preparations forward the Link refusal in TCP payload
units and retain the Link header writeback. -/
theorem prepare_tcp_eth_link_refused_after_lower (s : Stack R MB)
    (t offered next : fictionet_layer_tcp.Tcp T B G C O) (u uIdle : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (startNetwork : _) (nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (header : layer.Header (Frame U32)) (why reported : SendRefusal)
    (link finalNetwork : _) (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (tcpReady : (tcpLayer tcp).prepare t s.last_now = ok (some offer, offered))
    (udpIdle : s.turn = .Second → (udpLayer udp).prepare u s.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare startNetwork s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (carried : Link.supports_family linkMem s.link offer.requested.destination = ok true)
    (ready : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
    (refused : Link.prepare_header linkMem s.link header.requested = ok (.Never why, link))
    (headerBound : header.len.val ≤ U32.max)
    (refusal : tx.transport_refusal why header.len = ok reported)
    (unsent : (tcpLayer tcp).unsent offered s.last_now reported = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨link, s.ip, nextInner⟩ s.last_now =
      ok (lowerOffer, finalNetwork)) :
    tx.Stack.prepare_tcp_eth tcp s t = ok (.Retry, { s with link, turn := .Second }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨startNetwork, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨next, fictionet_layer_tcp.PROTOCOL,
        udp_after_preference s.turn u uIdle, fictionet_layer_udp.PROTOCOL, .Second, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) := by
  obtain ⟨fastLink, joinedLink⟩ :=
    LinkEffect.send_to_header linkMem s.link header.requested (.Never why) link refused
  have networkHeader : (networkTakes R MB).LayerInst.header ⟨s.link, s.ip, nextInner⟩ offer.requested =
      ok (.Never reported, ⟨link, s.ip, nextInner⟩) := by
    change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
      linkTakes linkTold (ipLearns R MB) ⟨s.link, s.ip, nextInner⟩ offer.requested = _
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
    rw [ready, bind_ok]
    change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header linkMem s.link header.requested =
      ok (.Never why, link) at joinedLink
    have converts := ip_prepared_refusal_eq s.ip why header.len headerBound
    rw [refusal] at converts
    simp only [joinedLink, converts, uncurry_apply_pair, bind_ok]
  refine ⟨?_, iface_prepare_tcp_refused_after_lower tcp udp s t offered next u uIdle holder startNetwork outer offer reported
    _ _ _ lowerOffer tcpReady udpIdle quiet networkHeader unsent lower⟩
  have fastHeader := tx_ip_header_now s offer.requested header carried ready
  change Link.send_to linkMem s.link header.requested = ok (.Never why, link) at fastLink
  unfold linkMem at fastLink
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    tcp t s.last_now = _ at tcpReady
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
    tcp offered s.last_now reported = _ at unsent
  exact (StackEffect.Tx.PrepareTcpEth.refused tcpReady ((StackEffect.Tx.tx_ip_header_turn _ .First _).symm.trans fastHeader) fastLink refusal unsent).run

theorem prepare_tcp_eth_link_refused_eq (s : Stack R MB)
    (t offered next : fictionet_layer_tcp.Tcp T B G C O) (u uIdle : fictionet_layer_udp.Udp X U P D A)
    (holder : layer.Turn) (inner nextInner : layer.Pending (Frame U32))
    (outer : layer.Pending (IpSend U32 Unit))
    (offer : layer.Header (IpSend U32 Unit)) (header : layer.Header (Frame U32)) (why reported : SendRefusal)
    (link finalNetwork : _) (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (tcpReady : (tcpLayer tcp).prepare t s.last_now = ok (some offer, offered))
    (udpIdle : s.turn = .Second → (udpLayer udp).prepare u s.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare ⟨s.link, s.ip, inner⟩ s.last_now =
      ok (none, ⟨s.link, s.ip, nextInner⟩))
    (carried : Link.supports_family linkMem s.link offer.requested.destination = ok true)
    (ready : (ipLayer R MB).header s.ip offer.requested = ok (.Now header, s.ip))
    (refused : Link.prepare_header linkMem s.link header.requested = ok (.Never why, link))
    (headerBound : header.len.val ≤ U32.max)
    (refusal : tx.transport_refusal why header.len = ok reported)
    (unsent : (tcpLayer tcp).unsent offered s.last_now reported = ok next)
    (lower : (networkTakes R MB).LayerInst.prepare ⟨link, s.ip, nextInner⟩ s.last_now =
      ok (lowerOffer, finalNetwork)) :
    tx.Stack.prepare_tcp_eth tcp s t = ok (.Retry, { s with link, turn := .Second }, next) ∧
    ifacePrepare tcp udp R MB
      ⟨⟨s.link, s.ip, inner⟩, ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
        s.turn, holder⟩, outer⟩ s.last_now =
      ok (lowerOffer, ⟨finalNetwork, ⟨next, fictionet_layer_tcp.PROTOCOL,
        udp_after_preference s.turn u uIdle, fictionet_layer_udp.PROTOCOL, .Second, holder⟩,
        lowerOffer.elim .Nothing (fun _ => .Lower)⟩) :=
  prepare_tcp_eth_link_refused_after_lower tcp udp s t offered next u uIdle holder ⟨s.link, s.ip, inner⟩ nextInner
    outer offer header why reported link finalNetwork lowerOffer tcpReady udpIdle quiet carried ready refused
    headerBound refusal unsent lower

#print axioms prepare_tcp_ip_wait_eq
#print axioms prepare_tcp_eth_link_wait_eq
#print axioms prepare_tcp_eth_link_refused_eq

end StackGlue
