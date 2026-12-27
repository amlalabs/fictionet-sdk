module

public import FictionetStack.Groups.tx_Stack_defer_tcp_eth
public import StackProofs.Effect.Tx.Lookups
import all FictionetStack.Groups.tx_Stack_defer_tcp_eth

@[expose] public section

/-! # `defer_tcp_eth`: TCP's datagram waits for the link to resolve its next hop -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize} {M Buffer Runs Rows Owed : Type}

/-- The link is asked for the next hop of `request`, or the lookup is put off (`ask`). If it runs an IPv6 resolution, TCP is
told which one (`named`). TCP keeps the datagram (`deferred`), the stack notes when
the link is next due (`sync`), and the turn passes to UDP. -/
inductive DeferTcpEth (mem : fictionet_layer_tcp.memory.Memory M Buffer Runs Rows Owed) (s : Stack R MB)
    (host : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed) (now : U64)
    (request : fictionet_interface_packets.Frame U32) :
    Stack R MB → fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed → Prop
  | waits {asked : Stack R MB} {link hop told synced kept}
      (asks : ask s now request = ok asked)
      (resolving : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        asked.link request = ok (hop, link))
      (named : (match (generalizing := false) hop with
        | none => ok host
        | some hop => fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem host hop) = ok told)
      (sync : Stack.sync_link_due { asked with link := link } = ok synced)
      (deferred : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem told now = ok kept) :
      DeferTcpEth mem s host now request
        { synced with turn := .Second } kept

variable {mem : fictionet_layer_tcp.memory.Memory M Buffer Runs Rows Owed} {s s' : Stack R MB}
  {host host' : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {now : U64}
  {request : fictionet_interface_packets.Frame U32}

/-- The call asks first, and the rest reads what that left. -/
theorem defer_tcp_eth_eq :
    tx.Stack.defer_tcp_eth mem s host now request = (do
      let asked ← ask s now request
      let (hop, link) ← fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        asked.link request
      let told ← match hop with
        | none => ok host
        | some hop => fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem host hop
      let synced ← Stack.sync_link_due { asked with link := link }
      let kept ← fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem told now
      ok ({ synced with turn := .Second }, kept)) := by
  unfold tx.Stack.defer_tcp_eth ask
  rw [Std.bind_assoc]
  rfl

/-- What the call did. -/
theorem DeferTcpEth.of_run (run : tx.Stack.defer_tcp_eth mem s host now request = ok (s', host')) :
    DeferTcpEth mem s host now request s' host' := by
  rw [defer_tcp_eth_eq] at run
  obtain ⟨asked, asks, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨hop, link⟩, resolving, run⟩ := Library.bind_ok_inv run
  obtain ⟨told, named, run⟩ := Library.bind_ok_inv run
  obtain ⟨synced, sync, run⟩ := Library.bind_ok_inv run
  obtain ⟨kept, deferred, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact .waits asks resolving named sync deferred

/-- That is what the call answers. -/
theorem DeferTcpEth.run (case_ : DeferTcpEth mem s host now request s' host') :
    tx.Stack.defer_tcp_eth mem s host now request = ok (s', host') := by
  rw [defer_tcp_eth_eq]
  cases case_ with
  | @waits _ _ hop _ _ _ asks resolving named sync deferred =>
    cases hop <;> simp only at named <;>
      simp only [asks, resolving, named, sync, deferred, bind_ok, uncurry_apply_pair]

/-- The call reads the link only through the calls below, and carries the generation along:
a change of them that those calls carry goes through the call. -/
theorem defer_tcp_eth_link (change : _ → _) (gen)
    (known : fictionet_layer_link.Link.takes_known fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32 (change s.link) request.next_hop =
      fictionet_layer_link.Link.takes_known fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32 s.link request.next_hop)
    (want : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        (change s.link) now request =
      (fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s.link now request >>= fun asked => ok (change asked)))
    (resolving : ∀ link, fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        (change link) request =
      (fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        link request >>= fun r => ok (r.1, change r.2)))
    (sync : ∀ s : Stack R MB, Stack.sync_link_due { s with link := change s.link, config_gen := gen } =
      (Stack.sync_link_due s >>= fun r =>
        ok { r with link := change r.link, config_gen := gen })) :
    tx.Stack.defer_tcp_eth mem { s with link := change s.link, config_gen := gen } host now request =
      (tx.Stack.defer_tcp_eth mem s host now request >>= fun r =>
        ok ({ r.1 with link := change r.1.link, config_gen := gen }, r.2)) := by
  simp only [defer_tcp_eth_eq, ask_changed change gen known want, bind_tc_eq, Std.bind_assoc]
  refine congrArg (Std.bind _) (funext fun asked => ?_)
  simp only [resolving, bind_tc_eq, bind_ok, Std.bind_assoc]
  refine congrArg (Std.bind _) (funext fun ⟨hop, link⟩ => ?_)
  simp only [bind_ok, uncurry_apply_pair, Std.bind_assoc]
  refine congrArg (Std.bind _) (funext fun told => ?_)
  simp only [sync { asked with link := link }, bind_tc_eq, bind_ok, Std.bind_assoc]

end StackEffect.Tx
