import StackProofs.Top.Glue.PollLowerRun
import StackProofs.Top.Glue.PollTurnTrace
import LayerJoin.ChainIngress

/-! History transfer for native egress calls on the Link/IP chain. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls
open StackDriven.Prepare (chainPrepare ifacePrepare ifaceEmit ipLayer ipTakes linkTakes networkTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : fictionet_layer_tcp.memory.Memory TM B G C O}
variable {udp : fictionet_layer_udp.memory.Memory UM U P Rows Addr}

local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-- Transfer a live network history through a lower receipt when its actual
prepare agrees with the preparation of the live network. The receipt still
executes against the original joined state. -/
theorem LowerCall.keeps_network_history_of_prepare_eq
    {Q A : Type} {api : Api (Network R MB) Q A}
    {bound back backUp networkInv sized sizedDown inside arrival}
    (laws : Lawful (networkTakes R MB) api bound back backUp networkInv sized sizedDown
      (fun _ => True) inside arrival)
    {before after : Point} {went : iface.Went} {frame : Option (Slice U8)} {history : _}
    {source : Network R MB}
    (live : networkInv source history)
    (prepareEq : chainPrepare R MB before.joined.lower before.concrete.ifaceState.stack.last_now =
      chainPrepare R MB source before.concrete.ifaceState.stack.last_now)
    (call : LowerCall driver now tcp udp before went frame after) :
    ∃ history', networkInv after.joined.lower history' := by
  let tick := before.concrete.ifaceState.stack.last_now
  obtain ⟨offer, preparedLower, h, preparedSource, _, livePrepared, mayEmit⟩ :=
    laws.prepare tick trivial live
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
    have expected : ifacePrepare tcp udp R MB before.joined tick =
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

/-- A native lower receipt advances the network history through its actual
prepare and, when a transmit buffer was granted, its exact emit. -/
theorem LowerCall.keeps_network_history
    {Q A : Type} {api : Api (Network R MB) Q A}
    {bound back backUp networkInv sized sizedDown inside arrival}
    (laws : Lawful (networkTakes R MB) api bound back backUp networkInv sized sizedDown
      (fun _ => True) inside arrival)
    {before after : Point} {went : iface.Went} {frame : Option (Slice U8)} {history : _}
    (live : networkInv before.joined.lower history)
    (call : LowerCall driver now tcp udp before went frame after) :
    ∃ history', networkInv after.joined.lower history' :=
  call.keeps_network_history_of_prepare_eq laws live rfl

/-- A transport retry can write the network's Link or IP state before the
lower prepare. The actual want carries the component history through that
write, preserving the connection between the two boundary histories. -/
theorem TransportRetryNetworkWrite.keeps_network_history
    {LQ LA IQ IA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {linkBound ipBound linkBack ipBack pairBack linkInv ipInv
      ipSized linkSized wireSized linkInside ipInside}
    {linkArrival ipArrival : _ → Prop}
    (linkLaws : Lawful linkTakes linkApi linkBound linkBack ipBack linkInv linkSized wireSized
      (fun _ => True) linkInside linkArrival)
    (ipLaws : Lawful (ipTakes R MB) ipApi ipBound ipBack pairBack ipInv ipSized linkSized
      (fun _ => True) ipInside ipArrival)
    {before after : Stack R MB} {pending pendingAfter : _} {history : _}
    (write : TransportRetryNetworkWrite before after)
    (live : ChainInv linkTakes (ipTakes R MB) linkInv ipInv ⟨before.link, before.ip, pending⟩ history) :
    ChainInv linkTakes (ipTakes R MB) linkInv ipInv ⟨after.link, after.ip, pendingAfter⟩ history := by
  obtain ⟨h₁, h₂, linkLive, ipLive, frame⟩ := live
  cases write with
  | unchanged link ip =>
    exact ⟨h₁, h₂, link.symm ▸ linkLive, ip.symm ▸ ipLive, frame⟩
  | ipWant request link want =>
    obtain ⟨written, ran, kept⟩ := ipLaws.want before.last_now trivial request ipLive
    change (ipLayer R MB).want before.ip before.last_now request = ok written at ran
    have same := Library.ok_inj (ran.symm.trans want)
    exact ⟨h₁, h₂, link.symm ▸ linkLive, same ▸ kept, frame⟩
  | linkWant request ip want =>
    obtain ⟨_, ran, kept⟩ := linkLaws.want before.last_now trivial request linkLive
    have same := Library.ok_inj (ran.symm.trans want)
    exact ⟨h₁, h₂, same ▸ kept, ip.symm ▸ ipLive, frame⟩

#print axioms LowerCall.keeps_network_history_of_prepare_eq
#print axioms LowerCall.keeps_network_history
#print axioms TransportRetryNetworkWrite.keeps_network_history

end StackGlue.Poll
