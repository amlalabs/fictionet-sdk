import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEgressFrame
import FictionetLayerUdp.Groups.Udp_unsendable
import StackProofs.Top.Glue.PollNetTraceBootstrapPermissionTable
import StackProofs.Top.Glue.PollPublicPollJoinUdpHead

/-! # `pull` with a datagram from 0.0.0.0 first on the chosen row -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- A queued datagram from 0.0.0.0 has its number in the ledger. -/
theorem UdpCarried.bootstrap_send {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {u : Udp UM U P Rows Addr} {next : PublicSourceHistory}
    {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)} {owing : Option Nat}
    (carried : UdpCarried mem c₀ facts₀ n u next accepted ended owing) {t : BootstrapUdpTracked}
    (here : .bootstrap t ∈ next.entries) : ∃ id entry, PublicBootstrapSend accepted t id entry := by
  obtain ⟨q, tagged, st, aligned⟩ := carried.state
  obtain ⟨id, entry, read, queued, unique⟩ := aligned.queued_source_id st.body.ordered here
  exact ⟨id, entry, read, queued, source_sends carried.ledger.holds read queued, unique⟩

/-- The state of UDP between public calls, in the form a step of a poll reads. -/
theorem PublicReached.udpCarried {p : PublicProfile} {state : p.State} {model : PublicModel p}
    (reached : PublicReached p state model) : ∃ owing, UdpCarried p.udp.fictionet_layer_udpmemoryMemoryInst
      model.base.udpCfg model.base.udpFacts model.base.udpRows state.sockets.udp.udp model.udp model.accepted
      model.ended owing := by
  obtain ⟨owing, ledger, owes⟩ := reached.udp.ledger
  exact ⟨owing, ledger, owes, reached.udp.carrier.rows.1, reached.udp.aligned⟩

end StackGlue.Poll
