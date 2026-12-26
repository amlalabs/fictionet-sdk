import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEgressPull
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEgressCheck
import FictionetLayerUdp.Groups.Udp_unsendable
import StackProofs.Top.Glue.PollNetTraceBootstrapPermissionTable
import StackProofs.Top.Glue.PollPublicPollJoinUdpHead

/-! # `pull` with a datagram from 0.0.0.0 first on the chosen row -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- Two queued datagrams of one row with one place are the same. -/
theorem bootstrap_place_unique {records : List BootstrapUdpTracked}
    (ordered : records.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos) {a b : BootstrapUdpTracked}
    (hereA : a ∈ records) (hereB : b ∈ records) (slot : a.occ.slot = b.occ.slot) (pos : a.pos = b.pos) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hereA
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hereB
  have rank := List.pairwise_iff_getElem.mp ordered
  rcases Nat.lt_trichotomy i j with lt | rfl | lt
  · exact (Nat.ne_of_lt (rank i j hi hj lt slot) pos).elim
  · rfl
  · exact (Nat.ne_of_lt (rank j i hj hi lt slot.symm) pos.symm).elim

theorem BootstrapUdpStopped.of_not {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {u : Udp UM U P Rows Addr} {t : BootstrapUdpTracked} (check : t.check = .Unspecified ∨ t.check = .Revoked)
    (not_ : ¬ t.MayGo mem u) : BootstrapUdpStopped mem u t := by
  rcases check with fresh | old
  · by_cases holds : ∃ i, UdpHolds mem u t.occ.srcPort i
    · exact .remote ⟨fresh, holds⟩ fun all => not_ ⟨⟨fresh, holds⟩, all⟩
    · exact .ended ⟨fresh, fun i here => holds ⟨i, here⟩⟩
  · exact .revoked old

/-- A queued datagram from 0.0.0.0 has its number in the ledger. -/
theorem UdpCarried.bootstrap_send {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {u : Udp UM U P Rows Addr} {next : PublicSourceHistory}
    {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)} {owing : Option Nat}
    (carried : UdpCarried mem c₀ facts₀ n u next accepted ended owing) {t : BootstrapUdpTracked}
    (here : .bootstrap t ∈ next.entries) : ∃ id entry, PublicBootstrapSend accepted t id entry := by
  obtain ⟨q, tagged, st, aligned⟩ := carried.state
  obtain ⟨id, entry, read, queued, unique⟩ := aligned.queued_source_id st.body.ordered here
  exact ⟨id, entry, read, queued, source_sends carried.ledger.holds read queued, unique⟩

/-- With no report owed, the row is native code's own choice. If a datagram from 0.0.0.0
is first on it, the answer says whether it might go, and it has its accepted number. -/
theorem UdpCarried.permission_pulled {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : Udp UM U P Rows Addr}
    {next : PublicSourceHistory} {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)}
    {owing : Option Nat} (carried : UdpCarried mem c₀ facts₀ n u next accepted ended owing) (free : u.send_error = none)
    {now : U64} {p : layer.Pulled Ab} (run : udpPull mem u now = ok (p, u')) :
    ∃ s1 r, UdpSelectRun mem n u now s1 r ∧
      ∀ t, .bootstrap t ∈ next.entries → t.pos = 0 → r = some t.occ.slot →
        (∃ records, PublicPermissionPulled mem u (publicBootstraps next.entries) t p records ∧
          BootstrapUdpTable mem n u' records) ∧
        ∃ id entry, PublicBootstrapSend accepted t id entry := by
  obtain ⟨q, tagged, st, _⟩ := carried.state
  obtain ⟨table, plain⟩ := st.bootstrap_table storage
  obtain ⟨s1, r, after, select, did, table', _, _⟩ :=
    bootstrapUdp_pull storage table plain st.body.config.addresses free run
  refine ⟨s1, r, select, fun t here head row => ⟨?_, carried.bootstrap_send here⟩⟩
  have mine := mem_publicBootstraps.mpr here
  cases did with
  | idle => cases row
  | @goes t' queued head' may size =>
    obtain rfl := bootstrap_place_unique table.ordered queued mine (Option.some.inj row) (head'.trans head.symm)
    exact ⟨_, .stays may size, table'⟩
  | @refused t' fits queued head' not_ size =>
    obtain rfl := bootstrap_place_unique table.ordered queued mine (Option.some.inj row) (head'.trans head.symm)
    cases fits with
    | false => exact ⟨_, .unfit size, table'⟩
    | true =>
      obtain ⟨sock, read⟩ := table.present _ queued
      obtain ⟨_, _, _, view⟩ := table.views _ sock read
      obtain ⟨_, _, entry⟩ := table.tracked _ queued sock _ _ _ read view
      exact ⟨_, .notLocal (.of_not entry.checkOf fun may => not_ ⟨may, rfl⟩) size, table'⟩
  | otherStays other | otherLeft other => exact (other t mine (Option.some.inj row).symm head).elim

/-- The state of UDP between public calls, in the form a step of a poll reads. -/
theorem PublicReached.udpCarried {p : PublicProfile} {state : p.State} {model : PublicModel p}
    (reached : PublicReached p state model) : ∃ owing, UdpCarried p.udp.fictionet_layer_udpmemoryMemoryInst
      model.base.udpCfg model.base.udpFacts model.base.udpRows state.sockets.udp.udp model.udp model.accepted
      model.ended owing := by
  obtain ⟨owing, ledger, owes⟩ := reached.udp.ledger
  exact ⟨owing, ledger, owes, reached.udp.carrier.rows.1, reached.udp.aligned⟩

/-- The same in a reached state of the public trace. -/
theorem PublicReached.permission_pulled {p : PublicProfile} {state : p.State} {model : PublicModel p}
    (reached : PublicReached p state model) (free : state.sockets.udp.udp.send_error = none) {now : U64}
    {answer : layer.Pulled Ab} {u' : Udp p.UM p.U p.P p.Rows p.Addr}
    (run : udpPull p.udp.fictionet_layer_udpmemoryMemoryInst state.sockets.udp.udp now = ok (answer, u')) :
    ∃ s1 r, UdpSelectRun p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpRows state.sockets.udp.udp now s1 r ∧
      ∀ t, .bootstrap t ∈ model.udp.entries → t.pos = 0 → r = some t.occ.slot →
        (∃ records, PublicPermissionPulled p.udp.fictionet_layer_udpmemoryMemoryInst state.sockets.udp.udp
            (publicBootstraps model.udp.entries) t answer records ∧
          BootstrapUdpTable p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpRows u' records) ∧
        ∃ id entry, PublicBootstrapSend model.accepted t id entry := by
  obtain ⟨owing, carried⟩ := reached.udpCarried
  exact carried.permission_pulled p.storage.udpLayer free run

end StackGlue.Poll
