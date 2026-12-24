import StackProofs.Top.Glue.PollUdpPublicResolvingSourcePullAllRows
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupFailed

/-! # The pull of an owed report, with its totals -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

theorem publicLayerLog_sources (items : List UdpPullHistoryItem) : (publicLayerLog items).sources = [] := by
  induction items with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem publicSourceLeftCount_drops (first : List PublicSourceDrop) :
    publicSourceLeftCount (first.map (·.pullLeft)) = publicSourceGone first := by
  funext i
  unfold publicSourceLeftCount publicSourceLeftAt publicSourceGone publicSourceDropsAt
  rw [List.filter_map, List.length_map]; rfl

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

theorem publicSource_owed_pull_did (storage : UdpStorageLaws (udpMemOf udp)) {history : PublicSourceHistory}
    {set : Socks} {u' : UdpState} {now : U64} {why : fictionet_interface_datagrams.SendRefusal}
    {p : layer.Pulled Ab} (initial : history.OnRows udp c₀ facts₀ n set) (owed : set.udp.udp.send_error = some why)
    (run : udpPull (udpMemOf udp) set.udp.udp now = ok (p, u')) :
    ∃ left after, PublicSourcePullDid (udpMemOf udp) c₀ facts₀ n now history set.udp.udp p left after u' := by
  obtain ⟨first, entries', lookups', pulled⟩ := publicSource_pull_owed_on_rows storage initial owed run
  obtain ⟨a, reads⟩ : ∃ a, UdpEffect.ReadsAs (udpMemOf udp).AddressListInst set.udp.udp.addresses a := by
    obtain ⟨_, _, _, st⟩ := initial; exact ⟨_, st.body.config.addresses⟩
  have table : (udpMemOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.count set.udp.udp.rows = ok n := by
    obtain ⟨_, _, _, st⟩ := initial; exact st.body.count
  have scan := pulled.scan
  have left := scan.left
  refine ⟨_, _, .owed owed pulled.answer pulled.owner scan, ?_, pulled.at_⟩
  have count := publicSourceLeftCount_drops first
  refine ⟨⟨_, _, rfl, rfl, ?_, ?_⟩, ?_, fun i k d at_ => ?_, fun i k d at_ => ?_, ⟨a, reads, ?_⟩, ?_,
    fun d hd token eq => ?_, ?_, ?_⟩
  · -- Only an entry of the public history has events, one when it leaves.
    rw [PublicUdpLog.sources_append, List.filter_append]
    have handed : (publicSourceHandedLog (history.refusal.map Prod.fst) why
        (.IpResult (some set.udp.udp.send_error_at) (.Refused why))).sources.filter (·.pullLeaves) = [] := by
      rcases history.refusal with _ | ⟨_ | _, _⟩ <;> rfl
    rw [handed, List.nil_append]
    cases scan with
    | occupied | nothing => rfl
    | took d =>
      obtain ⟨_, _, occ, token⟩ := d
      rcases occ with _ | ⟨_ | _⟩ <;> rcases token with _ | _ <;> rfl
  · rw [PublicUdpLog.sources_append, List.filterMap_append]
    have handed : (publicSourceHandedLog (history.refusal.map Prod.fst) why
        (.IpResult (some set.udp.udp.send_error_at) (.Refused why))).sources.filterMap (·.handedUp) =
          history.refusal.toList := by
      have owner := pulled.owner
      generalize history.refusal = refusal at owner ⊢
      rcases refusal with _ | ⟨_ | _, reason⟩
      · rfl
      all_goals obtain ⟨rfl, _⟩ := owner _ rfl; rfl
    rw [handed, List.append_assoc]
    congr 1
    cases scan with
    | occupied | nothing => rfl
    | took d =>
      obtain ⟨_, _, occ, token⟩ := d
      rcases occ with _ | ⟨_ | _⟩ <;> rcases token with _ | _ <;> rfl
  · rw [scan.reports rfl, pulled.answer, List.map_map]
    unfold udpSlotReports; rw [owed]; rfl
  · unfold publicSourceLeftAt at at_
    rw [List.filter_map, List.getElem?_map] at at_
    obtain ⟨e, get, rfl⟩ := Option.map_eq_some_iff.mp at_
    exact scan.occs (i := i) (k := k) (d := e) get
  · unfold publicSourceLeftAt at at_
    rw [List.filter_map, List.getElem?_map] at at_
    obtain ⟨e, get, rfl⟩ := Option.map_eq_some_iff.mp at_
    exact ⟨e.entry, scan.queuedAt table (i := i) (k := k) (d := e) get, rfl⟩
  · rw [count, ← left.1]; exact .refl _
  · rw [count]; exact left.2
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    obtain rfl := PublicSourcePullReason.lookup.inj eq
    cases scan with
    | occupied | nothing => cases he
    | took e' _ drop => obtain rfl := List.mem_singleton.mp he; exact drop.token
  · rw [count]; exact scan.queues
  · have frame := scan.frame
    generalize u'.rows = rows at frame ⊢
    generalize u'.send_error = err at frame ⊢
    generalize u'.send_error_at = at_ at frame ⊢
    subst frame; rfl

end StackGlue.Poll
