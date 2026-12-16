import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSyncState

/-! # A resolving sync receipt with its size drops in another order

Every size drop has the same report. So a receipt holds for any list with the
same drops on each row, once the stages are given for that list. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- Two lists with the same drops on each row have the same drops. -/
theorem coldWildcardDrops_perm {drops drops' : List ColdWildcardManyDrop}
    (same_ : ∀ i, coldWildcardDropsAt drops' i = coldWildcardDropsAt drops i) : drops'.Perm drops := by
  classical
  refine List.perm_iff_count.mpr fun d => ?_
  have on_row : ∀ l : List ColdWildcardManyDrop, (coldWildcardDropsAt l d.slot).count d = l.count d := fun l =>
    List.count_filter (by simp)
  rw [← on_row drops', ← on_row drops, same_]

private theorem ordinary_same {drops drops' : List ColdWildcardManyDrop} {report : Ab} (perm : drops'.Perm drops)
    (all_ : ∀ d ∈ drops, d.report = report) :
    coldWildcardOrdinaryReports (coldWildcardDropReports drops') =
      coldWildcardOrdinaryReports (coldWildcardDropReports drops) := by
  have moved : (coldWildcardOrdinaryReports (coldWildcardDropReports drops')).Perm
      (coldWildcardOrdinaryReports (coldWildcardDropReports drops)) := ((perm.map _).filter _).map _
  have one : ∀ r ∈ coldWildcardOrdinaryReports (coldWildcardDropReports drops), r = report := by
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
    exact all_ d hd
  rw [List.eq_replicate_of_mem one] at moved ⊢
  exact List.perm_replicate.mp moved

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {s : iface.InterfaceOf R MB}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}

/-- The whole receipt for `post'`, from the one for `post` and the stages of `post'`. -/
theorem ColdWildcardResolvingSynced.reorder {ss ss' : Sockets}
    {pre post post' : List ColdWildcardManyDrop} {esPre esPost : List RetainedUdpEvent}
    {oldAddrs : UdpEffect.AddressLists}
    (synced : ColdWildcardResolvingSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs)
    (same_ : ∀ i, coldWildcardDropsAt post' i = coldWildcardDropsAt post i)
    (stages : ∃ addrs' uPre uSized uDrained uChecked tMtu tracked₁ tracked₂,
      RetainedUdpSyncReportReceipt tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu
        ((coldWildcardOwed ss.udp.udp history.base.refusal ++ coldWildcardDropReports pre).map Prod.fst)
        ((coldWildcardDropReports post').map Prod.fst) ∧
      uPre.size4_max = ss.udp.udp.size4_max ∧ uPre.size6_max = ss.udp.udp.size6_max ∧
      ColdWildcardFailedDrops udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp.rows history.base.tracked
        history.lookups pre uPre.rows tracked₁ (history.lookups.left (coldWildcardGone pre)) ∧
      NoFailedLookupBelow udp.fictionet_layer_udpmemoryMemoryInst uPre.rows n.val ∧
      ColdWildcardDrops udp.fictionet_layer_udpmemoryMemoryInst s.stack.sizes.1 s.stack.sizes.2
        uPre.rows tracked₁ post' uDrained.rows tracked₂ ∧
      UdpTableChecked udp.fictionet_layer_udpmemoryMemoryInst (addressListsOf s.stack.addresses)
        uDrained uChecked ∧
      UdpUnblocked udp.fictionet_layer_udpmemoryMemoryInst uChecked ss'.udp.udp) :
    ColdWildcardResolvingSynced tcp udp s ss ss' c₀ facts₀ n history pre post' esPre esPost oldAddrs := by
  have perm := coldWildcardDrops_perm same_
  have rowSame : ∀ i, coldWildcardDropsAt (pre ++ post') i = coldWildcardDropsAt (pre ++ post) i := fun i => by
    have := same_ i
    unfold coldWildcardDropsAt at this ⊢
    rw [List.filter_append, List.filter_append, this]
  have gone : coldWildcardGone (pre ++ post') = coldWildcardGone (pre ++ post) :=
    funext fun i => congrArg List.length (rowSame i)
  have left : coldWildcardSynced (udpSyncLive s.stack) (pre ++ post') history.base.tracked =
      coldWildcardSynced (udpSyncLive s.stack) (pre ++ post) history.base.tracked := by
    unfold coldWildcardSynced; rw [gone]
  have pulls : pullHistoryOfReports (coldWildcardOrdinaryReports (coldWildcardOwed ss.udp.udp history.base.refusal ++
        coldWildcardDropReports (pre ++ post'))) =
      pullHistoryOfReports (coldWildcardOrdinaryReports (coldWildcardOwed ss.udp.udp history.base.refusal ++
        coldWildcardDropReports (pre ++ post))) := by
    rw [coldWildcardDropReports_append, coldWildcardDropReports_append, ← List.append_assoc, ← List.append_assoc,
      pullHistory_ordinary_append (_ ++ _) (coldWildcardDropReports post'),
      pullHistory_ordinary_append (_ ++ _) (coldWildcardDropReports post), ordinary_same perm synced.postUnfit]
  refine { synced with
    stages := stages
    postUnfit := fun d hd => synced.postUnfit d (perm.mem_iff.mp hd)
    table := { synced.table with
      row := fun i sock es met pay read view => by
        rw [rowSame i]; exact synced.table.row i sock es met pay read view }
    waits := fun i sock sock' read read' => by rw [gone]; exact synced.waits i sock sock' read read'
    postQuiet := fun all_ => synced.postQuiet fun r hr => all_ r ((perm.map _).mem_iff.mpr hr)
    at_ := ?_ }
  have old := synced.at_
  rw [gone, left, pulls]
  exact ⟨old.1, old.2.1, old.2.2⟩

#print axioms ColdWildcardResolvingSynced.reorder

end StackGlue.Poll
