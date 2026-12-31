import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.DebtsNamed

/-! # Each report TCP handed up is on a name of the log

A report is on the log as its pull, and a report that is pulled was owed to a connection of the log
(`TcpLayerTopJoin.report_named`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

theorem reported_named (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {report : fictionet_interface_streams.tcp.TcpRowReport}
    (told : .up (.record (.Report report)) ∈ h ∨ .up (.answer (.inr (.inr (.Up (.Report report))))) ∈ h) :
    tcpNameId report.name ∈ names (toHostLog (project l)) := by
  obtain ⟨kept, _, inv, _, _, trace, _, _, held, -⟩ := rel
  obtain ⟨_, read, -⟩ := inv.host_queue.pending_reports_match
  obtain ⟨t, crossed, reads⟩ : ∃ t ∈ ups h, ∀ u, tcpReadingWithSettle.up t u →
      u = .base (.user (tcpNameId report.name) (.report (tcpReportOf report.report))) := by
    rcases told with told | told <;> refine ⟨_, List.mem_filterMap.mpr ⟨_, told, rfl⟩, fun u is => ?_⟩ <;>
      cases u <;> first | exact congrArg _ is | exact is.elim
  obtain ⟨same, each⟩ := List.forall₂_iff_get.mp kept.up
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp crossed
  have made := List.get_mem _ ⟨i, i.isLt.trans_eq same⟩
  rw [reads _ (each i i.isLt _)] at made
  obtain ⟨e, logged, up⟩ := List.mem_flatMap.mp made
  cases e with
  | base c =>
    obtain ⟨_, up, is⟩ := List.mem_map.mp up
    cases is
    have listed : c ∈ project l := List.mem_flatMap.mpr ⟨_, logged, List.mem_singleton_self _⟩
    cases c with
    | pullReport t _ _ =>
      cases List.mem_singleton.mp up
      exact report_named read trace held.named (.inr ⟨t, listed⟩)
    | host e =>
      cases e with
      | conn nm x =>
        rcases List.mem_append.mp up with opens | up
        · split at opens
          · cases List.mem_singleton.mp opens
          · cases opens
        · obtain ⟨_, _, is⟩ := List.mem_map.mp up
          cases is
          obtain ⟨_, _, split⟩ := List.append_of_mem listed
          exact mem_names_of_conn_mem (x := x) (by
            rw [split, toHostLog_append]; exact List.mem_append_right _ List.mem_cons_self)
      | refused => cases List.mem_singleton.mp up
      | _ => cases up
    | hostRefused _ asked _ => cases asked <;> exact nomatch (Up.user.inj (List.mem_singleton.mp up)).2
    | _ => first | cases List.mem_singleton.mp up | cases up
  | pullReport empty => obtain ⟨_, _, is⟩ := List.mem_map.mp up; cases is
  | _ => cases List.mem_singleton.mp up

end TcpTop
