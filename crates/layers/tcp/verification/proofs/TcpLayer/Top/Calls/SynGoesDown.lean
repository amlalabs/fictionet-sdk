import LayerRfc.Restrict
import TcpLayer.Top.Calls.MadeDown
import TcpLayer.Top.Calls.SegmentOnRecord
import TcpLayer.Top.Calls.SynNoReset
import TcpLayer.Top.Join.SynOnRecord

/-! # A SYN gets on record only with a segment that goes down -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerNoHangs
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h xs : List LayerEvSettle} {nm : TcpName} {tx : Tx}

/-- The segment is a SYN on the record of `nm`. -/
structure SynOn (l : List TcpSettleEv) (nm : TcpName) (tx : Tx) : Prop where
  sent : ∃ y more, .conn (tcpNameId nm) y ∈ toHostLog (project l) ∧ y.ev = .entry (.sent tx more)
  syn : tx.seg.header.flags.syn = true

theorem synOn_append : SynOn (l ++ es) nm tx ↔ SynOn l nm tx ∨ SynOn es nm tx := by
  constructor
  · rintro ⟨⟨y, more, there, is⟩, syn⟩
    rw [project_append, toHostLog_append, List.mem_append] at there
    exact there.imp (⟨⟨y, more, ·, is⟩, syn⟩) (⟨⟨y, more, ·, is⟩, syn⟩)
  · rintro (⟨⟨y, more, there, is⟩, syn⟩ | ⟨⟨y, more, there, is⟩, syn⟩) <;>
      refine ⟨⟨y, more, ?_, is⟩, syn⟩ <;> rw [project_append, toHostLog_append, List.mem_append]
    exacts [.inl there, .inr there]

/-- What a call that hands nothing down logs, hands nothing down. -/
theorem no_down_of_quiet_call (kept : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle l h)
    (kept' : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle (l ++ es) (h ++ xs)) (quiet : NoneDown xs) :
    (project es).flatMap CallsEv.down = [] := by
  refine List.flatMap_eq_nil_iff.mpr fun e among => List.eq_nil_iff_forall_not_mem.mpr fun made gives => ?_
  obtain ⟨step, member, base_⟩ := List.mem_flatMap.mp among
  have made : made ∈ es.flatMap (tcpForm config key cookieKey deviceMtu).down :=
    List.mem_flatMap.mpr ⟨step, member, by cases step <;> cases base_ <;> first | exact gives | contradiction⟩
  have down := (kept.step kept').2.2.2
  obtain ⟨i, inside, -⟩ := List.getElem_of_mem made
  have inside' := down.length_eq ▸ inside
  have reads : tcpReadingWithSettle.down ((downs xs)[i]'inside') _ := (List.forall₂_iff_get.mp down).2 i inside' inside
  obtain ⟨w, crossed, asked⟩ := List.mem_filterMap.mp (List.getElem_mem inside')
  obtain rfl : w = .down _ := by cases w <;> cases asked; rfl
  generalize (downs xs)[i]'inside' = item at reads crossed
  obtain ⟨_, rfl⟩ := quiet _ crossed
  exact reads

/-- A SYN gets on record only with a segment that goes down. -/
theorem no_syn_of_quiet_call (kept : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs)) (quiet : NoneDown xs) {id : Nat}
    {y : Tagged Msg} {more : SendMore} (there : .conn id y ∈ toHostLog (project es)) (is : y.ev = .entry (.sent tx more)) :
    tx.seg.header.flags.syn = false := by
  by_contra syn
  replace syn := Bool.of_not_eq_false syn
  have down := no_down_of_quiet_call kept rel'.1 quiet
  obtain ⟨-, _, base, -⟩ := rel'
  obtain ⟨_, reads, -⟩ := base.witness
  have inside : .conn id y ∈ toHostLog (project (l ++ es)) := by
    rw [project_append, toHostLog_append]; exact List.mem_append_right _ there
  obtain ⟨_, _, ends, -⟩ := sent_between reads inside is
  obtain ⟨e, among, _, _, _, _, _, _, gives⟩ := sent_made_down
    (fun e here => base.clock_inv.log_owes.resets e (project_append .. ▸ List.mem_append_right _ here)) there is
    (syn_no_reset reads (mem_subLog_of_entry inside) is syn) ends
  exact List.ne_nil_of_mem gives (List.flatMap_eq_nil_iff.mp down e among)

theorem no_syn_of_quiet (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs)) (quiet : NoneDown xs) : ¬ SynOn es nm tx :=
  fun ⟨⟨_, _, there, is⟩, syn⟩ => Bool.false_ne_true ((no_syn_of_quiet_call rel.1 rel' quiet there is).symm.trans syn)

end TcpTop
