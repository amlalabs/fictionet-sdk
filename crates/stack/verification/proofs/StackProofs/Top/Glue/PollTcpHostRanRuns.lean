import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import StackProofs.Top.Glue.PollTcpHostRanNumbers
import StackProofs.Top.Glue.PollTcpHostRanRelated
import TcpLayer.Top.Join.PlacesAfter
import TcpLayer.Top.Runs.Calls

/-! # The first run of ready octets over the host calls of one call on the table

`TcpHostRan.runs`: the host calls take from the run of a connection no more than the octets their RECEIVEs gave at its
place (`takenOf`). `TcpHostRan.opened_runs`: where they opened a connection and received nothing, the whole ring lies
ahead. -/

open Aeneas Aeneas.Std Result fictionet_core
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer LayerEvSettle named_append opensCall placesAfter_named project)
open TcpProtoSpec.HostCalls (RowPlaces tcpNameId toHostLog toHostLog_append)
open TcpProtoSpec.HostForm (names)
open TcpTop (RunHolds takenBy)

set_option autoImplicit false

namespace StackGlue.Poll

/-- How many octets the RECEIVEs of a list of host calls gave at the place `i`. -/
def takenOf (calls : List (TcpSettleCall × TcpSettleAnswer)) (i : Usize) : Nat :=
  (calls.map fun c => takenBy c.1 c.2 i).sum

/-- Calls that receive at no such place take nothing there. -/
theorem takenOf_eq_zero {calls : List (TcpSettleCall × TcpSettleAnswer)} {i : Usize}
    (none_ : ∀ who count data answer, (.inl (.ReceiveRead who count, data), answer) ∈ calls → who.row ≠ i) :
    takenOf calls i = 0 := by
  refine List.sum_eq_zero fun n mem => ?_
  obtain ⟨⟨question, answer⟩, there, rfl⟩ := List.mem_map.mp mem
  dsimp only
  unfold takenBy
  split
  · exact ite_eq_right fun same => none_ _ _ _ _ there same.symm
  · rfl

variable {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws mem} {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop} {now : U64}
  {host last : fictionet_layer_tcp.Tcp TM B G C O} {calls : List (TcpSettleCall × TcpSettleAnswer)}
  {log : List TcpLayerTopJoin.TcpSettleEv} {events : List LayerEvSettle} {places : RowPlaces}
  {nm : fictionet_interface_streams.tcp.TcpName} {k : Nat}

local notation "Related" => TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu

/-- The memory of a connection on record is the one before the calls. -/
theorem TcpHostRan.runs (ran : TcpHostRan mem laws deviceMtu opens now host calls last) (live : Related host log events)
    (named : tcpNameId nm ∈ names (toHostLog (project log)))
    (is : places = (config.after log).places (tcpNameId nm))
    (fits : k ≤ places.receive_bytes.val) (holds : RunHolds mem places host nm k) :
    RunHolds mem places last nm (k - takenOf calls nm.row) := by
  have onward (es : List TcpLayerTopJoin.TcpSettleEv) {log : List TcpLayerTopJoin.TcpSettleEv}
      (named : tcpNameId nm ∈ names (toHostLog (project log)))
      (is : places = (config.after log).places (tcpNameId nm)) :
      places = (config.after (log ++ es)).places (tcpNameId nm) :=
    is.trans (placesAfter_named named es).symm
  induction ran generalizing log events k with
  | nil => exact holds
  | call admitted _ ran _ ih =>
    obtain ⟨es, _, after⟩ := related_call live admitted ran
    have same := onward es named is
    have first := holds.call laws live fits (same ▸ TcpTop.TcpRel.run_holds after nm) ran
    simpa [takenOf, Nat.sub_sub] using ih after (named_append named) same ((Nat.sub_le _ _).trans fits) first
  | rows same _ ih =>
    exact ih (openResolutionRelWithSettle_of_rowsAgree same live) named is fits
      (holds.of_runs (TcpLayerTopJoin.RowsKept.of_reads same.count fun i => .inl (same.row i)).fronts)
  | room held _ ih =>
    exact ih (live.of_rowsHeld held) named is fits (holds.of_runs (TcpLayerTopJoin.RowsKept.of_rowsHeld held).fronts)
  | sent place owned ran written _ ih =>
    obtain ⟨es, after, -⟩ := TcpLayerTopJoin.send_in_place_open _ _ live place owned ran written
    simpa [takenOf, takenBy] using ih after (named_append named) (onward es named is) fits
      (holds.of_runs (.of_send_written laws place ran rfl))
  | @received _ _ who count data row _ _ _ place owned some_ held consumed _ ih =>
    obtain ⟨es, after, -⟩ := TcpLayerTopJoin.consume_in_place_open _ live data place owned some_ held consumed
    have same := onward es named is
    have first := holds.of_consume laws (same ▸ TcpTop.TcpRel.run_holds after nm) place consumed rfl
    obtain ⟨_, _, read, lent⟩ := laws.rows.1 _ who.row
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj (place.symm.trans lent)
    have took := TcpTop.takenBy_receive (nm := who) laws (TcpTop.row_wf_of_rel live read owned.2).2.1 held nm.row data
    simpa [takenOf, took, Nat.sub_sub] using ih after (named_append named) same ((Nat.sub_le _ _).trans fits) first

/-- After an OPEN and calls that receive nothing there, the whole ring lies ahead, by any log of the host. -/
theorem TcpHostRan.opened_runs {who : fictionet_interface_streams.tcp.TcpName} {call} {data : Slice U8}
    {octets : List U8} (opening : opensCall call = true) {pre post : List (TcpSettleCall × TcpSettleAnswer)}
    (live : Related host log events)
    (ran : TcpHostRan mem laws deviceMtu opens now host
      (pre ++ (.inl (call, data), .inl (.Named who, octets)) :: post) last)
    (later : takenOf post who.row = 0) {log' : List TcpLayerTopJoin.TcpSettleEv} {events' : List LayerEvSettle}
    (after : Related last log' events') (is : places = (config.after log').places (tcpNameId who)) :
    RunHolds mem places last who places.receive_bytes.val := by
  obtain ⟨before, _, _, first, admitted, run, rest⟩ := ran.at_call
    ⟨fun _ _ _ _ same => (by cases same; cases opening), fun _ _ _ same => (by cases same; cases opening)⟩
  obtain ⟨steps, there⟩ := first.related live
  obtain ⟨opened, -, -⟩ := TcpTop.TcpRel.host_steps there admitted run
  obtain ⟨_, _, _, _, _, _, _, entry⟩ := TcpTop.opened_entry there opened (List.mem_singleton_self _)
  have named : tcpNameId who ∈ names (toHostLog (project (log ++ steps ++
      TcpTop.hostSteps mem before now (.inl (call, data)) (.inl (.Named who, octets))))) := TcpProtoSpec.HostForm.mem_names_of_conn_mem (by
    rw [TcpLayerTopJoin.project_append, toHostLog_append]
    exact List.mem_append_right _ entry)
  have ahead := rest.runs opened named rfl le_rfl (RunHolds.opened laws (related_counted there) opening run)
  obtain ⟨more, reached, -⟩ := rest.stepped opened
  refine TcpTop.RunHolds.whole reached after ?_ is
  rw [show (config.after (_ ++ more)).places (tcpNameId who) = (config.after _).places (tcpNameId who) from
    placesAfter_named named more]
  simpa [later] using ahead

end StackGlue.Poll
