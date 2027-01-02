import TcpLayer.Top.Calls.OpenedEntry
import TcpLayer.Top.Join.PlacesAfter
import TcpLayer.Top.Ran.Holders
import TcpLayer.Top.Runs.Calls

/-! # The octets that are ready, over a run of calls

`CallsRan.runs`: the calls take from the run of a connection no more than the octets their RECEIVEs gave at its place
(`takenOf`). `CallsRan.opened_runs`: where they opened a connection and received nothing, the whole ring lies ahead. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerStepClock (effNow)
open TcpRan (RowStep)
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

local notation "Ran" => List (TcpSettleCall × TcpSettleAnswer)

/-- How many octets the RECEIVEs of a list of calls gave at the place `i`. -/
def takenOf (calls : Ran) (i : Usize) : Nat :=
  (calls.map fun c => takenBy c.1 c.2 i).sum

/-- Calls that receive at no such place take nothing there. -/
theorem takenOf_eq_zero {calls : Ran} {i : Usize}
    (none_ : ∀ who count data answer, (.inl (.ReceiveRead who count, data), answer) ∈ calls → who.row ≠ i) :
    takenOf calls i = 0 := by
  refine List.sum_eq_zero fun n mem => ?_
  obtain ⟨⟨question, answer⟩, there, rfl⟩ := List.mem_map.mp mem
  dsimp only
  unfold takenBy
  split
  · exact ite_eq_right fun same => none_ _ _ _ _ there same.symm
  · rfl

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop} {now : U64}
  {host next last : Tcp M Bf Rn Rw Ow} {calls : Ran} {log : List TcpSettleEv} {events : List LayerEvSettle}
  {places : RowPlaces} {nm : TcpName} {k : Nat}

private theorem runs_step {one : Ran} (did : RowStep mem laws deviceMtu opens now host one next)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events) (fits : k ≤ places.receive_bytes.val)
    (inside : RunHolds mem places next nm 0) (holds : RunHolds mem places host nm k) :
    RunHolds mem places next nm (k - takenOf one nm.row) := by
  cases did with
  | call _ _ ran => simpa [takenOf] using holds.call laws live fits inside ran
  | room held => exact holds.of_runs (RowsKept.of_rowsHeld held).fronts
  | sent room place _ ran _ same =>
    exact ((holds.of_runs (RowsKept.of_rowsHeld room).fronts).of_runs (.of_send_written laws place ran rfl)).of_runs
      (RowsKept.of_rowsHeld same).fronts
  | @received who _ data _ _ _ place owned _ held consumed =>
    obtain ⟨_, _, read, lent⟩ := laws.rows.1 _ who.row
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj (place.symm.trans lent)
    have took := takenBy_receive (nm := who) laws (row_wf_of_rel live read owned.2).2.1 held nm.row data
    simpa [takenOf, took] using holds.of_consume laws inside place consumed rfl
  | refused asks _ same =>
    have holds : RunHolds mem places { host with clock := effNow host now } nm k := holds
    rcases asks with rfl | rfl <;> simpa [takenOf, takenBy] using holds.of_runs (RowsKept.of_rowsHeld same).fronts

/-- The memory of a connection on record is the one before the calls. -/
theorem CallsRan.runs (ran : CallsRan mem deviceMtu opens now host calls last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events)
    (named : tcpNameId nm ∈ names (toHostLog (project log))) (is : places = (config.after log).places (tcpNameId nm))
    (fits : k ≤ places.receive_bytes.val) (holds : RunHolds mem places host nm k) :
    RunHolds mem places last nm (k - takenOf calls nm.row) := by
  refine ran.walk live (P := fun host log _ calls => ∀ k, tcpNameId nm ∈ names (toHostLog (project log)) →
      places = (config.after log).places (tcpNameId nm) → k ≤ places.receive_bytes.val → RunHolds mem places host nm k →
      RunHolds mem places last nm (k - takenOf calls nm.row)) (fun _ _ _ _ _ holds => holds)
    (fun {_ _ _ _ _ es _} live did _ onward _ ih k named is fits holds => ?_) k named is fits holds
  have same := is.trans (placesAfter_named named es).symm
  have := ih _ (named_append named) same ((Nat.sub_le _ _).trans fits)
    (runs_step did live fits (same ▸ onward.after.run_holds nm) holds)
  simpa [takenOf, Nat.sub_sub] using this

/-- After an OPEN and calls that receive nothing there, the whole ring lies ahead, by any log of the host. -/
theorem CallsRan.opened_runs {call} {data : Slice U8} {octets : List U8} (opening : opensCall call = true) {pre post : Ran}
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events)
    (ran : CallsRan mem deviceMtu opens now host (pre ++ (.inl (call, data), .inl (.Named nm, octets)) :: post) last)
    (later : takenOf post nm.row = 0) {log' : List TcpSettleEv} {events' : List LayerEvSettle}
    (after : TcpRel mem laws config key cookieKey deviceMtu last log' events')
    (is : places = (config.after log').places (tcpNameId nm)) :
    RunHolds mem places last nm places.receive_bytes.val := by
  obtain ⟨_, _, before, es, -, there, step, onward, rest⟩ := ran.split live
  cases step with
  | call _ _ run =>
  obtain ⟨_, _, _, _, _, _, _, entry⟩ := opened_entry there onward.after (List.mem_singleton_self _)
  have named : tcpNameId nm ∈ names (toHostLog (project (log ++ before ++ es))) :=
    mem_names_of_conn_mem (by rw [project_append, toHostLog_append]; exact List.mem_append_right _ entry)
  have ahead := rest.runs onward.after named rfl le_rfl (RunHolds.opened laws (rows_counted there) opening run)
  obtain ⟨more, reached⟩ := rest.related onward.after
  refine RunHolds.whole reached after ?_ is
  rw [show (config.after (_ ++ more)).places (tcpNameId nm) = (config.after _).places (tcpNameId nm) from
    placesAfter_named named more]
  simpa [later] using ahead

#print axioms CallsRan.runs
#print axioms CallsRan.opened_runs

end TcpTop
