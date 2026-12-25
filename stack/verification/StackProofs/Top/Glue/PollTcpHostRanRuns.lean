import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import StackProofs.Top.Glue.PollTcpHostRanNumbers
import TcpLayer.Top.Runs.Calls

/-! # The first run of ready octets over the host calls of one call on the table

`TcpTableLive.runs`: at each place the host calls take from the run no more than the octets their RECEIVEs gave there
(`takenOf`). `TcpTableLive.opened_runs`: where they opened a connection and received nothing, the whole ring lies
ahead. -/

open Aeneas Aeneas.Std Result fictionet_core
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer LayerEvSettle opensCall)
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

section

variable {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws mem} {config : fictionet_layer_tcp.memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop} {now : U64}
  {host last : fictionet_layer_tcp.Tcp TM B G C O} {calls : List (TcpSettleCall × TcpSettleAnswer)}
  {log : List TcpLayerTopJoin.TcpSettleEv} {events : List LayerEvSettle} {i : Usize} {k : Nat}

local notation "Related" => TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu

theorem TcpHostRan.runs (ran : TcpHostRan mem laws deviceMtu opens now host calls last) (live : Related host log events)
    (fits : k ≤ config.receive_bytes.val) (holds : RunHolds mem config host i k) :
    RunHolds mem config last i (k - takenOf calls i) := by
  induction ran generalizing log events k with
  | nil => exact holds
  | call admitted _ ran _ ih =>
    obtain ⟨_, _, after⟩ := related_call live admitted ran
    have first := holds.call laws live fits (TcpTop.TcpRel.run_holds after i) ran
    simpa [takenOf, Nat.sub_sub] using ih after ((Nat.sub_le _ _).trans fits) first
  | rows same _ ih =>
    exact ih (openResolutionRelWithSettle_of_rowsAgree same live) fits
      (holds.of_runs (TcpLayerTopJoin.RowsKept.of_reads same.count fun i => .inl (same.row i)).fronts)
  | room held _ ih =>
    exact ih (live.of_rowsHeld held) fits (holds.of_runs (TcpLayerTopJoin.RowsKept.of_rowsHeld held).fronts)
  | sent place owned ran written _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.send_in_place_open _ live place owned ran written
    simpa [takenOf, takenBy] using ih after fits (holds.of_runs (.of_send_written laws place ran rfl))
  | @received _ _ nm count data row _ _ _ place owned some_ held consumed _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.consume_in_place_open _ live data place owned some_ held consumed
    have first := holds.of_consume laws (TcpTop.TcpRel.run_holds after i) place consumed rfl
    obtain ⟨_, _, read, lent⟩ := laws.rows.1 _ nm.row
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj (place.symm.trans lent)
    have wf := (open_resolution_rows_ringWf live read).2
    have size := TcpLayerTopDataRecv.ringBytes_length (TcpLayerTopInv.bufLaw laws) row.recv_buffer wf
    have gives : min count.val (TcpLayerTopDataRing.ringBytes (TcpLayerTopInv.bufLaw laws) row.recv_buffer).length =
        count.val := by omega
    simpa [takenOf, takenBy, Nat.sub_sub, gives] using ih after ((Nat.sub_le _ _).trans fits) first

/-- After an OPEN and calls that receive nothing there, the whole ring lies ahead. -/
theorem TcpHostRan.opened_runs {who : fictionet_interface_streams.tcp.TcpName} {call} {data : Slice U8}
    {octets : List U8} (opening : opensCall call = true) {pre post : List (TcpSettleCall × TcpSettleAnswer)}
    (live : Related host log events)
    (ran : TcpHostRan mem laws deviceMtu opens now host
      (pre ++ (.inl (call, data), .inl (.Named who, octets)) :: post) last)
    (later : takenOf post who.row = 0) : RunHolds mem config last who.row config.receive_bytes.val := by
  obtain ⟨_, _, first, admitted, run, rest⟩ := ran.at_call
    ⟨fun _ _ _ _ same => (by cases same; cases opening), fun _ _ _ same => (by cases same; cases opening)⟩
  obtain ⟨_, there⟩ := first.related live
  obtain ⟨_, _, after⟩ := related_call there admitted run
  simpa [later] using rest.runs after le_rfl (RunHolds.opened laws (related_counted there) opening run)

end

variable {p : PublicProfile} {m : PublicModel p} {one two : p.TcpTable} {opens : Usize → Prop}
  {calls : List (TcpSettleCall × TcpSettleAnswer)}

local notation "Memory" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The same of a call on a table TCP's theorem speaks of: the device MTU is no part of a row. -/
theorem TcpTableLive.runs (live : TcpTableLive p m one)
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens one calls two) (i : Usize) (k : Nat)
    (fits : k ≤ m.base.tcpCfg.receive_bytes.val) (holds : RunHolds Memory m.base.tcpCfg one.host i k) :
    RunHolds Memory m.base.tcpCfg two.host i (k - takenOf calls i) := by
  obtain ⟨_, _, rel⟩ := live
  exact ran.1.runs rel fits holds

theorem TcpTableLive.opened_runs (live : TcpTableLive p m one) {who : fictionet_interface_streams.tcp.TcpName} {call}
    {data : Slice U8} {octets : List U8} {pre post : List (TcpSettleCall × TcpSettleAnswer)}
    (opening : opensCall call = true)
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens one calls two)
    (split : calls = pre ++ [(.inl (call, data), .inl (.Named who, octets))] ++ post)
    (later : takenOf post who.row = 0) :
    RunHolds Memory m.base.tcpCfg two.host who.row m.base.tcpCfg.receive_bytes.val := by
  obtain ⟨_, _, rel⟩ := live
  rw [split, List.append_assoc, List.singleton_append] at ran
  exact (ran.1.opened_runs opening rel later :)

#print axioms TcpTableLive.runs
#print axioms TcpTableLive.opened_runs

end StackGlue.Poll
