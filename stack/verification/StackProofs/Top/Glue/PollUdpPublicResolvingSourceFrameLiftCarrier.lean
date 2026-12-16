import StackProofs.Top.Glue.PollUdpPublicResolvingSourceFrameLift
import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancy

/-! # One carrier for the public source history on its native table

`PublicSourceCarrier` holds, at one returned socket set:
- `rows`: the history on the `capacity` physical rows;
- `table`: the native entries over the same rows. Their count is the `Named` and
  `Leaving` ones, apart from `capacity`;
- `eligible`: what each queued entry's check says of the host fields UDP holds.
  `Eligible` is open, for `any_ip` and for the bootstrap source. `UdpSourceNative`
  is the instance every `OnRows` gives;
- `aligned`: the acceptance indexes of the queued entries. `Aligned` is open. It
  sees the occurrences with their FIFO indexes, in order, and the occurrence a
  report is owed for, and nothing that a source check or a selection writes.

None of them names a packet, a call or an answer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The queued occurrences in order, with their FIFO indexes. -/
def PublicSourceHistory.queued (history : PublicSourceHistory) : List (PublicSourceOccurrence × Nat) :=
  history.entries.map fun e => (e.occ, e.pos)

def PublicSourceHistory.owed (history : PublicSourceHistory) : Option PublicSourceOccurrence :=
  history.refusal.map Prod.fst

theorem PublicSourceHistory.settled_queued (history : PublicSourceHistory) :
    history.settled.queued = history.queued := by
  simp [PublicSourceHistory.queued, PublicSourceHistory.settled, Function.comp_def]

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

structure PublicSourceCarrier (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg)
    (facts₀ : Udp.Host.Facts) (capacity : Usize)
    (Eligible : UdpSourceHost Addr → PublicSourceOccurrence → SourceCheck → Prop)
    (Aligned : List (PublicSourceOccurrence × Nat) → Option PublicSourceOccurrence → Prop)
    (history : PublicSourceHistory) (set : Sockets) : Prop where
  rows : history.OnRows udp c₀ facts₀ capacity set
  table : UdpSocketOccupiedTable udp set.udp capacity
  eligible : ∀ e ∈ history.entries, ∀ sc, e.check? = some sc → Eligible (udpSourceHost set.udp.udp) e.occ sc
  aligned : Aligned history.queued history.owed

variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {capacity : Usize}
variable {Eligible : UdpSourceHost Addr → PublicSourceOccurrence → SourceCheck → Prop}
variable {Aligned : List (PublicSourceOccurrence × Nat) → Option PublicSourceOccurrence → Prop}

/-- The history and the table alone give the carrier at the native checks. -/
theorem PublicSourceHistory.OnRows.carrier {history : PublicSourceHistory} {set : Sockets}
    (rows : history.OnRows udp c₀ facts₀ capacity set)
    (table : UdpSocketOccupiedTable udp set.udp capacity) (aligned : Aligned history.queued history.owed) :
    PublicSourceCarrier udp c₀ facts₀ capacity (UdpSourceNative (udpMemOf udp).AddressListInst) Aligned history
      set :=
  ⟨rows, table, fun e he sc carried => by
    obtain ⟨_, _, entries⟩ := rows.native_checks
    rcases entries e he with none_ | ⟨sc', carried', native⟩
    · rw [none_] at carried; cases carried
    · obtain rfl := Option.some.inj (carried.symm.trans carried')
      exact native, aligned⟩

theorem UdpSocketOccupiedTable.framed (laws : RowsOk (udpRowsOf udp))
    {us us' : sockets.udp.UdpSockets UM UE U P Rows Addr}
    (table : UdpSocketOccupiedTable udp us capacity) (facade : us' = { us with udp := us'.udp })
    (frame : UdpSourceFrame (udpMemOf udp) capacity us.udp us'.udp) : UdpSocketOccupiedTable udp us' capacity := by
  obtain ⟨entries, read, length, count, all⟩ := table.backing
  have rowCount := frame.count.trans table.rowCount
  refine ⟨rowCount, entries, by rw [facade]; exact read, length, by rw [facade]; exact count,
    fun i entry inside here => ?_⟩
  have old := all i entry inside here
  have tag : us'.set = us.set := by rw [facade]
  revert old
  cases entry.state with
  | Named => rw [tag]; exact id
  | Leaving => exact id
  | Free =>
    refine fun ⟨zero, empty⟩ => ⟨zero, fun sock now => ?_⟩
    obtain ⟨o, _, access⟩ := laws.law.agree us.udp.rows i
    cases o with
    | none => cases Library.ok_inj (((frame.rows i inside).1 access.row).symm.trans now)
    | some before =>
      obtain ⟨d, after⟩ := (frame.rows i inside).2 before access.row
      obtain rfl := Option.some.inj (Library.ok_inj (after.symm.trans now))
      exact empty before access.row

/-- A step that writes nothing the history reads keeps the carrier, whatever the
two open parts say. -/
theorem PublicSourceCarrier.framed {history : PublicSourceHistory} {set set' : Sockets}
    (laws : RowsOk (udpRowsOf udp))
    (carrier : PublicSourceCarrier udp c₀ facts₀ capacity Eligible Aligned history set)
    (facade : set'.udp = { set.udp with udp := set'.udp.udp })
    (frame : UdpSourceFrame (udpMemOf udp) capacity set.udp.udp set'.udp.udp) :
    PublicSourceCarrier udp c₀ facts₀ capacity Eligible Aligned history.settled set' ∧
      (set'.udp.udp.chosen = set.udp.udp.chosen →
        PublicSourceCarrier udp c₀ facts₀ capacity Eligible Aligned history set') := by
  have table := carrier.table.framed laws facade frame
  have host : udpSourceHost set'.udp.udp = udpSourceHost set.udp.udp :=
    (frame.checks laws carrier.table.rowCount).host
  refine ⟨⟨carrier.rows.framed laws frame, table, fun e' he' sc carried => ?_, ?_⟩, fun chosen =>
    ⟨carrier.rows.framed_same laws frame chosen, table, by rw [host]; exact carrier.eligible, carrier.aligned⟩⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    rw [host, e.settled_occ]
    refine carrier.eligible e he sc (carried.symm.trans ?_).symm
    cases e with
    | named _ | bootstrap _ | late _ _ => rfl
    | wildcard t => exact t.settled_check
  · rw [history.settled_queued]; exact carrier.aligned

#print axioms PublicSourceHistory.OnRows.carrier
#print axioms UdpSocketOccupiedTable.framed
#print axioms PublicSourceCarrier.framed

end StackGlue.Poll
