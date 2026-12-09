import TcpLayer.Inv.PathRetry.Frame
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # The flight table of every seated row (`FlightInv`)

`RowFlight` is what the host keeps of one row's flight table: the planner's
well-formedness (`PlanningFlightWf`, in every state) and, for a row with a
four-tuple, `RowPathRetry` against the last log of its record. `FlightInv`
is `RowFlight` of every seated row, the carrier next to `RecordsInv`.

The frames, in the shape of the `RecordsInv` kit:

* `RowFlight.of_kept`: the row keeps its table, send positions, send buffer
  and MSS, and the record keeps its logs;
* `RowFlight.of_silent`: the same row facts, and the last log grows by
  entries outside the protocol log;
* `flightInv_step`: one slot changes, every other slot and record is kept;
* `flightInv_of_rows`: every slot is kept.

A step that changes the table, SND.UNA, SND.MAX, the sent FIN or the MSS
gives `RowPathRetry` of the new row from the step lemmas in
`TcpLayer.Lemmas.PathRetry`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (slotSome_eq_of_row)

set_option autoImplicit false

namespace TcpLayerPathRetry

/-- The flight table of `row` against the logs `L` of its record. -/
structure RowFlight {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn Bf Rn) (L : List (Inc Msg)) : Prop where
  planning : PlanningFlightWf lwE row
  retry : HasFourTuple row.state → ∀ inc, L.getLast? = some inc →
    RowPathRetry lwE row inc.agreed (entries inc.log)

section Row

variable {Bf Rn : Type}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwE : PoolProofs.Lawful eR eM}

/-- The frame of `RowFlight` under the same logs. -/
theorem RowFlight.of_kept {row row' : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (h : RowFlight lwE row L)
    (tracked : row'.flight = row.flight) (send : row'.send = row.send)
    (buffer : row'.send_buffer = row.send_buffer)
    (mss : row'.agreed.send_mss = row.agreed.send_mss)
    (state : HasFourTuple row'.state → HasFourTuple row.state) :
    RowFlight lwE row' L :=
  ⟨h.planning.kept tracked send buffer, fun four inc last =>
    (h.retry (state four) inc last).of_row tracked (congrArg conn.Sending.una send)
      (congrArg conn.Sending.max send) (congrArg conn.Sending.fin send) mss⟩

/-- The frame of `RowFlight` when the last log grows by entries outside the
protocol log. -/
theorem RowFlight.of_silent {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (h : RowFlight lwE row (init ++ [inc]))
    (tracked : row'.flight = row.flight) (send : row'.send = row.send)
    (buffer : row'.send_buffer = row.send_buffer)
    (mss : row'.agreed.send_mss = row.agreed.send_mss)
    (state : HasFourTuple row'.state → HasFourTuple row.state)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (silent : ∀ e ∈ es, e.event? = none) :
    RowFlight lwE row' (init ++ [inc']) := by
  refine ⟨h.planning.kept tracked send buffer, fun four last isLast => ?_⟩
  have same : inc' = last := Option.some.inj (by simpa using isLast)
  subst same
  rw [agreed, log]
  exact (h.retry (state four) inc (by simp)).frame tracked (congrArg conn.Sending.una send)
    (congrArg conn.Sending.max send) (congrArg conn.Sending.fin send) mss silent

end Row

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

/-- Every seated row has its flight table against its record. -/
def FlightInv (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) : Prop :=
  ∀ i row, SlotSome mem s i row → RowFlight (runsLaw laws) row (cs (slotRecordId i row))

/-- The planner's flight premise of every seated row. -/
theorem FlightInv.planning {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (inv : FlightInv laws s cs) : RowsPlanningFlightWf laws s :=
  fun i row slot => (inv i row slot).planning

/-- The path retry of a live row against its last log. -/
theorem FlightInv.retry {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (inv : FlightInv laws s cs) {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row)
    (four : HasFourTuple row.state) {inc : Inc Msg}
    (last : (cs (slotRecordId i row)).getLast? = some inc) :
    RowPathRetry (runsLaw laws) row inc.agreed (entries inc.log) :=
  (inv i row slot).retry four inc last

/-- **The one-slot frame.** Slot `at_` changes from `row` to `row'`, every
other slot keeps its row and every other record its logs. -/
theorem flightInv_step {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hold : FlightInv laws s cs)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row'))
    (hnew : RowFlight (runsLaw laws) row (cs (slotRecordId at_ row)) →
      RowFlight (runsLaw laws) row' (cs' (slotRecordId at_ row'))) :
    FlightInv laws s' cs' := by
  intro i r0 slot
  by_cases hi : i = at_
  · subst hi
    obtain rfl := slotSome_eq_of_row slot at_row
    exact hnew (hold i row hslot)
  · obtain ⟨n, hn, hlt, hr⟩ := slot
    rw [other i hi] at hr
    rw [cs'_other _ (TcpLayerTopFrameHost.other_id_ne i r0 hi)]
    exact hold i r0 ⟨n, by rw [← count]; exact hn, hlt, hr⟩

/-- The same rows (count and every read) keep `FlightInv` under the same logs. -/
theorem flightInv_of_rows {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (hold : FlightInv laws s cs)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (rows : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) :
    FlightInv laws s' cs := by
  intro i r0 slot
  obtain ⟨n, hn, hlt, hr⟩ := slot
  rw [rows i] at hr
  exact hold i r0 ⟨n, by rw [← count]; exact hn, hlt, hr⟩

/-- The same row table keeps `FlightInv` under the same logs. -/
theorem flightInv_of_rows_eq {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (hold : FlightInv laws s cs) (hrows : s'.rows = s.rows) : FlightInv laws s' cs :=
  flightInv_of_rows hold (by rw [hrows]) (fun _ => by rw [hrows])

end TcpLayerPathRetry
