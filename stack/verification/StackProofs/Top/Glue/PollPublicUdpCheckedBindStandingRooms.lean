import StackProofs.Top.Glue.PollPublicUdpCheckedBindNative
import UdpLayer.Lemmas.Sim.BindFrame

/-! A checked bind cannot alter the row of an existing send reservation. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_udp
open UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

private abbrev bindRows (udp : sockets.UdpMemory UM UE U P Rows Addr) :=
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

local notation "RowsOf" => bindRows udp
local notation "Socks" => sockets.udp.UdpSockets UM UE U P Rows Addr

theorem public_udp_checked_bind_keeps_bound_rows
    (rows : RowsOk RowsOf) {before after : Socks} {handle : sockets.UdpHandle}
    {endpoint : sockets.ListenEndpoint} {answer : core.result.Result Unit sockets.udp.BindError}
    (ran : sockets.udp_calls.UdpSockets.bind udp before handle endpoint = ok (answer, after)) :
    after.entries = before.entries ∧
      after.udp.send_error = before.udp.send_error ∧
      after.udp.send_error_at = before.udp.send_error_at ∧
      ∀ i row, (RowsOf).row before.udp.rows i = ok (some row) → row.port ≠ 0#u16 →
        (RowsOf).row after.udp.rows i = ok (some row) := by
  cases udpSockets_checked_bind_of_run ran with
  | invalidHandle _ _ | missingRow _ _ _ | occupiedRow _ _ _ _ _ =>
      exact ⟨rfl, rfl, rfl, fun _ _ read _ => read⟩
  | checked slot old _ next _ read free layer =>
      have keeps := bind_at_frame rows layer
      refine ⟨rfl, ?_, ?_, fun i row found bound => ?_⟩
      · rw [keeps.fields]
      · rw [keeps.fields]
      · have other : i ≠ slot := by
          intro here
          subst i
          have same := Option.some.inj (Library.ok_inj (found.symm.trans read))
          exact bound (same.symm ▸ free)
        exact (keeps.others i other).trans found

private theorem bind_select_with_report
    (mem : memory.Memory UM U P Rows Addr) (u : Udp UM U P Rows Addr)
    (err : Option fictionet_interface_datagrams.SendRefusal) (at_ : Usize)
    (address : Option fictionet_core.addresses.Address)
    (remote : Option (fictionet_core.addresses.Address × U16)) (rand : U32) :
    Udp.select_ephemeral mem { u with send_error := err, send_error_at := at_ } address remote rand =
      Udp.select_ephemeral mem u address remote rand := by
  let other : Udp UM U P Rows Addr := { u with send_error := err, send_error_at := at_ }
  have loop : ∀ remaining : Nat, ∀ count : U32, ∀ port : U16, count.val = remaining →
      Udp.select_ephemeral_loop mem other address remote port count =
        Udp.select_ephemeral_loop mem u address remote port count := by
    intro remaining
    induction remaining with
    | zero =>
      intro count port value
      have exhausted : ¬ count > 0#u32 := by scalar_tac
      rw [Udp.select_ephemeral_loop, Udp.select_ephemeral_loop]
      simp [exhausted]
    | succ remaining next =>
      intro count port value
      have positive : count > 0#u32 := by scalar_tac
      have overlap : Udp.port_overlaps mem other { address, port, remote } =
          Udp.port_overlaps mem u { address, port, remote } := rfl
      obtain ⟨rest, sub, restValue⟩ :=
        Library.ok_of_spec (U32.sub_spec (x := count) (y := 1#u32) (by scalar_tac))
      rw [Udp.select_ephemeral_loop, Udp.select_ephemeral_loop]
      simp only [positive, ↓reduceIte, overlap, sub, Std.bind_ok]
      congr 1
      funext used
      cases used with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        congr 1
        funext nextPort
        exact next rest nextPort (by rw [restValue.1, value]; rfl)
  unfold Udp.select_ephemeral
  congr 1
  funext offset
  congr 1
  funext first
  congr 1
  funext port
  exact loop _ _ port rfl

private theorem bind_row_with_report
    {mem : memory.Memory UM U P Rows Addr} {before after : Udp UM U P Rows Addr}
    {i : Usize} {req : fictionet_interface_datagrams_with_ports.BindRequest}
    {answer : fictionet_interface_datagrams_with_ports.BindOutcome}
    (ran : BindRowRun mem before i req answer after)
    (err : Option fictionet_interface_datagrams.SendRefusal) (at_ : Usize) :
    BindRowRun mem { before with send_error := err, send_error_at := at_ } i req answer
      { after with send_error := err, send_error_at := at_ } := by
  cases ran with
  | missing row => exact .missing row
  | wrote row bind check => exact .wrote row bind check

/-- A selected bind commutes with replacing the owed report and its row.
The same request, selected row, port draw and writes occur with either report. -/
theorem udp_bind_at_with_report
    {mem : memory.Memory UM U P Rows Addr} {before after : Udp UM U P Rows Addr}
    {i : Usize} {req : fictionet_interface_datagrams_with_ports.BindRequest}
    {answer : fictionet_interface_datagrams_with_ports.BindOutcome}
    (ran : Udp.bind_at mem before i req = ok (answer, after))
    (err : Option fictionet_interface_datagrams.SendRefusal) (at_ : Usize) :
    Udp.bind_at mem { before with send_error := err, send_error_at := at_ } i req =
      ok (answer, { after with send_error := err, send_error_at := at_ }) := by
  apply (bind_at_effect mem _ _ _ _ _).mpr
  cases (bind_at_effect mem _ _ _ _ _).mp ran with
  | invalid invalid => exact .invalid invalid
  | missing valid row => exact .missing valid row
  | occupied valid row bound => exact .occupied valid row bound
  | noPort valid row free zero draw select =>
    exact .noPort valid row free zero draw
      ((bind_select_with_report mem (drewPort before) err at_ req.address req.remote _).trans select)
  | drawn valid row free zero draw select write =>
    exact .drawn valid row free zero draw
      ((bind_select_with_report mem (drewPort before) err at_ req.address req.remote _).trans select)
      (bind_row_with_report write err at_)
  | inUse valid row free named overlap => exact .inUse valid row free named overlap
  | named valid row free named apart write =>
    exact .named valid row free named apart (bind_row_with_report write err at_)

#print axioms udp_bind_at_with_report
#print axioms public_udp_checked_bind_keeps_bound_rows

end StackGlue.Poll
