import Library
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_bind

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams_with_ports

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

private abbrev checkedMem (udp : sockets.UdpMemory UM UE U P Rows Addr) :=
  udp.fictionet_layer_udpmemoryMemoryInst

private abbrev checkedRows (udp : sockets.UdpMemory UM UE U P Rows Addr) :=
  (checkedMem udp).fictionet_corelayerRowsSelf_RowsSocketInst

def publicUdpBindResult (answer : BindOutcome) : core.result.Result Unit sockets.udp.BindError :=
  match answer with
  | .Bound _ => .Ok ()
  | .Refused .InUse => .Err .InUse
  | .Refused .NotLocal => .Err .NotLocal
  | .Refused _ => .Err .Unaddressable

/-- The native wrapper either refuses before entering the layer or calls the
checked layer operation on the slot read from the caller's handle. -/
inductive PublicUdpCheckedBindRun (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (before : UdpSocks) (handle : sockets.UdpHandle) (endpoint : sockets.ListenEndpoint) :
    core.result.Result Unit sockets.udp.BindError → UdpSocks → Prop where
  | invalidHandle (err : sockets.InvalidHandle)
      (lookup : sockets.udp.UdpSockets.row_of udp before handle = ok (.Err err)) :
      PublicUdpCheckedBindRun udp before handle endpoint (.Err .InvalidHandle) before
  | missingRow (slot : Usize)
      (lookup : sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot))
      (row : (checkedRows udp).row before.udp.rows slot = ok none) :
      PublicUdpCheckedBindRun udp before handle endpoint (.Err .InvalidHandle) before
  | occupiedRow (slot : Usize) (row : Socket U P)
      (lookup : sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot))
      (read : (checkedRows udp).row before.udp.rows slot = ok (some row))
      (occupied : row.port ≠ 0#u16) :
      PublicUdpCheckedBindRun udp before handle endpoint (.Err .InvalidState) before
  | checked (slot : Usize) (row : Socket U P) (answer : BindOutcome) (after : UdpState)
      (lookup : sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot))
      (read : (checkedRows udp).row before.udp.rows slot = ok (some row))
      (free : row.port = 0#u16)
      (run : Udp.bind_at (checkedMem udp) before.udp slot
        { address := endpoint.address, port := endpoint.port, remote := none } = ok (answer, after)) :
      PublicUdpCheckedBindRun udp before handle endpoint
        (publicUdpBindResult answer) { before with udp := after }

theorem udpSockets_checked_bind_of_run {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : UdpSocks} {handle : sockets.UdpHandle} {endpoint : sockets.ListenEndpoint}
    {result : core.result.Result Unit sockets.udp.BindError}
    (run : sockets.udp_calls.UdpSockets.bind udp before handle endpoint = ok (result, after)) :
    PublicUdpCheckedBindRun udp before handle endpoint result after := by
  unfold sockets.udp_calls.UdpSockets.bind at run
  obtain ⟨found, lookup, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err err =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .invalidHandle err lookup
  | Ok slot =>
      obtain ⟨read, rowRead, run⟩ := Library.bind_ok_inv run
      cases read with
      | none =>
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact .missingRow slot lookup rowRead
      | some row =>
          by_cases free : row.port = 0#u16
          · have test : (row.port != 0#u16) = false := by simp [free]
            simp only [test, Bool.false_eq_true, ↓reduceIte] at run
            obtain ⟨⟨answer, next⟩, layerRun, run⟩ := Library.bind_ok_inv run
            have output : (result, after) = (publicUdpBindResult answer, { before with udp := next }) := by
              cases answer with
              | Bound _ => exact (Library.ok_inj run).symm
              | Refused reason =>
                  cases reason <;> exact (Library.ok_inj run).symm
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj output
            exact .checked slot row answer next lookup rowRead free layerRun
          · have test : (row.port != 0#u16) = true := by simp [free]
            simp only [test, ↓reduceIte] at run
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
            exact .occupiedRow slot row lookup rowRead free

theorem udpSockets_checked_bind_of_layer_run {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before : UdpSocks} {after : UdpState} {handle : sockets.UdpHandle}
    {endpoint : sockets.ListenEndpoint} {slot : Usize} {row : Socket U P} {answer : BindOutcome}
    (lookup : sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot))
    (read : (checkedRows udp).row before.udp.rows slot = ok (some row))
    (free : row.port = 0#u16)
    (run : Udp.bind_at (checkedMem udp) before.udp slot
      { address := endpoint.address, port := endpoint.port, remote := none } = ok (answer, after)) :
    sockets.udp_calls.UdpSockets.bind udp before handle endpoint =
      ok (publicUdpBindResult answer, { before with udp := after }) := by
  have isBound : (row.port != 0#u16) = false := by simp [free]
  unfold sockets.udp_calls.UdpSockets.bind
  dsimp only [checkedRows, checkedMem] at read run
  rw [lookup, Std.bind_ok]
  dsimp only
  rw [read, Std.bind_ok]
  simp only [isBound, Bool.false_eq_true, ↓reduceIte, run, Std.bind_ok, uncurry_apply_pair]
  cases answer with
  | Bound _ => rfl
  | Refused reason => cases reason <;> rfl

#print axioms udpSockets_checked_bind_of_run
#print axioms udpSockets_checked_bind_of_layer_run

end StackGlue.Poll
