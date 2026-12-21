import StackProofs.Top.Glue.PollNativeIpAdmissionOutSent
import StackProofs.Top.Glue.PollNativeIpAdmissionOutWriters

/-! Each native call of IP outside an arrival, `prepare` and the calls that change what a
message is checked against keeps the book. `emit` has its own theorem, `IpOwedBook.At.emit`. -/

open Aeneas Aeneas.Std Result fictionet_core
open fictionet_layer_ip fictionet_stack
open fictionet_interface_datagrams (IpSend TooBig)
open StackEffect.Tx (ipMem)
open StackDriven (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {now : U64} {ip after : StackEffect.StackIp R MB}

namespace IpCallKeeps

private theorem asked (now start : U64) : IpCallClock now start now := .inl rfl

theorem refused {why : _} (run : (ipTakes R MB).refused ip now why = ok after) : IpCallKeeps (.refused why) now ip after :=
  .of (checks := []) rfl (IpOwedKept.refused rfl rfl rfl (ipCallClock_cut _ _) (asked _ _) run)

theorem release {why : _} (run : (ipTakes R MB).HoldsInst.release ip now why = ok after) : IpCallKeeps (.release why) now ip after :=
  .of (checks := []) rfl (IpOwedKept.release rfl rfl rfl (ipCallClock_cut _ _) (asked _ _) run)

theorem pull {answer : _} (run : (ipTakes R MB).pull ip now = ok (answer, after)) : IpCallKeeps (.pull answer) now ip after :=
  .of (checks := []) rfl (IpOwedKept.pull run)

theorem header {request : _} {answer : _} (run : (ipTakes R MB).LayerInst.header ip request = ok (answer, after)) :
    IpCallKeeps (.header request answer) now ip after :=
  .of (checks := []) rfl (IpOwedKept.header run)

theorem wrap {request : _} {out written : Slice U8} (late : ip.host.now.val ≤ Machines.callTime now)
    (run : (ipTakes R MB).LayerInst.wrap ip now request out = ok (after, written)) : IpCallKeeps (.wrap request out written) now ip after :=
  .of (checks := []) rfl (IpOwedKept.wrap trivial rfl rfl (ipCallClock_cut _ _) (asked _ _) late run)

theorem want {request : _} (run : (ipTakes R MB).LayerInst.want ip now request = ok after) : IpCallKeeps (.want request) now ip after :=
  .of (checks := []) rfl (IpOwedKept.want trivial rfl rfl run)

theorem unsent {why : _} (run : (ipTakes R MB).LayerInst.unsent ip now why = ok after) : IpCallKeeps (.unsent why) now ip after :=
  .of (checks := []) rfl (IpOwedKept.unsent rfl rfl run)

theorem deferred (run : (ipTakes R MB).LayerInst.deferred ip now = ok after) : IpCallKeeps .deferred now ip after :=
  .of (checks := []) rfl (IpOwedKept.deferred run)

theorem deferredFor {retry : _} (run : (ipTakes R MB).LayerInst.deferred_for ip now retry = ok after) :
    IpCallKeeps (.deferredFor retry) now ip after :=
  .of (checks := []) rfl (IpOwedKept.deferred_for run)

theorem takeFailed6 {answer : _} (run : (ipTakes R MB).LayerInst.take_failed_v6 ip = ok (answer, after)) :
    IpCallKeeps (.takeFailed6 answer) now ip after :=
  .of (checks := []) rfl (IpOwedKept.take_failed_v6 run)

theorem lowerProgress (run : (ipTakes R MB).LayerInst.lower_progress ip = ok after) : IpCallKeeps .lowerProgress now ip after :=
  .of (checks := []) rfl (IpOwedKept.lower_progress run)

theorem unblocked (run : (ipTakes R MB).LayerInst.unblocked ip = ok after) : IpCallKeeps .unblocked now ip after :=
  .of (checks := []) rfl (IpOwedKept.unblocked run)

theorem pathTooBig {lesson : _} (run : Ip.path_too_big (ipMem R MB) ip now lesson = ok after) :
    IpCallKeeps (.pathTooBig lesson) now ip after :=
  .of (checks := []) rfl (IpOwedKept.path_too_big trivial rfl rfl (ipCallClock_cut _ _) (asked _ _) run)

theorem acquiring {enabled : Bool} (run : Ip.set_acquiring4 (ipMem R MB) ip enabled = ok after) :
    IpCallKeeps (.acquiring enabled) now ip after :=
  .of (checks := []) rfl (IpOwedKept.acquiring trivial rfl rfl run)

variable {before next : Stack R MB}

theorem setLoopback {on : Bool} (run : Stack.set_loopback before on = ok next) :
    IpCallKeeps (.setLoopback on) before.last_now before.ip next.ip := .of (checks := []) rfl (IpOwedKept.loopback trivial rfl rfl run)

theorem setReassembly {timeout : time.Duration} {accepted : Bool}
    (run : Stack.set_reassembly_timeout before timeout = ok (accepted, next)) :
    IpCallKeeps (.setReassembly (StackEffect.millis timeout) accepted) before.last_now before.ip next.ip := .of (checks := []) rfl (IpOwedKept.reassembly_timeout trivial rfl rfl run)

theorem join4 {group : U32} {joined : Bool} (run : Stack.join_group4 before group = ok (joined, next)) :
    IpCallKeeps (.join4 group joined) before.last_now before.ip next.ip := .of (checks := []) rfl (IpOwedKept.join4 rfl rfl run)

theorem leave4 {group : U32} {left : Bool} (run : Stack.leave_group4 before group = ok (left, next)) :
    IpCallKeeps (.leave4 group left) before.last_now before.ip next.ip := .of (checks := []) rfl (IpOwedKept.leave4 rfl rfl run)

theorem join6 {group : U128} {joined : Bool} (run : Stack.join_group6 before group = ok (joined, next)) :
    IpCallKeeps (.join6 group joined) before.last_now before.ip next.ip := .of (checks := []) rfl (IpOwedKept.join6 rfl rfl run)

theorem leave6 {group : U128} {left : Bool} (run : Stack.leave_group6 before group = ok (left, next)) :
    IpCallKeeps (.leave6 group left) before.last_now before.ip next.ip := .of (checks := []) rfl (IpOwedKept.leave6 rfl rfl run)

end IpCallKeeps

#print axioms IpCallKeeps.refused
#print axioms IpCallKeeps.release
#print axioms IpCallKeeps.wrap
#print axioms IpCallKeeps.want
#print axioms IpCallKeeps.unsent
#print axioms IpCallKeeps.pathTooBig
#print axioms IpCallKeeps.leave6

end StackGlue.Poll
