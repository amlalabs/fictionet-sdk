import TcpLayer.Lemmas.SegmentKept
import TcpLayer.Top.Join.NamesSteps

/-! # The host's relation over the strict form

The host's relation is kept over the form with every name settled (`tcpHostForm`). With the
names beside it (`NamesOk`) it is kept over the form that says which names were settled
(`tcpHostFormStrict`), and the two forms leave the same time to finish a log. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type}

/-- The relation `Rel` with the names the host gave, at a host that owes no reset for the pair of a connection. -/
def WithNames (mem : memory.Memory M Bf Rn Rw Ow) (settled : Nat → Nat → Prop)
    (Rel : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) : Prop :=
  Rel s l h ∧ NamesOk mem settled s l ∧ TcpLayerTopRowsInvPlus.PairsFree mem s

variable {receiveBytes : Nat → Usize} {deviceMtu : U32} {key : Std.Array U8 32#usize}
  {cookies : Option Cookie.Tag} {settled : Nat → Nat → Prop}

theorem kept_strict {l : List (CallsEv Msg)} {h : List LayerEv}
    (kept : Kept (tcpHostForm receiveBytes deviceMtu key cookies) tcpReading l h)
    (refused : HostReceiveRefusedOk l settled) :
    Kept (tcpHostFormStrict receiveBytes deviceMtu key cookies settled) tcpReading l h :=
  ⟨form_allowed_strict kept.allowed refused, kept.below, kept.above, kept.up, kept.down⟩

theorem strict_latest (l : List (CallsEv Msg)) :
    (tcpHostFormStrict receiveBytes deviceMtu key cookies settled).latest l =
      (tcpHostForm receiveBytes deviceMtu key cookies).latest l := by
  induction l with
  | nil => rfl
  | cons e rest ih => exact congrArg (max ((CallsEv.time e).getD 0)) ih

theorem strict_clock (l : List (CallsEv Msg)) (now : U64) :
    (tcpHostFormStrict receiveBytes deviceMtu key cookies settled).clock l now =
      (tcpHostForm receiveBytes deviceMtu key cookies).clock l now :=
  congrArg (max (callTime now)) (strict_latest l)

/-- A step on time over the wide form is on time over the strict one. -/
theorem onTime_strict {l es : List (CallsEv Msg)} {t t' : Nat}
    (refused : HostReceiveRefusedOk (l ++ es) settled)
    (onTime : OnTime (tcpHostForm receiveBytes deviceMtu key cookies) l es t t') :
    OnTime (tcpHostFormStrict receiveBytes deviceMtu key cookies settled) l es t t' :=
  fun recoverable => form_recoverable_strict (onTime (form_recoverable_weaken recoverable)) refused

end TcpLayerTopJoin
