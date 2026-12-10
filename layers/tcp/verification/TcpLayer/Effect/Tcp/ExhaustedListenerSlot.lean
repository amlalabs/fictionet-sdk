import FictionetLayerTcp.Groups.Tcp_exhausted_listener_slot
import Library

/-! # `Tcp::exhausted_listener_slot`, the one place proofs read it

`exhausted_listener_slot` answers the row that keeps a port open for a segment
no row takes: `none` when `find_for` finds a row (a connection or a row in
LISTEN takes the segment), else what `persistent_listener_slot` answers for
the destination port.

`exhausted_listener_slot_effect` states a run as `ExhaustedListenerSlotRun`
(`found`, `persistent`). It is the only proof that unfolds
`Tcp.exhausted_listener_slot`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A run of `Tcp::exhausted_listener_slot`, one constructor per outcome. -/
inductive ExhaustedListenerSlotRun (s : Tcp M Bf Rn Rw Ow)
    (network : fictionet_proto_tcp.segment.Network) (sourcePort destinationPort : U16) :
    Option Usize → Prop
  /-- A row takes the segment: no persistent slot is read. -/
  | found {at_ : Usize}
      (find : Tcp.find_for mem s network sourcePort destinationPort = ok (some at_)) :
      ExhaustedListenerSlotRun s network sourcePort destinationPort none
  /-- No row takes it: the row that keeps the destination port, if any. -/
  | persistent {out : Option Usize}
      (find : Tcp.find_for mem s network sourcePort destinationPort = ok none)
      (slot : Tcp.persistent_listener_slot mem s network destinationPort = ok out) :
      ExhaustedListenerSlotRun s network sourcePort destinationPort out

/-- The effect lemma of `Tcp::exhausted_listener_slot`. -/
theorem exhausted_listener_slot_effect (s : Tcp M Bf Rn Rw Ow)
    (network : fictionet_proto_tcp.segment.Network) (sourcePort destinationPort : U16)
    (out : Option Usize) :
    Tcp.exhausted_listener_slot mem s network sourcePort destinationPort = ok out ↔
      ExhaustedListenerSlotRun mem s network sourcePort destinationPort out := by
  unfold Tcp.exhausted_listener_slot
  constructor
  · intro run
    obtain ⟨o, find, run⟩ := Library.bind_ok_inv run
    cases o with
    | none =>
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte] at run
      exact .persistent find run
    | some at_ =>
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at run
      cases Library.ok_inj run
      exact .found find
  · intro run
    cases run with
    | found find =>
      simp only [find, bind_ok, core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
    | persistent find slot =>
      simp only [find, bind_ok, core.option.Option.is_some, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, slot]

end TcpEffect
