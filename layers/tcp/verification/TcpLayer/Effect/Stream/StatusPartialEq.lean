import FictionetLayerTcp.Groups.stream_Status

/-! Status equality compares the counts and peer FIN before the state.
`status_partial_eq` is the only proof that unfolds the translated comparison. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem status_partial_eq (s other : stream.Status) :
    stream.Status.Insts.CoreCmpPartialEqStatus.eq s other =
      if s.ready = other.ready ∧ s.queued = other.queued ∧ s.ended = other.ended then
        conn.State.Insts.CoreCmpPartialEqState.eq s.state other.state
      else ok false := by
  unfold stream.Status.Insts.CoreCmpPartialEqStatus.eq
  split_ifs <;> simp_all

end TcpEffect
