import FictionetLayerTcp.Groups.alive_Conn_undelivered
import Library

/-! # `Conn::undelivered`, the one place proofs read it

A SYN, text or a FIN waits for its acknowledgment, or for the layer below to take it for the first
time, or a closed window is probed for it (`undelivered`). Nothing changes. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The answer of `undelivered`. -/
def undelivered (row : conn.Conn B E) : Bool :=
  ((row.incarnation.send.max > row.incarnation.send.una) ||
    match row.incarnation.retrans.first_handoff with
    | .None => false
    | .Deferred => true) || (row.incarnation.retrans.probe_ms != 0#u64)

/-- The effect lemma of `Conn::undelivered`. -/
theorem undelivered_eq (row : conn.Conn B E) :
    alive.Conn.undelivered iR iM eR eM row = ok (undelivered row) := by
  unfold alive.Conn.undelivered undelivered
  cases row.incarnation.retrans.first_handoff <;> simp only [bind_ok]

theorem undelivered_iff {row : conn.Conn B E} : undelivered row = true ↔
    row.incarnation.send.una.val < row.incarnation.send.max.val ∨
      row.incarnation.retrans.first_handoff = .Deferred ∨ row.incarnation.retrans.probe_ms ≠ 0#u64 := by
  unfold undelivered
  cases row.incarnation.retrans.first_handoff <;> simp [UScalar.lt_equiv]

/-- `undelivered` reads SND.UNA, SND.MAX, the put-off mark of a first segment and the probes' interval. -/
theorem undelivered_congr {row row' : conn.Conn B E} (una : row'.incarnation.send.una = row.incarnation.send.una)
    (max_ : row'.incarnation.send.max = row.incarnation.send.max)
    (handoff : row'.incarnation.retrans.first_handoff = row.incarnation.retrans.first_handoff)
    (ms : row'.incarnation.retrans.probe_ms = row.incarnation.retrans.probe_ms) :
    undelivered row' = undelivered row := by
  simp only [undelivered, una, max_, handoff, ms]

theorem undelivered_of_outstanding {row : conn.Conn B E}
    (outstanding : row.incarnation.send.una.val < row.incarnation.send.max.val) : undelivered row = true :=
  undelivered_iff.mpr (.inl outstanding)

/-- Nothing waits: all is acknowledged, no first segment was put off and no window is probed. -/
theorem undelivered_none {row : conn.Conn B E} (idle : row.incarnation.send.max = row.incarnation.send.una)
    (none : row.incarnation.retrans.first_handoff = .None)
    (unprobed : row.incarnation.retrans.probe_ms = 0#u64) : undelivered row = false := by
  simp [undelivered, idle, none, unprobed]

end TcpEffect
