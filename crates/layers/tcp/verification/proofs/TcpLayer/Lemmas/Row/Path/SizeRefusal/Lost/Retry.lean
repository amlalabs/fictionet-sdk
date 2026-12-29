import TcpLayer.Lemmas.Row.Path.SizeRefusal.Due.Retry

/-! # The path retry of a row after a size refusal that keeps its MSS

A size refusal whose limit keeps the send MSS writes the path MSS alone and
arms no retry. Against the log with the reduction, the packet history
carries over (`FlightAtWireCut.after_reduction`), and a retry an earlier
reduction armed stays backed by that reduction: the new entries are neither
segments of ours nor path confirmations (`ArmedAt.frame`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopInv
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerPathRetry

set_option autoImplicit false

namespace TcpLayerSizeRefusal

variable {B E Message : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem RowPathRetry.after_size_kept {law : PoolProofs.Lawful eR eM}
    {before after : conn.Conn B E} {agreed : Agreed} {tr : List (Entry Message)} {t limit : Nat}
    (retry : RowPathRetry law before agreed tr)
    (tracked : after.flight = before.flight)
    (una : after.send.una = before.send.una) (max : after.send.max = before.send.max)
    (fin : after.incarnation.send.fin = before.incarnation.send.fin)
    (mss : after.agreed.send_mss = before.agreed.send_mss) :
    RowPathRetry law after agreed (tr ++ [Entry.wire (Event.pathMtuReduced t limit)]) := by
  refine ⟨FlightAtWireCut.after_reduction retry.history tracked una max fin,
    by rw [tracked]; exact retry.marked, ?_, by rw [tracked, max]; exact retry.pending,
    retry.once.kept tracked una (fun _ => by rw [show after.send.fin = before.send.fin from fin])
      (.of_unsent fun e member z m same => by rw [List.mem_singleton.mp member] at same; cases same),
    by rw [tracked, una]; exact retry.cursor⟩
  intro active
  rw [tracked] at active
  obtain ⟨j, held, armed⟩ := retry.armed active
  refine ⟨j, held, armed.frame tracked (by rw [una]) mss (fun at_ sent => fin ▸ sent) ?_ ?_⟩
  · intro e member z m same
    subst same
    simp at member
  · intro e member t' n same
    subst same
    simp at member

/-- The record form, with a silent suffix after the reduction (the
congestion record). -/
theorem RowRetry.after_size_kept {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row after : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc next : Inc Msg}
    {t limit : Nat} {es : List (Entry Msg)}
    (retry : RowRetry lwE row (init ++ [inc]))
    (tracked : after.flight = row.flight)
    (una : after.send.una = row.send.una) (max : after.send.max = row.send.max)
    (fin : after.incarnation.send.fin = row.incarnation.send.fin)
    (mss : after.agreed.send_mss = row.agreed.send_mss)
    (state : HasFourTuple after.state → HasFourTuple row.state)
    (agreed : next.agreed = inc.agreed)
    (log : entries next.log = entries inc.log ++ [Entry.sizeRefusal t limit] ++
      [Entry.wire (Event.pathMtuReduced t limit)] ++ es)
    (silent : ∀ e ∈ es, e.event? = none) :
    RowRetry lwE after (init ++ [next]) := by
  refine RowRetry.snoc fun four => ?_
  have refused := (retry.last (state four)).frame (after := row)
    (es := [Entry.sizeRefusal t limit]) rfl rfl rfl rfl rfl
    (fun e member => by
      rw [List.mem_singleton] at member
      subst member
      rfl)
  have reduced := RowPathRetry.after_size_kept (t := t) (limit := limit) refused
    tracked una max fin mss
  have whole := reduced.frame (after := after) rfl rfl rfl rfl rfl silent
  rw [agreed, log]
  exact whole

end TcpLayerSizeRefusal
