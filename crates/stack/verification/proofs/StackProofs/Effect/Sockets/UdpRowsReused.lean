import StackProofs.Effect.Sockets.UdpSettle

/-! # Rows on which a socket was left, or that got other queues

`UdpRowsReused` is what both are to the rest of the table: a socket that has a port or a datagram to send stays as it
was. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackGlue.Poll UdpLayerTop

set_option autoImplicit false

namespace StackEffect

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- `next` is the socket `row`, or, if that had nothing to send, one with other empty queues or no deferral. -/
inductive UdpRowReused (udp : sockets.UdpMemory UM UE U P Rows Addr) (row : Socket U P) : Socket U P → Prop
  | same : UdpRowReused udp row row
  | settled (idle : row.tx.len = 0#usize) : UdpRowReused udp row { row with waiting := 0#usize }
  | refit {next sizes} (gives : udp.AT_OPEN = ok true) (fit : SizesFit sizes)
      (refit : RowRefit (udpMemOf udp) sizes row next) : UdpRowReused udp row next

theorem UdpRowReused.idle {row next : Socket U P} (reused : UdpRowReused udp row next) (idle : row.tx.len = 0#usize) :
    next.tx.len = 0#usize := by
  cases reused with
  | same | settled => exact idle
  | refit _ _ refit => exact refit.off.2

theorem UdpRowReused.port {row next : Socket U P} (reused : UdpRowReused udp row next) : next.port = row.port := by
  cases reused with
  | same | settled => rfl
  | refit _ _ refit => exact refit.off.1.trans refit.port.symm

theorem UdpRowReused.trans {a b c : Socket U P} (first : UdpRowReused udp a b) (second : UdpRowReused udp b c) :
    UdpRowReused udp a c := by
  cases second with
  | same => exact first
  | settled idle =>
    cases first with
    | same | settled => exact .settled idle
    | refit gives fit refit =>
      have still : { b with waiting := 0#usize } = b := by rw [refit.is]
      rw [still]
      exact .refit gives fit refit
  | refit gives fit refit =>
    cases first with
    | same => exact .refit gives fit refit
    | settled => exact .refit gives fit { refit with is := refit.is }
    | refit _ _ before => exact .refit gives fit (before.trans refit)

/-- The rows `after` are those of `before`, and each may have been reused. -/
structure UdpRowsReused (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : Rows) : Prop where
  count : (udpRowsOf udp).count after = (udpRowsOf udp).count before
  some_ : ∀ i row, (udpRowsOf udp).row before i = ok (some row) →
    ∃ next, (udpRowsOf udp).row after i = ok (some next) ∧ UdpRowReused udp row next
  none_ : ∀ i, (udpRowsOf udp).row before i = ok none → (udpRowsOf udp).row after i = ok none

/-- A row that is there now was there before. -/
theorem UdpRowsReused.back {before after : Rows} (reused : UdpRowsReused udp before after)
    (rows : RowsLawful (udpRowsOf udp)) {i : Usize} {next : Socket U P}
    (read : (udpRowsOf udp).row after i = ok (some next)) :
    ∃ row, (udpRowsOf udp).row before i = ok (some row) ∧ UdpRowReused udp row next := by
  obtain ⟨_ | row, _, was, -⟩ := rows.1 before i
  · cases Library.ok_inj ((reused.none_ i was).symm.trans read)
  · obtain ⟨_, now, reused⟩ := reused.some_ i row was
    cases Library.ok_inj (now.symm.trans read)
    exact ⟨row, was, reused⟩

theorem _root_.UdpLayerTop.TableRefit.reused {sizes : memory.QueueSizes} (gives : udp.AT_OPEN = ok true)
    (fit : SizesFit sizes) {at_ : Usize}
    {done : Bool} {before after : Udp UM U P Rows Addr} (refit : TableRefit (udpMemOf udp) sizes at_ done before after) :
    UdpRowsReused udp before.rows after.rows := by
  have here := refit.here
  refine ⟨refit.count, fun i row read => ?_, fun i none_ => ?_⟩ <;> by_cases is : i = at_
  · subst is
    cases done with
    | false => exact ⟨row, here.trans read, .same⟩
    | true =>
      obtain ⟨_, next, was, now, did⟩ := here
      cases Library.ok_inj (was.symm.trans read)
      exact ⟨next, now, .refit gives fit did⟩
  · exact ⟨row, (refit.others i is).trans read, .same⟩
  · subst is
    cases done with
    | false => exact here.trans none_
    | true =>
      obtain ⟨_, _, was, -⟩ := here
      cases Library.ok_inj (was.symm.trans none_)
  · exact (refit.others i is).trans none_

theorem UdpRowSettled.fields {at_ : Usize} {before after : Udp UM U P Rows Addr}
    (settled : UdpRowSettled udp at_ before after) : after = { before with rows := after.rows } := by
  cases settled with
  | keeps _ fields => exact fields
  | gives _ refit => exact refit.fields

theorem UdpRowSettled.reused {at_ : Usize} {before after : Udp UM U P Rows Addr}
    (settled : UdpRowSettled udp at_ before after)
    (idle : ∀ old, (udpRowsOf udp).row before.rows at_ = ok (some old) → old.tx.len = 0#usize) :
    UdpRowsReused udp before.rows after.rows := by
  cases settled with
  | gives gives refit => exact refit.reused gives .none
  | keeps _ _ count others here =>
    refine ⟨count, fun i row read => ?_, fun i none_ => ?_⟩ <;> by_cases is : i = at_
    · subst is
      exact ⟨_, here _ read, .settled (idle _ read)⟩
    · exact ⟨row, (others i is).trans read, .same⟩
    · subst is
      exact here _ none_
    · exact (others i is).trans none_

end StackEffect
