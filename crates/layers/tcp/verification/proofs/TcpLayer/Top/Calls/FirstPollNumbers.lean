import TcpLayer.Inv.TopInv.ActiveOfOpen
import TcpLayer.Top.Calls.DialsMarked
import TcpLayer.Top.Join.InPlace.HeldTextWaits
import TcpLayer.Top.Wake.Rests

/-! # The first poll after a dial gives it its number

A poll ends with the host at rest, or with the walk of `held_text_waits`. No dial is without a number after either. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpRowKept

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {now : U64} {t : Nat} {i : Usize} {row : conn.Conn Bf Rn}

/-- A dial without a number owes its SYN, or it is put off. -/
private theorem unnumbered_owes (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (marked : DialsMarked mem s) (slot : SlotSome mem s i row) (open_ : row.state ≠ .Closed) (due : Unnumbered row) :
    row.state = .SynSent ∧ row.send.next = row.send.iss ∧ row.send.max = row.send.iss ∧ RowReadyOrDeferred row := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨passive, dials⟩ := marked i row slot
  obtain ⟨state, una, next, max⟩ := unsent_dial base slot open_ passive due (dials due).1
  obtain ⟨_, -, plus, -, dues⟩ := base.witness
  obtain ⟨inc, active, -⟩ := active_of_open plus.rows slot open_
  exact ⟨state, next, max, (dues.active_open_syn_due i row inc active state next).resolve_right fun sent =>
    sent.1.ne (congrArg UScalar.val (una.trans max.symm))⟩

/-- Once the walk of `held_text_waits` is made, no dial is without a number. -/
theorem numbered_of_timed (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (marked : DialsMarked mem s)
    (timed : s.text_untimed = false) (slot : SlotSome mem s i row) (open_ : row.state ≠ .Closed) : ¬ Unnumbered row :=
  fun due => Bool.false_ne_true (timed.symm.trans
    (((marked i row slot).2 due).2 (unnumbered_owes rel marked slot open_ due).1).1)

/-- `held_text_waits`, which ends a poll that did not ask every connection, leaves no dial without a number. -/
theorem numbered_of_held (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (marked : DialsMarked mem s)
    (run : Tcp.held_text_waits mem s now = ok s') (slot : SlotSome mem s' i row) (open_ : row.state ≠ .Closed) :
    ¬ Unnumbered row := by
  cases untimed : s.text_untimed with
  | false =>
    obtain rfl := Library.ok_inj (((TcpEffect.held_text_waits_effect mem).mpr (.timed untimed)).symm.trans run)
    exact numbered_of_timed rel marked untimed slot open_
  | true =>
    intro due
    obtain ⟨old, prior, held⟩ := (held_text_waits_walked laws untimed run).back i row slot
    have waits (live : old.state ≠ .Closed) (was : Unnumbered old) :
        old.owes = true ∧ TcpEffect.synUnsent old = true := by
      obtain ⟨dials, -, unsent, owes⟩ := unnumbered_owes rel marked prior live was
      exact ⟨owes.resolve_right (((marked i old prior).2 was).2 dials).2,
        (TcpEffect.synUnsent_true old).mpr ⟨was.1, .inl dials, unsent⟩⟩
    cases held with
    | still quiet => exact Bool.false_ne_true (quiet.symm.trans (waits open_ due).1)
    | waits _ numbered =>
      obtain ⟨_, _, shape, -⟩ := TcpEffect.waitedRow_shape (TcpEffect.clockedRow (TcpLayerStepClock.effNow s now) old)
      rw [shape] at due open_
      exact Bool.false_ne_true (numbered.symm.trans (waits open_ due).2)
    | opens _ _ seat => exact nomatch (TcpEffect.seat_syn_iss_seated seat).symm.trans due.1

/-- A host at rest has no dial without a number. -/
theorem numbered_of_rest (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (marked : DialsMarked mem s)
    (rests : RestsAt mem s t) (slot : SlotSome mem s i row) (open_ : row.state ≠ .Closed) : ¬ Unnumbered row := fun due => by
  obtain ⟨dials, -, -, owes⟩ := unnumbered_owes rel marked slot open_ due
  rcases (rests.rows i row slot).1 with quiet | ⟨closed, -⟩
  · exact Bool.false_ne_true (quiet.symm.trans (owes.resolve_right (((marked i row slot).2 due).2 dials).2))
  · exact open_ closed

#print axioms numbered_of_held
#print axioms numbered_of_timed
#print axioms numbered_of_rest

end TcpTop
