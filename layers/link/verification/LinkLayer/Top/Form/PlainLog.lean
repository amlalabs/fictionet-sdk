import LinkLayer.Lemmas.PlainFrame
import LinkLayer.Top.Form.Normal

/-! # The frames in the log of the form are plain -/

open Aeneas Aeneas.Std Result
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerForm

/-- Each ARP packet that the log takes came in a frame with type field 0806, each IPv4 packet handed up under 0800, and
no Neighbor Solicitation of the log has an extension header. -/
def PlainLog (l : List LinkConfigEv) : Prop := ∀ e, .normal e ∈ l → PlainFrame e

theorem PlainLog.direct {l : List LinkConfigEv} (plain : PlainLog l) {ev : LinkConfigEv}
    (direct : ∀ e, ev ≠ .normal e := by exact fun _ => nofun) : PlainLog (l ++ [ev]) := fun e there =>
  (List.mem_append.mp there).elim (plain e) fun last => absurd (List.mem_singleton.mp last).symm (direct e)

theorem PlainLog.extend {l : List LinkConfigEv} (plain : PlainLog l) {es : List _root_.Link.Calls.Ev}
    (new : ∀ e ∈ es, PlainFrame e) : PlainLog (l ++ es.map .normal) := fun e there =>
  (List.mem_append.mp there).elim (plain e) fun last => by
    obtain ⟨_, inside, same⟩ := List.mem_map.mp last
    cases same
    exact new _ inside

theorem PlainLog.event {l : List LinkConfigEv} (plain : PlainLog l) {e : _root_.Link.Calls.Ev}
    (one : PlainFrame e := by exact True.intro) : PlainLog (l ++ [e].map .normal) :=
  plain.extend fun _ there => List.mem_singleton.mp there ▸ one

/-- A pull takes no frame. -/
@[simp] theorem below_not_pulled (p) (frame : fictionet_interface_frames.Wire (Slice U8)) :
    Machines.Calls.Ev.below frame ∉ (Machines.Calls.pulled p : LinkCrossed) := by
  cases p <;> simp [Machines.Calls.pulled]

/-- A pull hands no frame down. -/
@[simp] theorem down_not_pulled (p) (asked : fictionet_interface_frames.Device) (wire : List U8) :
    Machines.Calls.Ev.down (.unit asked wire) ∉ (Machines.Calls.pulled p : LinkCrossed) := by
  cases p <;> simp [Machines.Calls.pulled]

end LinkLayerForm
