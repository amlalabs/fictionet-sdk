import LinkLayer.Lemmas.TypedFrame
import LinkLayer.Top.Form.Normal

/-! # In the log of the form each packet came under its EtherType -/

open Aeneas Aeneas.Std Result
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerForm

/-- Each ARP packet that the log takes came in a frame with type field 0806, each IPv4 packet handed up under 0800. -/
def TypedLog (l : List LinkConfigEv) : Prop := ∀ e, .normal e ∈ l → TypedFrame e

theorem TypedLog.direct {l : List LinkConfigEv} (typed : TypedLog l) {ev : LinkConfigEv}
    (direct : ∀ e, ev ≠ .normal e := by exact fun _ => nofun) : TypedLog (l ++ [ev]) := fun e there =>
  (List.mem_append.mp there).elim (typed e) fun last => absurd (List.mem_singleton.mp last).symm (direct e)

theorem TypedLog.extend {l : List LinkConfigEv} (typed : TypedLog l) {es : List _root_.Link.Calls.Ev}
    (new : ∀ e ∈ es, TypedFrame e) : TypedLog (l ++ es.map .normal) := fun e there =>
  (List.mem_append.mp there).elim (typed e) fun last => by
    obtain ⟨_, inside, same⟩ := List.mem_map.mp last
    cases same
    exact new _ inside

theorem TypedLog.event {l : List LinkConfigEv} (typed : TypedLog l) {e : _root_.Link.Calls.Ev}
    (one : TypedFrame e := by exact True.intro) : TypedLog (l ++ [e].map .normal) :=
  typed.extend fun _ there => List.mem_singleton.mp there ▸ one

/-- A pull takes no frame. -/
theorem below_not_mem_pulled (p) (b) : (Machines.Calls.Ev.below b : Machines.Calls.Ev
      (fictionet_interface_frames.Wire (Slice U8)) (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken fictionet_interface_frames.Device
      fictionet_interface_frames.Device fictionet_interface_packets.LinkCall fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal) ∉ Machines.Calls.pulled p := by
  cases p <;> simp [Machines.Calls.pulled]

end LinkLayerForm
