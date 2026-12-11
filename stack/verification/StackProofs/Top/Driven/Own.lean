import StackProofs.Top.Driven.Call
import RfcRefines

/-! # The driven stack's own facts: `Own` and its frame

`Own` is what the stack and its upper keep that no layer's relation
states: the stack's link deadline, the link's clock on Ethernet, the
upper's device MTU, on a bare IP link the link's MTU, and IP's clock
(`stack/src/own_tests.rs` checks each after every call `net` makes).

The frame: `OwnFld` names each field, with `holds` (its statement, word for
word) and `reads` (the parts of the state it reads, `OwnPart`). A step that
keeps every part a field reads keeps that field (`OwnFld.frame`), so
`own_frame` builds `Own` after a step from `Own` before it, a proof that
every part not named is kept, and a proof of only the fields that read a
named part.

Use: `refine own_frame h [parts changed] ?_ ?_`, then `own_same`, which
leaves one goal per kept part not closed by `rfl` or a hypothesis, and
`own_rest`, which leaves one goal per touched field (`case ip_clock => ...`).
-/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines

set_option autoImplicit false

namespace StackDriven

variable {R MB : Usize}

variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}

/-- **The stack's own facts.** The stack's link deadline is the link's
earliest; on Ethernet the link's clock is the stack's; the upper's device
MTU is IP's; on a bare IP link the link's MTU for either family is IP's
(IP's MTU check is the link's); IP's clock is never past the
stack's. -/
structure Own (s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD) : Prop where
  link_due : s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val
  link_clock : s.stack.link.medium = .Ethernet → s.stack.link.now.val = callTime s.stack.last_now
  device_mtu : s.up.device_ip_mtu.val = s.stack.ip.host.config.mtu.val
  ip_fits_link : s.stack.link.medium = .Ip →
    s.stack.link.device_mtu.val = s.stack.ip.host.config.mtu.val ∧
      s.stack.link.nd.link_mtu.val = s.stack.ip.host.config.mtu.val
  ip_clock : s.stack.ip.host.now.val ≤ s.stack.last_now.val

/-! ## The parts `Own` reads -/

/-- A part of the driven state that a field of `Own` reads. -/
inductive OwnPart where
  | linkDue | linkTimers | medium | linkNow | lastNow | linkMtus | ipMtu | deviceIpMtu | ipNow
  deriving DecidableEq, Repr

/-- Part `p` is the same in `s` and `s'`. -/
def OwnPart.Same (s s' : State R MB M Bf Rn Rw Ow UX UM UP UR UAD) : OwnPart → Prop
  | .linkDue => s'.stack.link_due = s.stack.link_due
  | .linkTimers => s'.stack.link.due = s.stack.link.due ∧ s'.stack.link.arp_due = s.stack.link.arp_due
  | .medium => s'.stack.link.medium = s.stack.link.medium
  | .linkNow => s'.stack.link.now = s.stack.link.now
  | .lastNow => s'.stack.last_now = s.stack.last_now
  | .linkMtus =>
    s'.stack.link.device_mtu = s.stack.link.device_mtu ∧ s'.stack.link.nd.link_mtu = s.stack.link.nd.link_mtu
  | .ipMtu => s'.stack.ip.host.config.mtu = s.stack.ip.host.config.mtu
  | .deviceIpMtu => s'.up.device_ip_mtu = s.up.device_ip_mtu
  | .ipNow => s'.stack.ip.host.now = s.stack.ip.host.now

/-! ## The fields -/

/-- One field of `Own`. -/
inductive OwnFld where
  | link_due | link_clock | device_mtu | ip_fits_link | ip_clock
  deriving DecidableEq, Repr

/-- The parts each field reads. -/
def OwnFld.reads : OwnFld → List OwnPart
  | .link_due => [.linkDue, .linkTimers]
  | .link_clock => [.medium, .linkNow, .lastNow]
  | .device_mtu => [.deviceIpMtu, .ipMtu]
  | .ip_fits_link => [.medium, .linkMtus, .ipMtu]
  | .ip_clock => [.ipNow, .lastNow]

/-- Each field's statement in `Own`, word for word. -/
def OwnFld.holds (f : OwnFld) (s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD) : Prop :=
  match f with
  | .link_due => s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val
  | .link_clock => s.stack.link.medium = .Ethernet → s.stack.link.now.val = callTime s.stack.last_now
  | .device_mtu => s.up.device_ip_mtu.val = s.stack.ip.host.config.mtu.val
  | .ip_fits_link => s.stack.link.medium = .Ip →
    s.stack.link.device_mtu.val = s.stack.ip.host.config.mtu.val ∧
      s.stack.link.nd.link_mtu.val = s.stack.ip.host.config.mtu.val
  | .ip_clock => s.stack.ip.host.now.val ≤ s.stack.last_now.val

theorem Own.field {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} (h : Own s) : ∀ f : OwnFld, f.holds s
  | .link_due => h.link_due
  | .link_clock => h.link_clock
  | .device_mtu => h.device_mtu
  | .ip_fits_link => h.ip_fits_link
  | .ip_clock => h.ip_clock

theorem Own.ofFields {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} (h : ∀ f : OwnFld, f.holds s) :
    Own s :=
  ⟨h .link_due, h .link_clock, h .device_mtu, h .ip_fits_link, h .ip_clock⟩

/-- Field `f` reads a part in `changed`. -/
def OwnFld.Touched (f : OwnFld) (changed : List OwnPart) : Bool :=
  f.reads.any fun p => decide (p ∈ changed)

theorem OwnFld.untouched_reads {f : OwnFld} {changed : List OwnPart}
    (h : f.Touched changed = false) : ∀ p ∈ f.reads, p ∉ changed := by
  intro p hp hc
  simp only [OwnFld.Touched, List.any_eq_false, decide_eq_true_eq] at h
  exact h p hp hc

/-! ## The frame -/

section
variable {s s' : State R MB M Bf Rn Rw Ow UX UM UP UR UAD}

/-- A field holds after a step that keeps every part it reads. -/
theorem OwnFld.frame (f : OwnFld) (hs : ∀ p ∈ f.reads, OwnPart.Same s s' p) (h : f.holds s) :
    f.holds s' := by
  cases f <;> dsimp only [OwnFld.holds] at h ⊢
  case link_due =>
    have e1 : s'.stack.link_due = s.stack.link_due := hs .linkDue (by decide)
    have e2 := hs .linkTimers (by decide)
    dsimp only [OwnPart.Same] at e2
    rw [e1, e2.1, e2.2]
    exact h
  case link_clock =>
    have e1 : s'.stack.link.medium = s.stack.link.medium := hs .medium (by decide)
    have e2 : s'.stack.link.now = s.stack.link.now := hs .linkNow (by decide)
    have e3 : s'.stack.last_now = s.stack.last_now := hs .lastNow (by decide)
    rw [e1, e2, e3]
    exact h
  case device_mtu =>
    have e1 : s'.up.device_ip_mtu = s.up.device_ip_mtu := hs .deviceIpMtu (by decide)
    have e2 : s'.stack.ip.host.config.mtu = s.stack.ip.host.config.mtu := hs .ipMtu (by decide)
    rw [e1, e2]
    exact h
  case ip_fits_link =>
    have e1 : s'.stack.link.medium = s.stack.link.medium := hs .medium (by decide)
    have e2 := hs .linkMtus (by decide)
    dsimp only [OwnPart.Same] at e2
    have e3 : s'.stack.ip.host.config.mtu = s.stack.ip.host.config.mtu := hs .ipMtu (by decide)
    rw [e1, e2.1, e2.2, e3]
    exact h
  case ip_clock =>
    have e1 : s'.stack.ip.host.now = s.stack.ip.host.now := hs .ipNow (by decide)
    have e2 : s'.stack.last_now = s.stack.last_now := hs .lastNow (by decide)
    rw [e1, e2]
    exact h

/-- **The frame of `Own`.** A step that changes only the parts in `changed`
keeps every field of `Own` that reads none of them; the step proves the
touched fields. -/
theorem own_frame (h : Own s) (changed : List OwnPart)
    (hsame : ∀ p, p ∉ changed → OwnPart.Same s s' p)
    (hrest : ∀ f : OwnFld, f.Touched changed = true → f.holds s') : Own s' := by
  refine Own.ofFields fun f => ?_
  cases ht : f.Touched changed with
  | true => exact hrest f ht
  | false => exact f.frame (fun p hp => hsame p (OwnFld.untouched_reads ht p hp)) (h.field f)

end

/-- After `refine own_frame ...`, on the parts goal: the kept parts that hold
by `rfl` or by a hypothesis are closed; one goal is left per other kept part,
named by the part, stated as `OwnPart.Same` unfolded. -/
macro "own_same" : tactic =>
  `(tactic| (intro p hp; cases p <;>
    first
    | exact absurd hp (by decide)
    | (clear hp; dsimp only [StackDriven.OwnPart.Same]
       try with_reducible (first | rfl | assumption | exact ⟨rfl, rfl⟩))))

/-- After `refine own_frame ...`, on the last goal: one goal per touched
field, named by the field, stated as the field's type in `Own`. -/
macro "own_rest" : tactic =>
  `(tactic| (intro f hf; cases f <;>
    first | exact absurd hf (by decide) | (clear hf; dsimp only [StackDriven.OwnFld.holds])))

/-- A call that changes only the upper's TCP and UDP hosts (`tcpCall`,
`udpCall`, `udpErrors`, `seat`, `unseat`) keeps `Own`: no field reads them. -/
theorem Own.hosts {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} (h : Own s)
    (tcp' : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (udp' : fictionet_layer_udp.Udp UX UM UP UR UAD) :
    Own { s with up := { s.up with tcp := tcp', udp := udp' } } := by
  refine own_frame h [] ?_ ?_
  · own_same
  · own_rest

end StackDriven
