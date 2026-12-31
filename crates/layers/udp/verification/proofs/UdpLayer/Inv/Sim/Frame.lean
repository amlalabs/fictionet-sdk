import UdpLayer.Inv.Sim.Fields

/-! # The frame of `Sim`

A step from the layer's record `s` to `s'`, with the reading moving from `q`,
`ups`, `n` to `q'`, `ups'`, `n'`, names the record parts it changes
(`changed : List UdpLayerRecord.Part`) and the other parts it moves
(`moved : List Obs`). `sim_frame` then gives `Sim` after the step from `Sim`
before it, a proof that every other part is kept, and a proof of only the
fields that read a changed or moved part (`Fld.Touched`). Every other field
is carried by `Fld.frame`, proved once per field.

Use: `refine sim_frame hs [record parts] [other parts] ?_ ?_ ?_`, then
`sim_same` and `sim_kept`, which leave one goal per kept part that is not
closed by `rfl` or a hypothesis (`case rows => ...`), and `sim_rest`, which
leaves one goal per touched field (`case errs => ...`).
-/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open UdpLayerRecord

set_option autoImplicit false

namespace UdpLayerSim

/-- Field `f` reads a record part in `changed` or another part in `moved`. -/
def Fld.Touched (f : Fld) (changed : List Part) (moved : List Obs) : Bool :=
  f.reads.any (fun p => decide (p ∈ changed)) || f.obs.any (fun o => decide (o ∈ moved))

theorem Fld.untouched_reads {f : Fld} {changed : List Part} {moved : List Obs}
    (h : f.Touched changed moved = false) : ∀ p ∈ f.reads, p ∉ changed := by
  intro p hp hc
  simp only [Fld.Touched, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq] at h
  exact h.1 p hp hc

theorem Fld.untouched_obs {f : Fld} {changed : List Part} {moved : List Obs}
    (h : f.Touched changed moved = false) : ∀ o ∈ f.obs, o ∉ moved := by
  intro o ho hc
  simp only [Fld.Touched, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq] at h
  exact h.2 o ho hc

section
variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {c : Cfg}
  {s s' : Udp X M P R AD} {q q' : Udp.Host.Run} {ups ups' : List Up'} {n n' : Usize}

/-- A field holds after a step that keeps every part it reads. -/
theorem Fld.frame (f : Fld) (hs : ∀ p ∈ f.reads, p.Same s s')
    (ho : ∀ o ∈ f.obs, o.Same q ups n q' ups' n')
    (h : f.holds mem c s q ups n) : f.holds mem c s' q' ups' n' := by
  cases f <;> dsimp only [Fld.holds] at h ⊢
  case config =>
    have e1 : s'.source4 = s.source4 := hs .source4 (by decide)
    have e2 : s'.source6 = s.source6 := hs .source6 (by decide)
    have e3 : s'.size4_max = s.size4_max := hs .size4Max (by decide)
    have e4 : s'.size6_max = s.size6_max := hs .size6Max (by decide)
    have e5 : s'.addresses = s.addresses := hs .addresses (by decide)
    rw [e1, e2, e3, e4, e5]
    exact h
  case ephemeral =>
    have e1 : s'.ephemeral_key = s.ephemeral_key := hs .ephemeralKey (by decide)
    have e2 : s'.ephemeral_binds = s.ephemeral_binds := hs .ephemeralBinds (by decide)
    have o1 : q'.ephemeralBinds = q.ephemeralBinds := ho .ephemeralBinds (by decide)
    rw [e1, e2, o1]
    exact h
  case count =>
    have e1 : s'.rows = s.rows := hs .rows (by decide)
    have o1 : n' = n := ho .count (by decide)
    rw [e1, o1]
    exact h
  case sockets =>
    have e1 : s'.rows = s.rows := hs .rows (by decide)
    have o1 : q'.sockets = q.sockets := ho .sockets (by decide)
    rw [e1, o1]
    exact h
  case ports =>
    have e1 : s'.rows = s.rows := hs .rows (by decide)
    have o1 : q'.host.ports = q.host.ports := ho .ports (by decide)
    have o2 : n' = n := ho .count (by decide)
    rw [e1, o1, o2]
    exact h
  case nodup =>
    have o1 : q'.host.ports = q.host.ports := ho .ports (by decide)
    rw [o1]
    exact h
  case apart =>
    have e1 : s'.rows = s.rows := hs .rows (by decide)
    have o1 : n' = n := ho .count (by decide)
    rw [e1, o1]
    exact h
  case heldPorts =>
    have o1 : q'.host.held = q.host.held := ho .held (by decide)
    have o2 : q'.host.ports = q.host.ports := ho .ports (by decide)
    rw [o1, o2]
    exact h
  case errs =>
    have e1 : s'.send_error = s.send_error := hs .sendError (by decide)
    have o1 : q'.errors = q.errors := ho .errors (by decide)
    rw [e1, o1]
    exact h
  case sentBound =>
    have o1 : q'.errors = q.errors := ho .errors (by decide)
    have o2 : q'.host.sent = q.host.sent := ho .sent (by decide)
    rw [o1, o2]
    exact h
  case rows =>
    have e1 : s'.rows = s.rows := hs .rows (by decide)
    have o1 : n' = n := ho .count (by decide)
    have o2 : q'.host.held = q.host.held := ho .held (by decide)
    have o3 : ∀ hd, handlePort ups' hd = handlePort ups hd := ho .handles (by decide)
    have o4 : q'.sending = q.sending := ho .sending (by decide)
    rw [e1, o1, o4]
    obtain ⟨g, hg, hgn, hp⟩ := h
    refine ⟨g, fun i si hi hsi => ?_, fun i hi hsi => ?_, hp⟩
    · have r := hg i si hi hsi
      exact ⟨by rw [o3]; exact r.handle, by rw [o2]; exact r.rx, r.tx, r.slot⟩
    · rw [o3]
      exact hgn i hi hsi
  case far =>
    have o1 : ∀ hd, handlePort ups' hd = handlePort ups hd := ho .handles (by decide)
    have o2 : n' = n := ho .count (by decide)
    rw [o2]
    intro i hi
    rw [o1]
    exact h i hi
  case boot =>
    have e1 : s'.rows = s.rows := hs .rows (by decide)
    have o1 : q'.host.bootstrap = q.host.bootstrap := ho .hostBootstrap (by decide)
    have o2 : n' = n := ho .count (by decide)
    rw [e1, o1, o2]
    exact h
  case bootstrapMode =>
    have e1 : s'.bootstrap = s.bootstrap := hs .bootstrap (by decide)
    rw [e1]
    exact h
  case waits =>
    have e1 : s'.rows = s.rows := hs .rows (by decide)
    have e2 : s'.deferred_at = s.deferred_at := hs .deferredAt (by decide)
    have o1 : n' = n := ho .count (by decide)
    rw [e1, e2, o1]
    exact h

/-- The frame theorem: a step that changes only the record parts in `changed`
and moves only the other parts in `moved` keeps every field of `Sim` that
reads none of them; the step proves the touched fields. -/
theorem sim_frame (h : Sim mem c s q ups n) (changed : List Part) (moved : List Obs)
    (hsame : ∀ p, p ∉ changed → p.Same s s')
    (hkept : ∀ o, o ∉ moved → o.Same q ups n q' ups' n')
    (hrest : ∀ f : Fld, f.Touched changed moved = true → f.holds mem c s' q' ups' n') :
    Sim mem c s' q' ups' n' := by
  refine Sim.ofFields fun f => ?_
  cases ht : f.Touched changed moved with
  | true => exact hrest f ht
  | false =>
    exact f.frame (fun p hp => hsame p (Fld.untouched_reads ht p hp))
      (fun o ho => hkept o (Fld.untouched_obs ht o ho)) (h.field f)

end

/-- After `refine sim_frame ...`, on the record goal: the kept parts that hold
by `rfl` or by a hypothesis are closed; one goal is left per other kept part,
named by the part, stated as `Part.Same` unfolded. -/
macro "sim_same" : tactic =>
  `(tactic| (intro p hp; cases p <;>
    first
    | exact absurd hp (by decide)
    | (clear hp; dsimp only [UdpLayerRecord.Part.Same]; try with_reducible (first | rfl | assumption))))

/-- After `refine sim_frame ...`, on the goal of the other parts: the kept
parts that hold by `rfl` (for `handles`, at every handle) or by a hypothesis
are closed; one goal is left per other kept part, named by the part, stated as
`Obs.Same` unfolded. -/
macro "sim_kept" : tactic =>
  `(tactic| (intro o ho; cases o <;>
    first
    | exact absurd ho (by decide)
    | (clear ho; dsimp only [UdpLayerSim.Obs.Same]
       try with_reducible (first | rfl | assumption | (intro; rfl)))))

/-- After `refine sim_frame ...`, on the last goal: one goal per touched
field, in the order of `Sim`'s fields, named by the field, stated as the
field's type in `Sim` (`Fld.holds` unfolded, nothing else reduced). -/
macro "sim_rest" : tactic =>
  `(tactic| (intro f hf; cases f <;>
    first | exact absurd hf (by decide) | (clear hf; dsimp (config := { proj := false, zeta := false }) only [UdpLayerSim.Fld.holds])))

end UdpLayerSim
