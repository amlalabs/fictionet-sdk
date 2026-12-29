import LinkLayer.Lemmas.ResCap.Preserve
import LinkLayer.Top.Deps.CallFinish
import LinkLayer.Top.Deps.Takes

/-! # `emit` and `unsent`: what one did after the start of its call gives `TopRel` again

Both are called with a frame `prepare` made ready, so the link's clock is already at the call's time. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c : _root_.Link.Calls.Config} {s s' : lm.State} {q q1 q' : _root_.Link.Calls.State} {now : U64}
  {log es es1 : List _root_.Link.Calls.Ev} {h : LinkLayerForm.LinkCrossed} {out out' : Slice U8}

/-- `emit` wrote one frame into `out`: the events `es` from `q`, at the link's time. -/
structure EmitRun (c : _root_.Link.Calls.Config) (s : lm.State) (now : U64) (q : _root_.Link.Calls.State)
    (out : Slice U8) (s' : lm.State) (out' : Slice U8) (es : List _root_.Link.Calls.Ev)
    (q' : _root_.Link.Calls.State) : Prop where
  run : lm.layer.emit s now out = ok (s', out')
  out_len : out'.length = out.length
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  below_nil : es.flatMap (_root_.Link.Calls.rfc c).below = []
  above_nil : es.flatMap (_root_.Link.Calls.rfc c).above = []
  up_nil : es.flatMap (_root_.Link.Calls.rfc c).up = []
  down_eq : es.flatMap (_root_.Link.Calls.rfc c).down = [.frame (out'.val.map _root_.Link.ofWire)]
  time_ok : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val
  plain : ∀ e ∈ es, PlainFrame e
  inv : StateInv c s' q'
  solicit_at : SolicitAtInv s'
  clean : CleanAt c s q s.now.val → CleanAt c s' q' s.now.val

theorem EmitRun.finish (ran : EmitRun c s now q1 out s' out' es q') (rel : TopRelBody c s log h q)
    (held : min now.val (U64.max - 1) ≤ s.now.val) (start : CallStart c s q s.now q1 es1)
    (requested : fictionet_interface_frames.Device) :
    ∃ es', TopRel c s' (log ++ es') (h ++ [.down (.unit requested out'.val)]) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock log now) es' ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) log es'
        ((_root_.Link.Calls.rfc c).clock log now) ((_root_.Link.Calls.rfc c).clock log now) := by
  obtain ⟨all, _, post⟩ := finish_call (xs := [.down (.unit requested out'.val)]) rel start
    (Nat.max_eq_left held).symm ran.runs
    (by simpa [Machines.Calls.tookBelow] using ran.below_nil)
    (by simpa [Machines.Calls.tookAbove] using ran.above_nil)
    (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, ran.up_nil])
    (by rw [ran.down_eq]; simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, linkReading])
    ran.time_ok ran.inv ran.solicit_at
    (LinkLayerResCap.emit_preserves_resolution_capacity rel.cap_fresh.1 ran.run) ran.clean
  exact ⟨all, post.rel, post.at_time, post.on_time⟩

theorem finish_unsent {f : fictionet_interface_datagrams.SendRefusal}
    (ran : UnsentRunOfEmitRunPost c q1 q' s.now.val f es) (rel : TopRelBody c s log h q)
    (held : min now.val (U64.max - 1) ≤ s.now.val) (start : CallStart c s q s.now q1 es1)
    (requested : fictionet_interface_frames.Device) (inv : StateInv c s' q') (solicit : SolicitAtInv s')
    (capacity : ResolutionCapacity s') (clean : CleanAt c s q1 s.now.val → CleanAt c s' q' s.now.val) :
    ∃ es', TopRel c s' (log ++ es') (h ++ [.down (.request requested), .unsent f]) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock log now) es' ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) log es'
        ((_root_.Link.Calls.rfc c).clock log now) ((_root_.Link.Calls.rfc c).clock log now) := by
  obtain ⟨all, _, post⟩ := finish_call (xs := [.down (.request requested), .unsent f]) rel start
    (Nat.max_eq_left held).symm ran.runs
    (by rw [ran.below_eq]; simp [Machines.Calls.tookBelow, linkReading])
    (by simpa [Machines.Calls.tookAbove] using ran.above_nil)
    (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, ran.up_nil])
    (by rw [ran.down_eq]; simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, linkReading])
    ran.time_ok inv solicit capacity clean
  exact ⟨all, post.rel, post.at_time, post.on_time⟩

end LinkLayerTop
