import FictionetLayerUdp.Groups.Udp_retry_at
import UdpLayer.Inv.Sim.Frame
import UdpLayer.Lemmas.Sim.Sockets

/-! # Datagrams that wait for the layer below

A step that changes only how many datagrams of each socket wait (`Rewaits`)
keeps `Sim` and the sends of each row (`sim_rewaits`). `Udp::clear_deferred`
is one (`clear_deferred_spec`), and with it `Udp::retry_at`, which `pull` and
`prepare` begin with: when `now` is past the last deferral none waits any more
(`Retried`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- `new` is `old` but for how many of its datagrams wait. -/
def Rewaits (new old : Socket M P) : Prop := new = { old with waiting := new.waiting }

variable {mem} in
theorem Rewaits.sameButSends {new old : Socket M P} (h : Rewaits new old) : SameButSends mem new old := by
  rw [h]
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, .refl _⟩

theorem Rewaits.tx {new old : Socket M P} (h : Rewaits new old) : new.tx = old.tx := by rw [h]

/-- `new` is `old` with none of its datagrams waiting. -/
def NoneLeftWaiting (new old : Socket M P) : Prop := new = { old with waiting := 0#usize }

theorem NoneLeftWaiting.rewaits {new old : Socket M P} (h : NoneLeftWaiting new old) : Rewaits new old := by
  subst h; rfl

/-- What `Udp::retry_at` at `now` leaves of `s`. -/
inductive Retried (s : Udp X M P R AD) (n : Usize) (now : U64) : Udp X M P R AD → Prop
  /-- Nothing changes. -/
  | kept : Retried s n now s
  /-- `now` is past the deferral: none waits any more. -/
  | cleared {rows : R} (deferred : s.deferred_at ≠ core.num.U64.MAX) (past : now ≠ s.deferred_at)
      (none_waits : EachSocket mem NoneLeftWaiting s.rows rows n) :
      Retried s n now { s with rows, deferred_at := core.num.U64.MAX }

variable {mem} {c : Cfg} {s s' : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize} {now : U64}

/-- The turn stays. -/
theorem Retried.turn (retried : Retried mem s n now s') : s'.turn = s.turn := by cases retried <;> rfl

/-- The sends of each row, when only how many wait changes. -/
theorem EachSocket.rewaits_sends {rows : R} {g : Nat → List Udp.Host.Taken}
    (each : EachSocket mem Rewaits s.rows rows n) (view : RowsWithSends mem c s q ups n g) :
    RowsWithSends mem c { s with rows } q ups n g :=
  each.sends (fun _ _ h => h.sameButSends) (fun _ _ _ h tx => h.tx ▸ tx) view

/-- `Sim` does not read which row is chosen. -/
theorem sim_chosen (sim : Sim mem c s q ups n) (chosen : Usize) : Sim mem c { s with chosen } q ups n := by
  refine sim_frame sim [.chosen] [] (by sim_same) (by sim_kept) ?_
  sim_rest

/-- `Sim` holds when only how many wait changes. -/
theorem sim_rewaits (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (sim : Sim mem c s q ups n) {rows : R} {turn chosen : Usize} {deferred_at : U64}
    (each : EachSocket mem Rewaits s.rows rows n) (waits : NoneWaits mem rows deferred_at n) :
    Sim mem c { s with rows, turn, chosen, deferred_at } q ups n := by
  obtain ⟨g, view⟩ := sim.rows
  exact sim_sockets laws sim (each.mono fun _ _ h => h.sameButSends) (each.rewaits_sends view) waits sim.errs sim.sentBound

/-- After `clear_deferred` no datagram waits, and nothing else has changed. -/
theorem clear_deferred_spec (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n) :
    ∃ after, Udp.clear_deferred mem s = ok { s with rows := after, deferred_at := core.num.U64.MAX } ∧
      EachSocket mem NoneLeftWaiting s.rows after n := by
  obtain ⟨after, run, each⟩ := EachSocket.loop (mem := mem) (E := NoneLeftWaiting) (Q := fun _ => True) (table := s.rows)
    (loop := fun table at_ => Udp.clear_deferred_loop mem table n at_) rows
    (fun table at_ stop => by rw [Udp.clear_deferred_loop, ite_eq_right stop])
    (fun table at_ next back inside succ read => by
      rw [Udp.clear_deferred_loop, ite_eq_left inside]
      simp only [read, succ, bind_ok, uncurry_apply_pair])
    (fun old _ => ⟨_, rfl, fun table at_ next back inside succ read => by
      rw [Udp.clear_deferred_loop, ite_eq_left inside]
      simp only [read, succ, bind_ok, uncurry_apply_pair]⟩)
    (fun _ _ _ _ => trivial)
  exact ⟨after, by unfold Udp.clear_deferred; rw [count, bind_ok, run, bind_ok], each⟩

theorem EachSocket.none_waits {table after : R} {deferred_at : U64} (each : EachSocket mem NoneLeftWaiting table after n) :
    NoneWaits mem after deferred_at n := fun _ _ _ inside read => by
  obtain ⟨_, _, rfl⟩ := each.back inside read
  rfl

/-- `Sim` holds after `clear_deferred`. -/
theorem sim_cleared (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (sim : Sim mem c s q ups n) {rows : R} (each : EachSocket mem NoneLeftWaiting s.rows rows n) :
    Sim mem c { s with rows, deferred_at := core.num.U64.MAX } q ups n :=
  sim_rewaits laws sim (each.mono fun _ _ h => h.rewaits) each.none_waits

/-- `retry_at` returns, and what is deferred afterwards was so at `now`. -/
theorem retry_at_spec (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n) (now : U64) :
    ∃ s', Udp.retry_at mem s now = ok s' ∧ Retried mem s n now s' ∧
      (s'.deferred_at = core.num.U64.MAX ∨ s'.deferred_at = now) := by
  unfold Udp.retry_at
  by_cases quiet : s.deferred_at = core.num.U64.MAX
  · exact ⟨s, by simp [quiet], .kept, .inl quiet⟩
  · by_cases same_ : now = s.deferred_at
    · exact ⟨s, by simp [same_], .kept, .inr same_.symm⟩
    · obtain ⟨after, run, each⟩ := clear_deferred_spec rows count
      exact ⟨_, by simp [quiet, same_, run], .cleared quiet same_ each, .inl rfl⟩

theorem Retried.sim (h : Retried mem s n now s') (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (sim : Sim mem c s q ups n) : Sim mem c s' q ups n := by
  cases h with
  | kept => exact sim
  | cleared _ _ each => exact sim_cleared laws sim each

/-- Only how many datagrams wait changes. -/
theorem Retried.rewaits (h : Retried mem s n now s') (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) :
    EachSocket mem Rewaits s.rows s'.rows n := by
  cases h with
  | kept => exact .refl rows fun _ => rfl
  | cleared _ _ each => exact each.mono fun _ _ h => h.rewaits

/-- `retry_at` does nothing when nothing is deferred, or it was at `now`. -/
theorem retry_at_current (current : s.deferred_at = core.num.U64.MAX ∨ s.deferred_at = now) :
    Udp.retry_at mem s now = ok s := by
  unfold Udp.retry_at
  rcases current with h | h <;> simp [h]

/-- `clear_deferred` writes the rows and the time of the deferral alone. -/
theorem clear_deferred_writes (run : Udp.clear_deferred mem s = ok s') :
    ∃ rows, s' = { s with rows, deferred_at := core.num.U64.MAX } := by
  unfold Udp.clear_deferred at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  exact ⟨_, (Library.ok_inj run).symm⟩

/-- After a run of `clear_deferred` each socket is what it was, with no datagram waiting. -/
theorem clear_deferred_each (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (run : Udp.clear_deferred mem s = ok s') : EachRow mem (fun old new => NoneLeftWaiting new old) s.rows s'.rows := by
  have counted := run
  unfold Udp.clear_deferred at counted
  obtain ⟨n, count, _⟩ := Library.bind_ok_inv counted
  obtain ⟨after, ran, each⟩ := clear_deferred_spec rows count
  obtain rfl := Library.ok_inj (ran.symm.trans run)
  exact each.rows rows count

/-- `retry_at` does nothing, or it is `clear_deferred`. -/
theorem retry_at_run (run : Udp.retry_at mem s now = ok s') :
    s' = s ∧ (s.deferred_at = core.num.U64.MAX ∨ s.deferred_at = now) ∨ Udp.clear_deferred mem s = ok s' := by
  unfold Udp.retry_at at run
  split at run
  · split at run
    · exact .inr run
    · next current =>
      exact .inl ⟨(Library.ok_inj run).symm, .inr (by simpa only [bne_iff_ne, not_not, eq_comm (a := now)] using current)⟩
  · next quiet => exact .inl ⟨(Library.ok_inj run).symm, .inl (by simpa only [bne_iff_ne, not_not] using quiet)⟩

/-- `retry_at` writes the rows and the time of the deferral alone, and what is
deferred afterwards was so at `now`. -/
theorem retry_at_writes (run : Udp.retry_at mem s now = ok s') :
    ∃ rows deferred_at, s' = { s with rows, deferred_at } ∧ (deferred_at = core.num.U64.MAX ∨ deferred_at = now) := by
  rcases retry_at_run run with ⟨rfl, current⟩ | cleared
  · exact ⟨_, _, rfl, current⟩
  · obtain ⟨_, written⟩ := clear_deferred_writes cleared
    exact ⟨_, _, written, .inl rfl⟩

/-- What is deferred after `retry_at` was so at `now`. -/
theorem retry_at_time (run : Udp.retry_at mem s now = ok s') :
    s'.deferred_at = core.num.U64.MAX ∨ s'.deferred_at = now := by
  obtain ⟨_, _, rfl, current⟩ := retry_at_writes run
  exact current

end UdpLayerSim
