import UdpLayer.Effect.Unblocked
import UdpLayer.Effect.Deferred
import UdpLayer.Lemmas.Sim.Deferred

/-! # Deferring and unblocking keep `Sim`

`deferred_sim`: `Layer.deferred` has one more datagram of the chosen socket
wait; `unblocked_sim`: after `Layer.unblocked` none waits. Both keep `Sim`
with no change to `rfc/udp`'s state. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpEffect

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- What `Layer.deferred` at `now` leaves of the rows of `s` (the first `n`),
in `s'`: when the chosen row is one of them and `now` is short of `U64.MAX`,
`deferred_at` is `now`, one more datagram of the chosen row's socket waits and
every other row is as it was. -/
def DeferredMarks (s : Udp X M P R AD) (now : U64) (n : Usize) (s' : Udp X M P R AD) : Prop :=
  s.chosen < n → now < core.num.U64.MAX →
    s'.deferred_at = now ∧
    (∀ i, i ≠ s.chosen →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i =
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i) ∧
    ∀ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen = ok (some sock) →
      ∃ new, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows s.chosen = ok (some new) ∧ OneMoreWaits new sock

/-- `Layer.deferred` keeps `Sim`: it changes only how many datagrams wait, as
`DeferredMarks` says. -/
theorem deferred_sim
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (sim : Sim mem c s q ups n) (now : U64) :
    ∃ s',
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred mem s now = ok s' ∧
      Sim mem c s' q ups n ∧ DeferredMarks mem s now n s' ∧ EachSocket mem Rewaits s.rows s'.rows n := by
  by_cases active : s.chosen < n ∧ now < core.num.U64.MAX
  swap
  · exact ⟨_, deferred_idle mem sim.count active, sim_chosen sim _, fun inside early => (active ⟨inside, early⟩).elim,
      .refl rows fun _ => rfl⟩
  obtain ⟨slot, back, access⟩ := rows.law.agree s.rows s.chosen
  obtain ⟨slot', one, run⟩ := deferred_active mem sim.count active.1 active.2 access.row_mut
  refine ⟨_, run, ?_⟩
  have waits (after : R) : NoneWaits mem after now n := fun quiet => (ne_of_lt active.2 quiet).elim
  cases one with
  | empty =>
    rw [rows.none_back s.rows s.chosen back access.row_mut]
    exact ⟨sim_rewaits rows sim (.refl rows fun _ => rfl) (waits _),
      fun _ _ => ⟨rfl, fun _ _ => rfl, fun sock read => by cases Library.ok_inj (access.row.symm.trans read)⟩,
      .refl rows fun _ => rfl⟩
  | @socket old new more =>
    have each : EachSocket mem Rewaits s.rows (back (some new)) n :=
      .write (E := Rewaits) rows (fun _ => rfl) access.row_mut more.others
    have written := (rows.law.write s.rows s.chosen old back access.row_mut new).rows
    refine ⟨sim_rewaits rows sim each (waits _),
      fun _ _ => ⟨rfl, fun i other => (written i).trans (ite_eq_right other), fun sock read => ?_⟩, each⟩
    cases Library.ok_inj (access.row.symm.trans read)
    exact ⟨new, (written s.chosen).trans (ite_eq_left rfl), more⟩

/-- After `Layer.unblocked` no datagram waits; `Sim` is kept, with no event of
`rfc/udp`. -/
theorem unblocked_sim
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (sim : Sim mem c s q ups n) :
    ∃ s',
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem s = ok s' ∧
      Sim mem c s' q ups n ∧ EachSocket mem Rewaits s.rows s'.rows n := by
  by_cases quiet : s.deferred_at = core.num.U64.MAX
  · exact ⟨s, unblocked_quiet mem quiet, sim, .refl rows fun _ => rfl⟩
  · obtain ⟨_, run, each⟩ := clear_deferred_spec rows sim.count
    exact ⟨_, (unblocked_held mem quiet).trans run, sim_cleared rows sim each, each.mono fun _ _ h => h.rewaits⟩

end UdpLayerSim
