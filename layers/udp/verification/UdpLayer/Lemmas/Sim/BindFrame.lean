import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Effect.BindAt

/-! # What `Udp::bind_at` leaves alone

`bind_at_frame`: a bind on the row `at_` writes that row and the count of
ephemeral draws, and nothing else. `bind_at_refused`: a refused one leaves the
layer as it was, but for the draw of an ephemeral bind that found no port. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- A bind on the row `at_` writes that row and `ephemeral_binds` alone: every
other field, the number of rows and every other row stay. -/
structure BindFrame (s s' : Udp X M P R AD) (at_ : Usize) : Prop where
  /-- Every other field is as it was. -/
  fields : s' = { s with rows := s'.rows, ephemeral_binds := s'.ephemeral_binds }
  /-- The number of rows is as it was. -/
  count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s'.rows =
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows
  /-- Every other row is as it was. -/
  others : ∀ i, i ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i =
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i

variable {mem}

theorem BindRowRun.frame (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s s' : Udp X M P R AD} {at_ : Usize}
    {req : fictionet_interface_datagrams_with_ports.BindRequest}
    {outcome : fictionet_interface_datagrams_with_ports.BindOutcome}
    (run : BindRowRun mem s at_ req outcome s') : BindFrame mem s s' at_ := by
  cases run with
  | missing row =>
    have back := rows.none_back s.rows at_ _ row
    exact { fields := rfl, count := by rw [back], others := fun i _ => by rw [back] }
  | wrote row _ _ =>
    have written := rows.law.write s.rows at_ _ _ row
    exact { fields := rfl, count := (written _).count,
            others := fun i other => by simp only [(written _).rows i, ite_eq_right other] }

theorem bind_at_frame (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s s' : Udp X M P R AD} {at_ : Usize}
    {req : fictionet_interface_datagrams_with_ports.BindRequest}
    {outcome : fictionet_interface_datagrams_with_ports.BindOutcome}
    (run : Udp.bind_at mem s at_ req = ok (outcome, s')) : BindFrame mem s s' at_ := by
  cases (bind_at_effect mem _ _ _ _ _).mp run with
  | invalid | missing | occupied | noPort | inUse =>
    exact { fields := rfl, count := rfl, others := fun _ _ => rfl }
  | named _ _ _ _ _ write => exact write.frame rows
  | drawn _ _ _ _ _ _ write =>
    have kept := write.frame rows
    refine { fields := ?_, count := kept.count, others := kept.others }
    have fields := kept.fields
    cases s'
    simpa [drewPort] using fields

/-- `bind_row` on a row that holds a socket refuses port zero alone. -/
theorem BindRowRun.refused_zero (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s s' : Udp X M P R AD} {at_ : Usize} {sock : Socket M P}
    {req : fictionet_interface_datagrams_with_ports.BindRequest}
    {why : fictionet_interface_datagrams_with_ports.BindRefusal}
    (present : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some sock))
    (run : BindRowRun mem s at_ req (.Refused why) s') : why = .PortZero := by
  generalize answer : fictionet_interface_datagrams_with_ports.BindOutcome.Refused why = outcome at run
  cases run with
  | missing row =>
    obtain ⟨o, back, held⟩ := rows.law.agree s.rows at_
    have read := held.row
    have write := held.row_mut
    rw [present] at read
    rw [row] at write
    cases Library.ok_inj read
    cases Library.ok_inj write
  | wrote _ bind _ =>
    subst answer
    unfold Socket.bind at bind
    split at bind
    · cases Library.ok_inj bind
      rfl
    · simp only [UdpEffect.socket_receive_port_eq, Std.bind_ok] at bind
      cases Library.ok_inj bind

/-- A refused bind leaves the layer as it was; `NoEphemeralPort` keeps the
draw. -/
theorem bind_at_refused (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s s' : Udp X M P R AD} {at_ : Usize}
    {req : fictionet_interface_datagrams_with_ports.BindRequest}
    {why : fictionet_interface_datagrams_with_ports.BindRefusal}
    (run : Udp.bind_at mem s at_ req = ok (.Refused why, s')) (named : why ≠ .PortZero) :
    s' = s ∨ (why = .NoEphemeralPort ∧ s' = drewPort s) := by
  generalize answer : fictionet_interface_datagrams_with_ports.BindOutcome.Refused why = outcome at run
  cases (bind_at_effect mem _ _ _ _ _).mp run with
  | invalid | missing | occupied | inUse => exact .inl rfl
  | noPort => cases answer; exact .inr ⟨rfl, rfl⟩
  | named _ row _ _ _ write =>
    subst answer
    exact (named (write.refused_zero rows row)).elim
  | drawn _ row _ _ _ _ write =>
    subst answer
    exact (named (BindRowRun.refused_zero (s := drewPort s) rows row write)).elim

end UdpLayerSim
