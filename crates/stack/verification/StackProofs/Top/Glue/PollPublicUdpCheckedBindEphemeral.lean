import StackProofs.Top.Glue.PollPublicUdpCheckedBindRefusal
import UdpLayer.Lemmas.Sim.BindFrame
import StorageLaws

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams_with_ports Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev checkedMem (udp : sockets.UdpMemory UM UE U P Rows Addr) :=
  udp.fictionet_layer_udpmemoryMemoryInst

private theorem select_ephemeral_loop_min {mem : memory.Memory UM U P Rows Addr}
    {s : UdpState} {address : Option addresses.Address} {remote : Option (addresses.Address × U16)}
    {port selected : U16} {remaining : U32} (minimum : EPHEMERAL_MIN.val ≤ port.val)
    (run : Udp.select_ephemeral_loop mem s address remote port remaining = ok (some selected)) :
    EPHEMERAL_MIN.val ≤ selected.val := by
  generalize fuel : remaining.val = n at *
  induction n generalizing remaining port with
  | zero =>
      have done : ¬remaining > 0#u32 := by scalar_tac
      rw [Udp.select_ephemeral_loop, ite_eq_right done] at run
      cases Library.ok_inj run
  | succ n ih =>
      have more : remaining > 0#u32 := by scalar_tac
      rw [Udp.select_ephemeral_loop, ite_eq_left more] at run
      obtain ⟨clash, _, run⟩ := Library.bind_ok_inv run
      cases clash with
      | false =>
          have same := Option.some.inj (Library.ok_inj run)
          rwa [← same]
      | true =>
          simp only [↓reduceIte] at run
          obtain ⟨next, nextPort, run⟩ := Library.bind_ok_inv run
          obtain ⟨rest, subtract, run⟩ := Library.bind_ok_inv run
          have subValue := (U32.sub_spec (x := remaining) (y := 1#u32) (by scalar_tac))
          obtain ⟨rest', expected, value⟩ := Library.ok_of_spec subValue
          obtain rfl := Library.ok_inj (expected.symm.trans subtract)
          have nextMin : EPHEMERAL_MIN.val ≤ next.val := by
            by_cases wrap : port = EPHEMERAL_MAX
            · simp only [wrap, ↓reduceIte] at nextPort
              rw [← Library.ok_inj nextPort]
            · simp only [wrap, ↓reduceIte] at nextPort
              have lt : port.val < U16.max := by
                have maxVal : EPHEMERAL_MAX.val = U16.max := by
                  unfold EPHEMERAL_MAX
                  rw [U16.max_eq]
                  rfl
                have different : port.val ≠ U16.max := by
                  intro same
                  exact wrap (UScalar.eq_of_val_eq (same.trans maxVal.symm))
                scalar_tac
              obtain ⟨next', expected, value⟩ := Library.ok_of_spec
                (U16.add_spec (x := port) (y := 1#u16) (by scalar_tac))
              obtain rfl := Library.ok_inj (expected.symm.trans nextPort)
              scalar_tac
          exact ih nextMin run (by scalar_tac)

theorem udp_selected_ephemeral_min {mem : memory.Memory UM U P Rows Addr}
    {s : UdpState} {address : Option addresses.Address} {remote : Option (addresses.Address × U16)}
    {draw : U32} {selected : U16}
    (run : Udp.select_ephemeral mem s address remote draw = ok (some selected)) :
    EPHEMERAL_MIN.val ≤ selected.val := by
  unfold Udp.select_ephemeral at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨start, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨port, initial, run⟩ := Library.bind_ok_inv run
  have spec := UScalar.add_equiv EPHEMERAL_MIN start
  rw [initial] at spec
  have sum : port.val = EPHEMERAL_MIN.val + start.val := spec.2.1
  exact select_ephemeral_loop_min (by omega) run

private theorem bind_row_fixed_cannot_refuse {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {before after : UdpState} {slot : Usize} {row : Socket U P} {req : BindRequest}
    {why : BindRefusal}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before.rows slot = ok (some row))
    (nonzero : req.port ≠ 0#u16)
    (write : UdpLayerSim.BindRowRun mem before slot req (.Refused why) after) : False := by
  generalize answer : BindOutcome.Refused why = result at write
  cases write with
  | missing written =>
      obtain ⟨_, _, same, exactWrite⟩ := rows.1 before.rows slot
      rw [read] at same
      rw [written] at exactWrite
      cases Library.ok_inj same
      cases Library.ok_inj exactWrite
  | wrote _ bind _ =>
      subst result
      unfold Socket.bind at bind
      simp only [nonzero, ↓reduceIte] at bind
      obtain ⟨_, _, bind⟩ := Library.bind_ok_inv bind
      cases (Library.ok_pair_inj bind).1

/-- Only the native ephemeral allocator can change the state of a refused
public bind. Its exhausted-draw branch preserves the exact counter write. -/
theorem udpSockets_checked_bind_refused_state {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (checkedMem udp).fictionet_corelayerRowsSelf_RowsSocketInst)
    {before after : UdpSocks} {handle : sockets.UdpHandle} {endpoint : sockets.ListenEndpoint}
    {error : sockets.udp.BindError}
    (run : sockets.udp_calls.UdpSockets.bind udp before handle endpoint = ok (.Err error, after)) :
    after = before ∨
      (error = .Unaddressable ∧ endpoint.port = 0#u16 ∧
        after = { before with udp := UdpLayerSim.drewPort before.udp }) := by
  have wrap := udpSockets_checked_bind_of_run run
  generalize eq : (core.result.Result.Err error : core.result.Result Unit sockets.udp.BindError) = res at wrap
  cases wrap with
  | invalidHandle | missingRow | occupiedRow => exact .inl rfl
  | checked slot row outcome next lookup read free layer =>
      cases outcome with
      | Bound _ => cases eq
      | Refused why =>
          generalize dispos : BindOutcome.Refused why = result at layer
          cases (UdpLayerSim.bind_at_effect (checkedMem udp) _ _ _ _ _).mp layer with
          | invalid | missing | occupied | inUse => exact .inl rfl
          | noPort _ _ _ zero _ _ =>
              cases dispos
              cases eq
              exact .inr ⟨rfl, zero, rfl⟩
          | named _ current _ fixed _ write =>
              cases dispos
              exact (bind_row_fixed_cannot_refuse rows current fixed write).elim
          | @drawn _ _ chosen _ _ _ current _ _ _ selection write =>
              cases dispos
              have minimum := udp_selected_ephemeral_min selection
              have nonzero : chosen ≠ 0#u16 := by
                intro zero
                rw [zero] at minimum
                have value : EPHEMERAL_MIN.val = 1024 := by
                  unfold EPHEMERAL_MIN
                  rfl
                scalar_tac
              exact (bind_row_fixed_cannot_refuse rows (before := UdpLayerSim.drewPort before.udp)
                (req := ⟨endpoint.address, chosen, none⟩) current nonzero write).elim

#print axioms udp_selected_ephemeral_min
#print axioms udpSockets_checked_bind_refused_state

end StackGlue.Poll
