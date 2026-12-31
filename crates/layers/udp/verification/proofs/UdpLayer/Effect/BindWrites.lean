import UdpLayer.Effect.Bind
import UdpLayer.Effect.BindAt

/-! # What a run of `Udp::bind` writes

One row at most, as `bind_row` writes it (`bind_writes`). A run is all this asks for: no table need read back. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open fictionet_interface_datagrams_with_ports (BindRequest BindOutcome)

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {s s' : Udp X M P R AD} {req : BindRequest} {n : Usize}

/-- A scan leaves the rows as they are, or writes one as `bind_row` does. -/
private theorem BindScan.writes {loop : Usize → Usize → Result (BindOutcome × Option Usize × R)}
    (scan : BindScan mem s.rows req n (bindCheck mem s) loop) {free at_ : Usize} {outcome handle rows}
    (run : loop free at_ = ok (outcome, handle, rows)) :
    rows = s.rows ∨ ∃ at_, BindRowRun mem s at_ req outcome { s with rows } := by
  have on {free next} (inside : at_ < n) (advance : at_ + 1#usize = ok next) (rest : loop free next = ok (outcome, handle, rows)) :
      rows = s.rows ∨ ∃ at_, BindRowRun mem s at_ req outcome { s with rows } :=
    have := Counted.uscalar_add_ok advance
    scan.writes rest
  rw [scan] at run
  split at run
  · next inside =>
    obtain ⟨slot, _, run⟩ := Library.bind_ok_inv run
    cases slot with
    | none =>
      obtain ⟨_, advance, run⟩ := Library.bind_ok_inv run
      exact on inside advance run
    | some sock =>
      dsimp only at run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, advance, run⟩ := Library.bind_ok_inv run
        exact on inside advance run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run
        · cases Library.ok_inj run
          exact .inl rfl
        · obtain ⟨_, advance, run⟩ := Library.bind_ok_inv run
          exact on inside advance run
  · obtain ⟨⟨slot, _⟩, row, run⟩ := Library.bind_ok_inv run
    cases slot with
    | none =>
      cases Library.ok_inj run
      exact .inr ⟨free, .missing row⟩
    | some sock =>
      obtain ⟨⟨_, _⟩, bind, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, check, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact .inr ⟨free, .wrote row bind check⟩
termination_by n.val - at_.val
decreasing_by scalar_tac

/-- **`bind` writes nothing, or one row**, before or after it drew a port. -/
theorem bind_writes {answer} (run : Udp.bind mem s req = ok (answer, s')) :
    s' = s ∨ s' = drewPort s ∨ ∃ s₁ at_ port outcome, (s₁ = s ∨ s₁ = drewPort s) ∧
      BindRowRun mem s₁ at_ { req with port } outcome s' := by
  have ephemeral (run : Udp.bind_ephemeral mem s req = ok (answer, s')) : s' = s ∨ s' = drewPort s ∨
      ∃ s₁ at_ port outcome, (s₁ = s ∨ s₁ = drewPort s) ∧ BindRowRun mem s₁ at_ { req with port } outcome s' := by
    obtain same_ | drew | ⟨at_, port, outcome, write⟩ := bind_ephemeral_run mem run
    · exact .inl same_
    · exact .inr (.inl drew)
    · exact .inr (.inr ⟨_, at_, port, outcome, .inr rfl, write⟩)
  have scanned {loop : Usize → Usize → Usize → Result (BindOutcome × Option Usize × R)}
      (scan : ∀ n, BindScan mem s.rows req n (bindCheck mem s) (loop n))
      (run : (do
        let count ← mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows
        let (bo, o, t) ← loop count core.num.Usize.MAX 0#usize
        ok (.Bound bo o, { s with rows := t })) = ok (answer, s')) : s' = s ∨ s' = drewPort s ∨
      ∃ s₁ at_ port outcome, (s₁ = s ∨ s₁ = drewPort s) ∧ BindRowRun mem s₁ at_ { req with port } outcome s' := by
    obtain ⟨n, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨outcome, _, _⟩, ran, is⟩ := Library.bind_ok_inv run
    cases Library.ok_inj is
    obtain rfl | ⟨at_, write⟩ := (scan n).writes ran
    · exact .inl rfl
    · exact .inr (.inr ⟨s, at_, req.port, outcome, .inl rfl, write⟩)
  obtain ⟨addr, port, rem⟩ := req
  cases rem with
  | none =>
    unfold Udp.bind at run
    cases addr with
    | none =>
      dsimp only at run
      split at run
      · exact ephemeral run
      · exact scanned (bind_loop0_scan mem s · port) run
    | some a =>
      obtain ⟨held, _, run⟩ := Library.bind_ok_inv run
      split at run
      · split at run
        · exact ephemeral run
        · exact scanned (bind_loop1_scan mem s · port a) run
      · cases Library.ok_inj run; exact .inl rfl
  | some p =>
    obtain ⟨ra, rp⟩ := p
    by_cases zero : rp = 0#u16
    · subst zero
      cases Library.ok_inj run
      exact .inl rfl
    rw [udp_bind_some_ne_zero mem s addr port ra rp zero] at run
    cases addr with
    | none =>
      dsimp only at run
      split at run
      · exact ephemeral run
      · exact scanned (bind_loop2_scan mem s · port ra rp) run
    | some a =>
      obtain ⟨held, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨family, _, run⟩ := Library.bind_ok_inv run
        split at run
        · split at run
          · exact ephemeral run
          · exact scanned (bind_loop3_scan mem s · port a ra rp) run
        · cases Library.ok_inj run; exact .inl rfl
      · cases Library.ok_inj run; exact .inl rfl

end UdpLayerSim
