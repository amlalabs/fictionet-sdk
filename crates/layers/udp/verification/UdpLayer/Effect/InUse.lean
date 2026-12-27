import FictionetLayerUdp.Groups.Udp_in_use_loop
import Library
import StorageLaws

/-! `Udp.in_use` answers false exactly when IP's refusal of a datagram is not waiting to be told and every row is
unbound with nothing to send. The only proofs that unfold the call and its loop. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

local notation "rowOps" => mem.fictionet_corelayerRowsSelf_RowsSocketInst

theorem in_use_loop_false_iff (rows : RowsLawful rowOps) (t : R) (count : Usize) (left : Nat) :
    ∀ at_ : Usize, count.val - at_.val = left →
      (Udp.in_use_loop mem t count at_ = ok false ↔
        ∀ (i : Usize) sock, at_.val ≤ i.val → i.val < count.val → (rowOps).row t i = ok (some sock) →
          sock.port = 0#u16 ∧ sock.tx.len = 0#usize) := by
  induction left with
  | zero =>
    intro at_ gap
    rw [Udp.in_use_loop.eq_def]
    have done : ¬ at_ < count := by intro h; have : at_.val < count.val := h; omega
    simp only [done, ↓reduceIte, true_iff]
    intro i sock low high; omega
  | succ left ih =>
    intro at_ gap
    have inside : at_ < count := by change at_.val < count.val; omega
    have room : at_.val + (1#usize : Usize).val ≤ Usize.max := by
      have := count.hBounds; have : at_.val < count.val := inside; scalar_tac
    obtain ⟨next, advance, value⟩ := Library.ok_of_spec (Usize.add_spec room)
    have value : next.val = at_.val + 1 := value
    have rest := ih next (by omega)
    obtain ⟨o, _, read, _⟩ := rows.1 t at_
    rw [Udp.in_use_loop.eq_def]
    simp only [inside, ↓reduceIte, read, Std.bind_ok]
    have split_ : ∀ {i : Usize}, at_.val ≤ i.val → i = at_ ∨ next.val ≤ i.val := by
      intro i low
      by_cases same : i.val = at_.val
      · exact Or.inl (UScalar.eq_of_val_eq same)
      · exact Or.inr (by omega)
    cases o with
    | none =>
      simp only [advance, Std.bind_ok]
      rw [rest]
      refine ⟨fun all i sock low high present => ?_, fun all i sock low high present => all i sock (by omega) high present⟩
      rcases split_ low with rfl | later
      · rw [read] at present; cases Library.ok_inj present
      · exact all i sock later high present
    | some sock =>
      by_cases free : sock.port = 0#u16 ∧ sock.tx.len = 0#usize
      · have quiet : ((sock.port != 0#u16) || decide (sock.tx.len > 0#usize)) = false := by
          rw [free.1, free.2]; simp
        simp only [quiet, Bool.false_eq_true, ↓reduceIte, advance, Std.bind_ok]
        rw [rest]
        refine ⟨fun all i other low high present => ?_, fun all i other low high present => all i other (by omega) high present⟩
        rcases split_ low with rfl | later
        · rw [read] at present
          cases Library.ok_inj present
          exact free
        · exact all i other later high present
      · have busy : ((sock.port != 0#u16) || decide (sock.tx.len > 0#usize)) = true := by
          by_contra quiet
          simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not] at quiet
          exact free ⟨quiet.1, by have := quiet.2; scalar_tac⟩
        simp only [busy, ↓reduceIte]
        exact ⟨fun h => (by cases Library.ok_inj h), fun all => absurd (all at_ sock (Nat.le_refl _) inside read) free⟩

theorem in_use_false_iff (rows : RowsLawful rowOps) {s : Udp X M P R AD} {count : Usize}
    (counted : (rowOps).count s.rows = ok count) :
    Udp.in_use mem s = ok false ↔
      s.send_error = none ∧ ∀ (i : Usize) sock, i.val < count.val → (rowOps).row s.rows i = ok (some sock) →
        sock.port = 0#u16 ∧ sock.tx.len = 0#usize := by
  unfold Udp.in_use
  cases refused : s.send_error with
  | some why => simp [core.option.Option.is_some]
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, counted, Std.bind_ok, true_and]
    rw [in_use_loop_false_iff mem rows s.rows count _ 0#usize rfl]
    exact ⟨fun all i sock high => all i sock (Nat.zero_le _) high, fun all i sock _ high => all i sock high⟩

end UdpLayerSim
