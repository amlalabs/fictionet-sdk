import FictionetLayerTcp.Groups.assemble_reached_loop
import Library
import FictionetLayerTcp.Groups.arrive_Conn_join_early_held
import FictionetLayerTcp.Groups.assemble_Runs_reached

/-! # `Conn::join_early_held`, the one place proofs read it

`Conn::join_early_held self` joins held early runs starting at `RCV.NXT` via
`assemble.Runs.reached`, marks `ack_owed := true`, and updates `early`:

- When `end > RCV.NXT`, it extends `recv_buffer` by `(end - RCV.NXT) as usize`,
  advances `RCV.NXT` to `end`, and refreshes the cold mask via
  `conn.Conn.refresh_cold_mask`.
- Otherwise `RCV.NXT` and `recv_buffer` stay as they are.
- Finally (`JoinEarlyHeldFin`), if `end = recv_cold.early_fin` and
  `end < recv.edge`, it takes the held FIN via `arrive.Conn.arrive_fin`.

`join_early_held_effect` states a run as `JoinEarlyHeldRun`. This is the only
file that unfolds `arrive.Conn.join_early_held`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row passed to `conn.Conn.refresh_cold_mask` when held runs advance
`RCV.NXT` to `endPos`: marks `ack_owed`, sets `recv.next := endPos`, and
updates `recv_buffer` and `early`. -/
def joinEarlyHeldAdvancedRow (self : conn.Conn B E) (endPos : U64)
    (recv1 : ring.Ring B) (early1 : assemble.Runs E) : conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with
        ack_owed := true,
        recv := { self.incarnation.recv with next := endPos } },
    recv_buffer := recv1,
    early := early1 }

/-- The intermediate row when held runs do not advance `RCV.NXT`: marks
`ack_owed` and updates `early`. -/
def joinEarlyHeldKeptRow (self : conn.Conn B E) (early1 : assemble.Runs E) : conn.Conn B E :=
  { self with
    incarnation := { self.incarnation with ack_owed := true },
    early := early1 }

/-- Trailing FIN check of `arrive.Conn.join_early_held` after joining held runs
up to `endPos` on `self1`. -/
inductive JoinEarlyHeldFin (endPos : U64) (self1 : conn.Conn B E) : conn.Conn B E → Prop
  /-- `endPos` matches `recv_cold.early_fin` inside `recv.edge`: takes the held
  FIN via `arrive.Conn.arrive_fin`. -/
  | arrived {out : conn.Conn B E}
      (at_fin : endPos = self1.incarnation.recv_cold.early_fin)
      (below_edge : endPos < self1.incarnation.recv.edge)
      (arrive_ok : arrive.Conn.arrive_fin iR iM eR eM self1 = ok out) :
      JoinEarlyHeldFin endPos self1 out
  /-- Otherwise no held FIN is taken and `self1` is returned unchanged. -/
  | kept
      (not_due : endPos ≠ self1.incarnation.recv_cold.early_fin ∨
        self1.incarnation.recv.edge ≤ endPos) :
      JoinEarlyHeldFin endPos self1 self1

/-- Every run of the trailing FIN check produces the same connection. -/
theorem JoinEarlyHeldFin.det {endPos : U64} {self1 out1 out2 : conn.Conn B E}
    (h1 : JoinEarlyHeldFin iR iM eR eM endPos self1 out1)
    (h2 : JoinEarlyHeldFin iR iM eR eM endPos self1 out2) : out1 = out2 := by
  match h1 with
  | .arrived (at_fin := hf1) (below_edge := he1) (arrive_ok := ha1) =>
    match h2 with
    | .arrived (arrive_ok := ha2) .. => exact Library.ok_inj (ha1.symm.trans ha2)
    | .kept (not_due := hnd2) =>
      rcases hnd2 with hne | hle
      · exact absurd hf1 hne
      · exact absurd he1 (Nat.not_lt_of_le hle)
  | .kept (not_due := hnd1) =>
    match h2 with
    | .arrived (at_fin := hf2) (below_edge := he2) .. =>
      rcases hnd1 with hne | hle
      · exact absurd hf2 hne
      · exact absurd he2 (Nat.not_lt_of_le hle)
    | .kept .. => rfl

/-- What a run of `arrive.Conn.join_early_held` produces. -/
inductive JoinEarlyHeldRun (self : conn.Conn B E) : conn.Conn B E → Prop
  /-- Held runs advance `RCV.NXT`: extends `recv_buffer`, advances `recv.next`
  to `endPos`, sets `ack_owed`, refreshes the cold mask, and runs the trailing
  FIN check. -/
  | advanced {endPos delta : U64} {early1 : assemble.Runs E}
      {recv1 : ring.Ring B} {self1 out : conn.Conn B E}
      (reached_ok : assemble.Runs.reached eR eM self.early self.incarnation.recv.next =
        ok (endPos, early1))
      (advanced : self.incarnation.recv.next < endPos)
      (delta_ok : endPos - self.incarnation.recv.next = ok delta)
      (extend_ok : ring.Ring.extend iR iM self.recv_buffer
        (UScalar.cast .Usize delta) = ok recv1)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        (joinEarlyHeldAdvancedRow self endPos recv1 early1) = ok self1)
      (fin : JoinEarlyHeldFin iR iM eR eM endPos self1 out) :
      JoinEarlyHeldRun self out
  /-- Held runs do not advance `RCV.NXT`: updates `early`, sets `ack_owed`, and
  runs the trailing FIN check. -/
  | unchanged {endPos : U64} {early1 : assemble.Runs E} {out : conn.Conn B E}
      (reached_ok : assemble.Runs.reached eR eM self.early self.incarnation.recv.next =
        ok (endPos, early1))
      (not_advanced : endPos ≤ self.incarnation.recv.next)
      (fin : JoinEarlyHeldFin iR iM eR eM endPos
        (joinEarlyHeldKeptRow self early1) out) :
      JoinEarlyHeldRun self out

/-- Every run of `arrive.Conn.join_early_held` produces the same connection. -/
theorem JoinEarlyHeldRun.det {self out1 out2 : conn.Conn B E}
    (h1 : JoinEarlyHeldRun iR iM eR eM self out1)
    (h2 : JoinEarlyHeldRun iR iM eR eM self out2) : out1 = out2 := by
  match h1 with
  | .advanced (reached_ok := hr1) (advanced := hadv1) (delta_ok := hd1)
      (extend_ok := he1) (refresh_ok := href1) (fin := hf1) =>
    match h2 with
    | .advanced (reached_ok := hr2) (delta_ok := hd2)
        (extend_ok := he2) (refresh_ok := href2) (fin := hf2) .. =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hr1.symm.trans hr2)
      cases Library.ok_inj (hd1.symm.trans hd2)
      cases Library.ok_inj (he1.symm.trans he2)
      cases Library.ok_inj (href1.symm.trans href2)
      exact JoinEarlyHeldFin.det iR iM eR eM hf1 hf2
    | .unchanged (reached_ok := hr2) (not_advanced := hle2) .. =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hr1.symm.trans hr2)
      exact absurd hadv1 (Nat.not_lt_of_le hle2)
  | .unchanged (reached_ok := hr1) (not_advanced := hle1) (fin := hf1) =>
    match h2 with
    | .advanced (reached_ok := hr2) (advanced := hadv2) .. =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hr1.symm.trans hr2)
      exact absurd hadv2 (Nat.not_lt_of_le hle1)
    | .unchanged (reached_ok := hr2) (fin := hf2) .. =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hr1.symm.trans hr2)
      exact JoinEarlyHeldFin.det iR iM eR eM hf1 hf2

theorem join_early_held_to_run {self out : conn.Conn B E}
    (h : arrive.Conn.join_early_held iR iM eR eM self = ok out) :
    JoinEarlyHeldRun iR iM eR eM self out := by
  unfold arrive.Conn.join_early_held at h
  obtain ⟨endPos, early1, hreached, h⟩ := Library.bind_pair_ok_inv h
  obtain ⟨self1, hself1, h⟩ := Library.bind_ok_inv h
  have hfin : JoinEarlyHeldFin iR iM eR eM endPos self1 out := by
    split at h
    · rename_i hgo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgo
      obtain ⟨hat, hedge⟩ := hgo
      exact .arrived hat hedge h
    · rename_i hstay
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hstay
      rw [← Library.ok_inj h]
      by_cases heq : endPos = self1.incarnation.recv_cold.early_fin
      · exact .kept (Or.inr (Nat.le_of_not_lt (hstay heq)))
      · exact .kept (Or.inl heq)
  by_cases hadv : endPos > self.incarnation.recv.next
  · simp only [hadv, ↓reduceIte] at hself1
    obtain ⟨delta, hdelta, hself1⟩ := Library.bind_ok_inv hself1
    simp only [lift, bind_ok] at hself1
    obtain ⟨recv1, hextend, hself1⟩ := Library.bind_ok_inv hself1
    exact .advanced hreached hadv hdelta hextend hself1 hfin
  · simp only [hadv, ↓reduceIte] at hself1
    cases Library.ok_inj hself1
    exact .unchanged hreached (Nat.le_of_not_lt hadv) hfin

theorem join_early_held_of_run {self out : conn.Conn B E}
    (run : JoinEarlyHeldRun iR iM eR eM self out) :
    arrive.Conn.join_early_held iR iM eR eM self = ok out := by
  have fin_tail : ∀ {endPos : U64} {self1 out : conn.Conn B E},
      JoinEarlyHeldFin iR iM eR eM endPos self1 out →
      (if (endPos = self1.incarnation.recv_cold.early_fin) &&
          (endPos < self1.incarnation.recv.edge)
        then arrive.Conn.arrive_fin iR iM eR eM self1
        else ok self1) = ok out := by
    intro endPos self1 out hfin
    cases hfin with
    | arrived at_fin below_edge arrive_ok =>
      have hcond : ((endPos = self1.incarnation.recv_cold.early_fin) &&
          (endPos < self1.incarnation.recv.edge)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨at_fin, below_edge⟩
      simp only [hcond, ↓reduceIte]
      exact arrive_ok
    | kept not_due =>
      have hcond : ((endPos = self1.incarnation.recv_cold.early_fin) &&
          (endPos < self1.incarnation.recv.edge)) = false := by
        rw [Bool.and_eq_false_iff]
        rcases not_due with hne | hle
        · exact Or.inl (decide_eq_false hne)
        · exact Or.inr (decide_eq_false (Nat.not_lt_of_le hle))
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  unfold arrive.Conn.join_early_held
  match run with
  | .advanced (endPos := endPos) (delta := delta) (early1 := early1) (recv1 := recv1)
      (self1 := self1) (reached_ok := hreached) (advanced := hadv) (delta_ok := hdelta)
      (extend_ok := hextend) (refresh_ok := hrefresh) (fin := hfin) =>
    have hgt : endPos > self.incarnation.recv.next := hadv
    simp only [joinEarlyHeldAdvancedRow] at hrefresh
    simp only [hreached, bind_ok, uncurry_apply_pair, hgt, ↓reduceIte, hdelta, lift,
      hextend, hrefresh]
    exact fin_tail hfin
  | .unchanged (endPos := endPos) (early1 := early1) (reached_ok := hreached)
      (not_advanced := hle) (fin := hfin) =>
    have hnot : ¬ endPos > self.incarnation.recv.next := Nat.not_lt_of_le hle
    simp only [joinEarlyHeldKeptRow] at hfin
    simp only [hreached, bind_ok, uncurry_apply_pair, hnot, ↓reduceIte]
    exact fin_tail hfin

/-- `arrive.Conn.join_early_held` succeeds with `out` iff `JoinEarlyHeldRun` holds. -/
theorem join_early_held_effect (self out : conn.Conn B E) :
    arrive.Conn.join_early_held iR iM eR eM self = ok out ↔
      JoinEarlyHeldRun iR iM eR eM self out :=
  ⟨join_early_held_to_run iR iM eR eM, join_early_held_of_run iR iM eR eM⟩

/-- When held runs advance `RCV.NXT`, `arrive.Conn.join_early_held` extends
`recv_buffer`, refreshes the cold mask, and runs the trailing FIN check. -/
theorem join_early_held_advanced_eq {self self1 out : conn.Conn B E}
    {endPos delta : U64} {early1 : assemble.Runs E} {recv1 : ring.Ring B}
    (reached_ok : assemble.Runs.reached eR eM self.early self.incarnation.recv.next =
      ok (endPos, early1))
    (advanced : self.incarnation.recv.next < endPos)
    (delta_ok : endPos - self.incarnation.recv.next = ok delta)
    (extend_ok : ring.Ring.extend iR iM self.recv_buffer
      (UScalar.cast .Usize delta) = ok recv1)
    (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
      (joinEarlyHeldAdvancedRow self endPos recv1 early1) = ok self1)
    (fin : JoinEarlyHeldFin iR iM eR eM endPos self1 out) :
    arrive.Conn.join_early_held iR iM eR eM self = ok out :=
  join_early_held_of_run iR iM eR eM
    (.advanced reached_ok advanced delta_ok extend_ok refresh_ok fin)

/-- When held runs do not advance `RCV.NXT`, `arrive.Conn.join_early_held`
updates `early`, sets `ack_owed`, and runs the trailing FIN check. -/
theorem join_early_held_unchanged_eq {self out : conn.Conn B E}
    {endPos : U64} {early1 : assemble.Runs E}
    (reached_ok : assemble.Runs.reached eR eM self.early self.incarnation.recv.next =
      ok (endPos, early1))
    (not_advanced : endPos ≤ self.incarnation.recv.next)
    (fin : JoinEarlyHeldFin iR iM eR eM endPos (joinEarlyHeldKeptRow self early1) out) :
    arrive.Conn.join_early_held iR iM eR eM self = ok out :=
  join_early_held_of_run iR iM eR eM (.unchanged reached_ok not_advanced fin)

end TcpEffect
