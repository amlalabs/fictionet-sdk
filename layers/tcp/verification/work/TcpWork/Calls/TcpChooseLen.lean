import FictionetLayerTcpCounted.Tcp_choose_len_loop0
import TcpWork.Calls.TcpChooseRowsCold
import TcpWork.Calls.TcpMaybeClearDeferred
import TcpWork.Loops.TcpChooseLenLoop0
import TcpWork.Loops.TcpChooseLenLoop1
import TcpWork.Keeps.TcpMaybeClearDeferred
import TcpWork.Keeps.TcpOffer
import TcpWork.Keeps.TcpStepClock

/-! # Work of `Tcp.choose_len`

The clock stepped, deferred rows cleared (one walk over the `n` rows), then
either the owed reset's length, the walk over the rows offering each at most
twice for a deferred reset (`Tcp.choose_rows_cold`), or the ring walk from
the turn offering each row once (`Tcp.choose_len_loop0`/`loop1`). Each step
before an offer keeps the table's count and what its plans read
(`TableKeeps`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

/-- `Tcp.choose_len` on `n` rows with `RowWork R E F S`. -/
def chooseLenWorkOf (n R E F S : Nat) : Nat := 12 + 19 * n + n * (1 + 2 * offerWorkOf R E F S)

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)

include hRows in
theorem Tcp.choose_len.work (self : Tcp M Bf Rn Rw Ow) (now : Std.U64) {n : Std.Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows = ok n)
    {R E' F S : Nat} (hW : RowsWork mem R E' F S self) :
    Bounded (Tcp.choose_len mem self now) (chooseLenWorkOf n.val R E' F S) := by
  have hcold : ∀ (s : Tcp M Bf Rn Rw Ow) now, TableKeeps mem self.rows s.rows →
      Bounded (Tcp.choose_rows_cold mem s now) (2 + n.val * (1 + 2 * offerWorkOf R E' F S)) :=
    fun s now hk => Tcp.choose_rows_cold.work mem hRows s now (hk.1.trans hn) (hW.keeps hk)
  have offerBound : 1 + offerWorkOf R E' F S ≤ 1 + 2 * offerWorkOf R E' F S := by omega
  have hl0 : ∀ (s : Tcp M Bf Rn Rw Ow) now cnt start «at», TableKeeps mem self.rows s.rows →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok cnt →
      «at».val < cnt.val → start.val ≤ «at».val →
      Bounded (Tcp.choose_len_loop0 mem now s start «at» cnt)
        (n.val * (1 + 2 * offerWorkOf R E' F S)) := by
    intro s now cnt start «at» hk hc hat hstart
    have e : cnt = n := by
      have := hc.symm.trans (hk.1.trans hn)
      simpa using this
    subst e
    have inside : ¬ «at».val < start.val := Nat.not_lt_of_ge hstart
    simpa only [TcpEffect.Tcp.chooseLenBoundary, ite_eq_right inside] using
      (Tcp.choose_len_loop0_rounds_le mem now s cnt start «at» (offerWorkOf R E' F S)
      (RowsWork mem R E' F S) (fun s a h => Tcp.offer.work mem hRows s a now h)
      (fun s a p c h hr => RowsWork.table h (Tcp.offer.keeps hRows hr)) (hW.keeps hk) hat
      (Nat.lt_of_le_of_lt hstart hat)).mono (Nat.mul_le_mul_left cnt.val offerBound)
  have hl1 : ∀ (s : Tcp M Bf Rn Rw Ow) now cnt start «at», TableKeeps mem self.rows s.rows →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok cnt →
      «at».val < cnt.val → start.val ≤ «at».val →
      Bounded (Tcp.choose_len_loop1 mem now s start «at» cnt)
        (n.val * (1 + 2 * offerWorkOf R E' F S)) := by
    intro s now cnt start «at» hk hc hat hstart
    have e : cnt = n := by
      have := hc.symm.trans (hk.1.trans hn)
      simpa using this
    subst e
    have inside : ¬ «at».val < start.val := Nat.not_lt_of_ge hstart
    simpa only [TcpEffect.Tcp.chooseLenBoundary, ite_eq_right inside] using
      (Tcp.choose_len_loop1_rounds_le mem now s cnt start «at» (offerWorkOf R E' F S)
      (RowsWork mem R E' F S) (fun s a h => Tcp.offer.work mem hRows s a now h)
      (fun s a p c h hr => RowsWork.table h (Tcp.offer.keeps hRows hr)) (hW.keeps hk) hat
      (Nat.lt_of_le_of_lt hstart hat)).mono (Nat.mul_le_mul_left cnt.val offerBound)
  have hmcd : ∀ (s : Tcp M Bf Rn Rw Ow) now, TableKeeps mem self.rows s.rows →
      Bounded (Tcp.maybe_clear_deferred mem s now) (3 + 19 * n.val) :=
    fun s now hk => Tcp.maybe_clear_deferred.work mem s now n (hk.1.trans hn)
  have hmcdk : ∀ (s : Tcp M Bf Rn Rw Ow) now out c,
      (Tcp.maybe_clear_deferred mem s now).run = ok (out, c) → TableKeeps mem s.rows out.rows :=
    fun s now out c h => Tcp.maybe_clear_deferred.keeps hRows h
  unfold Tcp.choose_len chooseLenWorkOf
  generalize Tcp.choose_rows_cold mem = coldF at hcold ⊢
  generalize Tcp.choose_len_loop0 mem = l0F at hl0 ⊢
  generalize Tcp.choose_len_loop1 mem = l1F at hl1 ⊢
  generalize Tcp.maybe_clear_deferred mem = mcdF at hmcd hmcdk ⊢
  bound_walk_split
  bound_prep
  all_goals keep_saturate
  all_goals first
    | scalar_tac
    | table_chain hRows

end fictionet_layer_tcp.Counted
