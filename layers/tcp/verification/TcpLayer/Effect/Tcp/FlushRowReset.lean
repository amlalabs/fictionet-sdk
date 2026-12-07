import Library
import FictionetLayerTcp
import TcpLayer.Effect.Tcp.TickRowForTake

/-! # `Tcp::flush_row_reset`, the one place proofs read it

Before a row is reused, the reset its abort still owes goes into the owed
ring: the row then owes no reset, and a CLOSED row owes nothing at all.
`flush_row_reset_effect` states a run as `Flushed`: an empty slot, a row
owing no reset (written back as it was), or a row whose reset is owed
(`owe_with_ts`) after the row is written back flushed (`flushed`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.flush_row_reset_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  («at» : Std.Usize) :
    fictionet_layer_tcp.Tcp.flush_row_reset memoryMemoryInst self «at» =
      ((do
      let (o, row_mut_back) ←
        memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
          self.rows «at»
      match o with
      | none => let t := row_mut_back none
                ok { self with rows := t }
      | some row =>
        match row.reset with
        | conn.Reset.None => let t := row_mut_back o
                             ok { self with rows := t }
        | conn.Reset.Owed ends seq tos hop_limit ts_present ts_val ts_ecr =>
          let (s, b) ←
            match row.incarnation.state with
            | conn.State.Closed => ok (conn.State.Closed, true)
            | conn.State.Listen => ok (conn.State.Listen, false)
            | conn.State.SynSent => ok (conn.State.SynSent, false)
            | conn.State.SynReceived => ok (conn.State.SynReceived, false)
            | conn.State.Established => ok (conn.State.Established, false)
            | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
            | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
            | conn.State.CloseWait => ok (conn.State.CloseWait, false)
            | conn.State.Closing => ok (conn.State.Closing, false)
            | conn.State.LastAck => ok (conn.State.LastAck, false)
            | conn.State.TimeWait => ok (conn.State.TimeWait, false)
          let b1 ← if b
                     then ok false
                     else ok row.owes
          let t :=
            row_mut_back (some
              {
                row
                  with
                  incarnation := { row.incarnation with state := s },
                  owes := b1,
                  reset := conn.Reset.None
              })
          Tcp.owe_with_ts memoryMemoryInst { self with rows := t } ends
            (arrive.Reply.Reset seq) tos hop_limit ts_present ts_val ts_ecr
      ) : Result (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)) := rfl

end TcpEffect

namespace TcpLayerFlushRowReset

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The row with its reset flushed: no reset owed, and a CLOSED row owes
nothing. -/
def flushed {Bf Rn : Type} (row : conn.Conn Bf Rn) : conn.Conn Bf Rn :=
  { row with
    owes := if TcpLayerTickRowForTake.stateClosed row.incarnation.state then false else row.owes
    reset := .None }

theorem flushed_incarnation {Bf Rn : Type} (row : conn.Conn Bf Rn) :
    (flushed row).incarnation = row.incarnation := rfl

theorem flushed_reset {Bf Rn : Type} (row : conn.Conn Bf Rn) :
    (flushed row).reset = .None := rfl

/-- The translation's rebuilt row is `flushed row`. -/
private theorem rebuilt_eq {Bf Rn : Type} (row : conn.Conn Bf Rn) (st : conn.State)
    (hst : row.incarnation.state = st) (b1 : Bool)
    (hb : b1 = if TcpLayerTickRowForTake.stateClosed st then false else row.owes) :
    ({ row with
        incarnation := { row.incarnation with state := st }
        owes := b1
        reset := .None } : conn.Conn Bf Rn) = flushed row := by
  subst hst
  subst hb
  rfl

/-- What a run of `flush_row_reset` at `at_` does. -/
inductive Flushed (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) : Tcp M Bf Rn Rw Ow → Prop
  | vacant {back : Option (conn.Conn Bf Rn) → Rw}
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
        ok (none, back)) :
      Flushed s at_ { s with rows := back none }
  | quiet {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
        ok (some row, back))
      (noReset : row.reset = .None) :
      Flushed s at_ { s with rows := back (some row) }
  | owed {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
      {ends : conn.Ends} {seq : U32} {tos : U8} {hop : Option U8} {tsP : Bool} {tsV tsE : U32}
      {s' : Tcp M Bf Rn Rw Ow}
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
        ok (some row, back))
      (owedReset : row.reset = .Owed ends seq tos hop tsP tsV tsE)
      (owe : Tcp.owe_with_ts mem { s with rows := back (some (flushed row)) } ends
        (.Reset seq) tos hop tsP tsV tsE = ok s') :
      Flushed s at_ s'

/-- A row owing a reset is flushed, then its reset is owed. -/
theorem flush_owed_eq (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {ends : conn.Ends} {seq : U32} {tos : U8}
    {hop : Option U8} {tsP : Bool} {tsV tsE : U32}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
      ok (some row, back))
    (owedReset : row.reset = .Owed ends seq tos hop tsP tsV tsE) :
    Tcp.flush_row_reset mem s at_ =
      Tcp.owe_with_ts mem { s with rows := back (some (flushed row)) } ends (.Reset seq) tos hop
        tsP tsV tsE := by
  unfold Tcp.flush_row_reset
  rw [slot, bind_ok]
  simp only [uncurry_apply_pair, owedReset]
  cases hs : row.incarnation.state <;>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true] <;>
    first
    | rw [rebuilt_eq row _ hs false (by simp [TcpLayerTickRowForTake.stateClosed])]
    | rw [rebuilt_eq row _ hs row.owes (by simp [TcpLayerTickRowForTake.stateClosed])]

theorem flush_row_reset_effect (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (s' : Tcp M Bf Rn Rw Ow) :
    Tcp.flush_row_reset mem s at_ = ok s' ↔ Flushed mem s at_ s' := by
  constructor
  · intro h
    have run := h
    unfold Tcp.flush_row_reset at h
    obtain ⟨⟨o, back⟩, slot, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    cases o with
    | none =>
      simp only [] at h
      obtain rfl := Result.ok_injective h
      exact .vacant slot
    | some row =>
      simp only [] at h
      cases hr : row.reset with
      | None =>
        simp only [hr] at h
        obtain rfl := Result.ok_injective h
        exact .quiet slot hr
      | Owed ends seq tos hop tsP tsV tsE =>
        rw [flush_owed_eq mem s at_ slot hr] at run
        exact .owed slot hr run
  · intro run
    cases run with
    | vacant slot => unfold Tcp.flush_row_reset; rw [slot, bind_ok]; rfl
    | quiet slot noReset =>
      unfold Tcp.flush_row_reset
      rw [slot, bind_ok]
      simp only [uncurry_apply_pair, noReset]
    | owed slot owedReset owe => rw [flush_owed_eq mem s at_ slot owedReset]; exact owe

end TcpLayerFlushRowReset
