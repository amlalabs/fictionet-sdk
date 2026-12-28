import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq

/-! # The host's queue after a row's reset is moved to it

The queue holds what it held, and at most one reset more. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopHandshakeSpecs

set_option autoImplicit false

namespace TcpLayerTier1

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s t : Tcp M Bf Rn Rw Ow} {i : Usize}

/-- The queue of `t` starts where that of `s` does and has the same places. -/
structure RingGrown (laws : TcpStorageLaws mem) (s t : Tcp M Bf Rn Rw Ow) : Prop where
  start : t.owed_start = s.owed_start
  places : ((owedLaw laws).view t.owed).length = ((owedLaw laws).view s.owed).length
  length : t.owed_len.val ≤ s.owed_len.val + 1
  /-- What it holds stood there before, or is a reset. -/
  held : ∀ k item, k < t.owed_len.val →
    ((owedLaw laws).view t.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]? = some item →
    (k < s.owed_len.val ∧
      ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]? = some item) ∨
      item.flags = arrive.RST

theorem ringGrown_of_flush (laws : TcpStorageLaws mem) (startLt : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (capOk : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2) (run : Tcp.flush_row_reset mem s i = ok t) :
    RingGrown laws s t := by
  have refl (rows : Rw) : RingGrown laws s { s with rows } :=
    ⟨rfl, rfl, Nat.le_succ _, fun _ _ inside at_ => .inl ⟨inside, at_⟩⟩
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem s i t).mp run with
  | vacant | quiet => exact refl _
  | @owed row back _ sq tos hop tsP tsV tsE _ _ _ owe =>
  by_cases room : s.owed_len.val < ((owedLaw laws).view s.owed).length
  · obtain ⟨_, owe', -, -, -, -, -, -, -, -, -, start, places, -, grown⟩ := owe_with_ts_spec laws
      { s with rows := back (some (TcpLayerFlushRowReset.flushed row)) } (Nat.zero_lt_of_lt startLt) capOk startLt
      room _ (.Reset sq) tos hop tsP tsV tsE
    cases Library.ok_inj (owe.symm.trans owe')
    obtain ⟨count, kept, new, last, -, -, -, -, -, -, -, -, flags⟩ := grown nofun
    refine ⟨start, places, Nat.le_of_eq count, fun k item inside at_ => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp (count ▸ inside) with early | rfl
    · exact .inl ⟨early, (kept k early).symm.trans at_⟩
    · cases last.symm.trans at_
      exact .inr flags
  · rcases (TcpEffect.owe_with_ts_effect mem _ _ _ tos hop tsP tsV tsE t).mp owe with is | is | ⟨is, queue⟩ | ⟨is, -⟩
    · cases is
    · cases is
    · obtain ⟨back', slot, view⟩ := (owedLaw laws).as_mut s.owed
      cases queue with
      | full slot' =>
        cases Library.ok_inj (slot.symm.trans slot')
        have same := view _ rfl
        refine ⟨rfl, congrArg Slice.length same, Nat.le_succ _, fun k item inside at_ => .inl ⟨inside, ?_⟩⟩
        dsimp only at at_
        rwa [same] at at_
      | queued slot' room' =>
        cases Library.ok_inj (slot.symm.trans slot')
        exact absurd (Slice.len_val _ ▸ (room' : s.owed_len.val < _)) room
    · cases is

/-- With room in the queue it is moved there. -/
theorem flush_row_reset_returns (laws : TcpStorageLaws mem)
    (startLt : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (capOk : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (room : s.owed_len.val < ((owedLaw laws).view s.owed).length) (i : Usize) :
    ∃ t, Tcp.flush_row_reset mem s i = ok t := by
  simp only [TcpLayerFlushRowReset.flush_row_reset_effect]
  obtain ⟨o, back, -, slot⟩ := laws.rows.1 s.rows i
  cases o with
  | none => exact ⟨_, .vacant slot⟩
  | some row =>
    cases owes : row.reset with
    | None => exact ⟨_, .quiet slot owes⟩
    | Owed ends sq tos hop tsP tsV tsE =>
      obtain ⟨_, owe, -⟩ := owe_with_ts_spec laws
        { s with rows := back (some (TcpLayerFlushRowReset.flushed row)) } (Nat.zero_lt_of_lt startLt) capOk startLt
        room ends (.Reset sq) tos hop tsP tsV tsE
      exact ⟨_, .owed slot owes owe⟩

end TcpLayerTier1
