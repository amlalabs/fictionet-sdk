import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpProtoSpec.Wire

/-! # An OPEN puts no SYN in the host's ring

An OPEN moves the reset that the row still owed to the host's ring. So a pair that the ring owed nothing is owed no SYN
after it (`NoSynFor.of_flush`): a SYN,ACK with a cookie is in the ring alone. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopHandshakeSpecs

set_option autoImplicit false

namespace TcpLayerAnswers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s s' : Tcp M Bf Rn Rw Ow} {ends : conn.Ends}

/-- What the host's ring holds for `ends` is no SYN. -/
def NoSynFor (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) : Prop :=
  ∀ k < s.owed_len.val, ∀ item, ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) %
    ((owedLaw laws).view s.owed).length]? = some item → item.ends = ends →
      (TcpProtoSpec.Flags.ofNat item.flags.val).syn = false

/-- Moving the reset of a row to the ring puts no SYN there. -/
theorem NoSynFor.of_flush {at_ : Usize} (startLt : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (capOk : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (room : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) →
      row.reset ≠ .None → s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (free : ¬ OwedFor ((owedLaw laws).view s.owed).val ends s.owed_start.val s.owed_len.val)
    (run : Tcp.flush_row_reset mem s at_ = ok s') : NoSynFor laws s' ends := by
  have old : NoSynFor laws s ends := fun k inside item read is => (free ⟨k, inside, item, read, is⟩).elim
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem s at_ s').mp run with
  | vacant | quiet => exact old
  | @owed row back _ sq tos hop tsP tsV tsE _ slot owes owe =>
    obtain ⟨_, _, read, slot'⟩ := laws.rows.1 s.rows at_
    cases Library.ok_inj (slot.symm.trans slot')
    obtain ⟨_, owe', -, -, -, -, -, -, -, -, -, start, size, -, grown⟩ := owe_with_ts_spec laws
      { s with rows := back (some (TcpLayerFlushRowReset.flushed row)) } (Nat.zero_lt_of_lt startLt) capOk startLt
      (room row read (by rw [owes]; nofun)) _ (.Reset sq) tos hop tsP tsV tsE
    cases Library.ok_inj (owe.symm.trans owe')
    obtain ⟨count, kept, new, last, -, -, -, -, -, -, -, -, flags⟩ := grown nofun
    intro k inside item at_ is
    rw [size, start] at at_
    rcases Nat.lt_succ_iff_lt_or_eq.mp (count ▸ inside) with early | rfl
    · exact old k early item ((kept k early).symm.trans at_) is
    · cases last.symm.trans at_
      rw [flags]
      simp [TcpProtoSpec.Flags.ofNat, arrive.RST, Nat.testBit]

#print axioms NoSynFor.of_flush

end TcpLayerAnswers
