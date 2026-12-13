import FictionetLayerTcp
import Library

/-! # A segment limit that keeps the send MSS writes only the path MSS

`limit_segment` with a segment budget (`Limit::Segment`, icmp.rs) lowers the send MSS
only when the budget's MSS is below it (`lower_send_mss`), and lowers the SMSS only when
the budget's MSS is below the SMSS. On a row whose SMSS is at most its send MSS
(`RowMatchesInc.smss_le_send_mss`), a budget that keeps the send MSS therefore keeps the
SMSS, the congestion state and `owes` too: the row changes only in its path MSS. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- A segment limit that does not lower the send MSS of a row whose SMSS is at most its
send MSS writes only the path MSS. -/
theorem limit_segment_kept {B E : Type}
    {bRef : core.convert.AsRef B (Slice U8)} {bMut : core.convert.AsMut B (Slice U8)}
    {eRef : core.convert.AsRef E (Slice assemble.Run)} {eMut : core.convert.AsMut E (Slice assemble.Run)}
    {row checked : conn.Conn B E} {cap : U32} {total header : U16}
    (run : icmp.Conn.limit_segment bRef bMut eRef eMut row (.Segment cap) total header = ok checked)
    (kept : ¬ checked.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss)
    (smss : row.incarnation.congestion.mss.val ≤ row.incarnation.agreed.send_mss.val) :
    ∃ pathMss : U64, checked = { row with incarnation.send_cold.path_mss := pathMss } := by
  unfold icmp.Conn.limit_segment at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · exact ⟨row.incarnation.send_cold.path_mss, (Library.ok_inj run).symm⟩
  · obtain ⟨⟨stamps, options⟩, read, run⟩ := Library.bind_ok_inv run
    have same : stamps = row.incarnation.agreed.stamps := by
      revert read
      cases row.incarnation.agreed.stamps <;> intro read <;>
        exact (Prod.mk.inj (Library.ok_inj read)).1.symm
    subst same
    unfold icmp.Conn.lower_send_mss at run
    obtain ⟨path, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨mss, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨sendMss, owes⟩, chosen, run⟩ := Library.bind_ok_inv run
    have notLow : ¬ mss < row.incarnation.agreed.send_mss := by
      intro low
      apply kept
      rw [ite_eq_left low] at chosen
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj chosen)
      change (if _ then _ else _) = ok _ at run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        change (if _ then _ else _) = ok _ at run
        split at run
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          rw [← Library.ok_inj run]; exact low
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          split at run
          · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            rw [← Library.ok_inj run]; exact low
          · rw [← Library.ok_inj run]; exact low
      · rw [← Library.ok_inj run]; exact low
    rw [ite_eq_right notLow] at chosen
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj chosen)
    have notCong : ¬ mss < row.incarnation.congestion.mss := by
      intro below
      apply notLow
      have b : mss.val < row.incarnation.congestion.mss.val := below
      show mss.val < row.incarnation.agreed.send_mss.val
      omega
    change (if _ then _ else _) = ok _ at run
    rw [ite_eq_right notCong] at run
    exact ⟨path, (Library.ok_inj run).symm⟩

end TcpEffect
