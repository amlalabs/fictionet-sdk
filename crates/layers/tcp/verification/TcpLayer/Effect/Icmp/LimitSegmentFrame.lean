import FictionetLayerTcp
import Library

/-! # What `Conn::limit_segment` writes for a segment limit

A carrier's size refusal supplies the segment budget (`Limit::Segment`,
icmp.rs). `limit_segment` then writes the row through `lower_send_mss` only:
its path MSS, its send MSS, whether it owes a segment, and its congestion
state. Every other field is the row's own. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- A segment limit writes only `owes`, the send MSS, the path MSS and the
congestion state. -/
theorem limit_segment_frame {B E : Type}
    {bRef : core.convert.AsRef B (Slice U8)} {bMut : core.convert.AsMut B (Slice U8)}
    {eRef : core.convert.AsRef E (Slice assemble.Run)} {eMut : core.convert.AsMut E (Slice assemble.Run)}
    {row checked : conn.Conn B E} {cap : U32} {total header : U16}
    (run : icmp.Conn.limit_segment bRef bMut eRef eMut row (.Segment cap) total header = ok checked) :
    ∃ (owes : Bool) (sendMss pathMss : U64) (cong : congestion.Congestion),
      checked = { row with
        owes := owes
        incarnation.agreed.send_mss := sendMss
        incarnation.send_cold.path_mss := pathMss
        incarnation.congestion := cong } := by
  unfold icmp.Conn.limit_segment at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · exact ⟨_, _, _, _, (Library.ok_inj run).symm⟩
  · obtain ⟨⟨stamps, options⟩, read, run⟩ := Library.bind_ok_inv run
    have same : stamps = row.incarnation.agreed.stamps := by
      revert read
      cases row.incarnation.agreed.stamps <;> intro read <;>
        exact (Prod.mk.inj (Library.ok_inj read)).1.symm
    subst same
    unfold icmp.Conn.lower_send_mss at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    change (if _ then _ else _) = ok _ at run
    split at run
    · obtain ⟨⟨state, _⟩, stateRead, run⟩ := Library.bind_ok_inv run
      have sameState : state = row.incarnation.state := by
        revert stateRead
        cases row.incarnation.state <;> intro stateRead <;>
          exact (Prod.mk.inj (Library.ok_inj stateRead)).1.symm
      subst sameState
      change (if _ then _ else _) = ok _ at run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        exact ⟨_, _, _, _, (Library.ok_inj run).symm⟩
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          exact ⟨_, _, _, _, (Library.ok_inj run).symm⟩
        · exact ⟨_, _, _, _, (Library.ok_inj run).symm⟩
    · exact ⟨_, _, _, _, (Library.ok_inj run).symm⟩

end TcpEffect
