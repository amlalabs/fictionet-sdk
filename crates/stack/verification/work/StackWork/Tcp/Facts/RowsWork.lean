import StackWork.Tcp.Facts.Tables
import TcpWork.Explore.Rows

/-! # Every row within what a plan reads, from the invariant

Under `TcpTopInvPlus`, each row of the table has its SACK scoreboard, early
runs and flight within their places and, in a synchronized state, SND.NXT
within two of SND.UNA past the send buffer's octets (`row_tables`): with the
places at most `R`, `E`, `F` and the buffers' octets at most `S`, the table
has `RowsWork R E F S`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem rows_work_of_inv {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {l : _} {h : _}
    (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {R E F S : Nat}
    (hR : ∀ i row, SlotSome mem s i row → ((runsLaw laws).view row.sacked.rows).length ≤ R)
    (hE : ∀ i row, SlotSome mem s i row → ((runsLaw laws).view row.early.rows).length ≤ E)
    (hF : ∀ i row, SlotSome mem s i row → flightPlaces (runsLaw laws) row.flight ≤ F)
    (hS : ∀ i row, SlotSome mem s i row →
      ((bufLaw laws).view row.send_buffer.storage).length ≤ S) :
    Counted.RowsWork mem R E F S s := by
  intro j row hj
  have lt : j.val < n.val := by
    by_contra ge
    rw [laws.rows.2.2.1 s.rows n j hn (by omega)] at hj
    simp at hj
  have slot : SlotSome mem s j row := ⟨n, hn, lt, hj⟩
  obtain ⟨hs, he, hf, hb, ho⟩ := row_tables inv slot
  have hsR := hR j row slot
  have heE := hE j row slot
  have hfF := hF j row slot
  have hbS := hS j row slot
  unfold Counted.RowWork
  refine ⟨by omega, by omega, by omega, ?_⟩
  unfold Counted.openSpan
  cases hst : row.incarnation.state <;> simp only [Counted.spanOf] <;>
    first
    | omega
    | (have := ho (by rw [hst]; trivial)
       omega)

end StackWork.Tcp
