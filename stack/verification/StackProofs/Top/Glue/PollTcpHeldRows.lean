import TcpLayer.Lemmas.Frame.SendHeldRecords
import TcpLayer.Top.Join.InPlace.Names
import TcpLayer.Top.Join.SettleRel

/-! # A write in free room alone keeps the TCP relation -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open Machines Machines.Calls Machines.Storage
open TcpLayerTopJoin (OpenResolutionRelWithSettle)
open TcpLayerTopInv (TcpStorageLaws)
open TcpLayerTopFrameSendHeld (RowsHeld tcpTopRel_of_rowsHeld recordsInv_of_rowsHeld)

set_option autoImplicit false

namespace StackGlue.Poll

variable {M B G C O : Type}
variable {mem : memory.Memory M B G C O}

/-- Any free-room write satisfying `RowsHeld` preserves `OpenResolutionRelWithSettle`
at the exact same protocol log and boundary history. -/
theorem openResolutionRelWithSettle_of_rowsHeld
    {laws : TcpStorageLaws mem} {config : memory.Config}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : fictionet_layer_tcp.Tcp M B G C O} {rows₁ : C}
    {log : List TcpLayerTopJoin.TcpSettleEv} {h : List TcpLayerTopJoin.LayerEvSettle}
    (held : RowsHeld mem laws s rows₁)
    (rel : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h) :
    OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu
      { s with rows := rows₁ } log h := by
  obtain ⟨hKept, hBase, hTop, names, waits, hTrace, hResHist, hWaiters⟩ := rel
  obtain ⟨cs, hReads, ⟨hRows, hRec⟩, hNb, hDue⟩ := hTop.witness
  have hBaseRel : TcpLayerTopInv.TcpTopRel mem laws config key cookieKey deviceMtu s
      (TcpLayerTopJoin.project log) hBase :=
    ⟨hTop.kept, hTop.clock_inv, hTop.host_queue, ⟨cs, hReads, hRows, hNb, hDue⟩,
      hTop.no_wire_close, hTop.no_rtt_cleared, hTop.open_first⟩
  obtain ⟨hRel', hRows', hNb', hDue'⟩ :=
    tcpTopRel_of_rowsHeld held hBaseRel hReads hRows hNb hDue
  have hRec' := recordsInv_of_rowsHeld held hRec
  have hWaiters' : TcpLayerTopJoin.WaitersAccounted (mem := mem) { s with rows := rows₁ } waits := by
    intro i r₁ hs hMark
    obtain ⟨r, hs0, t, hEq, _, _⟩ := held.slot_back hs
    have hW : r₁.incarnation.wait_v6 = r.incarnation.wait_v6 := by rw [hEq]
    have hId : TcpLayerTopInv.slotRecordId i r₁ = TcpLayerTopInv.slotRecordId i r := by
      unfold TcpLayerTopInv.slotRecordId; rw [hEq]
    rw [hId, hW]
    exact hWaiters i r hs0 (by rw [← hW]; exact hMark)
  exact ⟨hKept, hBase,
    ⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue, ⟨cs, hReads, ⟨hRows', hRec'⟩, hNb', hDue'⟩,
      hTop.no_wire_close, hTop.no_rtt_cleared, hTop.open_first⟩,
    names.of_same_log ⟨fun i r₁ slot => (held.slot_back slot).imp fun _ found => ⟨found.1, by
        obtain ⟨_, _, rfl, _⟩ := found; exact ⟨rfl, rfl, id⟩⟩,
      fun i r slot => (held.slot_fwd slot).imp fun _ found => ⟨found.1, by
        obtain ⟨_, _, rfl, _⟩ := found; exact ⟨rfl, rfl⟩⟩⟩,
    waits, hTrace, hResHist, hWaiters'⟩

#print axioms openResolutionRelWithSettle_of_rowsHeld

end StackGlue.Poll
