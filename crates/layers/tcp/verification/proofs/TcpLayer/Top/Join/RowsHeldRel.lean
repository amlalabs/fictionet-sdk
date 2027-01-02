import TcpLayer.Lemmas.Frame.SendHeldRecords
import TcpLayer.Lemmas.NoHangs.Fixed.Host
import TcpLayer.Top.Join.InPlace.Names
import TcpLayer.Top.Join.RowsKeptSendHeld
import TcpLayer.Top.Join.SettleRel

/-! # Other octets in the free send room keep the relation -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopFrameSendHeld (RowsHeld SendHeld tcpTopRel_of_rowsHeld recordsInv_of_rowsHeld)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {rows : Rw} {log : List TcpSettleEv} {h : List LayerEvSettle}

/-- The log and the crossings stay as they were. -/
theorem OpenResolutionRelWithSettle.of_rowsHeld
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h)
    (held : RowsHeld mem laws s rows) :
    OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu { s with rows := rows } log h := by
  obtain ⟨kept, crossed, top, names, waits, trace, history, waiting, holds, lost, skips, leads⟩ := related
  obtain ⟨cs, reads, ⟨inv, records⟩, notBefore, due⟩ := top.witness
  obtain ⟨after, inv1, notBefore1, due1⟩ := tcpTopRel_of_rowsHeld held top.toRel reads inv notBefore due
  have same := RowsKept.of_rowsHeld held
  have marks : RowsRel mem (fun _ old row => row.incarnation.wait_v6 = old.incarnation.wait_v6)
      s { s with rows := rows } := by
    have stable : ∀ {old row : conn.Conn Bf Rn}, SendHeld (bufLaw laws) old row →
        row.incarnation.wait_v6 = old.incarnation.wait_v6 := by
      rintro _ _ ⟨_, rfl, _⟩
      rfl
    exact ⟨fun _ _ slot => (held.slot_back slot).imp fun _ found => ⟨found.1, stable found.2⟩,
      fun _ _ slot => (held.slot_fwd slot).imp fun _ found => ⟨found.1, stable found.2⟩, held.count⟩
  have top' : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws (config.after log) key cookieKey deviceMtu
      { s with rows := rows } (project log) crossed :=
    ⟨after.kept, after.clock_inv, after.host_queue,
      ⟨cs, reads, ⟨inv1, recordsInv_of_rowsHeld held records⟩, notBefore1, due1⟩, top.only_logged, top.opened⟩
  have settled : TcpTop.SettledKept mem s { s with rows := rows } := fun i row slot =>
    (held.slot_back slot).imp fun _ found => ⟨found.1, by obtain ⟨-, _, rfl, _⟩ := found; exact id⟩
  exact ⟨kept, crossed, top',
    names.of_same_log same.holders, waits, trace, history, waiting.of_rowsKept same, holds.of_same_log same (.of_stable marks),
    lost, skips, leads.of_same_log top top' same (.of_same rfl rfl rfl) settled⟩

end TcpLayerTopJoin
