import TcpWork.Calls.TcpPrepare
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_prepare
import StackWork.Tcp.Facts.RowsWork
import StackWork.Tcp.Bounds

/-! # The work of `prepare`, bounded

`prepare` chooses a segment (`Tcp.choose_len`): it walks the `n` rows
offering each at most twice, and an offer ticks the row and plans it at most
twice (`Tcp.offer.work`). Under the invariant each row's tables are within
their places (`rows_work_of_inv`), and every step before a plan only
shrinks what it reads (`TcpWork.Keeps`), so each plan is within `planBound`
and each build within `8 * E` of its fixed steps. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem prepareBound_eq (n O R E F S : Nat) :
    fictionet_layer_tcp.Counted.prepareWorkOf n O R E F S = prepareBound n O R E F S := by
  rfl

theorem tcp_prepare_bounded {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {l : _} {h : _}
    (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (now : Std.U64) {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {R E F S : Nat}
    (hR : ∀ i row, SlotSome mem s i row → ((runsLaw laws).view row.sacked.rows).length ≤ R)
    (hE : ∀ i row, SlotSome mem s i row → ((runsLaw laws).view row.early.rows).length ≤ E)
    (hF : ∀ i row, SlotSome mem s i row → flightPlaces (runsLaw laws) row.flight ≤ F)
    (hS : ∀ i row, SlotSome mem s i row →
      ((bufLaw laws).view row.send_buffer.storage).length ≤ S) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now)
      (prepareBound n.val ((owedLaw laws).view s.owed).length R E F S) := by
  rw [← prepareBound_eq]
  exact fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare.work
    mem laws s now hn (rows_work_of_inv inv hn hR hE hF hS)

end StackWork.Tcp
