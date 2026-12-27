import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_prepare
import TcpWork.Calls.TcpChooseLen

/-! # Work of `Layer::prepare`

One step, `Tcp.choose_len`, then a fixed number of steps for the request:
the owed reset's or the chosen row's. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

/-- `prepare` on `n` rows with `RowWork R E F S`. -/
def prepareWorkOf (n R E F S : Nat) : Nat := 9 + chooseLenWorkOf n R E F S

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)

include hRows in
theorem Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare.work
    (self : Tcp M Bf Rn Rw Ow) (now : Std.U64) {n : Std.Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows = ok n)
    {R E' F S : Nat} (hW : RowsWork mem R E' F S self) :
    Bounded (Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem self now)
      (prepareWorkOf n.val R E' F S) := by
  have hcl := Tcp.choose_len.work mem hRows self now hn hW
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare prepareWorkOf
  generalize Tcp.choose_len mem self now = clF at hcl ⊢
  bound_done_split

end fictionet_layer_tcp.Counted
