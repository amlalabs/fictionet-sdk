import UdpLayer.Lemmas.QueueEntries

/-! # A UDP state with other octets outside every queued datagram -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpQueue

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}

/-- The queue `after` is `before` with other octets, none of them in a queued datagram. -/
structure UdpTxFilled (mem : memory.Memory UM U P Rows Addr) (before after : Queue U P) : Prop where
  queue : after = { before with payload := after.payload }
  octets : ∀ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst before es met pay → ∃ pay',
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst after es met pay' ∧
    pay'.length = pay.length ∧ ∀ e ∈ es, octetsOf pay'.val e = octetsOf pay.val e

/-- The UDP state `u'` is `u` but for octets outside every queued datagram. -/
structure UdpFilled (mem : memory.Memory UM U P Rows Addr) (u u' : Udp UM U P Rows Addr) : Prop where
  fields : u' = { u with rows := u'.rows }
  count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u'.rows =
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows
  none_ : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok none →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u'.rows i = ok none
  some_ : ∀ i row, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some row) → ∃ tx,
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u'.rows i = ok (some { row with tx := tx }) ∧
    UdpTxFilled mem row.tx tx

end StackGlue.Poll
