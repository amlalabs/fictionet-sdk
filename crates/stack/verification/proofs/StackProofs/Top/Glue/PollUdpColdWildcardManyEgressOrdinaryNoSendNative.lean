import StackProofs.Top.Glue.PollUdpColdWildcardManySizePop
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressUnsentNative

/-! # Native `Udp.unsent` on the first entry of the chosen row

Read back from the native run and the chosen row alone. The entry may be any
packet, and its row may have been waiting for an IPv6 lookup. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section UdpHeadUnsent

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsOu (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- What native `unsent` did with the first entry of row `s.chosen`: `s'` is `s`
without that entry, and the report slot holds `why` for its row. -/
structure UdpHeadUnsent (mem : memory.Memory UM U P Rows Addr) (s s' : UdpState)
    (why : fictionet_interface_datagrams.SendRefusal) : Prop where
  frame : s' = { s with
    rows := s'.rows, turn := s'.turn, chosen := core.num.Usize.MAX,
    send_error := some why, send_error_at := s.chosen }
  turn : s'.turn.val = s.chosen.val + 1
  count : (uRowsOu mem).count s'.rows = (uRowsOu mem).count s.rows
  /-- The entry left; those behind it keep their order, fields and octets. -/
  row : ∃ sock tx' m rest met, ∃ pay : Slice U8,
    (uRowsOu mem).row s.rows s.chosen = ok (some sock) ∧
    (uRowsOu mem).row s'.rows s.chosen = ok (some { sock with tx := tx', wait_v6 := .None }) ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: rest) met pay ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      tx' rest met pay
  other : ∀ j, j ≠ s.chosen → (uRowsOu mem).row s'.rows j = (uRowsOu mem).row s.rows j

theorem udp_unsent_head_of_run {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsOu mem))
    {s s' : UdpState} {now : U64} {sock : Socket U P} {m : Meta} {rest : List Meta} {met : Slice Meta}
    {pay : Slice U8} {why : fictionet_interface_datagrams.SendRefusal}
    (hRow : (uRowsOu mem).row s.rows s.chosen = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: rest) met pay)
    (run : udpUnsent mem s now why = ok s') : UdpHeadUnsent mem s s' why := by
  unfold udpUnsent Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent at run
  obtain ⟨left, refused, run⟩ := Library.bind_ok_inv run
  obtain ⟨next, hNext, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨tx', taken⟩ := refuse_takes_head laws (s := { s with chosen := core.num.Usize.MAX }) hRow view refused
  have frame := taken.frame
  exact
    { frame := by conv_lhs => rw [frame]
      turn := by
        have h := UScalar.add_equiv s.chosen 1#usize
        rw [hNext] at h
        simpa using h.2.1
      count := taken.count
      row := ⟨sock, tx', m, rest, met, pay, hRow, taken.rowAt, view, taken.view⟩
      other := taken.rowOther }

end UdpHeadUnsent

#print axioms udp_unsent_head_of_run

end StackGlue.Poll
