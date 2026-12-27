import TcpLayer.Lemmas.Handshake.Arrive.Base.SynRoute
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame

/-! # A SYN the host ignores reads no device MTU

`Tcp::take_with_mtu` sends a SYN to the general path at the device MTU; the
general path ignores a SYN `syn_ignored` names before any row reads the
MTU. So a run of `take_with_ce`
on such a SYN is the run of `take_with_mtu` at any MTU
(`take_with_mtu_of_take_with_ce_ignored`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerListenMtu

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem take_with_mtu_of_take_with_ce_ignored {s s' : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {r : Arrived} {decoded : fictionet_proto_tcp.segment.Decoded} {b : U8} (mtu : U32)
    (flags : Slice.index_usize bytes 13#usize = ok b) (syn : b &&& arrive.SYN ≠ 0#u8)
    (dec : fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded))
    (ignored : syn_ignored decoded.fields.flags syns network = ok true)
    (h : Tcp.take_with_ce mem s network bytes syns ce now = ok (r, s')) :
    Tcp.take_with_mtu mem s network bytes syns ce now mtu = ok (r, s') := by
  by_cases zero : mtu = 0#u32
  · rw [zero, TcpEffect.Tcp.take_with_mtu_zero]; exact h
  · rw [TcpEffect.Tcp.take_with_mtu_general mem s network bytes syns ce now mtu zero
      (Or.inr ⟨b, flags, syn⟩)]
    apply TcpLayerTakeGeneral.of_run_with_mtu mem
    cases TcpLayerArriveSynMtu.take_general_of_take_with_ce_syn (mem := mem) flags syn h with
    | dropped c decode => exact .dropped c decode
    | ignored c decode seg ignore => exact .ignored c decode seg ignore
    | @kept eff s1 decoded' sg _ _ c decode seg keep found =>
      rw [dec] at decode
      injection Library.ok_inj decode with same
      subst same
      obtain ⟨_, _, sameFlags, _⟩ := TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) sg seg
      rw [sameFlags, ignored] at keep
      cases Library.ok_inj keep

end TcpLayerListenMtu
