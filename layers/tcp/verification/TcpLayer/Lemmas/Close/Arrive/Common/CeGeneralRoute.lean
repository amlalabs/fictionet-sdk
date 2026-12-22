import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpLayer.Lemmas.Handshake.Cookie.TakeCookieAck
import TcpLayer.Lemmas.Close.Arrive.Common.RunMtuFree
import TcpLayer.Lemmas.Close.Arrive.Common.FlagsOctet
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpSegmentRfc.Constants

/-! # A CE-marked segment arrives as the general path at the device MTU

`Tcp::take_with_mtu` with the CE mark set reaches `take_general_with_mtu` at the
device MTU, or `take_with_ce`, which is the general path at MTU 0:

* MTU 0: `take_with_ce`, the general path at 0.
* a SYN or a short segment: the general path at the device MTU.
* no SYN, on a host that sent no cookie SYN,ACK or with flags other than ACK
  without RST: `take_with_ce`; the general path reads no MTU there
  (`run_mtu_free`).
* an ACK without SYN and RST on a host that sent a cookie SYN,ACK: the general
  path at the device MTU (`take_with_mtu_cookie_ack_ce`).

`take_with_mtu_ce_of_general`: so a run of the general path at the device MTU
is the arrival's run.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCeGeneralRoute

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- **A CE-marked segment the general path takes at the device MTU `mtu` is
taken alike by `Tcp::take_with_mtu` at `mtu`.** -/
theorem take_with_mtu_ce_of_general {s t : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {now : U64}
    {mtu : U32} {r : Arrived} {decoded : fictionet_proto_tcp.segment.Decoded}
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (run : Tcp.take_general_with_mtu mem s net bytes sy true now mtu = ok (r, t)) :
    Tcp.take_with_mtu mem s net bytes sy true now mtu = ok (r, t) := by
  by_cases zero : mtu = 0#u32
  · subst zero
    rw [TcpEffect.Tcp.take_with_mtu_zero, TcpLayerTakeWithCe.take_with_ce_eq]
    exact run
  have octet := TcpLayerTimeWaitRoute.flags_octet decode
  obtain ⟨h20, _, _, headerSize, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts decode
  obtain ⟨seg, segRead, -, -, segFlags, -⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes headerSize
  have long : fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes := by
    have fixed : (fictionet_proto_tcp.segment.FIXED_LEN).val = 20 := by
      simp [fictionet_proto_tcp.segment.FIXED_LEN_eq]
    show (fictionet_proto_tcp.segment.FIXED_LEN).val ≤ (Slice.len bytes).val
    rw [fixed, Slice.len_val]; exact h20
  by_cases synClear : decoded.fields.flags &&& arrive.SYN = 0#u8
  swap
  · rw [TcpEffect.Tcp.take_with_mtu_general mem s net bytes sy true now mtu zero
      (Or.inr ⟨_, octet, synClear⟩)]
    exact run
  have segOf : ∀ decoded' sg', fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded') →
      arrive.seg_of decoded' (Slice.len bytes) = ok sg' → sg' = seg := by
    intro decoded' sg' decode' seg'
    rw [decode] at decode'
    injection (Result.ok_injective decode') with same
    subst same
    rw [segRead] at seg'
    exact (Result.ok_injective seg').symm
  have noSyn : ∀ decoded' sg', fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded') →
      arrive.seg_of decoded' (Slice.len bytes) = ok sg' → sg'.flags &&& arrive.SYN = 0#u8 := by
    intro decoded' sg' decode' seg'
    rw [segOf decoded' sg' decode' seg', segFlags]; exact synClear
  have viaCe (sent : TcpLayerTimeWaitRoute.ConfirmsNone s seg) :
      Tcp.take_with_ce mem s net bytes sy true now = ok (r, t) := by
    rw [TcpLayerTakeWithCe.take_with_ce_eq]
    simp only [↓reduceIte]
    refine TcpLayerTakeGeneral.of_run mem (TcpLayerTimeWaitRoute.run_mtu_free mem noSyn ?_
      (TcpLayerTakeGeneral.to_run_with_mtu mem run))
    intro decoded' sg' decode' seg'
    rw [segOf decoded' sg' decode' seg']; exact sent
  by_cases cookie : s.cookie_sent_at = none
  · rw [TcpEffect.Tcp.take_with_mtu_no_cookie mem s net bytes sy true now mtu long octet synClear cookie]
    exact viaCe (.inl cookie)
  by_cases ack : (decoded.fields.flags &&& (arrive.ACK ||| arrive.RST)) = arrive.ACK
  swap
  · rw [TcpEffect.Tcp.take_with_mtu_cookie_not_ack mem s net bytes sy true now mtu long octet synClear ack]
    exact viaCe (.inr fun bits => ack (by
      rw [← segFlags]; exact TcpLayerTimeWaitRoute.ack_only_of_confirmBits bits))
  rw [TcpLayerCookieTakeAck.take_with_mtu_cookie_ack_ce s net bytes sy now mtu zero long octet synClear ack
    (Option.ne_none_iff_isSome.mp cookie)]
  exact run

end TcpLayerCeGeneralRoute
