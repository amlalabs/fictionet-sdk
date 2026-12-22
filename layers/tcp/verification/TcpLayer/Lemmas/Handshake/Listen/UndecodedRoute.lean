import TcpLayer.Lemmas.Handshake.Arrive.Base.CeRoute
import TcpSegmentRfc.Constants

/-! # A segment that does not decode, at the device MTU

`take_with_mtu` sends a segment either to `take_with_ce`, to the general path
at the device MTU, or (an ACK without SYN and RST once a cookie SYN,ACK was
sent, without CE) to `take` with the MTU in `cookie_ack_mtu`. A segment that
does not decode is dropped at the decode on every one of them, before any row
reads the MTU: `take_with_mtu_of_take_with_ce_undecoded` answers what
`take_with_ce` answers, on a host whose stash is empty (`cookie_ack_mtu = 0`,
`ClockInv.cookie_ack_mtu_zero`) and whose rows hold one connection per segment.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv (TcpStorageLaws)

set_option autoImplicit false

namespace TcpLayerArriveSynMtu

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- **A segment that does not decode arrives through `take_with_mtu` at every
MTU as `take_with_ce` answers it**, on a host with an empty stash. -/
theorem take_with_mtu_of_take_with_ce_undecoded (laws : TcpStorageLaws mem)
    {s s' : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {ce : Bool} {now : U64} {r : Arrived}
    {e : fictionet_proto_tcp.segment.DecodeError} (mtu : U32)
    (ackZero : s.cookie_ack_mtu = 0#u32)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (one : ∀ sp dp, TcpLayerFlow.OneConnection mem s.rows network sp dp)
    (decode : fictionet_proto_tcp.segment.decode_received network bytes = ok (.Err e))
    (take : Tcp.take_with_ce mem s network bytes syns ce now = ok (r, s')) :
    Tcp.take_with_mtu mem s network bytes syns ce now mtu = ok (r, s') := by
  -- No row reads the MTU: the run stops at the decode.
  have quiet : ∀ eff s1 decoded sg, Tcp.step_clock mem s now = ok (eff, s1) →
      fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg → RowQuiet mem s1 network decoded eff := by
    intro _ _ _ _ _ decoded _
    rw [decode] at decoded
    cases Result.ok_injective decoded
  by_cases zero : mtu = 0#u32
  · rw [zero, TcpEffect.Tcp.take_with_mtu_zero]
    exact take
  -- The general path at MTU 0, read at `mtu`, when `take` falls to it.
  have general (falls : ∀ (h20 : 20 ≤ bytes.val.length), (bytes.val[13]'(by omega)).val &&& 2 ≠ 0) :
      Tcp.take_general_with_mtu mem s network bytes syns ce now mtu = ok (r, s') := by
    apply TcpLayerTakeGeneral.of_run_with_mtu mem
    apply run_row_quiet laws quiet
    rw [TcpLayerTakeWithCe.take_with_ce_eq] at take
    cases ce with
    | true => exact TcpLayerTakeGeneral.to_run mem take
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at take
      obtain ⟨eff, clock, falling⟩ := TcpLayerTopHandshakeArriveBase.take_falls_to_general_of_syn mem s
        network bytes syns now falls
      rw [falling] at take
      refine run_restep ?_ (TcpLayerTakeGeneral.to_run mem take)
      rw [clock]
      exact TcpLayerStepClock.step_clock_at_clock mem rfl
  by_cases long : fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes
  swap
  · rw [TcpEffect.Tcp.take_with_mtu_general mem s network bytes syns ce now mtu zero (Or.inl long)]
    refine general fun h20 => absurd ?_ long
    show (fictionet_proto_tcp.segment.FIXED_LEN).val ≤ (Slice.len bytes).val
    simp only [fictionet_proto_tcp.segment.FIXED_LEN_eq, Slice.len_val]
    simpa [Slice.length] using h20
  have length : 20 ≤ bytes.val.length := by
    have bound : (fictionet_proto_tcp.segment.FIXED_LEN).val ≤ (Slice.len bytes).val := long
    simp only [fictionet_proto_tcp.segment.FIXED_LEN_eq, Slice.len_val] at bound
    simpa [Slice.length] using bound
  obtain ⟨b, octet, -⟩ := TcpLayerAcceptable.ok_of_spec
    (Slice.index_usize_spec bytes 13#usize (by simp [Slice.length]; omega))
  by_cases syn : b &&& arrive.SYN = 0#u8
  swap
  · rw [TcpEffect.Tcp.take_with_mtu_general mem s network bytes syns ce now mtu zero
      (Or.inr ⟨b, octet, syn⟩)]
    exact general (syn_octet octet syn)
  by_cases cookie : s.cookie_sent_at = none
  · rw [TcpEffect.Tcp.take_with_mtu_no_cookie mem s network bytes syns ce now mtu long octet syn
      cookie]
    exact take
  by_cases ack : (b &&& (arrive.ACK ||| arrive.RST)) = arrive.ACK
  swap
  · rw [TcpEffect.Tcp.take_with_mtu_cookie_not_ack mem s network bytes syns ce now mtu long octet
      syn ack]
    exact take
  have sent : s.cookie_sent_at.isSome := Option.ne_none_iff_isSome.mp cookie
  rw [TcpLayerTakeWithCe.take_with_ce_eq] at take
  cases ce with
  | true =>
    rw [TcpLayerCookieTakeAck.take_with_mtu_cookie_ack_ce s network bytes syns now _ zero long octet
      syn ack sent]
    exact TcpLayerTakeGeneral.of_run_with_mtu mem
      (run_row_quiet laws quiet (TcpLayerTakeGeneral.to_run mem take))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at take
    obtain ⟨stashed, keep⟩ := take_stash_of_rowQuiet laws mtu counted one quiet take
    have keepZero : s'.cookie_ack_mtu = 0#u32 := keep.trans ackZero
    rw [TcpLayerCookieTakeAck.take_with_mtu_cookie_ack s network bytes syns now _ zero long octet
      syn ack sent, stashed, bind_ok]
    simp only [uncurry_apply_pair]
    rw [← keepZero]

end TcpLayerArriveSynMtu
