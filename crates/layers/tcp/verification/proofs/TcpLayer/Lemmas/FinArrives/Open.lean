import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Effect.Arrive.ArriveOpen
import TcpLayer.Effect.Arrive.ArriveOpenGeneral
import TcpLayer.Effect.Arrive.PawsRejectsFields
import TcpLayer.Lemmas.PureAck.Statement

/-! # A FIN in FIN-WAIT-2 reaches the general path

`arrive_row_opens_general`: `arrive_row_with_mtu` on a FIN-WAIT-2 row whose clock the tick moved
up to `clock` when behind it, with no timer due, for a segment with no SACK blocks and no CE
mark, is `arrive_open_general_with` on that row with no SACK blocks: header prediction is only
for ESTABLISHED. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerPureAck

set_option autoImplicit false

namespace TcpLayerFinArrives

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

local notation "bR" => mem.coreconvertAsRefSelf_BufferSliceU8Inst
local notation "bM" => mem.coreconvertAsMutSelf_BufferSliceU8Inst
local notation "eR" => mem.coreconvertAsRefSelf_RunsSliceRunInst
local notation "eM" => mem.coreconvertAsMutSelf_RunsSliceRunInst

/-- `arrive_open` outside ESTABLISHED is `arrive_open_general`. -/
theorem arrive_open_fin_wait_two {c : conn.Conn Bf Rn} {sg : arrive.Seg} {bytes : Slice U8}
    {w : U32} (state : c.incarnation.state = .FinWait2) (idle : c.incarnation.idle = .Off)
    (stamps : c.incarnation.agreed.stamps = .Off) (rst : arrive.has sg.flags arrive.RST = ok false)
    (wire : seq.wire c.incarnation.recv.next = ok w) :
    arrive.Conn.arrive_open bR bM eR eM c sg bytes =
      arrive.Conn.arrive_open_general bR bM eR eM c sg bytes := by
  have paws : ∀ x : conn.Conn Bf Rn, x.incarnation.agreed.stamps = .Off →
      arrive.Conn.paws_rejects_fields bR bM eR eM x sg.flags sg.stamps = ok false :=
    fun x off => TcpEffect.paws_rejects_fields_of_run _ _ _ _ (.off rst off)
  rw [TcpEffect.arrive_open_eq]
  cases hf : c.incarnation.send.fin <;>
    simp only [state, idle, stamps, wire, bind_ok, uncurry_apply_pair, lift, paws,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;>
    (rw [← state, ← idle, ← stamps]; try rw [← hf])

/-- `arrive_row_with_mtu` on a FIN-WAIT-2 row with no timer due at `clock`, for a segment with no
SACK blocks and no CE mark: `arrive_open_general_with` on the row with its clock moved up to
`clock`, with no SACK blocks and no CE mark, and what waits on the row starts to wait. -/
theorem arrive_row_opens_general {mtu : U32} {b : conn.Conn Bf Rn} {key : Std.Array U8 32#usize} {micros : Std.U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {bytes : Slice U8}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {twOffers : Bool} {clock : U64}
    {w : U32}
    (state : b.state = .FinWait2) (idle : b.idle = .Off) (stamps : b.agreed.stamps = .Off)
    (wake : clock.val < b.timers.wake.val) (sackLen : decoded.options.sack_len = 0#u8)
    (rst : arrive.has sg.flags arrive.RST = ok false)
    (wire : seq.wire b.recv.next = ok w) :
    arrive_row_with_mtu bR bM eR eM { b with now := rowTime b clock } key micros decoded sg bytes net sp dp
        false twOffers clock mtu =
      TcpEffect.thenWaits (arrive.Conn.arrive_open_general_with bR bM eR eM { b with now := rowTime b clock } sg bytes
        (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 false) := by
  set c : conn.Conn Bf Rn := { b with now := rowTime b clock } with hc
  have st : c.incarnation.state = .FinWait2 := state
  have tick : TcpLayerTopDataGeneralRowWith.rowTick bR bM eR eM c clock = ok c := by
    unfold TcpLayerTopDataGeneralRowWith.rowTick
    have notDue : ¬ (c.incarnation.timers.wake ≤ clock) := by
      show ¬ (b.incarnation.timers.wake.val ≤ clock.val)
      have : clock.val < b.incarnation.timers.wake.val := wake
      omega
    have notLater : ¬ (clock > c.now) := by
      show ¬ (clock > rowTime b clock)
      unfold rowTime; split
      · exact fun h => (lt_irrefl clock) h
      · assumption
    simp only [notDue, notLater, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec _ _ _ _ c c key decoded sg bytes net
      sp dp false twOffers clock tick (Or.inr (Or.inr (Or.inr (Or.inl st)))),
    TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec _ _ _ _ c decoded sg bytes false twOffers
      (by rw [st]; exact conn.State.noConfusion) (Or.inl (by rw [st]; exact conn.State.noConfusion))]
  have noSack : decide (decoded.options.sack_len > 0#u8) = false := by rw [sackLen]; decide
  simp only [noSack, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [arrive_open_fin_wait_two st idle stamps rst wire, TcpEffect.arrive_open_general_eq]

end TcpLayerFinArrives
