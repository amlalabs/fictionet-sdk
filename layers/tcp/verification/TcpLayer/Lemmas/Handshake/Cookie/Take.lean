import TcpLayer.Lemmas.Handshake.SynRecv.Take

/-!
# `Tcp::take_general` on a cookie confirmation the found row seats

When the row `find_for` names is in LISTEN and the segment confirms a cookie
(RFC 4987 §3.6), `open_cookie_listener` seats the connection on it before the
row takes the segment (`TcpLayerTakeGeneral.Found.row` / `.moved`): the row
the arrival reads is the seated SYN-RECEIVED row, in the host
`open_cookie_listener` left.

`take_general_seated_spec`: `Tcp.take_general` once `find_for` named the
slot, `tick_row_for_take` ran and `open_cookie_listener` left the host `s3`
holding the SYN-RECEIVED row `row3`: `Untaken` when the reset ring is full
and the row would owe a reset, else the row's `arrive_row_with`, its report
flag, and its reply owed with `owe_with_ts`. It is
`TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_row_spec`
with the confirmation's run in place of a host without a key.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookieTake

open TcpLayerTopInv TcpLayerTopHandshakeSynRecvTake

variable {M Bf Rn Rw Ow : Type}

/-- `Tcp.take_general` on a segment `find_for` sends to slot `at_` (again
after a tick that closed the first one), where `open_cookie_listener` left the
host `s3` with the SYN-RECEIVED row `row3` in the slot. -/
theorem take_general_seated_spec (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (now now1 : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (initial at_ : Usize) (clocked s2 s3 : Tcp M Bf Rn Rw Ow)
    (closed : Bool) (row3 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (wr : Bool)
    (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, clocked))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some initial))
    (htick : Tcp.tick_row_for_take mem clocked initial now1 = ok (closed, s2))
    (hselect : if closed then Tcp.find_for mem s2 net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) else initial = at_)
    (confirm : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s2 at_ net decoded sg sy now1 0#u32 = ok s3)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s3.rows at_ =
      ok (some row3, back))
    (hstate : row3.incarnation.state = .SynReceived)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s3.owed_len = Slice.len ((owedLaw laws).view s3.owed) →
      Tcp.row_would_owe_reset mem s3 at_ sg = ok wr) :
    ((s3.owed_len = Slice.len ((owedLaw laws).view s3.owed) ∧ wr = true) →
      Tcp.take_general mem s net bytes sy ce now = ok (.Untaken, s3)) ∧
    (¬ (s3.owed_len = Slice.len ((owedLaw laws).view s3.owed) ∧ wr = true) →
      ∀ (r1 : arrive.Reply) (row' : conn.Conn Bf Rn) (tos : U8) (hop : Option U8),
        arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row3 s3.key decoded sg bytes net
          decoded.fields.source_port decoded.fields.destination_port ce
          (TcpEffect.rowSynOffer row3 sg) now1 = ok (r1, row') →
        ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row' tos hop →
        (r1 = .None →
          Tcp.take_general mem s net bytes sy ce now =
            ok (.Row at_, { s3 with
              rows := back (some row')
              reports_owed := row'.reports.pending || s3.reports_owed })) ∧
        (∀ s4, r1 ≠ .None →
          Tcp.owe_with_ts mem { s3 with
              rows := back (some row')
              reports_owed := row'.reports.pending || s3.reports_owed }
            ends r1 tos hop present (TcpLayerTopCloseSpec.resetTimestampValue row') ecr = ok s4 →
          Tcp.take_general mem s net bytes sy ce now = ok (.Row at_, s4))) := by
  have selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s3.rows at_ =
      ok (some row3) := by
    obtain ⟨option, back', read, write⟩ := laws.rows.1 s3.rows at_
    rw [hmut] at write
    simpa only [← (Prod.mk.inj (TcpLayerScoreboard.ok_inj write)).1] using read
  have notSynSent : row3.incarnation.state ≠ .SynSent := by
    rw [hstate]
    intro h
    cases h
  have noOpeningReset : TcpEffect.synResetWithoutDevice mem s3 at_ sg decoded.options.mss = ok false := by
    rw [TcpLayerTier1.opening_syn_would_owe_reset_spec mem s3 at_ row3 sg
      decoded.options.mss selected notSynSent]
    simp only [hstate, Bool.and_false]
  have reach : ∀ r s', TcpLayerTakeGeneral.AtRow mem s3 at_ net bytes decoded sg ce now1 0#u32 r s' →
      Tcp.take_general mem s net bytes sy ce now = ok (r, s') := by
    intro r s' atRow
    refine TcpLayerTakeGeneral.of_run mem (.kept hclk hdec hseg hign ?_)
    cases closed
    · have same : initial = at_ := hselect
      subst same
      exact .row hfind htick confirm atRow
    · exact .moved hfind htick hselect confirm atRow
  exact take_of_reach mem laws reach hmarks hmut (by rw [hstate]; nofun) hends hrw
    (fun _ => noOpeningReset)

end TcpLayerCookieTake
