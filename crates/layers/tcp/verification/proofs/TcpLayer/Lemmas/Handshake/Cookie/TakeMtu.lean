import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.Cookie.Stash.AtRowMtu

/-!
# The general path at a device MTU on a cookie confirmation the found row seats

`take_general_with_mtu_seated_spec`: `Tcp.take_general_with_mtu … mtu` at the
device MTU `mtu` (`Tcp.take_general` is the call at `0`) once `find_for`
named the slot, `tick_row_for_take` ran and `open_cookie_listener` (at `mtu`)
left the host `s3` holding the SYN-RECEIVED row `row3`. The segment carries
no SYN (a confirmation never does), so the row step reads no MTU
(`TcpLayerCookieStash.atRow_mtu`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookieTake

open TcpLayerTopInv TcpLayerTopHandshakeSynRecvTake

variable {M Bf Rn Rw Ow : Type}

/-- `Tcp.take_general_with_mtu` at `mtu` on a segment without SYN that
`find_for` sends to slot `at_` (again after a tick that closed the first
one), where `open_cookie_listener` at `mtu` left the host `s3` with the
SYN-RECEIVED row `row3` in the slot. -/
theorem take_general_with_mtu_seated_spec (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (now now1 : U64) (mtu : U32)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (initial at_ : Usize) (clocked s2 s3 : Tcp M Bf Rn Rw Ow)
    (closed : Bool) (row3 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (wr : Bool)
    (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, clocked))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (noSyn : sg.flags &&& arrive.SYN = 0#u8)
    (hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some initial))
    (htick : Tcp.tick_row_for_take mem clocked initial now1 = ok (closed, s2))
    (hselect : if closed then Tcp.find_for mem s2 net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) else initial = at_)
    (confirm : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s2 at_ net decoded sg sy now1 mtu = ok s3)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s3.rows at_ =
      ok (some row3, back))
    (hstate : row3.incarnation.state = .SynReceived)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s3.owed_len = Slice.len ((owedLaw laws).view s3.owed) →
      Tcp.row_would_owe_reset mem s3 at_ sg = ok wr) :
    ((s3.owed_len = Slice.len ((owedLaw laws).view s3.owed) ∧ wr = true) →
      Tcp.take_general_with_mtu mem s net bytes sy ce now mtu = ok (.Untaken, s3)) ∧
    (¬ (s3.owed_len = Slice.len ((owedLaw laws).view s3.owed) ∧ wr = true) →
      ∀ (r1 : arrive.Reply) (row' : conn.Conn Bf Rn) (tos : U8) (hop : Option U8),
        arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row3 s3.key s3.micros decoded sg bytes net
          decoded.fields.source_port decoded.fields.destination_port ce
          (TcpEffect.rowSynOffer row3 sg) now1 = ok (r1, row') →
        ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row' tos hop →
        (r1 = .None →
          Tcp.take_general_with_mtu mem s net bytes sy ce now mtu =
            ok (.Row at_, { s3 with
              rows := back (some row')
              reports_owed := row'.reports.pending || s3.reports_owed })) ∧
        (∀ s4, r1 ≠ .None →
          Tcp.owe_with_ts mem { s3 with
              rows := back (some row')
              reports_owed := row'.reports.pending || s3.reports_owed }
            ends r1 tos hop present (TcpLayerTopCloseSpec.resetTimestampValue row') ecr = ok s4 →
          Tcp.take_general_with_mtu mem s net bytes sy ce now mtu = ok (.Row at_, s4))) := by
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
  -- The row step at MTU 0 is the row step at `mtu`: the segment has no SYN.
  have reach : ∀ r s', TcpLayerTakeGeneral.AtRow mem s3 at_ net bytes decoded sg ce now1 0#u32 r s' →
      Tcp.take_general_with_mtu mem s net bytes sy ce now mtu = ok (r, s') := by
    intro r s' atRow
    have atRowMtu := TcpLayerCookieStash.atRow_mtu mem (mtu' := mtu) noSyn atRow
    refine TcpLayerTakeGeneral.of_run_with_mtu mem (.kept hclk hdec hseg hign ?_)
    cases closed
    · have same : initial = at_ := hselect
      subst same
      exact .row hfind htick confirm atRowMtu
    · exact .moved hfind htick hselect confirm atRowMtu
  -- The row step, as `take_of_reach` builds it.
  have handoff := TcpEffect.time_wait_handoff_non_tw_eq mem s3 at_ net decoded.fields.source_port
    decoded.fields.destination_port sg decoded.options.mss 0#u32 row3 selected
    (by rw [hstate]; nofun)
  have view := (owedLaw laws).as_ref s3.owed
  refine ⟨fun ⟨full, owes⟩ => reach _ _ (.refused handoff view full (owes ▸ hrw full)),
    fun canTake r1 row' tos hop harr hm => ?_⟩
  have room (full : s3.owed_len = Slice.len ((owedLaw laws).view s3.owed)) :
      Tcp.row_would_owe_reset mem s3 at_ sg = ok false ∧
        TcpEffect.synResetWithoutDevice mem s3 at_ sg decoded.options.mss = ok false := by
    cases wr with
    | false => exact ⟨hrw full, noOpeningReset⟩
    | true => exact absurd ⟨full, rfl⟩ canTake
  obtain ⟨quiet, replied⟩ := arrive_of_marks mem hmut harr
    (TcpEffect.settle_taken_syn_same (.inl (by rw [hstate]; nofun))) hm hmarks hends
  exact ⟨fun none => reach _ _ (.taken handoff view room (.none rfl) (quiet none)),
    fun s4 hne owe => reach _ _ (.taken handoff view room (.none rfl) (replied s4 hne owe))⟩

#print axioms take_general_with_mtu_seated_spec

end TcpLayerCookieTake
