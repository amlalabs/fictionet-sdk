import TcpLayer.Step.Handshake.Arrive.Cookie.SeatStep
import TcpLayer.Lemmas.Handshake.Cookie.Path.ConfirmTotal
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Inv.TopInv.RowsInv

/-!
# A non-SYN segment to a LISTEN row, at any key: seated or not

`take_general` runs the confirm hook `open_cookie_listener` on the LISTEN row
`find_for` names, after the row's tick and before the row takes the segment.
The hook answers (`TcpLayerCookieConfirmTotal.open_cookie_listener_total`),
and what it answers is one of `OpenCookieListenerRun`'s cases: the connection
the cookie stood for seated on the row (RFC 4987 §3.6), the slot found empty
for writing (impossible: the slot holds the row), or the host left as it was.

`arrive_transport_listen_non_syn_split`: the step's obligation at any key,
from the seated step (`CookieSeatStep`) and the step for every other case
(`ListenQuietStep`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeArriveBase

set_option autoImplicit false

namespace TcpLayerCookieListenSplit

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type}

/-- The front of the take on a LISTEN row exists: the clock step, the take as
`take_general` on a rows-equivalent host, the segment the row reads, and the
row's tick, which leaves it open. The ticked host holds the row with its clock
stepped. -/
theorem listenRun_exists {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    (F : ListenFront mem laws config key cookieKey s l h now proto dg srcA dstA net bytes syns ce
      segIn decoded seg at_ row) :
    ∃ eff s0 s2 sg row2, ListenRun mem s now net bytes syns ce decoded at_ eff s0 s2 sg ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some row2) := by
  have hnot_est : ∀ j rj,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some j) →
      SlotSome mem s j rj → rj.state ≠ .Established := by
    intro j rj hf hsj
    rw [F.find] at hf; obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj hf)
    obtain ⟨_, _, _, hr1⟩ := F.slot; obtain ⟨_, _, _, hr2⟩ := hsj
    rw [hr1] at hr2; obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj hr2)
    rw [F.lis]; intro hc; cases hc
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ :=
    TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_phase1 now net bytes syns ce
      decoded seg F.rel hnot_est F.rec_raw F.seg_hdr
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := F.rec_raw.2.2.2.1; rw [← F.rec_raw.2.2.2.2.2.1, F.seg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (F.rec_raw.2.2.2.2.2.1.symm.trans F.seg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, -⟩ := seg_of_spec decoded (Slice.len bytes) hdo_le
    (by simpa [Slice.len_val] using h4do)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hrow0_eq, -⟩ := id heq0
  obtain ⟨cs_w, -, hrows_w, hnb_w, -⟩ := F.rel.witness
  have hrow0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ =
      ok (some row) := by
    rw [hrow0_eq at_]; obtain ⟨_, _, _, hr⟩ := F.slot; exact hr
  have hwk_far : row.timers.wake = seq.FAR := (hrows_w.slot_wf at_ row F.slot).listener F.lis |>.1
  have htw_at_far : row.incarnation.tw_at_far = false :=
    (hnb_w.time_wait_only at_ row F.slot (by simp [ClosingTimerInactive, F.lis])).2
  obtain ⟨o_mut, back, ho_mut, hmut⟩ := laws.rows.1 s0.rows at_
  rw [hrow0] at ho_mut; obtain rfl := TcpLayerScoreboard.ok_inj ho_mut
  have htick := TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem s0 at_ eff row back
    hmut (by rw [hwk_far]; intro h0; exact Nat.lt_irrefl _ h0.2)
    (by rw [htw_at_far]; intro h0; cases h0.2)
    (by change row.state ≠ .Closed; rw [F.lis]; intro h0; cases h0)
  obtain ⟨-, hrow_b⟩ := laws.rows.2.1 s0.rows at_ row back hmut
    { row with now := if eff > row.now then eff else row.now }
  refine ⟨eff, s0, _, sg, { row with now := if eff > row.now then eff else row.now },
    ⟨hclk, heq0, htk_eq, hsg, htick⟩, ?_⟩
  have h1 := hrow_b at_
  simp only [↓reduceIte] at h1
  exact h1

/-- **The split.** A non-SYN segment to a LISTEN row meets the step's
obligation at any key: the confirm hook seats the connection the cookie
stood for (`CookieSeatStep`), or leaves the host as it was (`ListenQuietStep`). -/
theorem arrive_transport_listen_non_syn_split (seat : CookieSeatStep cookieKey)
    (quiet : ListenQuietStep cookieKey)
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    (F : ListenFront mem laws config key cookieKey s l h now proto dg srcA dstA net bytes syns ce
      segIn decoded seg at_ row) :
    ArriveObl mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨eff, s0, s2, sg, row2, R, slot2⟩ := listenRun_exists F
  obtain ⟨s3, confirm⟩ :=
    TcpLayerCookieConfirmTotal.open_cookie_listener_total mem laws s2 at_ net decoded sg eff
  have run := TcpEffect.open_cookie_listener_to_run mem confirm
  cases run with
  | noKey _ => exact quiet F R confirm
  | flags _ _ => exact quiet F R confirm
  | noRow _ _ _ => exact quiet F R confirm
  | notListen _ _ _ _ => exact quiet F R confirm
  | noCookie _ _ _ _ _ _ => exact quiet F R confirm
  | noRoute _ _ _ _ _ _ _ => exact quiet F R confirm
  | vacant _ _ slot _ _ _ _ slotMut =>
    exfalso
    obtain ⟨o, b, read, write⟩ := laws.rows.1 s2.rows at_
    rw [slot2] at read
    obtain rfl := TcpLayerScoreboard.ok_inj read
    rw [slotMut] at write
    cases (Prod.mk.inj (TcpLayerScoreboard.ok_inj write)).1
  | seated key bits slot state readEnds cookie route slotMut acceptSyn room seatIss synAckEnd =>
    exact seat F R key bits slot state readEnds cookie route slotMut acceptSyn room seatIss
      synAckEnd

end TcpLayerCookieListenSplit
