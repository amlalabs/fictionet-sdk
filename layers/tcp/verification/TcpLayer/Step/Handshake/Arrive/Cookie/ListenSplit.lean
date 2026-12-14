import TcpLayer.Step.Handshake.Arrive.Cookie.SeatStep
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Route
import TcpLayer.Lemmas.Handshake.Cookie.Path2.ConfirmCases
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.Specs.FindForCongr
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Inv.TopInv.RowsInv

/-!
# A non-SYN segment to a LISTEN row, at any key: seated or not

`take_general` runs the confirm hook `open_cookie_listener` on the LISTEN row
`find_for` names, after the row's tick and before the row takes the segment.
What the hook does is one of two things (`confirm_cases`): the connection the
cookie stood for seated on the row (RFC 4987 §3.6), or the host left as it
was.

* `seatFront_of_listen`: the seated step's front (`SeatFront`) on the host
  the tick left: the relation there with the clock step's events, the LISTEN
  row, the lookup (the first one, the tick leaving the row open).
* `arrive_transport_listen_non_syn_split`: the step's obligation at any key,
  from the seated step (`CookieSeatStep`) and the step for every other case
  (`ListenQuietStep`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeArriveBase

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieListenSplit

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type}

open TcpLayerScoreboard (ok_inj)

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
    (F : ListenFront mem laws config key cookieKey deviceMtu s l h now proto dg srcA dstA net bytes syns ce
      segIn decoded seg at_ row) :
    ∃ eff s0 s2 sg row2, ListenRun mem deviceMtu s now net bytes syns ce decoded at_ eff s0 s2 sg ∧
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
    TcpLayerCookieStash.take_with_mtu_route now net bytes syns ce
      decoded seg F.rel F.dec hnot_est
      (TcpLayerTopHandshakeArriveDispatch.dueAck_of_slot F.find F.slot (by simp [F.lis])) F.rec_raw F.seg_hdr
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

/-- **The seated step's front on a LISTEN row the first lookup named.** The
host `s2` the tick left holds the row with its clock stepped; it is related
with the log `l ++ events`, `events` the clock step's (`step_clock_rel`), at
the take's clock `eff`, which is the host form's clock of the call. The take is
`take_general` on `s0` at `eff`, whose clock step leaves `s0` as it is. -/
theorem seatFront_of_listen {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {sg : arrive.Seg}
    (F : ListenFront mem laws config key cookieKey deviceMtu s l h now proto dg srcA dstA net bytes syns ce
      segIn decoded seg at_ row)
    (R : ListenRun mem deviceMtu s now net bytes syns ce decoded at_ eff s0 s2 sg) :
    ∃ (events : List (CallsEv Msg)) (row1 : conn.Conn Bf Rn),
      SeatFront mem laws config key cookieKey deviceMtu s2 l events h s0 s0 eff eff proto dg srcA dstA net
        bytes syns segIn decoded seg sg at_ row1 ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val events ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events eff.val eff.val ∧
      eff.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
  obtain ⟨hRel, hnet_of, hdec, hsyns, hign, hfind, hslot, hlis, -, -, hrec_raw,
    hseg_hdr, hbytes_eq, hloc_eq, hnot_broadcast, hbcast_eq, hsrcv_eq, hnet_pair, hbelow_eq, -⟩ := F
  obtain ⟨eff', hclk', heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  rw [R.clock] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  -- The take's clock is the host form's clock of the call.
  have hclock : eff.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
    unfold Rfc.clock
    rw [← hRel.clock_inv.clock_eq, Nat.max_comm]
    exact heff
  -- The clock step: the relation at the stepped host with its events.
  have hstepped : TcpLayerStepClock.stepped s now = { s with clock := eff } := by
    have h1 := (TcpLayerStepClock.step_clock_eq mem s now).symm.trans R.clock
    exact (Prod.mk.inj (ok_inj h1)).2
  obtain ⟨hRel1, hAt1, hOn1⟩ := TcpLayerTopTimersReset.step_clock_rel now hRel
  rw [hstepped] at hRel1
  rw [← hclock] at hAt1 hOn1
  -- The rows-equivalent host `s0` and its tick.
  obtain ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq,
    hgen0, hck0, hcsa0⟩ := R.equiv
  dsimp only at ho0 hos0 hol0 hk0 ht0 hp0 hb0 hrep0 hadv0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq hgen0 hck0
  have ham0 := hcsa0.2.1
  have hdev0 := hcsa0.2.2
  have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, s0) :=
    TcpLayerStepClock.step_clock_at_clock mem hclk0_eq
  obtain ⟨cs_w, -, hrows_w, hnb_w, -⟩ := hRel.witness
  have hrow_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hrow0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ = ok (some row) := by
    rw [hrow0_eq at_]; exact hrow_at
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_) := by
    rw [TcpLayerTopHandshakeSpecs.find_for_congr laws.rows (by
      obtain ⟨n, hn, -⟩ := hrows_w.count_ok
      exact ⟨n, hn⟩) hcnt0 hrow0_eq]; exact hfind
  have hwk_far : row.timers.wake = seq.FAR := (hrows_w.slot_wf at_ row hslot).listener hlis |>.1
  have htw_at_far : row.incarnation.tw_at_far = false :=
    (hnb_w.time_wait_only at_ row hslot (by simp [ClosingTimerInactive, hlis])).2
  have hrow_now_le : row.now.val ≤ eff.val :=
    Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (by rw [heff]; exact Nat.le_max_left _ _)
  let row1 : conn.Conn Bf Rn := { row with now := eff }
  obtain ⟨o_mut, back, ho_mut, hmut⟩ := laws.rows.1 s0.rows at_
  rw [hrow0] at ho_mut; obtain rfl := ok_inj ho_mut
  obtain ⟨hcnt_b1, hrow_b1⟩ := laws.rows.2.1 s0.rows at_ row back hmut row1
  have hrep_b : (row.reports.pending || s0.reports_owed) = s0.reports_owed := by
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      cases hro : s0.reports_owed with
      | true => rfl
      | false =>
        exfalso
        have := hRel.host_queue.reports_owed_sound (by rw [← hrep0, hro]) at_ row hslot
        rw [hp] at this; cases this
  have hadv_b : (row.retrans.negative_advice_owed || s0.advice_owed) = s0.advice_owed := by
    cases ha_adv : row.retrans.negative_advice_owed with
    | false => rfl
    | true =>
      cases hao : s0.advice_owed with
      | true => rfl
      | false =>
        exfalso
        have := hRel.host_queue.advice_owed_sound (by rw [← hadv0, hao]) at_ row hslot
        rw [ha_adv] at this; cases this
  have hnow_b : (if eff > row.now then eff else row.now) = eff := by
    split
    · rfl
    · apply UScalar.eq_of_val_eq; rename_i hng; change ¬ (row.now.val < eff.val) at hng; omega
  have htick_take : Tcp.tick_row_for_take mem s0 at_ eff = ok (false, { s0 with rows := back (some row1) }) := by
    rw [TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem s0 at_ eff row back hmut
      (by rw [hwk_far]; intro h0; exact Nat.lt_irrefl _ h0.2)
      (by rw [htw_at_far]; intro h0; cases h0.2)
      (by change row.state ≠ .Closed; rw [hlis]; intro h0; cases h0)]
    rw [hnow_b, hrep_b, hadv_b]
  have hs2_eq : s2 = { s0 with rows := back (some row1) } :=
    (Prod.mk.inj (ok_inj (R.tick.symm.trans htick_take))).2
  subst hs2_eq
  have hrow2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) at_ =
      ok (some row1) := by
    rw [hrow_b1 at_]; simp
  -- The relation at the ticked host.
  have hRel2 :=
    TcpLayerTopHandshakeArriveDispatch.replace_listen_row_now_rel (s := s)
      (s_a := { s0 with rows := back (some row1) }) (s_b := { s with clock := eff })
      (hs'_gen := hgen0) (hs'_ck := hck0) (hs'_am := ham0) (hs'_dev := hdev0)
      at_ eff row hlis ho0 hos0 hol0 hk0 ht0 hrep0 hadv0 hdm0 hda0 hclk0_eq rfl
      (hcnt_b1.trans hcnt0) rfl
      (fun j hne => by dsimp only; rw [hrow_b1 j]; simp [hne, hrow0_eq j])
      hrow2 hrow_at hRel1
  have hslot2 : SlotSome mem { s0 with rows := back (some row1) } at_ row1 := by
    obtain ⟨n, hn, hlt, -⟩ := hslot
    exact ⟨n, by dsimp only; rw [hcnt_b1, hcnt0]; exact hn, hlt, hrow2⟩
  -- The listener takes the segment on the ticked host: `find_for` named it on `s`, and the
  -- tick changed only its clock.
  have htakes2 : TcpLayerTopHandshakeSpecs.ListenerTakes mem { s0 with rows := back (some row1) } row1
      net decoded.fields.source_port decoded.fields.destination_port := by
    obtain ⟨hml, hnc⟩ := TcpLayerTopHandshakeSpecs.listenerTakes_of_find_for laws.rows hslot hlis hfind
    refine ⟨hml, fun j other hsj hmc => ?_⟩
    obtain ⟨n, hn, hlt, hr⟩ := hsj
    by_cases hj : j = at_
    · subst hj
      rw [hrow2] at hr
      obtain rfl := Option.some.inj (ok_inj hr)
      have hft := hmc.1
      rw [show row1.state = row.state from rfl, hlis] at hft
      exact hft
    · have hr0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some other) := by
        rw [← hrow0_eq j]
        have h1 := hrow_b1 j
        simp only [hj, ↓reduceIte] at h1
        rw [← h1]
        exact hr
      exact hnc j other ⟨n, by dsimp only at hn; rw [hcnt_b1, hcnt0] at hn; exact hn, hlt, hr0⟩ hmc
  obtain ⟨sg', hsg, -, -, gfl, -⟩ := seg_of_spec decoded (Slice.len bytes)
    (by
      have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
      dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
      have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
      omega)
    (by
      have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
      simpa [Slice.length, tcpOcts, Slice.len_val] using h1)
  have hsg_eq : sg = sg' := ok_inj (R.seg.symm.trans hsg)
  subst hsg_eq
  refine ⟨_, row1, ⟨hRel2, hclk0_eq, hclk0, .kept hfind0 htick_take, hslot2, hlis, htakes2, hnet_of, hdec,
    R.seg, hsyns, by rw [gfl]; exact hign, hrec_raw, hseg_hdr, hbytes_eq, hloc_eq, hnot_broadcast,
    hbcast_eq, hsrcv_eq, hnet_pair, hbelow_eq⟩, hAt1, hOn1, hclock⟩

/-- **The split.** A non-SYN segment to a LISTEN row meets the step's
obligation at any key: the confirm hook seats the connection the cookie
stood for (`CookieSeatStep`, from the host the row's tick left), or leaves the
host as it was (`ListenQuietStep`). -/
theorem arrive_transport_listen_non_syn_split (seat : CookieSeatStep cookieKey deviceMtu)
    (quiet : ListenQuietStep cookieKey deviceMtu)
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    (F : ListenFront mem laws config key cookieKey deviceMtu s l h now proto dg srcA dstA net bytes syns ce
      segIn decoded seg at_ row)
    (v6ev : TcpEffect.V6Device net deviceMtu) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨eff, s0, s2, sg, row2, R, slot2⟩ := listenRun_exists F
  have cam2 : s2.cookie_ack_mtu = 0#u32 :=
    (TcpLayerCookieStash.tick_row_for_take_keep mem R.tick).trans
      (R.equiv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans F.rel.clock_inv.cookie_ack_mtu_zero)
  rcases confirm_cases_both laws (net := net) (decoded := decoded) (sg := sg) (syns := syns) (eff := eff)
      F.rel.clock_inv.device_mtu_range cam2 slot2 with ⟨confirmM, confirm0⟩ | seated
  · exact quiet F R confirmM confirm0
  · obtain ⟨events, row1, front, priorAt, priorOnTime, clockBefore⟩ := seatFront_of_listen F R
    obtain ⟨cs, reads, rows, notBefore, due⟩ := front.rel.witness
    obtain ⟨r, final, suffix, run, related, atTime, onTime, -⟩ :=
      seat (ce := ce) front reads rows notBefore due seated v6ev
    have arrived := F.take_arr r final (R.take r final run)
    exact TcpLayerTopCloseArriveTwListener.finish_after_listener now eff _ clockBefore priorAt
      priorOnTime arrived related atTime onTime

end TcpLayerCookieListenSplit
