import TcpLayer.Lemmas.RowsInvPlus.Arrive.WaitRecords
import TcpLayer.Step.Handshake.Arrive.Cookie.SeatStep
import TcpLayer.Lemmas.Handshake.Cookie.Path2.ConfirmCases
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.Specs.FindForCongr
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Seat
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Front

/-!
# A seated confirmation on a LISTEN row, at a named witness

`takeGeneral` runs the confirm hook `open_cookie_listener` on the LISTEN row
`find_for` names, after the row's tick and before the row takes the segment.
When the hook seats the connection the cookie stood for (RFC 4987 §3.6), the
take meets the records step from every witness `cs` of the host it started
from.

* `listenTick_with`: the host the row's tick left, related with the clock
  step's events and reading the witness `cs` of `s` (the tick only moved the
  row's clock: `RowBumpAt`).
* `seatFront_of_listen_with`: the seated step's front there,
  with the witness.
* `listen_seated_taken`, `listen_seated_taken_of_datagram`: the take of a
  seated confirmation, over the relation with the records step from `s` and
  `cs`, from `ListenFront` or from what the step reads of the datagram.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopRowsInvPlus TcpLayerTopArriveOver
open TcpLayerTopJoin (WaitRecords)
open TcpLayerTopHandshakeArriveBase TcpLayerTopHandshakeRowSpecs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieListenSplit

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type}

open TcpLayerScoreboard (ok_inj)

/-- **The tick of a LISTEN row the first lookup named, at a witness.** The
take's clock step to `eff` (the host form's clock of the call), the take's host
`s0` (rows-equivalent to the clocked host) and the row's tick, which leaves it
open in `s2` with its clock stepped: `s2` is related with the clock step's
events, it reads the witness `cs` of `s` (its row table is that of `s` with
the LISTEN row's clock moved to `eff`: `RowBumpAt`), and the lookup on `s0`
names the row there, which takes the segment. -/
theorem listenTick_with {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s0 s2 : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {net : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {at_ : Usize} {row : conn.Conn Bf Rn}
    {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (clock : Tcp.step_clock mem s now = ok (eff, { s with clock := eff }))
    (equiv : TcpRowsEquiv mem s0 { s with clock := eff })
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_))
    (hslot : SlotSome mem s at_ row) (hlis : row.state = .Listen)
    (tick : Tcp.tick_row_for_take mem s0 at_ eff = ok (false, s2))
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l) :
    ∃ events : List (CallsEv Msg),
      TcpTopRel mem laws config key cookieKey deviceMtu s2 (l ++ events) h ∧ s2.clock = eff ∧
      Tcp.step_clock mem s0 eff = ok (eff, s0) ∧
      ListenLookup mem s0 s2 net decoded eff at_ ∧
      SlotSome mem s2 at_ { row with now := eff } ∧
      TcpLayerTopHandshakeSpecs.ListenerTakes mem s2 { row with now := eff } net
        decoded.fields.source_port decoded.fields.destination_port ∧
      RowBumpAt mem laws config key cookieKey deviceMtu s cs s2 (l ++ events) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val events ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events eff.val eff.val ∧
      eff.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
  obtain ⟨eff', hclk', heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  rw [clock] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  have hclock : eff.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
    unfold Rfc.clock
    rw [← hRel.clock_inv.clock_eq, Nat.max_comm]
    exact heff
  have hstepped : TcpLayerStepClock.stepped s now = { s with clock := eff } := by
    have h1 := (TcpLayerStepClock.step_clock_eq mem s now).symm.trans clock
    exact (Prod.mk.inj (ok_inj h1)).2
  -- The clock step, at the witness `cs`.
  obtain ⟨-, -, -, -, hRel1, hR1, hRows1, hnb1, hdue1, hAt1, hOn1⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now hRel reads rows notBefore due
  rw [hstepped] at hRel1 hRows1 hnb1 hdue1
  rw [← hclock] at hAt1 hOn1
  obtain ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq,
    hgen0, hck0, hcsa0⟩ := equiv
  dsimp only at ho0 hos0 hol0 hk0 ht0 hp0 hb0 hrep0 hadv0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq hgen0 hck0
  have hdev0 := hcsa0.2.1
  have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, s0) :=
    TcpLayerStepClock.step_clock_at_clock mem hclk0_eq
  have hrow_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hrow0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ = ok (some row) := by
    rw [hrow0_eq at_]; exact hrow_at
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_) := by
    rw [TcpLayerTopHandshakeSpecs.find_for_congr laws.rows (by
      obtain ⟨n, hn, -⟩ := rows.count_ok
      exact ⟨n, hn⟩) hcnt0 hrow0_eq]; exact hfind
  have hwk_far : row.timers.wake = seq.FAR := (rows.slot_wf at_ row hslot).listener hlis |>.1
  have htw_at_far : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only at_ row hslot (by simp [ClosingTimerInactive, hlis])).2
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
    (Prod.mk.inj (ok_inj (tick.symm.trans htick_take))).2
  subst hs2_eq
  have hrow2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) at_ =
      ok (some row1) := by
    rw [hrow_b1 at_]; simp
  have hother : ∀ j, j ≠ at_ →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := fun j hne => by
    rw [hrow_b1 j]; simp only [hne, ↓reduceIte]; exact hrow0_eq j
  -- The relation and the witness at the ticked host.
  obtain ⟨hRel2, hrows2, hnb2, hdue2⟩ :=
    TcpLayerTopRowsInvPlusArrive.replace_listen_row_now_with (s := s)
      (s_a := { s0 with rows := back (some row1) }) (s_b := { s with clock := eff })
      (hs'_gen := hgen0) (hs'_ck := hck0) (hs'_dev := hdev0)
      at_ eff row hlis ho0 hos0 hol0 hk0 ht0 hrep0 hadv0 hdm0 hda0 hclk0_eq rfl
      (hcnt_b1.trans hcnt0) rfl hother hrow2 hslot hRel1 hR1 hRows1 hnb1 hdue1
  have hslot2 : SlotSome mem { s0 with rows := back (some row1) } at_ row1 := by
    obtain ⟨n, hn, hlt, -⟩ := hslot
    exact ⟨n, by dsimp only; rw [hcnt_b1, hcnt0]; exact hn, hlt, hrow2⟩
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
        rw [← hother j hj]; exact hr
      exact hnc j other ⟨n, by dsimp only at hn; rw [hcnt_b1, hcnt0] at hn; exact hn, hlt, hr0⟩ hmc
  exact ⟨_, hRel2, hclk0_eq, hclk0, .kept hfind0 htick_take, hslot2, htakes2,
    ⟨hRel2, hR1, hrows2, hnb2, hdue2, hcnt_b1.trans hcnt0, at_, row, eff, hslot, hrow_now_le, hother, hrow2⟩,
    hAt1, hOn1, hclock⟩

/-- The clock step leaves the host free to answer. -/
private theorem freeToTick_of_equiv {mem : memory.Memory M Bf Rn Rw Ow} {s s0 : Tcp M Bf Rn Rw Ow} {now eff : U64} {b : Bl}
    (free : FreeToTick mem s (TcpLayerStepClock.effNow s now) b)
    (clock : Tcp.step_clock mem s now = ok (eff, { s with clock := eff }))
    (equiv : TcpRowsEquiv mem s0 { s with clock := eff }) : FreeToTick mem s0 eff b :=
  (TcpLayerStepClock.step_clock_ok mem clock).1 ▸ free.of_same_rows ⟨equiv.count, equiv.row⟩ equiv.cookies equiv.cookieSentAt

/-- **The seated step's front on a LISTEN row the first lookup named, at a
witness.** The host `s2` the tick left reads the
witness `cs` of `s` with the clock step's events (`listenTick_with`). -/
theorem seatFront_of_listen_with {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {traffic : U8}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {sg : arrive.Seg} {cs : Nat → List (Inc Msg)}
    (F : ListenFront mem laws config key cookieKey deviceMtu s l h now proto dg srcA dstA net bytes syns traffic
      segIn decoded seg at_ row)
    (R : ListenRun mem deviceMtu s now net bytes syns traffic decoded at_ eff s0 s2 sg)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (free : FreeToTick mem s (TcpLayerStepClock.effNow s now) (.Upward (.Transport proto dg)) := by assumption) :
    ∃ (events : List (CallsEv Msg)) (row1 : conn.Conn Bf Rn),
      SeatFront mem laws config key cookieKey deviceMtu s2 l events h s0 s0 eff eff proto dg srcA dstA net
        bytes syns segIn decoded seg sg at_ row1 ∧
      RowBumpAt mem laws config key cookieKey deviceMtu s cs s2 (l ++ events) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val events ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events eff.val eff.val ∧
      eff.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
  obtain ⟨hRel, addresses, hnet_of, data, hdec, hsyns, hign, hfind, hslot, hlis, -, -, hrec_raw,
    hseg_hdr, hbytes_eq, hloc_eq, hnot_broadcast, hbcast_eq, hsrcv_eq, hnet_pair, hbelow_eq, -⟩ := F
  obtain ⟨events, hRel2, hclk2, hclk0, lookup, hslot2, htakes2, bump, hAt1, hOn1, hclock⟩ :=
    listenTick_with hRel R.clock R.equiv hfind hslot hlis R.tick reads rows notBefore due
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
  exact ⟨events, _, ⟨hRel2, hclk2, hclk0, lookup, hslot2, hlis, htakes2, hnet_of, hdec,
    R.seg, hsyns, by rw [gfl]; exact hign, hrec_raw, hseg_hdr, hbytes_eq, hloc_eq, hnot_broadcast,
    hbcast_eq, hsrcv_eq, hnet_pair, hbelow_eq,
    none_owed_of_lookup (freeToTick_of_equiv free R.clock R.equiv) hRel2.host_queue.owed_match addresses hnet_of data hdec
      R.seg hclk0 lookup⟩, bump, hAt1, hOn1, hclock⟩

/-- The seated step's `SeatOut` from the host the tick left, composed into a
taken arrival over the relation with the records step from `s` and `cs`. -/
theorem taken_of_seatOut {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s0 s2 : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {traffic : U8}
    {cs cs' : Nat → List (Inc Msg)}
    (out : SeatOut mem laws config key cookieKey deviceMtu s2 cs' l events h s0 eff eff proto dg net bytes syns traffic)
    (bump : RowBumpAt mem laws config key cookieKey deviceMtu s cs s2 (l ++ events) h)
    (kept : RecordsInv deviceMtu laws s cs → RecordsInv deviceMtu laws s2 cs')
    (clockBefore : eff.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (priorAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
      eff.val eff.val)
    (publicRun : ∀ r final, TcpEffect.takeGeneral mem s0 net bytes syns traffic eff deviceMtu = ok (r, final) →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    TakenOver mem config key cookieKey deviceMtu
      (WaitRecords mem laws config key cookieKey deviceMtu s cs l)
      s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨r, final, suffix, run, related, atTime, onTime, step, retired⟩ := out
  have arrived := publicRun r final run
  rw [List.append_assoc] at related step
  obtain ⟨cs'', reads'', rows'', notBefore'', due'', records⟩ := step
  refine ⟨final, events ++ suffix, arrived,
    ⟨⟨by simpa only [answer] using related,
      cs'', reads'', rows'', notBefore'', due'', fun hold => records (kept hold)⟩,
      by simpa only [List.drop_left] using (retired.after_bump bump).of_suffix (early := events)⟩, ?_, ?_⟩
  · rw [← clockBefore]
    intro event member time recorded
    rcases List.mem_append.mp member with earlier | later
    · exact priorAt event earlier time recorded
    · exact atTime event later time recorded
  · rw [← clockBefore]
    intro recoverable
    simpa only [List.append_assoc] using onTime (priorOnTime recoverable)

/-- **A seated confirmation on a LISTEN row the first lookup named, from the
datagram, at a witness** (RFC 4987 §3.6): as `listen_seated_taken`, from what
the step reads of the datagram (`seatOut_of_datagram`), whatever the reply
ring holds: the hook runs before the ring is read. -/
theorem listen_seated_taken_of_datagram {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s0 s2 : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {traffic : U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {at_ : Usize}
    {row : conn.Conn Bf Rn} {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (admitted : syn_ignored sg.flags sy net = ok false)
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (clock : Tcp.step_clock mem s now = ok (eff, { s with clock := eff }))
    (equiv : TcpRowsEquiv mem s0 { s with clock := eff })
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_))
    (hslot : SlotSome mem s at_ row) (hlis : row.state = .Listen)
    (tick : Tcp.tick_row_for_take mem s0 at_ eff = ok (false, s2))
    (seated : SeatedRun mem s2 at_ net decoded sg sy eff deviceMtu)
    (publicRun : ∀ r final, TcpEffect.takeGeneral mem s0 net bytes sy traffic eff deviceMtu = ok (r, final) →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (v6ev : TcpEffect.V6Device net deviceMtu)
    (free : FreeToTick mem s (TcpLayerStepClock.effNow s now) (.Upward (.Transport proto dg)) := by assumption) :
    TakenOver mem config key cookieKey deviceMtu
      (WaitRecords mem laws config key cookieKey deviceMtu s cs l)
      s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨events, hRel2, hclk2, hclk0, lookup, hslot2, htakes2, bump, priorAt, priorOnTime, clockBefore⟩ :=
    listenTick_with hRel clock equiv hfind hslot hlis tick reads rows notBefore due
  obtain ⟨-, cs', reads', rows', notBefore', due', kept⟩ :=
    TcpLayerTopRowsInvPlusArrive.recordsStep_of_rowBump bump
  exact taken_of_seatOut
    (seatOut_of_datagram (free := freeToTick_of_equiv free clock equiv) (v6ev := v6ev) (traffic := traffic) TcpLayerCookieCompose.cookieSeatStep addresses network data syns
      decode segment admitted unicast hclk0 lookup hslot2 hlis htakes2 hclk2 hRel2 reads' rows'
      notBefore' due' seated)
    bump kept clockBefore priorAt priorOnTime publicRun

/-- **A seated confirmation on a LISTEN row the first lookup named, at a
witness** (RFC 4987 §3.6): the confirm hook seats the connection the cookie
stood for on the host the row's tick left, and the same call takes the
segment; the arrival is taken, over the relation with the records step from
`s` and its witness `cs`. -/
theorem listen_seated_taken {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {traffic : U8}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {sg : arrive.Seg} {cs : Nat → List (Inc Msg)}
    (F : ListenFront mem laws config key cookieKey deviceMtu s l h now proto dg srcA dstA net bytes syns traffic
      segIn decoded seg at_ row)
    (R : ListenRun mem deviceMtu s now net bytes syns traffic decoded at_ eff s0 s2 sg)
    (seated : SeatedRun mem s2 at_ net decoded sg syns eff deviceMtu)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (v6ev : TcpEffect.V6Device net deviceMtu)
    (free : FreeToTick mem s (TcpLayerStepClock.effNow s now) (.Upward (.Transport proto dg)) := by assumption) :
    TakenOver mem config key cookieKey deviceMtu
      (WaitRecords mem laws config key cookieKey deviceMtu s cs l)
      s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨events, row1, front, bump, priorAt, priorOnTime, clockBefore⟩ :=
    seatFront_of_listen_with F R reads rows notBefore due
  obtain ⟨-, cs', reads', rows', notBefore', due', kept⟩ :=
    TcpLayerTopRowsInvPlusArrive.recordsStep_of_rowBump bump
  exact taken_of_seatOut
    (TcpLayerCookieCompose.cookieSeatStep (traffic := traffic) front reads' rows' notBefore' due' seated v6ev)
    bump kept clockBefore priorAt priorOnTime (fun r final run => F.take_arr r final (R.take r final run))

end TcpLayerCookieListenSplit
