import TcpLayer.Step.Handshake.Arrive.Cookie.SeatStep
import TcpLayer.Lemmas.Handshake.Cookie.ListenMtu
import TcpProtoSpec.WireRoundTrip
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import TcpSegment
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.StepHostNonConnWithRec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.FindForCongr
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.ListenRules
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Handshake.SynSent.Specs
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Tcp.ArriveRowWith
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Lemmas.Cookie.Tag

/-!
# A non-SYN segment to a LISTEN row whose confirm hook leaves the host

`ListenQuietStep`: the confirm hook `open_cookie_listener` ran on the ticked
LISTEN row and left the host as it was (no key, not a bare ACK, no cookie
confirmed, no route; RFC 4987 §3.6 seats a connection only on a confirmed
cookie). The row then takes the segment as LISTEN does (RFC 9293 §3.10.7.2):
an RST is dropped, an ACK is answered with <SEQ=SEG.ACK><CTL=RST>, any other
segment without SYN is dropped.

This is `TcpLayerTopHandshakeArriveDispatch.arrive_transport_listen_non_syn`'s
proof with the take read through the confirm run it is given
(`takeOut_quiet`) instead of through a host without a key. It holds at any
key: the relation steps it calls (`step_host_non_conn_with_rec`,
`step_host_reply_owe`, `replace_listen_row_now_rel`) are stated at any key.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeSynSentSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerCookieListenSplit

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerScoreboard (ok_inj bind_ok_inv)

variable {M Bf Rn Rw Ow : Type}

private theorem owe_with_ts_clock {mem : memory.Memory M Bf Rn Rw Ow}
    {s s' : Tcp M Bf Rn Rw Ow} {ends : conn.Ends} {reply : arrive.Reply}
    {tos : U8} {hop : Option U8} {tp : Bool} {tv te : U32}
    (howe : Tcp.owe_with_ts mem s ends reply tos hop tp tv te = ok s') :
    s'.clock = s.clock := by
  obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem howe
  rfl

private theorem flag_test_iff (flags flag : U8) (k : Nat) (hfk : flag.val = 2 ^ k) (_hk : k < 8) :
    ((flags &&& flag) != 0#u8) = true ↔ flags.val.testBit k = true := by
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hne
    by_contra hf
    apply hne
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val_and, hfk, UScalar.ofNatCore_val_eq]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hkj : k = j
    · subst hkj; simp_all
    · simp [hkj]
  · intro ht heq
    have hv := congrArg (fun x : U8 => x.val.testBit k) heq
    simp only [UScalar.val_and, hfk, Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true,
      UScalar.ofNatCore_val_eq, Nat.zero_testBit] at hv
    rw [ht] at hv; cases hv

/-- `Tcp.take_general` on a segment `find_for` sends to slot `at_` of `s0`
(whose clock is already at `eff`), the row's tick leaving it open in `s2`
and the confirm hook leaving `s2` as it was:
`TcpLayerTopHandshakeTakeRow.take_general_listen_spec` with the confirm run
given instead of read from a host without a key. -/
theorem takeOut_quiet (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {s0 : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {sy : Syns} {ce : Bool} {eff : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {s2 : Tcp M Bf Rn Rw Ow} {row2 : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {ends : conn.Ends} {wr : Bool}
    {present : Bool} {ecr : U32}
    (hclk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : TcpLayerTopHandshakeSynRecvTake.StampMarks sg present ecr)
    (hfind : Tcp.find_for mem s0 net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (htick : Tcp.tick_row_for_take mem s0 at_ eff = ok (false, s2))
    (quiet : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s2 at_ net decoded sg sy eff 0#u32 = ok s2)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ =
      ok (some row2, back))
    (notTimeWait : row2.incarnation.state ≠ .TimeWait)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (opening : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      TcpEffect.synResetWithoutDevice mem s2 at_ sg decoded.options.mss = ok false) :
    TcpLayerTopHandshakeTakeRow.TakeOut mem laws s0 net bytes sy ce eff eff decoded sg at_ s2 row2
      back ends wr present ecr :=
  TcpLayerTopHandshakeTakeRow.takeOut_of_reach mem laws
    (fun _ _ atRow => TcpLayerTakeGeneral.of_run mem
      (.kept hclk hdec hseg hign (.row hfind htick quiet atRow)))
    hmarks hmut notTimeWait hends hrw opening

/-- **`ListenQuietStep`**, at any key: a non-SYN segment to a LISTEN row whose
confirm hook left the host as it was meets the step's obligation. -/
theorem listen_quiet_step : ListenQuietStep cookieKey deviceMtu := by
  intro M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net bytes syns ce segIn
    decoded seg at_ row eff s0 s2 sg F R quietM quiet
  obtain ⟨hRel, hnet_of, hdec, hsyns, hign, hfind, hslot, hlis, hnon_syn, hnot_full, hrec_raw,
    hseg_hdr, hbytes_eq, hloc_eq, hnot_broadcast, hbcast_eq, hsrcv_eq, hnet_pair, hbelow_eq,
    htake_arr⟩ := F
  have hclk := R.clock
  have heq0 := R.equiv
  have htk_eq := R.take
  obtain ⟨eff', hclk', heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq, hgen0, hck0, hcsa0⟩ := heq0
  dsimp only [s1] at ho0 hos0 hol0 hk0 ht0 hp0 hb0 hrep0 hadv0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq hgen0 hck0
  have ham0 := hcsa0.2.1
  have hdev0 := hcsa0.2.2
  have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, s0) :=
    TcpLayerStepClock.step_clock_at_clock mem hclk0_eq
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg', hsg, gseq, gack, gfl, -, -, gat, gtxt, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  have hsg_eq : sg = sg' := ok_inj (R.seg.symm.trans hsg)
  subst hsg_eq
  obtain ⟨ends, hends, hel, her, hen⟩ := ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  -- `s0` has the same `find_for = some at_` and `row` at `at_`
  obtain ⟨cs_w, hreads_w, hrows_w, hnb_w, -⟩ := hRel.witness
  obtain ⟨n_cnt, hcnt, -⟩ := hrows_w.count_ok
  have hrow_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hrow0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ = ok (some row) := by
    rw [hrow0_eq at_]; exact hrow_at
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) := by
    rw [find_for_congr laws.rows (by
      obtain ⟨_, -, rows, -, -⟩ := hRel.witness
      obtain ⟨n, hn, -⟩ := rows.count_ok
      exact ⟨n, hn⟩) hcnt0 hrow0_eq]; exact hfind
  -- `row.timers.wake = FAR` (from `slot_wf` for `Listen`) → `tick_row_for_take` only bumps `row.now := eff`
  have hwk_far : row.timers.wake = seq.FAR := (hrows_w.slot_wf at_ row hslot).listener hlis |>.1
  have htw_at_far : row.incarnation.tw_at_far = false :=
    (hnb_w.time_wait_only at_ row hslot (by simp [ClosingTimerInactive, hlis])).2
  have hrow_now_le : row.now.val ≤ eff.val :=
    Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (by rw [heff]; exact Nat.le_max_left _ _)
  have hi_eq : (if eff > row.now then ok eff else ok row.now) = ok eff := by
    split
    · rfl
    · congr 1; apply UScalar.eq_of_val_eq; rename_i hng; change ¬ (row.now.val < eff.val) at hng; omega
  have hwk_rch : seq.reached row.timers.wake eff = ok false := by
    rw [hwk_far]; exact TcpLayerTier1.reached_far _
  let row1 : conn.Conn Bf Rn := { row with now := eff }
  obtain ⟨o_mut, back, ho_mut, hmut⟩ := laws.rows.1 s0.rows at_
  rw [hrow0] at ho_mut; obtain rfl := ok_inj ho_mut
  obtain ⟨hcnt_b1, hrow_b1⟩ := laws.rows.2.1 s0.rows at_ row back hmut row1
  let s0_ticked : Tcp M Bf Rn Rw Ow := { s0 with rows := back (some row1) }
  obtain ⟨o_mut2, back2, ho_mut2, hmut2⟩ := laws.rows.1 s0_ticked.rows at_
  have ho_mut2_eq : o_mut2 = some row1 := by
    have h1 := hrow_b1 at_; simp only [↓reduceIte] at h1
    exact ok_inj (ho_mut2.symm.trans h1)
  subst ho_mut2_eq
  obtain ⟨hcnt_b2, hrow_b2⟩ := laws.rows.2.1 s0_ticked.rows at_ row1 back2 hmut2 row1
  have hcnt_b : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back2 (some row1)) =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s0.rows := hcnt_b2.trans hcnt_b1
  have hrow_b : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back2 (some row1)) j =
      if j = at_ then ok (some row1) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows j := fun j => by
    rw [hrow_b2 j]; by_cases hja : j = at_
    · simp [hja]
    · simp only [hja, ↓reduceIte]; dsimp only [s0_ticked]; rw [hrow_b1 j]; simp [hja]
  -- Replacing `.Listen` row `row` at slot `at_` with `row1 = { row with now := eff }` preserves `TcpTopRel`!
  have hrel_replace_row1 : ∀ (s_a s_b : Tcp M Bf Rn Rw Ow) (l' : List (CallsEv Msg)) (h' : List LayerEv),
      s_a.owed = s_b.owed → s_a.owed_start = s_b.owed_start → s_a.owed_len = s_b.owed_len →
      s_a.key = s_b.key → s_a.turn = s_b.turn →
      s_a.reports_owed = s_b.reports_owed → s_a.advice_owed = s_b.advice_owed →
      s_a.deferred_mask = s_b.deferred_mask → s_a.deferred_at = s_b.deferred_at →
      s_a.clock = eff → s_b.clock = eff →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_a.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_b.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows →
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_a.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_b.rows j) →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_a.rows at_ = ok (some row1) →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_b.rows at_ = ok (some row) →
      s_a.generation = s_b.generation → s_a.cookies = s_b.cookies →
      s_a.cookie_ack_mtu = s_b.cookie_ack_mtu → s_a.device_mtu = s_b.device_mtu →
      TcpTopRel mem laws config key cookieKey deviceMtu s_b l' h' →
      TcpTopRel mem laws config key cookieKey deviceMtu s_a l' h' :=
    fun _ _ _ _ h_o h_os h_ol h_k h_t h_rep h_adv h_dm h_da h_ca h_cb h_cnta h_cntb h_rne h_rat_a h_rat_b h_g h_ck h_am h_dev hR =>
      replace_listen_row_now_rel (hs'_gen := h_g) (hs'_ck := h_ck) (hs'_am := h_am) (hs'_dev := h_dev) at_ eff row hlis
        h_o h_os h_ol h_k h_t h_rep h_adv h_dm h_da h_ca h_cb h_cnta h_cntb h_rne h_rat_a h_rat_b hR
  -- `Arriving` & `Dispatch = .listen w`
  let arr : HostForm.Arriving :=
    { source := tcpToAddr srcA, destination := tcpToAddr dstA, s := segIn, seg := seg }
  have hrec_sw := received_swap (netOf net) (tcpOcts bytes.val) (.accept seg) hrec_raw
  have hacc : arr.Accepted := ⟨netSwap (netOf net), hnet_pair _ _, by rwa [hbytes_eq]⟩
  obtain ⟨syns', hsyns', hign_rfc⟩ := TcpLayerHost.syn_ignored_rfc dg net sg.flags seg (by rw [hseg_hdr, gfl])
  rw [hsyns] at hsyns'; obtain rfl := ok_inj hsyns'
  rw [gfl, hign] at hign_rfc
  have hdisc_false : TcpProtoSpec.discardsSyn arr.arrival = false := by
    have h1 : TcpProtoSpec.discardsSyn
        ({ segment := seg
           broadcastDestination :=
             (match dg.delivery with | .Unicast => false | _ => true) ||
               (netSwap (netOf net)).localGroup
           sourceValid :=
             (match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
               !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : TcpProtoSpec.Arrival) = false := by
      cases net <;> exact (ok_inj hign_rfc).symm
    rw [netOf_source_of_network hnet_of] at h1
    simp only [discardsSyn, HostForm.Arriving.arrival, arr, hbcast_eq, hsrcv_eq] at h1 ⊢
    exact h1
  have notGroup : discardsBroadcast arr.arrival = false := hnot_broadcast
  have hpair_eq : arr.pair =
      ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arr, hseg_hdr]
  let nm := slotRecordId at_ row
  let w : Lookup.Awaits AddressesRoutes.Address :=
    ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
  have hdisp_listen : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l →
      Lookup.Dispatch (held cs (toHostLog l)) arr.pair arr.arrival (.listen w) ∧
      Holds cs (toHostLog l) nm (.listen w) := by
    intro cs hreads hrows
    obtain ⟨n2, hn2, -⟩ := hrows.count_ok
    obtain ⟨res, hres, hsome, -⟩ := find_for_spec laws.rows s n2 hn2 net
      decoded.fields.source_port decoded.fields.destination_port
    rw [hfind] at hres; obtain rfl := ok_inj hres
    obtain ⟨row', hs', hm'⟩ := hsome at_ rfl
    obtain ⟨_, _, _, hr'⟩ := hs'
    rw [hrow_at] at hr'; obtain rfl := Option.some.inj (ok_inj hr')
    have hml : MatchesPeerListen row net decoded.fields.destination_port ∧
        ∀ j r', SlotSome mem s j r' → ¬ MatchesPeerConn r' net decoded.fields.source_port decoded.fields.destination_port := by
      rcases hm' with hc | hl
      · exact False.elim (by simp [MatchesPeerConn, HasFourTuple, hlis] at hc)
      · exact hl
    have hwtk : w.takes arr.pair := by
      rw [hpair_eq]
      exact ((matchesPeerListen_iff_takes row srcA dstA net _ _ hnet_of).mp hml.1).2
    have hnt : arr.pair ∉ (held cs (toHostLog l)).tcbs := by
      intro hmem
      obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads hrows arr.pair).mp hmem
      rw [hpair_eq] at hpeq
      exact hml.2 j rj hsj ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hpeq⟩)
    have hw_mem : w ∈ (held cs (toHostLog l)).listening :=
      (mem_held_listening_iff hreads hrows w).mpr ⟨at_, row, hslot, hlis, rfl⟩
    exact ⟨⟨Bool.or_eq_false_iff.mpr ⟨notGroup, hdisc_false⟩, hnt, hw_mem, hwtk⟩, congrArg Lookup.Records.listening (recordAt_listen hreads hrows hslot hlis)⟩
  -- `reports_owed` and `advice_owed` are unchanged by ticking `row`
  have hrep_idem : (if row1.reports.pending = true then ok true else ok s0.reports_owed) = ok s0.reports_owed := by
    dsimp only [row1]
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      cases hro : s0.reports_owed with
      | true => rfl
      | false =>
        exfalso
        have := hRel.host_queue.reports_owed_sound (by rw [← hrep0, hro]) at_ row hslot
        rw [hp] at this; cases this
  -- The row's report and advice flags are already the host's.
  have hrep_b : (row.reports.pending || s0.reports_owed) = s0.reports_owed := by
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      have h1 := hrep_idem
      simp only [row1, hp, ↓reduceIte] at h1
      rw [Bool.true_or]; exact ok_inj h1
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
  have htick_take : Tcp.tick_row_for_take mem s0 at_ eff = ok (false, s0_ticked) := by
    rw [TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem s0 at_ eff row back hmut
      (by rw [hwk_far]; intro h0; exact Nat.lt_irrefl _ h0.2)
      (by rw [htw_at_far]; intro h0; cases h0.2)
      (by change row.state ≠ .Closed; rw [hlis]; intro h0; cases h0)]
    rw [hnow_b, hrep_b, hadv_b]
  have hs2_eq : s2 = s0_ticked := (Prod.mk.inj (ok_inj (R.tick.symm.trans htick_take))).2
  subst hs2_eq
  have notTimeWait : row1.incarnation.state ≠ .TimeWait := by
    change row.state ≠ .TimeWait
    intro state
    rw [hlis] at state
    cases state
  have harr_row_listen1 : ∀ rep row',
      listen mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff = ok (rep, row') →
      arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
        ce (TcpEffect.rowSynOffer row1 sg) eff =
        ok (rep, row') := by
    intro rep row' hl_ok
    simp only [TcpEffect.arrive_row_with_eq]
    have hng : ¬ (eff > row1.now) := by dsimp only [row1]; intro h; exact Nat.lt_irrefl _ h
    simp only [hng, ↓reduceIte, bind_ok]
    have hwk1 : seq.reached row1.timers.wake eff = ok false := hwk_rch
    rw [hwk1, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hr1_id : ({ row1 with now := row1.now } : conn.Conn Bf Rn) = row1 := rfl
    have hr1_st : row1.incarnation.state = .Listen := hlis
    rw [hr1_id, hr1_st]; dsimp only
    rw [hends, bind_ok]
    exact hl_ok
  let seg_ts_present : Bool := sg.stamps.isSome
  let seg_ts_ecr : U32 := match sg.stamps with | none => 0#u32 | some (v, _) => v
  have hsg_eta : ({ sg with stamps := sg.stamps } : arrive.Seg) = sg := rfl
  -- What `takeOut_quiet` reads.
  have hign_sg : syn_ignored sg.flags syns net = ok false := by rw [gfl]; exact hign
  have hmarks : TcpLayerTopHandshakeSynRecvTake.StampMarks sg seg_ts_present seg_ts_ecr := by
    cases hs : sg.stamps with
    | none => exact Or.inl ⟨hs, by simp [seg_ts_present, hs], by simp [seg_ts_ecr, hs]⟩
    | some p => exact Or.inr ⟨p.2, by simp [seg_ts_ecr, hs], by simp [seg_ts_present, hs]⟩
  have hrep_row1 : (row1.reports.pending || s0_ticked.reports_owed) = s0.reports_owed := hrep_b
  -- Flag bit bridges
  have hrst_iff : ((sg.flags &&& arrive.RST) != 0#u8) = true ↔ seg.header.flags.rst = true := by
    rw [flag_test_iff sg.flags arrive.RST 2 (by simp [arrive.RST_eq]) (by omega), hseg_hdr, gfl]; rfl
  have hack_iff : ((sg.flags &&& arrive.ACK) != 0#u8) = true ↔ seg.header.flags.ack = true := by
    rw [flag_test_iff sg.flags arrive.ACK 4 (by simp [arrive.ACK_eq]) (by omega), hseg_hdr, gfl]; rfl
  have hsyn_iff : ((sg.flags &&& arrive.SYN) != 0#u8) = true ↔ seg.header.flags.syn = true := by
    rw [flag_test_iff sg.flags arrive.SYN 1 (by simp [arrive.SYN_eq]) (by omega), hseg_hdr, gfl]; rfl
  have hfin_iff : ((sg.flags &&& arrive.FIN) != 0#u8) = true ↔ seg.header.flags.fin = true := by
    rw [flag_test_iff sg.flags arrive.FIN 0 (by simp [arrive.FIN_eq]) (by omega), hseg_hdr, gfl]; rfl
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  -- Helper when `listen` returns `(.None, row1)` (RST = true, or RST = false ∧ ACK = false ∧ (SYN = false ∨ FIN = true))
  have free : TcpLayerCookieListenMtu.NoAccept sg.flags := by
    rcases hnon_syn with e | e | e | e
    · exact .inl (hrst_iff.mpr e)
    · exact .inr (.inl (hack_iff.mpr e))
    · refine .inr (.inr (.inl ?_))
      cases hb : ((sg.flags &&& arrive.SYN) != 0#u8) with
      | false => rfl
      | true => rw [hsyn_iff.mp hb] at e; cases e
    · exact .inr (.inr (.inr (hfin_iff.mpr e)))
  have hrowT : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0_ticked.rows at_ =
      ok (some row1) := by
    dsimp only [s0_ticked]; rw [hrow_b1 at_]; simp
  have hfinish_none : (seg.header.flags.rst = true ∨ (seg.header.flags.rst = false ∧ seg.header.flags.ack = false ∧ (seg.header.flags.syn = false ∨ seg.header.flags.fin = true))) →
      ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
    intro hcase
    have hl_ok : listen mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff = ok (.None, row1) := by
      have hspec := listen_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff
      rcases hcase with hr | ⟨hr, ha, hdrop⟩
      · exact hspec.1 (hrst_iff.mpr hr)
      · exact hspec.2.2.2
          (by by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hr] at this; cases this)
          (by by_contra hne; have := hack_iff.mp (by simp [hne]); rw [ha] at this; cases this)
          (hdrop.imp (fun hs => by by_contra hne; have := hsyn_iff.mp (by simp [hne]); rw [hs] at this; cases this)
            (fun hf => hfin_iff.mpr hf))
    have hrwor_false : Tcp.row_would_owe_reset mem s0_ticked at_ sg = ok false := by
      have hrow_t : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0_ticked.rows at_ = ok (some row1) := by
        dsimp only [s0_ticked]; rw [hrow_b1 at_]; simp
      rcases hcase with hr | ⟨hr, ha, -⟩
      · exact TcpLayerRowWouldOweReset.reset_eq mem hrow_t (by simpa using hrst_iff.mpr hr)
      · have noRst : (sg.flags &&& arrive.RST) = 0#u8 := by
          by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hr] at this; cases this
        have noAck : (sg.flags &&& arrive.ACK) = 0#u8 := by
          by_contra hne; have := hack_iff.mp (by simp [hne]); rw [ha] at this; cases this
        rw [TcpLayerRowWouldOweReset.listen_eq mem hrow_t hlis noRst, noAck]; simp
    have opening : TcpEffect.synResetWithoutDevice mem s0_ticked at_ sg decoded.options.mss =
        ok false := by
      have selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0_ticked.rows at_ =
          ok (some row1) := by
        dsimp only [s0_ticked]
        rw [hrow_b1 at_]
        simp
      rw [TcpLayerTier1.listen_syn_would_owe_reset_spec mem s0_ticked at_ row1 sg
        decoded.options.mss selected hlis]
      have flags : TcpProtoSpec.Flags.ofNat sg.flags.val = seg.header.flags := by
        rw [hseg_hdr, gfl]
      rw [flags]
      rcases hcase with rst | ⟨_, _, hdrop⟩
      · simp [rst]
      · rcases hdrop with syn | fin
        · simp [syn]
        · simp [fin]
    let s2 : Tcp M Bf Rn Rw Ow := { s0_ticked with rows := back2 (some row1), reports_owed := s0.reports_owed }
    have hgen : Tcp.take_general mem s0 net bytes syns ce eff = ok (.Row at_, s2) := by
      have hgo := (takeOut_quiet mem laws (sy := syns) (ce := ce) (wr := false) (present := seg_ts_present)
        (ecr := seg_ts_ecr) hclk0 hdec hsg hign_sg hmarks hfind0 htick_take quiet hmut2 notTimeWait hends (fun _ => hrwor_false) (fun _ => opening)).2
        (fun h0 => by cases h0.2) .None row1 0#u8 none (harr_row_listen1 .None row1 hl_ok)
        ⟨fun _ => ⟨rfl, rfl⟩, fun h0 => absurd hlis h0.2⟩
      rw [hgo.1 rfl, hrep_row1]
    have harr := htake_arr (.Row at_) s2 (htk_eq _ _
        (TcpLayerCookieListenMtu.take_general_listen_mtu mem hclk0 hdec hsg hfind0 htick_take hrowT hlis
          free quiet quietM hgen))
    let he : HostEv Msg := .listen t nm arr none
    have hlis_ok (mmsS : Nat) (offer : Bool) : TcpProtoSpec.ListenOk mmsS offer arr.arrival .ignore true := by
      rcases hcase with hr | ⟨hr, ha, hdrop⟩
      · exact Or.inr (Or.inr (Or.inl hr))
      · exact Or.inr (Or.inr (Or.inr ⟨hr, ha, hdrop.imp id (fun hf => ⟨rfl, hf⟩)⟩))
    obtain ⟨hRel1, hAt, hOT⟩ := step_host_non_conn_with_rec
      (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff he hRel heff
      (fun _ _ hc => by simp [he] at hc) rfl rfl
      (fun cs hreads hrows => by
        obtain ⟨hd, hh⟩ := hdisp_listen cs hreads hrows
        exact ⟨hloc_eq, hacc, trivial, w, hd, hh, hlis_ok _ _⟩)
      (fun _ _ _ hc => by simp [he] at hc)
      (by simp [he, arr, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, hbelow_eq])
      (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
      (by simp [he, CallsEv.up, HostEv.up, ups, answer])
      (by simp [he, CallsEv.down, HostEv.down, downs, answer])
    have hRel2 := hrel_replace_row1 s2 s1 _ _ ho0 hos0 hol0 hk0 ht0 hrep0 hadv0 hdm0 hda0 hclk0_eq rfl
      (hcnt_b.trans hcnt0) rfl
      (fun j hne => by dsimp only [s2, s1]; rw [hrow_b j]; simp [hne, hne.symm, hrow0_eq j])
      (by dsimp only [s2]; rw [hrow_b at_]; simp) hrow_at hgen0 hck0 ham0 hdev0 hRel1
    exact ⟨.Done, s2, harr, trivial, Or.inl ⟨[.host he], hRel2, hAt, hOT,
      (fun h => by cases h), (fun _ h => by cases h)⟩⟩
  cases hrst : seg.header.flags.rst with
  | true => exact hfinish_none (Or.inl hrst)
  | false =>
    cases hack : seg.header.flags.ack with
    | false =>
      have hdrop : seg.header.flags.syn = false ∨ seg.header.flags.fin = true := by
        rcases hnon_syn with h1 | h1 | h1 | h1
        · rw [hrst] at h1; cases h1
        · rw [hack] at h1; cases h1
        · exact Or.inl h1
        · exact Or.inr h1
      exact hfinish_none (Or.inr ⟨hrst, hack, hdrop⟩)
    | true =>
      have hlt_cap : s.owed_len.val < ((owedLaw laws).view s.owed).length := hnot_full ⟨hrst, hack⟩
      have hl_ok : listen mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg ends eff = ok (.Reset sg.ack, row1) :=
        (listen_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg ends eff).2.1
          (by by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hrst] at this; cases this)
          (hack_iff.mpr hack)
      have howed_len_ne : s0_ticked.owed_len ≠ Slice.len ((owedLaw laws).view s0_ticked.owed) := by
        intro heq; have hv := congrArg UScalar.val heq
        dsimp only [s0_ticked] at hv
        rw [Slice.len_val, hol0, ho0] at hv; omega
      let s0_row : Tcp M Bf Rn Rw Ow := { s0_ticked with rows := back2 (some row1), reports_owed := s0.reports_owed }
      obtain ⟨s2, howe, hs2_rows, hs2_key, hs2_turn, hs2_prep, hs2_built, hs2_rep, hs2_adv, hs2_dm, hs2_da,
          hs2_st, hs2_cap, -, hs2_some⟩ :=
        owe_with_ts_spec laws s0_row
          (by rw [ho0]; exact hRel.clock_inv.owed_cap_pos)
          (by rw [ho0]; exact hRel.clock_inv.owed_cap_ok)
          (by rw [ho0, hos0]; exact hRel.clock_inv.owed_start_lt)
          (by rw [ho0, hol0]; exact hlt_cap)
          ends (.Reset sg.ack) 0#u8 none seg_ts_present 0#u32 seg_ts_ecr
      have hs2_clk : s2.clock = eff := (owe_with_ts_clock howe).trans hclk0_eq
      have hs2_gen : s2.generation = s.generation :=
        (TcpLayerGeneration.owe_with_ts_generation howe).trans hgen0
      obtain ⟨hs2_len, hs2_old, item, hs2_new, hitem_ends, hitem_tos, hitem_hop, -, -, -, hitem_rep⟩ :=
        hs2_some (by simp)
      have hitem_mss : item.syn_mss = 0#u16 :=
        owe_with_ts_item_syn_mss laws (by rw [ho0]; exact hRel.clock_inv.owed_cap_pos)
          (by rw [ho0]; exact hRel.clock_inv.owed_cap_ok) (by rw [ho0, hos0]; exact hRel.clock_inv.owed_start_lt)
          (by rw [ho0, hol0]; exact hlt_cap) howe (by simp) hs2_new
      have hs2_ck : s2.cookies = s.cookies := by
        obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem howe; rw [h]; exact hck0
      have hs2_am : s2.cookie_ack_mtu = s.cookie_ack_mtu := by
        obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem howe; rw [h]; exact ham0
      have hs2_dev : s2.device_mtu = s.device_mtu := by
        obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem howe; rw [h]; exact hdev0
      have hgen : Tcp.take_general mem s0 net bytes syns ce eff = ok (.Row at_, s2) := by
        have hgo := (takeOut_quiet mem laws (sy := syns) (ce := ce) (wr := false) (present := seg_ts_present)
          (ecr := seg_ts_ecr) hclk0 hdec hsg hign_sg hmarks hfind0 htick_take quiet hmut2 notTimeWait hends
          (fun h0 => absurd h0 howed_len_ne) (fun h0 => absurd h0 howed_len_ne)).2
          (fun h0 => howed_len_ne h0.1) (.Reset sg.ack) row1 0#u8 none
          (harr_row_listen1 (.Reset sg.ack) row1 hl_ok)
          ⟨fun _ => ⟨rfl, rfl⟩, fun h0 => absurd hlis h0.2⟩
        have listenZero : TcpLayerTopCloseSpec.resetTimestampValue row1 = 0#u32 := by
          unfold TcpLayerTopCloseSpec.resetTimestampValue
          rw [show row1.incarnation.state = .Listen from hlis]
        exact hgo.2 s2 (fun h0 => by cases h0) (by rw [hrep_row1, listenZero]; exact howe)
      have harr := htake_arr (.Row at_) s2 (htk_eq _ _
        (TcpLayerCookieListenMtu.take_general_listen_mtu mem hclk0 hdec hsg hfind0 htick_take hrowT hlis
          free quiet quietM hgen))
      have hitem_pair : endsToPair item.ends = arr.pair := by
        rw [hitem_ends, hpair_eq]
        cases srcA with
        | V4 a =>
          cases dstA with
          | V4 b =>
            simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
            subst hnet_of; simp only [endsToPair, hen, hel, her, tcpToAddr]
          | V6 _ => simp [TcpEffect.network_of_eq] at hnet_of
        | V6 a =>
          cases dstA with
          | V4 _ => simp [TcpEffect.network_of_eq] at hnet_of
          | V6 b =>
            simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
            subst hnet_of; simp only [endsToPair, hen, hel, her, tcpToAddr]
      have hnet_arr : HostForm.network arr.pair = some (netSwap (netOf net)) := by
        rw [hpair_eq]; exact hnet_pair _ _
      obtain ⟨r_seg, bs, hrep_ok, hmatch, hsp, hdp, hsq, hak, hfl, -, -⟩ :=
        build_owed_reset_seg arr (netSwap (netOf net)) item hnet_arr hitem_pair hitem_tos hitem_hop
      have hrst_ok : TcpProtoSpec.RstFormOk arr.seg r_seg :=
        rstFormOk_of_listen_ack sg seg item r_seg (by rw [hseg_hdr, gack]) hack
          hitem_rep.1 hitem_rep.2.2 hsp hdp hsq hfl
      let s2_base : Tcp M Bf Rn Rw Ow := { s2 with rows := s.rows }
      let ev : CallsEv Msg := .listenOwe t nm arr r_seg bs
      let he : HostEv Msg := .listen t nm arr (some (r_seg, bs))
      obtain ⟨hRel_base, hAt, hOT⟩ := step_host_reply_owe
        (s' := s2_base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
        now eff ev he arr r_seg bs item hRel heff
        rfl (fun _ _ hc => by simp [he] at hc) rfl rfl (fun _ => rfl) (fun _ => rfl)
        (fun _ _ hc => by simp [ev] at hc)
        (fun cs hreads hrows => by
          obtain ⟨hd, hh⟩ := hdisp_listen cs hreads hrows
          exact ⟨hloc_eq, hacc, hrep_ok, w, hd, hh, ⟨hdisc_false, notGroup, hrst, Or.inl hack, hrst_ok⟩⟩)
        (fun _ _ _ hc => by simp [he] at hc)
        (by simp [ev, arr, CallsEv.below, tookBelow, answer, hbelow_eq])
        (by simp [ev, CallsEv.above, tookAbove, answer])
        (by simp [ev, CallsEv.up, ups, answer])
        (by simp [ev, CallsEv.down, downs, answer])
        rfl (hs2_key.trans hk0) (hs2_turn.trans ht0)
        (hs2_rep.trans hrep0) (hs2_adv.trans hadv0) (hs2_dm.trans hdm0)
        (hs2_da.trans hda0) hs2_clk (hs2_st.trans hos0)
        (by rw [hs2_cap, ho0]) (by rw [hs2_len, hol0]) hlt_cap
        (fun k hk => by
          have h1 := hs2_old k (by rw [hol0]; exact hk)
          rwa [ho0, hos0] at h1)
        (by rwa [ho0, hos0, hol0] at hs2_new)
        hmatch
      have hRel2 := hrel_replace_row1 s2 s2_base _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl hs2_clk hs2_clk
        (by rw [hs2_rows]; exact hcnt_b.trans hcnt0) rfl
        (fun j hne => by dsimp only [s2_base]; rw [hs2_rows, hrow_b j]; simp [hne, hne.symm, hrow0_eq j])
        (by rw [hs2_rows, hrow_b at_]; simp) hrow_at rfl rfl rfl rfl hRel_base
      exact ⟨.Done, s2, harr, trivial, Or.inl ⟨[ev], hRel2, hAt, hOT,
        (fun h => by cases h), (fun _ h => by cases h)⟩⟩

end TcpLayerCookieListenSplit
