import TcpLayerTopHandshakeListenSynTrace
import TcpLayerCalls
import TcpLayerTopTimersEmitRow
import TcpLayerDispatch
import TcpLayerTopHandshakeTickTrace
import TcpLayerTopHandshakeTakeRow
import TcpLayerTopHandshakeSynRecvToListen
import TcpLayerTopRecoverable
import TcpLayerTopDataRelOnTime
import TcpLayerTopCloseHelpers
import TcpLayerTopDataTake
import TcpLayerTopTimersTickFrame

/-! # Phase 1 (`Handshake`): `Listen + SYN → SynReceived` arrival proof components

Complete 2H proof for `arrive_transport_listen_syn`:
* `arrive_listen_syn_step`: unpacks `(tcpTakes mem).arrive` → `Tcp.take` / `take_with_ce` →
  `take_general` → `tick_row_for_take` → `arrive_row_with` → `listen` (`ts_offset` + `accept_syn`).
* `accept_syn_row_wf`: proves all `RowsInv.slot_wf`, `ColdMaskSound`, `NotBeforeInv`, and
  `DueInv` obligations for the post-`accept_syn` `.SynReceived` row `row'`.
* `accept_syn_rowMatchesInc_core`: proves full `RowMatchesInc` for `row'` and `inc'`.
* `arrive_listen_syn_host_and_ontime`: proves `Kept`, `ClockInv`, `HostQueueInv`, `HostReads`,
  `At`, and `OnTime` (via `TcpLayerTopRecoverable.recoverable_of_rel_at`).
* `arrive_transport_listen_syn`: complete `ArriveObl` for `Listen + SYN → SynReceived`.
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
open TcpLayerTopHandshakeConnOps
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeTrace
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeListenSynTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveListenSyn

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## Local helpers -/

private theorem has_ok (flags flag : U8) :
    ∃ b : Bool, arrive.has flags flag = ok b ∧
      (b = true ↔ (flags &&& flag) ≠ 0#u8) ∧
      (b = false ↔ (flags &&& flag) = 0#u8) := by
  unfold arrive.has
  simp only [lift, bind_ok]
  refine ⟨((flags &&& flag) != 0#u8), rfl, ?_, ?_⟩ <;> simp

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

private theorem runsInv_zero {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (lo hi : Nat)
    (hlen : r.len = 0#usize) :
    TcpLayerSackInv.RunsInv lw r lo hi := by
  refine ⟨by rw [hlen]; exact Nat.zero_le _, ?_, ?_⟩
  · simp [TcpLayerSackInv.boardOf, hlen, TcpProtoSpec.SackRecovery.Apart]
  · intro x hx; simp [TcpLayerSackInv.boardOf, hlen] at hx

def swapNet : fictionet_proto_tcp.segment.Network → fictionet_proto_tcp.segment.Network
  | .V4 s d => .V4 d s
  | .V6 s d => .V6 d s

private theorem lastCall_append_received {M α : Type} (tr : List (Entry M)) (rx : Rx) (more : RecvMore)
    (f : UserCall → Option α) :
    lastCall (tr ++ [.received rx more]) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons]

private theorem settings_snoc_received {M : Type} (cfg : EndpointConfig) (tr : List (Entry M))
    (rx : Rx) (more : RecvMore) :
    nagleOn cfg (tr ++ [.received rx more]) = nagleOn cfg tr ∧
    cubicOn (tr ++ [.received rx more]) = cubicOn tr ∧
    r2Now cfg (tr ++ [.received rx more]) = r2Now cfg tr ∧
    userTimeoutNow (tr ++ [.received rx more]) = userTimeoutNow tr ∧
    keepAliveNow cfg (tr ++ [.received rx more]) = keepAliveNow cfg tr ∧
    reportsOn cfg (tr ++ [.received rx more]) = reportsOn cfg tr ∧
    diffservNow cfg (tr ++ [.received rx more]) = diffservNow cfg tr ∧
    ttlNow cfg (tr ++ [.received rx more]) = ttlNow cfg tr ∧
    openedPassively (tr ++ [.received rx more]) = openedPassively tr := by
  have settings (defaults : Settings) := TcpLayerTopHandshakeTickTrace.settings_read_snoc_nonUser
    defaults tr (.received rx more) (fun _ _ h => nomatch h)
  exact ⟨by simp only [nagleOn, settingsNow, settings, lastCall_append_received],
    by simp only [cubicOn, settings, lastCall_append_received],
    by simp only [r2Now, settingsNow, settings, lastCall_append_received],
    by simp only [userTimeoutNow, settings, lastCall_append_received],
    by simp only [keepAliveNow, settingsNow, settings, lastCall_append_received],
    by simp only [reportsOn, settingsNow, settings, lastCall_append_received],
    by simp only [diffservNow, settingsNow, settings, lastCall_append_received],
    by simp only [ttlNow, settingsNow, settings, lastCall_append_received],
    by rw [openedPassively, openedPassively, lastCall_append_received]⟩

private theorem sendStream_nil_of_listenClean {M : Type} {bound : conn.Bound} {tr : List (Entry M)}
    (h : ∀ e ∈ tr, ListenEntryOk bound e) : sendStream tr = [] := by
  induction tr with
  | nil => rfl
  | cons e rest ih =>
    have he := h e List.mem_cons_self
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases e with
    | user _ c =>
      cases c <;> simp [ListenEntryOk, UserCall.isSetting] at he
      all_goals simpa [sendStream] using hr
    | refused _ c _ => simpa [sendStream] using hr
    | _ => simp [ListenEntryOk, UserCall.isSetting] at he

private theorem closeCall_false_of_listenClean {M : Type} {bound : conn.Bound} {tr : List (Entry M)}
    (h : ∀ e ∈ tr, ListenEntryOk bound e) : tr.any Entry.closeCall = false := by
  rw [List.any_eq_false]
  intro e he
  have hok := h e he
  cases e with
  | user _ c => cases c <;> simp [ListenEntryOk, Entry.closeCall, UserCall.isSetting] at hok ⊢
  | refused _ _ _ => simp [Entry.closeCall]
  | _ => simp [ListenEntryOk, UserCall.isSetting] at hok

private theorem sentNew_zero_of_listenClean {M : Type} {bound : conn.Bound} (a : Agreed) {tr : List (Entry M)}
    (h : ∀ e ∈ tr, ListenEntryOk bound e) (rx : Rx) (more : RecvMore) :
    sentNew a (tr ++ [.received rx more]) = 0 := by
  have haux : ∀ (acc : List (Entry M)) (rest : List (Entry M)),
      (∀ e ∈ rest, ListenEntryOk bound e ∨ e = .received rx more) →
      ((prefixesAux acc rest).map fun pe =>
        match pe.2 with
        | .sent x _ => newOctets a (proj pe.1) x.seg
        | _ => 0).sum = 0 := by
    intro acc rest hrest
    induction rest generalizing acc with
    | nil => rfl
    | cons e rs ih =>
      have he := hrest e List.mem_cons_self
      have hrs := ih (acc ++ [e]) (fun x hx => hrest x (List.mem_cons_of_mem _ hx))
      simp only [prefixesAux, List.map_cons, List.sum_cons]
      rcases he with hok | rfl
      · cases e with
        | user _ _ => simpa using hrs
        | refused _ _ _ => simpa using hrs
        | _ => simp [ListenEntryOk, UserCall.isSetting] at hok
      · simpa using hrs
  unfold sentNew prefixes
  exact haux [] (tr ++ [.received rx more]) (fun e he => by
    rcases List.mem_append.mp he with h1 | h2
    · exact Or.inl (h e h1)
    · exact Or.inr (List.mem_singleton.mp h2))

private theorem latest_append_eq_clock {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    (l : List (CallsEv Msg)) (ev : CallsEv Msg) (now : U64)
    (ht : ev.time = some ((tcpHostForm receiveBytes key).clock l now)) :
    (tcpHostForm receiveBytes key).latest (l ++ [ev]) =
      (tcpHostForm receiveBytes key).clock l now := by
  let r := tcpHostForm receiveBytes key
  have hlat_app : ∀ (a b : List (CallsEv Msg)), r.latest (a ++ b) = max (r.latest a) (r.latest b) := by
    intro a b
    induction a with
    | nil => simp [Rfc.latest]
    | cons x rest ih => simp only [List.cons_append, Rfc.latest, ih, Nat.max_assoc]
  rw [hlat_app]
  have hsing : r.latest [ev] = r.clock l now := by
    have ht_ev : r.time ev = some (r.clock l now) := ht
    simp only [Rfc.latest, ht_ev, Option.getD_some, Nat.max_zero]
  rw [hsing]
  show max (r.latest l) (max now.val (r.latest l)) = max now.val (r.latest l)
  omega

private theorem rtoAfter_listen_syn {M : Type} {bound : conn.Bound} (p : RtoProfile) (a : Agreed)
    {tr : List (Entry M)} (h : ∀ e ∈ tr, ListenEntryOk bound e) (rx : Rx) (more : RecvMore) :
    rtoAfter p a (tr ++ [.received rx more]) =
      { estimate := none, rto := p.initial, backoffs := 0, shortSyn := false } := by
  have haux : ∀ (st : RtoState) (acc rest : List (Entry M)),
      st.shortSyn = false →
      (∀ e ∈ rest, ListenEntryOk bound e ∨ e = .received rx more) →
      (prefixesAux acc rest).foldl (rtoStep p a) st = st := by
    intro st acc rest hshort hrest
    induction rest generalizing acc st with
    | nil => rfl
    | cons e rs ih =>
      have he := hrest e List.mem_cons_self
      have hrs := ih st (acc ++ [e]) hshort (fun x hx => hrest x (List.mem_cons_of_mem _ hx))
      simp only [prefixesAux, List.foldl_cons]
      have hstep : rtoStep p a st (acc, e) = st := by
        rcases he with hok | rfl
        · cases e with
          | user _ _ => simp [rtoStep, hshort]
          | refused _ _ _ => simp [rtoStep, hshort]
          | _ => simp [ListenEntryOk, UserCall.isSetting] at hok
        · simp [rtoStep, hshort]
      rw [hstep]; exact hrs
  unfold rtoAfter prefixes
  exact haux { estimate := none, rto := p.initial, backoffs := 0, shortSyn := false }
    [] (tr ++ [.received rx more]) rfl (fun e he => by
    rcases List.mem_append.mp he with h1 | h2
    · exact Or.inl (h e h1)
    · exact Or.inr (List.mem_singleton.mp h2))

/-- The actual accepted-SYN row writer installs the newly initialized
estimator for the listener's receive history. -/
theorem accept_syn_write_containment {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (rows : Rw) (at_ : Usize) (row row' : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ts_off : U32)
    (mss : Option U16) (ws : Option U8) (sack : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (mutation : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut rows at_ = ok (some row, back))
    (listening : row.state = .Listen)
    (accepted : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mss ws sack seg ends now = ok row')
    (agreed : Agreed) (tr : List (Entry Msg)) (rx : Rx) (more : RecvMore)
    (prefixOk : ∀ e ∈ tr, ListenEntryOk row.bound e) :
    let written := { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some written)) at_ = ok (some written) ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp written.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto agreed (tr ++ [.received rx more])).estimate := by
  obtain ⟨_, empty, _, _⟩ := accept_syn_with_estimator_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) row row' mss ws sack seg ends now listening accepted
  dsimp only
  obtain ⟨_, read⟩ := laws.rows.2.1 rows at_ row back mutation
    { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
  refine ⟨by simpa only [↓reduceIte] using read at_, ?_⟩
  rw [rtoAfter_listen_syn tcpEndpointConfig.rto agreed prefixOk rx more]
  change RttSpec.Precision.ContainsEstimate (RttProofs.tcp row'.rtt).estimate none
  simp only [RttProofs.tcp, empty, Option.map_none, RttSpec.Precision.ContainsEstimate]

#print axioms accept_syn_write_containment

private theorem urgentEndOffset_listen_syn {M : Type} {bound : conn.Bound}
    {tr : List (Entry M)} (h : ∀ e ∈ tr, ListenEntryOk bound e) (rx : Rx) (more : RecvMore) :
    urgentEndOffset (tr ++ [.received rx more]) = none := by
  have haux : ∀ (acc rest : List (Entry M)),
      (∀ e ∈ rest, ListenEntryOk bound e ∨ e = .received rx more) →
      (prefixesAux acc rest).foldl (fun u pe => match pe.2 with
        | .user _ (.send bs true _) => some (written pe.1 + bs.length)
        | _ => u) none = none := by
    intro acc rest hrest
    induction rest generalizing acc with
    | nil => rfl
    | cons e rs ih =>
      have he := hrest e List.mem_cons_self
      have hrs := ih (acc ++ [e]) (fun x hx => hrest x (List.mem_cons_of_mem _ hx))
      simp only [prefixesAux, List.foldl_cons]
      rcases he with hok | rfl
      · cases e with
        | user _ uc => cases uc <;> simp [ListenEntryOk, UserCall.isSetting] at hok <;> exact hrs
        | refused _ _ _ => exact hrs
        | _ => simp [ListenEntryOk, UserCall.isSetting] at hok
      · exact hrs
  unfold urgentEndOffset prefixes
  exact haux [] (tr ++ [.received rx more]) (fun e he => by
    rcases List.mem_append.mp he with h1 | h2
    · exact Or.inl (h e h1)
    · exact Or.inr (List.mem_singleton.mp h2))

/-! ## Part 1: Stepping `Tcp.arrive` for `Listen + SYN → SynReceived` -/

def ListenSynMssUsable {B E : Type} (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) : Prop :=
  decoded.options.mss.any (fun m => decide (m.val + 20 ≤
    synHdrSize (row.settings.offer_timestamps && decoded.options.timestamps.isSome))) = false

/-- `accept_syn` on a SYN whose MSS option is usable (above the Timestamps
allowance when both sides stamp, RFC 9293 section 3.7.1) agrees a positive
send MSS. -/
theorem accept_syn_send_mss_ne_zero {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (mss : Option U16) (window_scale : Option U8)
    (sack_permitted : fictionet_proto_tcp.segment.Permitted) (sg : arrive.Seg) (ends : conn.Ends)
    (now : U64)
    (h : user.Conn.accept_syn iR iM eR eM row mss window_scale sack_permitted sg ends now = ok row')
    (usable : mss.any (fun m => decide (m.val + 20 ≤
      synHdrSize (row.settings.offer_timestamps && sg.stamps.isSome))) = false) :
    row'.agreed.send_mss ≠ 0#u64 := by
  intro zero
  obtain ⟨m, decodedMss, small⟩ :=
    TcpLayerDispatch.accept_syn_zero iR iM eR eM row row' mss window_scale sack_permitted sg ends now h zero
  rw [decodedMss] at usable
  have rejected : m.val + 20 ≤ synHdrSize (row.settings.offer_timestamps && sg.stamps.isSome) := by
    rcases small with atZero | ⟨under, offer, stamp⟩
    · rw [atZero]
      cases stamps : row.settings.offer_timestamps && sg.stamps.isSome <;> decide
    · change row.settings.offer_timestamps = true at offer
      rw [offer, stamp]
      simpa [synHdrSize, fixedHeaderLen] using under
  simp [rejected] at usable

theorem arrive_listen_syn_step {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hrst : seg.header.flags.rst = false)
    (hack : seg.header.flags.ack = false)
    (hsyn : seg.header.flags.syn = true)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (usableMss : ListenSynMssUsable row decoded)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ∃ (eff : U64) (ts_off : U32) (s2 : Tcp M Bf Rn Rw Ow) (row' : conn.Conn Bf Rn)
      (sg : arrive.Seg) (ends : conn.Ends),
      eff.val = max s.clock.val now.val ∧
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s2) ∧
      arrive.seg_of decoded (Slice.len bytes) = ok sg ∧
      sg.seq = decoded.fields.sequence ∧
      sg.flags = decoded.fields.flags ∧
      sg.window = decoded.fields.window ∧
      sg.stamps = (decoded.options.timestamps.map fun t => (t.value, t.echo)) ∧
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      ends.local_port = decoded.fields.destination_port ∧
      ends.remote_port = decoded.fields.source_port ∧
      ends.network = swapNet net ∧
      ts_offset s.key ends = ok ts_off ∧
      user.Conn.accept_syn
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff = ok row' ∧
      s2.owed = s.owed ∧ s2.owed_start = s.owed_start ∧ s2.owed_len = s.owed_len ∧
      s2.key = s.key ∧ s2.turn = s.turn ∧ s2.reports_owed = s.reports_owed ∧
      s2.advice_owed = s.advice_owed ∧
      s2.deferred_mask = s.deferred_mask ∧ s2.deferred_at = s.deferred_at ∧
      s2.clock = eff ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows at_ =
        ok (some { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }) ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) := by
  have hnot_est : ∀ j rj,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some j) →
      SlotSome mem s j rj → rj.state ≠ .Established := by
    intro j rj hf hs
    rw [hfind] at hf; obtain rfl := Option.some.inj (ok_inj hf)
    obtain ⟨_, _, _, h1⟩ := hslot; obtain ⟨_, _, _, h2⟩ := hs
    obtain rfl := Option.some.inj (ok_inj (h1.symm.trans h2))
    rw [hlis]; intro hc; cases hc
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := take_eq_take_general_of_phase1 now net bytes syns ce
    decoded seg hRel hnot_est hrec_raw hseg_hdr
  obtain ⟨eff', hclk', heff, -, -⟩ := step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ho0, hos0, hol0, hk0, ht0, -, -, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq⟩ := heq0
  dsimp only [s1] at ho0 hos0 hol0 hk0 ht0 hrep0 hadv0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq
  have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, s0) := by
    unfold Tcp.step_clock; simp [hclk0_eq]
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, gseq, -, gfl, gwnd, -, -, -, gstamps⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  obtain ⟨ends, hends, hel, her, hen⟩ := ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨cs_w, -, hrows_w, hnb_w, -⟩ := hRel.witness
  obtain ⟨n_cnt, hcnt, -⟩ := hrows_w.count_ok
  have hrow_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hrow0 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0.rows at_ = ok (some row) := by
    rw [hrow0_eq at_]; exact hrow_at
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) := by
    obtain ⟨res, hres, hsome, -⟩ := find_for_spec laws.rows s n_cnt hcnt net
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
    obtain ⟨res0, hres0, hsome0, hnone0⟩ := find_for_spec laws.rows s0 n_cnt (hcnt0.trans hcnt) net
      decoded.fields.source_port decoded.fields.destination_port
    cases res0 with
    | none =>
      exfalso
      exact (hnone0 rfl at_ row ⟨n_cnt, hcnt0.trans hcnt, by
        obtain ⟨n1, hn1, hlt1, -⟩ := hslot; rw [hcnt] at hn1; obtain rfl := ok_inj hn1; exact hlt1, hrow0⟩).2 hml.1
    | some j =>
      obtain ⟨rj, hsj0, hmj⟩ := hsome0 j rfl
      have hsj : SlotSome mem s j rj := by
        obtain ⟨n2, hn2, hj_lt, hrj⟩ := hsj0
        rw [hcnt0] at hn2; rw [hrow0_eq j] at hrj
        exact ⟨n2, hn2, hj_lt, hrj⟩
      rcases hmj with hc | ⟨hlj, -⟩
      · exact False.elim (hml.2 j rj hsj hc)
      · by_cases hja : j = at_
        · subst hja; exact hres0
        · exfalso
          have hnov := hrows_w.unique_listen j at_ rj row hja hsj hslot hlj.1 hlis (hlj.2.1.trans hml.1.2.1.symm)
          have hbd1 := hlj.2.2; have hbd2 := hml.1.2.2
          cases hrb1 : rj.bound <;> cases hrb2 : row.bound <;> cases hnn : net <;>
            simp [hrb1, hrb2, hnn, bounds_overlap] at hbd1 hbd2 hnov
          all_goals (subst hbd1; simp [hbd2] at hnov)
  have hwk_far : row.timers.wake = seq.FAR := (hrows_w.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis |>.1
  have htw_at_far : row.incarnation.tw_at_far = false :=
    (hnb_w.time_wait_only at_ row hslot (by rw [hlis]; intro h; cases h)).2
  have hrow_now_le : row.now.val ≤ eff.val :=
    Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (by rw [heff]; exact Nat.le_max_left _ _)
  have hi_eq : (if eff > row.now then ok eff else ok row.now) = ok eff := by
    split
    · rfl
    · congr 1; apply UScalar.eq_of_val_eq; rename_i hng; change ¬ (row.now.val < eff.val) at hng; omega
  have hwk_rch : seq.reached row.timers.wake eff = ok false := by
    unfold seq.reached; rw [hwk_far]; simp
  let row1 : conn.Conn Bf Rn := { row with now := eff }
  obtain ⟨ts_off, hts_off, -⟩ := TcpLayerTopTimersEmitRow.ts_offset_spec s0.key ends
  obtain ⟨row', hacc_syn, hr'_st, -, -, -, -, -, -, -, -, -, -, hr'_rep, -⟩ :=
    accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row1 decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff
  let row_ts : conn.Conn Bf Rn := { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
  have hrst_iff : ((sg.flags &&& arrive.RST) != 0#u8) = true ↔ seg.header.flags.rst = true := by
    rw [flag_test_iff sg.flags arrive.RST 2 (by simp [arrive.RST]) (by omega), hseg_hdr, gfl]; rfl
  have hack_iff : ((sg.flags &&& arrive.ACK) != 0#u8) = true ↔ seg.header.flags.ack = true := by
    rw [flag_test_iff sg.flags arrive.ACK 4 (by simp [arrive.ACK]) (by omega), hseg_hdr, gfl]; rfl
  have hsyn_iff : ((sg.flags &&& arrive.SYN) != 0#u8) = true ↔ seg.header.flags.syn = true := by
    rw [flag_test_iff sg.flags arrive.SYN 1 (by simp [arrive.SYN]) (by omega), hseg_hdr, gfl]; rfl
  have stampsPresent : sg.stamps.isSome = decoded.options.timestamps.isSome := by
    rw [gstamps, Option.isSome_map]
  have usableStampMss : decoded.options.mss.any (fun m => decide (m.val + 20 ≤
      synHdrSize (row.settings.offer_timestamps && sg.stamps.isSome))) = false := by
    rw [stampsPresent]
    exact usableMss
  have nonzeroMss : row'.agreed.send_mss ≠ 0#u64 :=
    accept_syn_send_mss_ne_zero _ _ _ _ row1 row' _ _ _ sg ends eff hacc_syn
      usableStampMss
  have hl_ok : listen mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff = ok (.None, row_ts) := by
    have hsp := (listen_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff).2.2.1
      (by by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hrst] at this; cases this)
      (by by_contra hne; have := hack_iff.mp (by simp [hne]); rw [hack] at this; cases this)
      (hsyn_iff.mpr hsyn)
    rw [hsp, hts_off, bind_ok, hacc_syn, bind_ok]
    simp only [nonzeroMss, ↓reduceIte]
    rfl
  obtain ⟨o_mut, back, ho_mut, hmut⟩ := laws.rows.1 s0.rows at_
  rw [hrow0] at ho_mut; obtain rfl := ok_inj ho_mut
  obtain ⟨hcnt_b1, hrow_b1⟩ := laws.rows.2.1 s0.rows at_ row back hmut row1
  let s0_ticked : Tcp M Bf Rn Rw Ow := { s0 with rows := back (some row1) }
  obtain ⟨o_mut2, back2, ho_mut2, hmut2⟩ := laws.rows.1 s0_ticked.rows at_
  have ho_mut2_eq : o_mut2 = some row1 := by
    have h1 := hrow_b1 at_; simp only [↓reduceIte] at h1
    exact ok_inj (ho_mut2.symm.trans h1)
  subst ho_mut2_eq
  obtain ⟨hcnt_b2, hrow_b2⟩ := laws.rows.2.1 s0_ticked.rows at_ row1 back2 hmut2 row_ts
  have hrowTicked : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0_ticked.rows at_ =
      ok (some row1) := by
    dsimp only [s0_ticked]
    rw [hrow_b1 at_]
    simp
  have guardOpening : Tcp.listen_syn_would_owe_reset mem s0_ticked at_ sg decoded.options.mss =
      ok false := by
    rw [TcpLayerTier1.listen_syn_would_owe_reset_spec mem s0_ticked at_ row1 sg
      decoded.options.mss hrowTicked (show row1.incarnation.state = .Listen from hlis)]
    have guard := usableStampMss
    change decoded.options.mss.any (fun m => decide (m.val + 20 ≤
      synHdrSize (row1.settings.offer_timestamps && sg.stamps.isSome))) = false at guard
    rw [guard, Bool.and_false]
  have hrwor_false : Tcp.row_would_owe_reset mem s0_ticked at_ sg = ok false := by
    unfold Tcp.row_would_owe_reset
    rw [hrowTicked, bind_ok]; dsimp only
    obtain ⟨br, hbr, hbr_t, -⟩ := has_ok sg.flags arrive.RST
    rw [hbr, bind_ok]
    have hbf : br = false := by
      cases br with
      | false => rfl
      | true => have := hrst_iff.mp (by simp [hbr_t.mp rfl]); rw [hrst] at this; cases this
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, row1, hlis]
    obtain ⟨ba, hba, hba_t, -⟩ := has_ok sg.flags arrive.ACK
    rw [hba]
    cases ba with
    | false => rfl
    | true => exfalso; have := hack_iff.mp (by simp [hba_t.mp rfl]); rw [hack] at this; cases this
  have hrep_row_idem : (if row.reports.pending = true then ok true else ok s0.reports_owed) = ok s0.reports_owed := by
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      cases hro : s0.reports_owed with
      | true => rfl
      | false =>
        exfalso
        have := hRel.host_queue.reports_owed_sound (by rw [← hrep0, hro]) at_ row hslot
        rw [hp] at this; cases this
  have hadv_row_idem : row.retrans.negative_advice_owed = true → s0.advice_owed = true := by
    intro hna
    cases ha : s0.advice_owed with
    | true => rfl
    | false =>
      exfalso
      have := hRel.host_queue.advice_owed_sound (by rw [← hadv0, ha]) at_ row hslot
      rw [hna] at this; cases this
  have htick_take : Tcp.tick_row_for_take mem s0 at_ eff = ok (false, s0_ticked) := by
    have noWake : ¬ (row.timers.wake ≤ eff ∧ row.timers.wake < seq.FAR) := by
      rw [hwk_far]
      simp
    have noTimeWait : ¬ (eff = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
      rw [htw_at_far]
      simp
    have openRow : row.state ≠ .Closed := fun closed => by rw [hlis] at closed; cases closed
    have clock : (if eff > row.now then eff else row.now) = eff := by
      split
      · rfl
      · rename_i notLater
        simp only [notLater, ↓reduceIte, ok.injEq] at hi_eq
        exact hi_eq
    have reports : (row.reports.pending || s0.reports_owed) = s0.reports_owed := by
      cases pending : row.reports.pending
      · simp
      · have idem := hrep_row_idem
        rw [pending] at idem
        have owed : true = s0.reports_owed := ok_inj idem
        simp [← owed]
    have advice : (row.retrans.negative_advice_owed || s0.advice_owed) = s0.advice_owed := by
      cases pending : row.retrans.negative_advice_owed
      · simp
      · rw [hadv_row_idem pending]
        rfl
    rw [TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec
      mem s0 at_ eff row back hmut noWake noTimeWait openRow, clock, reports, advice]
  have harr_row1 :
      arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port ce eff =
        ok (.None, row_ts) := by
    unfold arrive_row_with
    have hng : ¬ (eff > row1.now) := by dsimp only [row1]; intro h; exact Nat.lt_irrefl _ h
    simp only [hng, ↓reduceIte, bind_ok]
    have hwk1 : seq.reached row1.timers.wake eff = ok false := hwk_rch
    rw [hwk1, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hr1_id : ({ row1 with now := row1.now } : conn.Conn Bf Rn) = row1 := rfl
    rw [hr1_id]
    have hr1_st : row1.incarnation.state = .Listen := hlis
    rw [hr1_st]
    have same : ({ row1 with incarnation.state := .Listen } : conn.Conn Bf Rn) = row1 := by
      rw [← hr1_st]
    simp only [hends, bind_ok, same, hl_ok]
  have hrep_idem : (if row_ts.reports.pending = true then ok true else ok s0.reports_owed) = ok s0.reports_owed := by
    change (if row'.reports.pending = true then ok true else ok s0.reports_owed) = ok s0.reports_owed
    rw [hr'_rep]; exact hrep_row_idem
  obtain ⟨tos_r, htos_r⟩ : ∃ tos_r : U8,
      conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row_ts 0#u64 0#u64 arrive.RST = ok tos_r := by
    unfold conn.Conn.tx_tos
    cases row_ts.agreed.ecn <;> simp [arrive.has, arrive.RST, arrive.SYN, arrive.ACK, lift]
  let s2 : Tcp M Bf Rn Rw Ow := { s0_ticked with rows := back2 (some row_ts), reports_owed := s0.reports_owed }
  have htake_ok : (if ce then Tcp.take_with_ce mem s net bytes syns true now
      else Tcp.take mem s net bytes syns now) = ok (.Row at_, s2) := by
    rw [htk_eq]
    obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
    have sameClock : ({ s0 with clock := eff } : Tcp M Bf Rn Rw Ow) = s0 := by
      rw [← hclk0_eq]
    have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row_ts tos_r row_ts.hop_limit := by
      have state : row_ts.incarnation.state = .SynReceived := hr'_st
      refine ⟨?_, fun _ => ⟨htos_r, rfl⟩⟩
      intro closed
      rw [state] at closed
      rcases closed with impossible | impossible <;> cases impossible
    have result := TcpLayerTopHandshakeTakeRow.take_general_listen_spec mem laws
      s0 net bytes syns ce eff eff decoded sg at_ s0_ticked row1 back2 ends false present echo
      (by rwa [sameClock]) hdec hsg (by rwa [gfl]) stamps
      (by rwa [sameClock]) (by rwa [sameClock]) hmut2 hlis hends
      (fun _ => hrwor_false) (fun _ => guardOpening)
    have reportsKeep : (row_ts.reports.pending || s0.reports_owed) = s0.reports_owed := by
      cases pending : row_ts.reports.pending with
      | false => rfl
      | true =>
        simp only [pending, ↓reduceIte] at hrep_idem
        exact (ok_inj hrep_idem)
    have taken := (result.2 (fun impossible => by cases impossible.2)
      .None row_ts tos_r row_ts.hop_limit harr_row1 marks).1 rfl
    simpa only [s2, s0_ticked, reportsKeep] using taken
  have harr := htake_arr (.Row at_) s2 htake_ok
  refine ⟨eff, ts_off, s2, row', sg, ends, heff, harr, hsg, gseq, gfl, gwnd, gstamps, hends, hel, her,
    (by cases net <;> exact hen), (by rwa [← hk0]), hacc_syn, ho0, hos0, hol0, hk0, ht0, hrep0, hadv0,
    hdm0, hda0, hclk0_eq, (hcnt_b2.trans hcnt_b1).trans hcnt0, ?_, ?_⟩
  · dsimp only [s2]
    rw [hrow_b2 at_]
    simp [row_ts]
  · intro j different
    dsimp only [s2]
    rw [hrow_b2 j, ite_eq_right different]
    dsimp only [s0_ticked]
    rw [hrow_b1 j, ite_eq_right different]
    exact hrow0_eq j

/-! ## Part 2: Per-row well-formedness & `NotBeforeInv` for `row'` -/

private abbrev AcceptedSynTimers {Bf Rn : Type} (row' : conn.Conn Bf Rn) : Prop :=
  row'.timers.retransmit = seq.FAR ∧
  row'.timers.persist = seq.FAR ∧
  row'.timers.time_wait = seq.FAR ∧
  row'.timers.ack = seq.FAR ∧
  row'.timers.idle = seq.FAR ∧
  row'.keep_alive_at = seq.FAR ∧
  row'.user_timeout_at = seq.FAR ∧
  row'.keep_alive_owed = conn.KeepAlive.No ∧
  row'.incarnation.tw_at_far = false ∧
  row'.reopen.from_tw = false ∧
  keepAliveDeadline row' = seq.FAR.val ∧
  userTimeoutDeadline row' = seq.FAR.val ∧
  1000 ≤ row'.rtt_config.minimum.val ∧
  row'.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } ∧
  row'.timers.wake.val =
    min row'.timers.retransmit.val
      (min row'.timers.ack.val
        (min row'.timers.time_wait.val
          (min row'.timers.persist.val row'.timers.idle.val)))

private theorem idle_off_of_settings (ka ut : U64) :
    (if (ka &&& ut) = seq.FAR then conn.Idle.Off else .On) = conn.Idle.Off ↔
      ka = seq.FAR ∧ ut = seq.FAR := by
  have bound (x : U64) : x.val ≤ seq.FAR.val := by
    have far : seq.FAR.val = 18446744073709551615 := by
      simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]
    have bound : x.val < 2 ^ 64 := x.hBounds
    omega
  by_cases masked : (ka &&& ut) = seq.FAR
  · have value := congrArg UScalar.val masked
    rw [UScalar.val_and] at value
    simp only [masked, ↓reduceIte, true_iff]
    exact ⟨UScalar.eq_of_val_eq (Nat.le_antisymm (bound _) (value ▸ Nat.and_le_left)),
      UScalar.eq_of_val_eq (Nat.le_antisymm (bound _) (value ▸ Nat.and_le_right))⟩
  · simp only [masked, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨keep, timeout⟩
    apply masked
    rw [keep, timeout]
    apply UScalar.eq_of_val_eq
    simp [UScalar.val_and]

theorem accept_syn_row_wf {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64}
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hacc : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } mss ws sack_perm sg ends eff = ok row') :
    ColdMaskSound row' ∧
    row'.state = .SynReceived ∧
    row'.generation = row.generation ∧
    row'.reset = .None ∧
    row'.reports = row.reports ∧
    row'.reports.close = .None ∧
    row'.owes = true ∧
    (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
    row'.retrans.negative_advice_owed = false ∧
    tcpShiftFor ((bufLaw laws).view row'.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val ∧
    row'.send.max.val ≤ textStart row' + row'.send_buffer.len.val +
      (match row'.send.fin with | .Sent at' => if row'.send.una.val ≤ at'.val then 1 else 0 | _ => 0) ∧
    RingWf (bufLaw laws) row'.recv_buffer ∧
    RingWf (bufLaw laws) row'.send_buffer ∧
    config.receive_bytes.val ≤ ((bufLaw laws).view row'.recv_buffer.storage).length ∧
    config.send_bytes.val ≤ ((bufLaw laws).view row'.send_buffer.storage).length ∧
    config.runs.val ≤ ((runsLaw laws).view row'.early.rows).length ∧
    config.runs.val ≤ ((runsLaw laws).view row'.sacked.rows).length ∧
    TcpLayerSackInv.SackBoardInv (runsLaw laws) row' ∧
    TcpLayerSackInv.RunsInv (runsLaw laws) row'.early row'.recv.next.val
      (min row'.recv.edge.val
        (row'.recv.next.val +
          (((bufLaw laws).view row'.recv_buffer.storage).length - row'.recv_buffer.len.val))) ∧
    row'.ack_delay_ms.val ≤ 200 ∧
    row'.challenge.count.val ≤ row'.settings.challenge_limit.val ∧
    (row'.keep_alive_ms = seq.FAR ∨
      (1 ≤ row'.keep_alive_ms.val ∧ row'.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
    (row'.user_timeout_ms = seq.FAR ∨
      (1 ≤ row'.user_timeout_ms.val ∧ row'.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
    (row'.idle = conn.Idle.Off ↔
      (row'.keep_alive_ms = seq.FAR ∧ row'.user_timeout_ms = seq.FAR)) ∧
    (seq.CYCLE.val ≤ row'.send.iss.val ∧
      row'.send.iss.val ≤ row'.send.una.val ∧
      row'.send.una.val ≤ row'.send.next.val ∧
      row'.send.next.val ≤ row'.send.max.val ∧
      row'.send.max.val < seq.LIMIT.val ∧
      row'.send.max.val - row'.send.una.val ≤ 1073741826 ∧
      row'.send.window.val ≤ 1073741824 ∧
      row'.send.max_window.val ≤ 1073725440 ∧
      row'.agreed.send_shift.val ≤ 14 ∧
      row'.agreed.receive_shift.val ≤ 14 ∧
      seq.CYCLE.val ≤ row'.recv.irs.val ∧
      row'.recv.irs.val ≤ row'.recv.next.val ∧
      row'.recv.next.val ≤ row'.recv.edge.val ∧
      row'.recv.edge.val - row'.recv.next.val ≤ 1073741824 ∧
      row'.recv.edge.val - row'.recv.next.val ≤ 65535 * 2 ^ row'.agreed.receive_shift.val ∧
      row'.recv.edge.val < seq.LIMIT.val - 1 ∧
      (RttProofs.config row'.rtt_config).Valid ∧
      (RttProofs.tcp row'.rtt).Bounded ∧
      1000 ≤ row'.rtt.rto.val ∧ row'.rtt.rto.val ≤ 60000 ∧
      row'.keep_alive_from.val ≤ row'.now.val ∧
      row'.retrans.una_since.val ≤ row'.now.val ∧
      row'.outstanding_since.val ≤ row'.now.val ∧
      row'.last_heard.val ≤ row'.now.val ∧
      TxChecksumAndMtuOk row' ∧
      CongestionWf row'.congestion row'.cc.cubic ∧
      (∀ at' : U64, row'.send.fin = conn.Fin.Sent at' →
        (row'.send.una.val ≤ at'.val → at'.val = textStart row' + row'.send_buffer.len.val) ∧
        (at'.val < row'.send.una.val → row'.send_buffer.len.val = 0)) ∧
      row'.recv.edge.val - row'.recv.next.val ≤
        ((bufLaw laws).view row'.recv_buffer.storage).length - row'.recv_buffer.len.val ∧
      (row'.retrans.probe_since = seq.FAR ∨ row'.retrans.probe_since.val ≤ row'.now.val)) ∧
    AcceptedSynTimers row' ∧
    row'.retrans.r2_syn_ms = 180000#u64 ∧
    row'.agreed.receive_shift.val =
      (match row'.agreed.scaling with
      | .On => tcpShiftFor config.receive_bytes.val
      | .Off => 0) := by
  obtain ⟨r1, hacc1, h1_st, h1_gen, -, -, h1_now, h1_owes, -, h1_tx, -, -, h1_rst, h1_rep,
      h1_iss, h1_una, h1_nxt, h1_max, -, h1_fin, h1_sbs, h1_sbst, h1_sbl,
      h1_irs, h1_rnxt, h1_red, h1_rbs, h1_rbst, h1_rbl, h1_er, h1_el, -, h1_sr, h1_sl, h1_ss, h1_rs,
      h1_tr, h1_tp, h1_ttw, h1_ta, h1_tw, h1_cd⟩ :=
    accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) { row with now := eff } mss ws sack_perm sg ends eff
  rw [hacc] at hacc1; obtain rfl := ok_inj hacc1
  obtain ⟨acceptedFacts, _, keepSettings, keepFar, _⟩ := accept_syn_with_estimator_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) { row with now := eff } row' mss ws sack_perm sg ends eff hlis hacc
  obtain ⟨hcms, hrtt_v, hrtt_b, hrto_lo, hrto_hi, hcg_wf, hmw, hwnd, hed_diff, hed_lim,
      hka_fr, huna_s, hout_s, hlh, hidle_f, hka_at, hut_at, hka_ow, hprb,
      -, hro_eq, -, hid_eq, had_eq, hka_eq, hut_eq, _, -, -, hch_eq, -,
      -, -, -, -, -, -, -, -, -, hrtt_min,
      hed_sh, hed_room, hps_far, hnega_f, -, -, -, hrcfg_eq,
      -, -, -, -, -, -, -, _, -, -, synR2Eq, receivedShift, -⟩ := acceptedFacts
  have hwf := hrows.slot_wf at_ row hslot
  have hcl_rep : row.reports.close = .None :=
    hrows.live_no_close_report at_ row hslot (by rw [hlis]; intro hc; cases hc)
  have hftw_f : row.reopen.from_tw = false := by
    by_contra hne
    have hftw_t : row.reopen.from_tw = true := by
      cases read : row.reopen.from_tw
      · exact (hne read).elim
      · rfl
    obtain ⟨-, inc0, hlast0, hrm0, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
    have h0 := hrows.reopen_saved_sync at_ row inc0 ⟨hslot, (by rw [hlis]; intro h; cases h), hlast0, hrm0⟩ hftw_t
    rw [hlis] at h0; cases h0.1
  have htw_at_f : row.incarnation.tw_at_far = false :=
    (hnb.time_wait_only at_ row hslot (by rw [hlis]; intro h; cases h)).2
  have idlePolicy : row'.idle = conn.Idle.Off ↔
      row'.keep_alive_ms = seq.FAR ∧ row'.user_timeout_ms = seq.FAR := by
    rw [hid_eq, hka_eq, hut_eq]
    exact idle_off_of_settings row.keep_alive_ms row.user_timeout_ms
  have keepReset : row'.reset = .None :=
    h1_rst.trans (hrows.live_no_reset at_ row hslot (by rw [hlis]; exact conn.State.noConfusion))
  have hring_r : RingWf (bufLaw laws) row'.recv_buffer :=
    ⟨by rw [h1_rbs]; exact hwf.1.1,
     by rw [h1_rbl]; exact Nat.zero_le _,
     ⟨fun hpos => by rw [h1_rbst]; exact hpos,
      fun _ => ⟨by rw [h1_rbst]; rfl, by rw [h1_rbl]; rfl⟩⟩⟩
  have hring_s : RingWf (bufLaw laws) row'.send_buffer :=
    ⟨by rw [h1_sbs]; exact hwf.2.1.1,
     by rw [h1_sbl]; exact Nat.zero_le _,
     ⟨fun hpos => by rw [h1_sbst]; exact hpos,
      fun _ => ⟨by rw [h1_sbst]; rfl, by rw [h1_sbl]; rfl⟩⟩⟩
  have hlim : seq.CYCLE.val < seq.LIMIT.val := by simp [seq.CYCLE, seq.LIMIT]
  have hkad : keepAliveDeadline row' = seq.FAR.val := by
    unfold keepAliveDeadline; simp [h1_st]
  have hutd : userTimeoutDeadline row' = seq.FAR.val := by
    unfold userTimeoutDeadline; simp [h1_st, h1_una, h1_max, hprb]
  refine ⟨hcms, h1_st, h1_gen, keepReset, h1_rep,
    by rw [h1_rep]; exact hcl_rep, h1_owes, h1_cd, hnega_f,
    by rw [h1_rbs]; exact hrows.rx_shift_eq at_ row hslot,
    by
      unfold textStart
      rw [h1_iss, h1_una, h1_max, h1_fin]
      exact (Nat.le_max_left _ _).trans (Nat.le_add_right _ _),
    hring_r, hring_s,
    by rw [h1_rbs]; exact hwf.2.2.1,
    by rw [h1_sbs]; exact hwf.2.2.2.1,
    by rw [h1_er]; exact hwf.2.2.2.2.1,
    by rw [h1_sr]; exact hwf.2.2.2.2.2.1,
    runsInv_zero (runsLaw laws) row'.sacked _ _ h1_sl,
    runsInv_zero (runsLaw laws) row'.early _ _ h1_el,
    by rw [had_eq]; exact hwf.2.2.2.2.2.2.2.2.1,
    by rw [hch_eq]; simp [conn.ChallengeLimit.DEFAULT],
    by rw [hka_eq]; exact hwf.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hut_eq]; exact hwf.2.2.2.2.2.2.2.2.2.2.2.1,
    idlePolicy,
    ⟨by rw [h1_iss], by rw [h1_iss, h1_una], by rw [h1_una, h1_nxt], by rw [h1_nxt, h1_max],
      by rw [h1_max]; exact hlim, by rw [h1_una, h1_max, Nat.sub_self]; exact Nat.zero_le _, hwnd, hmw, h1_ss, h1_rs,
      by rw [h1_irs]; exact Nat.le_add_right _ _,
      by rw [h1_irs, h1_rnxt]; exact Nat.le_succ _,
      h1_red, hed_diff, hed_sh, hed_lim, hrtt_v, hrtt_b, hrto_lo, hrto_hi,
      by rw [hka_fr, h1_now], by rw [huna_s, h1_now], by rw [hout_s, h1_now], by rw [hlh, h1_now],
      h1_tx, hcg_wf, (fun at' hf => by rw [h1_fin] at hf; cases hf), hed_room, Or.inl hps_far⟩,
    ⟨h1_tr, h1_tp, h1_ttw, h1_ta, hidle_f, hka_at, hut_at, hka_ow,
      keepFar.trans htw_at_f,
      by rw [hro_eq]; exact hftw_f,
      hkad, hutd, hrtt_min, hrcfg_eq, by rw [h1_tw, h1_tr, h1_ta, h1_ttw, h1_tp, hidle_f]⟩, ?_, ?_⟩
  · rw [synR2Eq]
    exact hrows.retrans_limits_wf at_ row hslot
  · rw [receivedShift, h1_rbs]
    rw [hrows.rx_shift_eq at_ row hslot]
    rfl

/-! ## Part 3: Full `RowMatchesInc` for `Listen + SYN → SynReceived` -/

/-- A listener's log (`ListenClean`: user calls and refusals only) records no
congestion reduction (`lastReductionOffset = none`), so the incarnation a SYN
creates from LISTEN starts with no reduction for its reduction marker to cover
(RFC 3168 section 6.1.2). -/
theorem lro_none_of_listenClean {M : Type} {bound : conn.Bound} (a : Agreed)
    {tr : List (Entry M)} (clean : ∀ e ∈ tr, ListenEntryOk bound e) :
    lastReductionOffset a tr = none := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton rest e ih =>
    have allowed := clean e (by simp)
    rw [TcpLayerTopInv.lro_snoc_other a rest e
      (by cases e <;> trivial)]
    exact ih (fun x hx => clean x (by simp [hx]))

theorem accept_syn_rowMatchesInc_core {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {nm : Nat}
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : TcpProtoSpec.Segment}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64}
    {arr : HostForm.Arriving} {t : Nat}
    (hrm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (hclean : ListenClean l nm row.bound inc)
    (hlis : row.state = .Listen)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hhel : ends.local_port = decoded.fields.destination_port)
    (hlisten_port : ends.local_port = row.ends.local_port)
    (hher : ends.remote_port = decoded.fields.source_port)
    (hhen : ends.network = swapNet net)
    (hsg_seq : sg.seq = decoded.fields.sequence)
    (hsg_flags : sg.flags = decoded.fields.flags)
    (hsg_stamps : sg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)))
    (hsg_window : sg.window = decoded.fields.window)
    (hacc : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff = ok row')
    (hinc_ok : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig)
    (hnot_reop : inc.start ≠ .reopened)
    (hstart : inc.start = .fresh ∨ inc.start = .listen)
    (ht_le : ∀ e ∈ entries inc.log, e.time ≤ t)
    (hloc_bound : ∀ a, boundToAddr row.bound = some a → (netSwap (netOf net)).localAddress = a)
    (harr_arr : arr.arrival.segment = seg ∧ arr.arrival.returnRoute = none)
    (harr_pair : arr.pair =
      ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hmss_oc : TcpProtoSpec.OptionChoice seg.mssValues (decoded.options.mss.map (·.val)))
    (hws_oc : TcpProtoSpec.OptionChoice seg.wsValues (decoded.options.window_scale.map (·.val)))
    (hts_oc : TcpProtoSpec.OptionChoice seg.tsValues
      (decoded.options.timestamps.map fun ts => (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)))
    (hsp_oc : TcpSegmentRfc.isYes decoded.options.sack_permitted = seg.hasSackPermitted)
    (hdisc_false : TcpProtoSpec.discardsSyn arr.arrival = false)
    (hloc_grp_false : (netSwap (netOf net)).localGroup = false)
    (hrst : seg.header.flags.rst = false)
    (hack : seg.header.flags.ack = false)
    (hsyn : seg.header.flags.syn = true)
    (ht_eff : t = eff.val) :
    let rx : Rx :=
      { t := t
        arrival := arr.arrival
        bytes := tcpOcts bytes.val
        d :=
          { action := .process
            verdict := .accept
            inWindow := true
            invalidate := false
            queued := []
            rttSampleTicks := none
            tsVal := decoded.options.timestamps.map (fun ts => UInt32.ofNat ts.value.val)
            rstEcho := none
            ceHonored := false
            rcvNxt := 0
            rcvWnd := 0 } }
    let more : RecvMore := { localAddress := tcpToAddr dstA, ipOptions := [] }
    let net' : TcpProtoSpec.Network := netSwap (netOf net)
    let agreed' : Agreed :=
      { sendMss := match decoded.options.mss with
          | none => defaultSendMss net'.version
          | some m => m.val
        rcvShift := row'.agreed.receive_shift.val
        sndShift := row'.agreed.send_shift.val
        tsOk := match row'.agreed.stamps with | .On => true | .Off => false
        pawsEnabled := true }
    let inc' : Inc Msg :=
      { inc with
        pair := arr.pair
        agreed := agreed'
        own := inc.own ++ [.entry (.received rx more)] }
    let he : HostEv Msg := .conn nm ⟨some arr.pair, none, .entry (.received rx more)⟩
    inc'.proto = [.received rx] ∧
    inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig ∧
    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) nm row' inc' := by
  intro rx more net' agreed' inc' he
  obtain ⟨r1, hacc1, h1_st, -, h1_ends, h1_bound, h1_now, -, -, -, h1_ack_ow, -, -, h1_rep,
      h1_iss, h1_una, h1_nxt, h1_max, -, h1_fin, -, -, h1_sbl,
      h1_irs, h1_rnxt, -, -, -, h1_rbl, -, h1_el, h1_rfin, -, -, -, -, h1_tr, -, -, h1_ta, -, -⟩ :=
    accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) { row with now := eff } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg ends eff
  rw [hacc] at hacc1; obtain rfl := ok_inj hacc1
  obtain ⟨-, -, -, -, -, -, -, -, h2_edge, -, h2_kaf, -, -, h2_lh, -, -, -, -, h2_prb,
      h2_op, -, h2_nag, -, -, h2_ka, h2_ut, h2_r2, h2_tos, h2_hop, -, h2_alg,
      h2_ece, h2_cwr, h2_th, h2_red, h2_karn, h2_urg, h2_las, h2_smss, h2_stamps, -,
      -, -, -, -, h2_pa, h2_hraw, h2_unack, -, h2_rto, h2_sst, h2_tsb, h2_tsba, h2_urga,
      h2_rurg, h2_scaling, h2_r1, h2_rmss, h2_ecn_flags, -, -, h2_sack⟩ :=
    accept_syn_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) { row with now := eff } row' decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg ends eff hlis hacc
  obtain ⟨hproto0, hno_addr, hent_ok, -⟩ := hclean
  have hlog' : entries inc'.log = entries inc.log ++ [.received rx more] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received rx more)])) = _
    rw [← List.append_assoc, entries_append_ev]; rfl
  have hproto' : inc'.proto = [.received rx] := by
    show proj (entries inc'.log) = _
    rw [hlog', proj_append_entry]
    have h0 : proj (entries inc.log) = [] := hproto0
    rw [h0, List.nil_append]; rfl
  have hnet_arr : HostForm.network arr.pair = some net' := by
    rw [harr_pair]
    cases srcA with
    | V4 a =>
      cases dstA with
      | V4 b =>
        simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
        subst hnet_of; simp [HostForm.network, net', netSwap, netOf, tcpToAddr]
      | V6 _ => simp [network_of] at hnet_of
    | V6 a =>
      cases dstA with
      | V4 _ => simp [network_of] at hnet_of
      | V6 b =>
        simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
        subst hnet_of; simp [HostForm.network, net', netSwap, netOf, tcpToAddr]
  have hmore_loc : more.localAddress = net'.localAddress := by
    cases srcA with
    | V4 a =>
      cases dstA with
      | V4 b =>
        simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
        subst hnet_of; rfl
      | V6 _ => simp [network_of] at hnet_of
    | V6 a =>
      cases dstA with
      | V4 _ => simp [network_of] at hnet_of
      | V6 b =>
        simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
        subst hnet_of; rfl
  have hreop_f : inc.start.isReopened = false := by
    rcases hstart with fresh | listen
    · rw [fresh]
      rfl
    · rw [listen]
      rfl
  have hreop_f' : inc'.start.isReopened = false := hreop_f
  have hrec_sw : Received net' (tcpOcts bytes.val) (.accept seg) :=
    received_swap (netOf net) (tcpOcts bytes.val) (.accept seg) hrec_raw
  have hseg_syn : seg.isSyn = true := by simp [Segment.isSyn, hsyn, hrst]
  have hmss : SendMss net'.version seg agreed'.sendMss := by
    have h0 := sendMss_of_decode net'.version seg decoded.options.mss hseg_syn hmss_oc
    dsimp only [agreed']
    revert h0 hmss_oc
    cases decoded.options.mss <;> intro _ h0 <;> exact h0
  have hts_opt : OptionChoice (seg.tsValues.map Prod.fst) rx.d.tsVal :=
    optionChoice_tsVal_of_decode seg decoded.options.timestamps hts_oc
  obtain ⟨net_old, -, hok_old, htr_old⟩ := hinc_ok
  have notReopened : inc.start.isReopened = false := by
    rcases hstart with hs | hs <;> rw [hs] <;> rfl
  rw [notReopened] at htr_old
  have hlis_tr : listening (entries inc.log) = true := (hrm.listen_sync hlis).2.1
  obtain ⟨htr', hnop'⟩ := endpointTraceUntimed_and_noPending_snoc_listen_syn
    config.receive_bytes key net_old net' inc.agreed agreed' row.bound (entries inc.log) rx more
    htr_old hproto0 hlis_tr hent_ok ht_le hloc_bound hmore_loc harr_arr.2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hsyn)
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hrst)
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hack)
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hrec_sw) hdisc_false hloc_grp_false
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hmss)
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hts_opt)
    (by constructor <;> intro throttled <;> cases throttled)
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net', hnet_arr, ?_, ?_⟩
    · intro e he0
      rcases List.mem_append.mp he0 with h1 | h2
      · have hna := (hno_addr e h1).1
        have hok1 := hok_old e h1
        cases e with
        | entry x => cases x <;> first | exact trivial | exact hok1
        | dropped _ _ _ => simp [Ev.addressed] at hna
        | reset _ _ _ => simp [Ev.addressed] at hna
      · rw [List.mem_singleton] at h2; subst h2; trivial
    · rw [hlog', hreop_f']; exact htr'
  have hseg_data_lt : seg.data.length < 65536 := by
    have hmax := hrec_raw.2.1
    have hmax_le : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
      cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
    have hp := hrec_raw.2.2.2.2.2.2.1
    rw [hp]
    simp [TcpProtoSpec.payload, List.length_drop]
    omega
  have hrs' := receiveState_listen_syn agreed' rx rfl rfl rfl
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hsyn)
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hrst)
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hack)
    (by simpa [rx, Rx.seg, harr_arr.1] using hseg_data_lt)
  have hpair_ends : endsToPair row'.ends = inc'.pair := by
    dsimp only [inc']
    rw [h1_ends, harr_pair]
    show endsToPair ends = _
    cases srcA with
    | V4 a =>
      cases dstA with
      | V4 b =>
        simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
        subst hnet_of; simp [endsToPair, hhen, hhel, hher, tcpToAddr, swapNet]
      | V6 _ => simp [network_of] at hnet_of
    | V6 a =>
      cases dstA with
      | V4 _ => simp [network_of] at hnet_of
      | V6 b =>
        simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
        subst hnet_of; simp [endsToPair, hhen, hhel, hher, tcpToAddr, swapNet]
  have hopen_any : (entries inc.log).any Entry.openCall = true := by
    have h1 := hlis_tr
    unfold listening lastCall at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨tail, htail⟩ := List.head?_eq_some_iff.mp h1.1.1.1
    have hmem_fm := htail ▸ (List.mem_cons_self (a := true) (l := tail))
    obtain ⟨e, he_mem, he_f⟩ := List.mem_filterMap.mp hmem_fm
    rw [List.any_eq_true]
    refine ⟨e, List.mem_reverse.mp he_mem, ?_⟩
    cases e with
    | user _ c => cases c <;> simp [Entry.openCall] at he_f ⊢
    | _ => simp at he_f
  have hop_pass : openedPassively (entries inc.log) = true := by
    have h1 := hlis_tr
    unfold listening at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    unfold openedPassively; rw [h1.1.1.1]; rfl
  have hr_opened : row.opened = conn.Opened.Passive := by
    have h0 := hrm.settings_sync.2.2.2.2.2.2.2.2.2
    rw [hop_pass] at h0
    cases ho : row.opened with
    | Passive => rfl
    | Active => rw [ho] at h0; cases h0
  have hset_snoc := settings_snoc_received tcpEndpointConfig (entries inc.log) rx more
  obtain ⟨oldNagle, oldCubic, oldR2, oldTimeout, oldKeepOn, oldKeepMs, oldReports, oldClass, oldHop, oldOpened⟩ :=
    hrm.settings_sync
  have readback :=
    accept_syn_with_estimator_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) { row with now := eff } row'
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff hlis hacc
  have keepSettings : row'.settings = row.settings := readback.2.2.1
  have marker : row'.recv_cold.early_fin = seq.FAR := readback.2.2.2.2.1
  have epoch : row'.cc.cubic.epoch_active = false := readback.2.2.2.2.2.2.2
  clear readback
  have hss_nil : sendStream (entries inc'.log) = [] := by
    rw [hlog']
    simp only [sendStream, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      List.flatten_append, List.flatten_nil, List.append_nil]
    exact sendStream_nil_of_listenClean hent_ok
  have hrs_nil : receivedStream (entries inc'.log) = [] := by
    rw [hlog']
    simp only [receivedStream, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      List.flatten_append, List.flatten_nil, List.append_nil]
    exact receivedStream_nil_of_listenClean hent_ok
  have initialSend : sndState agreed' [.received rx] = SndState.init := by
    simp only [sndState, withPrefix, withPrefixAux, List.foldl_cons, List.foldl_nil,
      sndStep, SndState.init, Option.isSome, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
  have hest_f : established agreed' [.received rx] = false := by
    rw [established, initialSend]
    exact Bool.and_false _
  have hrcvd0 : rcvdData agreed' [.received rx] = 0 := by
    unfold rcvdData
    have htaken : rx.taken = true := rfl
    have hest : established agreed' [.received rx] = false := hest_f
    have hrs0 : receiveState agreed' [] = none := rfl
    simp [withPrefix, withPrefixAux, receiveArrival, htaken, hest, hrs0, hrs']
  have hrnxt_u32 : UInt32.ofNat row'.recv.next.val = rx.seg.header.seq + 1 := by
    dsimp only [rx, Rx.seg]
    rw [h1_rnxt, harr_arr.1, hseg_hdr, hsg_seq]
    apply UInt32.toNat.inj
    have hcyc : seq.CYCLE.val = 4294967296 := by simp [seq.CYCLE]
    have hsq_lt : decoded.fields.sequence.val < 4294967296 := decoded.fields.sequence.hBounds
    have h1 : (UInt32.ofNat decoded.fields.sequence.val).toNat = decoded.fields.sequence.val :=
      UInt32.toNat_ofNat_of_lt' hsq_lt
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat, h1, hcyc]
    change (4294967296 + decoded.fields.sequence.val + 1) % 4294967296 =
      (decoded.fields.sequence.val + 1 % 4294967296) % 4294967296
    omega
  have hirs_u32 : rx.seg.header.seq = UInt32.ofNat row'.recv.irs.val := by
    dsimp only [rx, Rx.seg]
    rw [h1_irs, harr_arr.1, hseg_hdr, hsg_seq]
    apply UInt32.toNat.inj
    have hcyc : seq.CYCLE.val = 4294967296 := by simp [seq.CYCLE]
    have hsq_lt : decoded.fields.sequence.val < 4294967296 := decoded.fields.sequence.hBounds
    simp only [UInt32.toNat_ofNat', hcyc]
    omega
  have hws_iff : decoded.options.window_scale.isSome = true ↔ !seg.wsValues.isEmpty = true := by
    cases hwo : decoded.options.window_scale with
    | none =>
      rw [hwo] at hws_oc
      cases hvs : seg.wsValues with
      | nil => simp
      | cons _ _ => rw [hvs] at hws_oc; simp [OptionChoice] at hws_oc
    | some w =>
      rw [hwo] at hws_oc
      cases hvs : seg.wsValues with
      | nil => rw [hvs] at hws_oc; simp [OptionChoice] at hws_oc
      | cons _ _ => simp
  have hbytes0 : ∀ t0, bytesSent [.received rx] t0 = 0 := fun _ => rfl
  have replies : owedReplies agreed' [.received rx] = [.synAck] := by rfl
  have noAcks : sentAcks agreed' [.received rx] = [] := by rfl
  have carriedEq : listenCarried agreed' (inc.log ++ [.entry (.received rx more)]) = inc.log := by
    rw [TcpLayerTopHandshakeSynRecvToListen.listenCarried_snoc_rx]
    · exact listenCarried_of_empty_protocol agreed' inc.log hproto0
    · have protocol : proj (entries (inc.log ++ [.entry (.received rx more)])) =
          [.received rx] := by
        rw [← show inc'.log = inc.log ++ [.entry (.received rx more)] from
          (List.append_assoc inc.carried inc.own [.entry (.received rx more)]).symm]
        exact hproto'
      rw [protocol]
      simp [phase, hest_f, peerSyn, ourSyns, rxs, txs, Event.rx?, Event.tx?,
        rx, Rx.taken, Rx.seg, Segment.isSyn, harr_arr.1, hsyn, hrst]
      split <;> intro impossible <;> cases impossible
  have peerSyns_single : peerSyns [.received rx] = [seg] := by
    simp [peerSyns, withPrefix, withPrefixAux, rxs, Event.rx?, rx, Rx.seg,
      Segment.isInitialSyn, Segment.isSynAck, Segment.isSyn, harr_arr.1, hsyn, hrst, hack]
  refine ⟨hproto', hinc'_ok, ?_⟩
  exact
    { in_names := by
        rw [toHostLog_append, TcpLayerTopHandshakeHostLog.names_append]
        exact List.mem_append_left _ hrm.in_names
      not_ended := by rw [hproto']; rfl
      not_awaiting_rst := by rw [hproto']; simp [awaitingRstClose, lastRxTx, rx, Rx.seg, harr_arr.1, hrst]
      not_pending_abort := by rw [hproto']; rfl
      no_abort_call := by rw [hlog', List.any_append, hrm.no_abort_call]; rfl
      no_owed_rst := fun reset impossible => by
        rw [hproto', replies] at impossible
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at impossible
      no_pending_obl := by rw [hlog', hreop_f']; exact hnop'
      sent_le_now := fun time _ => by rw [hproto', hbytes0, hbytes0]
      pair_eq := fun _ => hpair_ends
      phase_eq := by
        dsimp only [inc']
        rw [hproto', rowPhase, h1_st]
        simp [phase, established, sndState, withPrefix, withPrefixAux, sndStep, SndState.init,
          peerSyn, ourSyns, ourFinSeq, rxs, txs, Event.rx?, Event.tx?, rx, Rx.taken, Rx.seg,
          Segment.isSyn, harr_arr.1, hsyn, hrst]
      listening_eq := by
        rw [h1_st, hlog']
        unfold listening
        have hp_eq : proj (entries inc.log ++ [.received rx more]) = [.received rx] := by
          rw [← hlog']; exact hproto'
        rw [hp_eq]
        simp [peerSyn, rxs, Event.rx?, rx, Rx.taken, Rx.seg, Segment.isSyn, harr_arr.1, hsyn, hrst]
      listen_sync := fun h => by rw [h1_st] at h; cases h
      syn_sent_syns := fun h => by rw [h1_st] at h; cases h
      syn_recv_passive := fun _ => by
        rw [hproto', h2_op, hr_opened]
        have synFlag : rx.seg.isSyn = true := by
          simpa only [rx, Rx.seg, harr_arr.1, Segment.isSyn] using hsyn
        have firstPeer : peerSyn [Event.received rx] = some rx := by
          change [rx].find? (fun x => x.seg.isSyn && x.d.action == .process) = some rx
          simp [List.find?_cons, synFlag, show rx.d.action = .process from rfl]
        rw [passiveOpen, firstPeer]
        exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
      syn_recv_reopened := fun _ reopened => False.elim (hnot_reop reopened)
      syn_recv_crossing_offer := fun _ _ hpo => by
        rw [hproto'] at hpo
        simp [passiveOpen, ourSyns, txs, Event.tx?] at hpo
      syn_recv_not_resumed := fun _ => by
        rcases hstart with fresh | listen
        · change inc.start.isResumed = false
          rw [fresh]
          rfl
        · change inc.start.isResumed = false
          rw [listen]
          rfl
      syn_recv_listen_carried := fun _ _ _ => by
        have incarnationLog : inc'.log = inc.log ++ [.entry (.received rx more)] := by
          exact (List.append_assoc inc.carried inc.own [.entry (.received rx more)]).symm
        have incarnationAgreed : inc'.agreed = agreed' := rfl
        rw [incarnationAgreed, incarnationLog, carriedEq]
        have listened := hrm.listen_sync hlis
        refine ⟨hnot_reop, listened.1, listened.2.1, hproto0, ?_, ?_, ?_⟩
        · rw [toHostLog_append]
          change awaitsAt nm (toHostLog l ++ [he]) = _
          rw [awaitsAt_snoc_non_open nm (toHostLog l) ⟨some arr.pair, none, .entry (.received rx more)⟩ rfl]
          rw [h1_bound, h1_ends, hlisten_port]
          exact listened.2.2.2.1
        · intro entry member
          rw [h1_bound]
          exact listened.2.2.2.2.1 entry member
        · intro Secret cfgOf secret network agreed timestamps valid localBound
          exact endpointTraceUntimed_and_noPending_of_listen_prefix
            (tcpLocalConfigOf config.receive_bytes) key cfgOf secret net_old network
            inc.agreed agreed tcpEndpointConfig row.bound (entries inc.log)
            htr_old hproto0 hent_ok valid timestamps
            (fun address bound => localBound address (by rwa [h1_bound]))
      agreed_scaling_sync := fun _ _ => by
        rw [hproto', peerSyns_single, h2_scaling, hws_iff]
        simp
      agreed_sack_sync := fun _ _ _ => by
        have hrx_seg : rx.seg = seg := harr_arr.1
        have hps : peerSyn inc'.proto = some rx := by
          rw [hproto']
          have hsyn_rx : rx.seg.isSyn = true := by
            rw [hrx_seg]; exact hsyn
          simp [peerSyn, rxs, Event.rx?, List.find?_cons, hsyn_rx, rx]
        have hos : ourSyns inc'.proto = [] := by
          rw [hproto']; rfl
        rw [hps, hos]
        refine ⟨?_, fun _ hne => absurd rfl hne⟩
        rw [h2_sack]
        show _ ↔ rx.seg.hasSackPermitted = true
        rw [hrx_seg, ← hsp_oc]
        cases decoded.options.sack_permitted <;> simp [TcpSegmentRfc.isYes]
      repair_sack_sync := fun _ =>
        (accept_syn_retrans_and_repair _ _ _ _ (bufLaw laws) { row with now := eff } row'
          decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg ends eff hlis hacc).2.2
      live_sync := fun _ =>
        ⟨by
          rw [hlog', hreop_f']
          unfold connectionLive
          have hp_eq : proj (entries inc.log ++ [.received rx more]) = [.received rx] := by
            rw [← hlog']; exact hproto'
          rw [hp_eq, List.any_append, hopen_any]; rfl,
         fun h => by rw [h1_st] at h; cases h⟩
      state_sync := fun _ => by
        dsimp only [inc']
        rw [hproto', h1_st]
        exact ⟨by simp [timeWait, activeClose, ourFinSeq, withPrefix, withPrefixAux, txs, Event.tx?],
               by simp [closing, activeClose, ourFinSeq, withPrefix, withPrefixAux, txs, Event.tx?],
               by simp [lastAck, activeClose, ourFinSeq, withPrefix, withPrefixAux, txs, Event.tx?],
               by simp [ourFinAcked, ourFinSeq, txs, Event.tx?]⟩
      fin_called_iff := fun _ => by
        rw [h1_fin, hlog', List.any_append, closeCall_false_of_listenClean hent_ok]
        simp [Entry.closeCall]
      fin_in_closing := fun h => by
        rw [h1_st] at h; rcases h with h | h | h | h | h <;> cases h
      fin_sent_iff := fun _ => by
        constructor
        · intro at' hf
          rw [h1_fin] at hf
          cases hf
        · intro _
          rw [hproto']
          rfl
      snd_sync := fun _ hlt => by rw [h1_iss, h1_max] at hlt; omega
      unsent_syn_no_syns := fun _ _ => by
        have hrx_seg : rx.seg = seg := harr_arr.1
        have hsyn_rx : rx.seg.isSyn = true := by rw [hrx_seg]; exact hsyn
        have hps : peerSyn inc'.proto = some rx := by
          rw [hproto']
          simp [peerSyn, rxs, Event.rx?, List.find?_cons, hsyn_rx, rx]
        have hsend_sync := accept_syn_send_sync mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) { row with now := eff } row'
          decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff hacc
        rw [hps]
        refine ⟨by rw [hproto']; rfl, ?_, ?_⟩
        · show row'.send.max_window.val = peerWindow rx.seg 0
          rw [hsend_sync.1, hsg_window]
          unfold peerWindow
          simp only [hsyn_rx, ↓reduceIte]
          rw [hrx_seg, hseg_hdr]
          exact (UInt16.toNat_ofNat_of_lt' (by simpa using decoded.fields.window.hBounds)).symm
        · -- a passive open: WL1 = IRS, WL2 = ISS (`accept_syn_send_sync`), the SYN's
          -- sequence number is IRS
          intro p hp _
          obtain rfl := Option.some.inj hp
          refine ⟨hsend_sync.2.1, ?_, hirs_u32⟩
          rw [hsend_sync.2.2]
          unfold initialWl2
          rfl
      rcv_sync := fun _ _ => by
        refine ⟨{ next := rx.seg.header.seq + 1, queued := [], fin := none, finDone := false },
          ?_, hrnxt_u32.symm, h1_rfin.symm, (fun _ => (keptPeerFin_fresh row' marker).symm),
          ?_, ?_, ?_, ?_⟩
        · rw [hproto']
          exact hrs'
        · rw [hproto', h1_rfin]
          unfold peerFinSeq
          rw [hrs']
          rfl
        · intro window member
          rw [hproto', noAcks] at member
          cases member
        · intro window member
          rw [hproto', noAcks] at member
          cases member
        · intro position member
          cases member
      rx_ack_window_sync := fun _ => by
        rw [hproto', h2_hraw]
        simp [rxs, Event.rx?, rx, Rx.seg, harr_arr.1, hack]
      rx_urgent_sync := fun _ _ _ => by
        dsimp only [inc']
        rw [hproto']
        have hru : rcvUpOffset agreed' [.received rx] = none := by
          simp [rcvUpOffset, withPrefix, withPrefixAux,
            phase_ne_synchronized_of_no_fin hest_f rfl]
        rw [hru]
        exact ⟨fun _ => ⟨h2_urg, by rw [h2_rurg, h1_rnxt, h1_irs]⟩,
          fun _ h => by cases h⟩
      agreed_sync := fun _ _ =>
        ⟨by
          rw [h1_ends, hhen]
          dsimp only [inc', agreed']
          rw [hhen] at h2_smss
          revert h2_smss hacc
          cases decoded.options.mss <;> intro _ h2
          · cases net <;> (simp only [net', netSwap, netOf, defaultSendMss, swapNet, TcpProtoSpec.Network.version] at h2 ⊢; cases hst : row'.agreed.stamps <;> simp only [hst] at h2 ⊢ <;> omega)
          · exact h2,
         rfl, rfl, rfl, rfl,
         fun hest => by dsimp only [inc'] at hest; rw [hproto', hest_f] at hest; cases hest⟩
      our_syns_ws := fun _ s1 hs1 => by rw [hproto'] at hs1; simp [ourSyns, txs, Event.tx?] at hs1
      crossing_offers := fun _ _ hcr => by
        rw [hproto'] at hcr
        simp [crossingSyns, ourSyns, txs, Event.tx?] at hcr
      ts_sync := fun _ hst_on => by
        obtain ⟨v, e_ts, hsg_st, hts_r, hts_at⟩ := h2_stamps hst_on
        have hts_opt_v : decoded.options.timestamps.map (fun ts => UInt32.ofNat ts.value.val) = some (UInt32.ofNat v.val) := by
          rw [hsg_stamps] at hsg_st
          cases hdo : decoded.options.timestamps with
          | none => rw [hdo] at hsg_st; cases hsg_st
          | some ts =>
            rw [hdo] at hsg_st
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsg_st
            simp [hsg_st.1]
        have hts_eq : tsState agreed' [.received rx] = some
            { st := { tsRecent := UInt32.ofNat v.val, tsRecentValid := true, lastAckSent := rx.seg.header.seq + 1 },
              lastSegmentMs := t, lastRecordMs := t } := by
          simp [tsState, withPrefix, withPrefixAux, tsStep, rxEffect, peerSyn, rxs, Event.rx?,
            tsInitFrom, rx, Rx.seg, Segment.isSyn, harr_arr.1, hsyn, hrst, hts_opt_v]
        refine ⟨fun _ => by dsimp only [inc']; rw [hproto', hts_eq]; rfl,
          by rw [h2_tsb]; decide,
          by rw [h2_tsba]; exact Nat.zero_le _,
          fun t0 => by rw [hproto', hbytes0]; split <;> simp [hbytes0],
          by rw [hproto', hbytes0]; split <;> simp [hbytes0],
          fun t0 _ => by rw [hproto', hbytes0]; split <;> simp [hbytes0],
          fun tc htc => by
            dsimp only [inc'] at htc; rw [hproto', hts_eq, Option.some.injEq] at htc; subst htc
            exact ⟨by rw [hts_r], by rw [h2_las, hrnxt_u32], by rw [hts_at, ht_eff],
              (fun h => by cases h), by rw [h2_las], by rw [h2_las]; exact h2_edge⟩⟩
      settings_sync := by
        obtain ⟨newNagle, newCubic, newR2, newTimeout, newKeep, newReports, newClass, newHop, newOpened⟩ := hset_snoc
        refine ⟨by rw [hlog', newNagle, h2_nag]; exact oldNagle,
          by rw [hlog', newCubic, h2_alg]; exact oldCubic,
          by rw [hlog', newR2, h2_r2]; exact oldR2,
          by rw [hlog', newTimeout, h2_ut]; exact oldTimeout,
          by rw [hlog', newKeep, h2_ka]; exact oldKeepOn,
          fun h => by rw [hlog', newKeep, h2_ka]; exact oldKeepMs (by rwa [← h2_ka]),
          by rw [hlog', newReports, keepSettings]; exact oldReports,
          by rw [hlog', newClass, h2_tos]; exact oldClass,
          by rw [hlog', newHop, h2_hop]; exact oldHop,
          by rw [hlog', newOpened, h2_op]; exact oldOpened⟩
      cong_sync := fun _ hest => by dsimp only [inc'] at hest; rw [hproto', hest_f] at hest; cases hest
      cubic_sync := fun _ _ active => by rw [epoch] at active; cases active
      ecn_sync := fun _ => by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h
          rw [hproto'] at h
          simp [ectEver, txs, Event.tx?] at h
        · intro h
          rw [hproto'] at h
          simp [ecnMayMark, ourSyns, txs, Event.tx?] at h
        · intro h
          rw [hproto'] at h
          simp [ecnRequired, txs, Event.tx?] at h
        · rw [hproto', h2_ece]
          simp [eceOn, rxs, Event.rx?, rx]
        · intro h
          dsimp only [inc'] at h
          rw [hproto'] at h
          simp [cwrPending, withPrefix, withPrefixAux, rx] at h
        · intro h _
          rw [h2_cwr] at h
          cases h
        · intro h
          rw [h1_una, TcpLayerTier1.eceDataEnd_of_fin_none h1_fin, h1_max, h2_red] at h
          simp [seq.CYCLE] at h
        · intro _
          dsimp only
          intro index received more read _ _ mayMark
          rw [hlog'] at read
          have boundary : index = (entries inc.log).length := by
            by_cases before : index < (entries inc.log).length
            · rw [List.getElem?_append_left before] at read
              have allowed := hent_ok (.received received more) (List.mem_of_getElem? read)
              cases allowed
            · have within := (List.getElem?_eq_some_iff.mp read).1
              simp only [List.length_append, List.length_singleton] at within
              omega
          subst index
          rw [hlog', List.take_append_of_le_length (le_refl _), List.take_length] at mayMark
          change ecnMayMark inc.proto = true at mayMark
          rw [hproto0] at mayMark
          cases mayMark
        · intro h
          rw [h1_una, TcpLayerTier1.eceDataEnd_of_fin_none h1_fin, h1_max, h2_red] at h
          simp [seq.CYCLE] at h
        · simp [h2_red]
        · -- the new incarnation's log records no reduction: the listener's held none
          intro _ off hoff
          rw [hlog', TcpLayerTopInv.lro_snoc_received, lro_none_of_listenClean _ hent_ok] at hoff
          cases hoff
      owed_sync := fun _ reply member => by
        rw [hproto', replies] at member
        obtain rfl := List.mem_singleton.mp member
        exact Or.inr (Or.inr ⟨rfl, h1_nxt.trans h1_iss.symm⟩)
      receive_mss_ok := fun _ => h2_rmss
      syn_unacked_no_text := fun _ _ closed => by
        rw [h1_st] at closed
        cases closed
      syn_ack_peer_sync := fun _ _ _ => by
        refine ⟨rx, ?_, ?_⟩
        · rw [hproto']
          simp [peerSyn, rxs, Event.rx?, rx, Rx.seg, Segment.isSyn,
            harr_arr.1, hsyn, hrst]
        · exact hrnxt_u32
      ecn_setup_syn_ack := fun _ enabled _ => by
        obtain ⟨eceRead, cwrRead⟩ := h2_ecn_flags enabled
        have eceBit : sg.flags.val.testBit 6 = true := by
          obtain ⟨value, read, trueIff, _⟩ := has_ok sg.flags arrive.ECE
          have valueTrue : value = true := ok_inj (read.symm.trans eceRead)
          apply (flag_test_iff sg.flags arrive.ECE 6 (by simp [arrive.ECE]) (by decide)).mp
          simpa only [bne_iff_ne] using trueIff.mp valueTrue
        have cwrBit : sg.flags.val.testBit 7 = true := by
          obtain ⟨value, read, trueIff, _⟩ := has_ok sg.flags arrive.CWR
          have valueTrue : value = true := ok_inj (read.symm.trans cwrRead)
          apply (flag_test_iff sg.flags arrive.CWR 7 (by simp [arrive.CWR]) (by decide)).mp
          simpa only [bne_iff_ne] using trueIff.mp valueTrue
        rw [hsg_flags] at eceBit cwrBit
        have ece : seg.header.flags.ece = true := by
          rw [hseg_hdr]
          exact eceBit
        have cwr : seg.header.flags.cwr = true := by
          rw [hseg_hdr]
          exact cwrBit
        rw [hproto']
        simp [peerSyns, rxs, Event.rx?, rx, Rx.seg, Segment.isSyn,
          Segment.isInitialSyn, Segment.isEcnSetupSyn, harr_arr.1, hsyn, hrst, hack, ece, cwr]
      path_room := by
        intro event member time mtu kind
        rw [hproto'] at member
        obtain rfl := List.mem_singleton.mp member
        rcases kind with impossible | impossible <;> cases impossible
      urgent_sync := fun _ => by
        rw [hlog', urgentEndOffset_listen_syn hent_ok rx more]; exact h2_urga
      alive_sync := fun _ =>
        ⟨by rw [h2_prb]; exact Nat.zero_le _,
         fun _ =>
          ⟨fun r0 hr0 => by
             rw [hproto'] at hr0; simp [rxs, Event.rx?, rx] at hr0; subst hr0
             rw [h2_lh, ← ht_eff],
           fun r0 hr0 => by
             rw [hproto'] at hr0; simp [rxs, Event.rx?, rx] at hr0; subst hr0
             rw [h2_kaf, ← ht_eff],
           fun t0 ht0 => by
             dsimp only [inc'] at ht0; rw [hproto'] at ht0
             simp [lastKeepAliveTime, withPrefix, withPrefixAux] at ht0⟩,
         fun _ => by dsimp only [inc']; rw [hproto', h2_pa]; simp [probesAnswered, withPrefix, withPrefixAux]⟩
      ack_allowance_sync := fun _ _ =>
        ⟨by rw [h2_unack]; exact Nat.zero_le _,
         fun _ => h2_unack,
         fun h => by rw [h1_ack_ow] at h; cases h⟩
      ack_timer_unacked := fun _ _ active => False.elim (active h1_ta)
      syn_probe_unanswered := fun _ _ => h2_pa
      tw_una_max := fun state => by rw [h1_st] at state; cases state
      tw_probe_clear := fun state => by rw [h1_st] at state; cases state
      tw_retransmit_clear := fun state => by rw [h1_st] at state; cases state
      settings_reads := by
        obtain ⟨e1, e2, e3⟩ := settingsReads_append_noSettings inc.agreed inc'.agreed
          inc.start.isReopened inc'.start.isReopened (entries inc.log) [.received rx more]
          (by simp [Entry.setting])
        rw [hlog', e1, e2, e3, keepSettings]
        exact hrm.settings_reads
      retrans_sync := fun _ hlt => by rw [h1_una, h1_max] at hlt; omega
      rto_sync := fun _ => by
        dsimp only [inc']
        rw [hlog', rtoAfter_listen_syn tcpEndpointConfig.rto agreed' hent_ok rx more, h2_rto, h2_sst]
        exact ⟨by simp [tcpEndpointConfig], rfl⟩
      retrans_timer_ge_lastSend := fun _ hne => False.elim (hne h1_tr)
      last_send_rto := fun _ hest => by
        dsimp only [inc'] at hest; rw [hproto', hest_f] at hest; cases hest
      karn_sync := fun _ => by
        constructor
        · intro active
          rw [h2_karn] at active
          cases active
        · intro _ _
          dsimp only
          intro index sent more _ read
          have member := List.mem_of_getElem? read
          rw [hlog', List.mem_append, List.mem_singleton] at member
          rcases member with old | impossible
          · have allowed := hent_ok (.sent sent more) old
            cases allowed
          · cases impossible
      sent_before := fun _ y _ h2 => by rw [h1_sbl] at h2; simp at h2; omega
      written_eq := fun _ => by
        unfold TcpProtoSpec.written
        rw [hss_nil, hlog', sentNew_zero_of_listenClean agreed' hent_ok rx more]
        unfold textStart
        rw [h1_iss, h1_una, h1_max, h1_sbl]
        simp
      send_buf_bytes := fun _ =>
        ⟨by rw [hss_nil, h1_fin, h1_sbl]; unfold textStart; rw [h1_iss, h1_una]; simp,
         fun k hk => by rw [h1_sbl] at hk; exact absurd hk (Nat.not_lt_zero _)⟩
      recv_buf_bytes := fun _ _ => by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hrs_nil, hproto', hrcvd0, h1_rbl]
          simp
        · rw [h1_rfin, h1_rnxt, h1_irs, hproto', hrcvd0]
          simp
        · intro hu _
          rw [h2_urg] at hu
          cases hu
        · intro k hk
          rw [h1_rbl] at hk
          exact absurd hk (Nat.not_lt_zero _)
      recv_early_bytes := fun _ _ r0 hr0 => by
        simp [TcpLayerSackInv.boardOf, h1_el] at hr0
      early_above_next := fun _ r0 hr0 => by
        simp [TcpLayerSackInv.boardOf, h1_el] at hr0
      kept_fin_backed := fun _ active => by
        rw [keptPeerFin_fresh row' marker] at active
        cases active
      rx_urgent_floor := fun _ _ _ => by
        dsimp only [inc']
        rw [hproto']
        have hru : rcvUpOffset agreed' [.received rx] = none := by
          simp [rcvUpOffset, withPrefix, withPrefixAux,
            phase_ne_synchronized_of_no_fin hest_f rfl]
        rw [hru]
        exact ⟨by rw [h2_rurg, h1_rnxt, h1_irs], fun _ _ h => by cases h⟩ }

/-! ## Part 4: `Kept`, `ClockInv`, `HostQueueInv`, `HostReads`, `At`, and `OnTime` -/

private theorem ended_of_mem_init_linked {b : Option (Conn Msg)} :
    ∀ (init : List (Inc Msg)) (last : Inc Msg),
      Linked b ((init ++ [last]).map Inc.toConn) →
      ∀ d ∈ init, ended d.proto = true
  | [], _, _, _, hd => by cases hd
  | a :: rest, last, hlk, d, hd => by
    simp only [List.cons_append, List.map_cons] at hlk
    rcases List.mem_cons.mp hd with rfl | hr
    · cases rest with
      | nil => simp [Linked, Follows] at hlk; exact hlk.1
      | cons b2 rest2 => simp [Linked, Follows] at hlk; exact hlk.1
    · cases rest with
      | nil => cases hr
      | cons b2 rest2 =>
        simp only [List.cons_append, List.map_cons, Linked] at hlk
        exact ended_of_mem_init_linked (b2 :: rest2) last hlk.2 d hr

private theorem recordAt_empty_of_nil (cs : Nat → List (Inc Msg)) (P : List (HostEv Msg))
    (n : Nat) (h : cs n = []) :
    recordAt cs P n = ⟨[], []⟩ := by
  unfold recordAt stateOf
  rw [h]; simp [current]

private theorem hostReads_normalize {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) :
    HostReads cfgOf secret tolPpm cfg L (fun n => if n ∈ names L then cs n else []) := by
  let cs0 : Nat → List (Inc Msg) := fun n => if n ∈ names L then cs n else []
  have hmem_take : ∀ i n, n ∈ names (L.take i) → n ∈ names L := by
    intro i n hn
    have hsp : names L = names (L.take i) ++ names (L.drop i) := by
      rw [← TcpLayerTopHandshakeHostSpecs.names_append, List.take_append_drop]
    rw [hsp]; exact List.mem_append_left _ hn
  have hrec_eq : ∀ i n, n ∈ names L → recordAt cs0 (L.take i) n = recordAt cs (L.take i) n := by
    intro i n hn; unfold recordAt; simp [cs0, hn]
  have hheld_eq : ∀ i, held cs0 (L.take i) = held cs (L.take i) := by
    intro i; unfold held
    congr 1
    · apply List.flatMap_congr; intro n hn; rw [hrec_eq i n (hmem_take i n hn)]
    · apply List.flatMap_congr; intro n hn; rw [hrec_eq i n (hmem_take i n hn)]
  have other_eq : ∀ n k aw,
      otherListenerAt cs0 (hostPrefixAt n L k) n aw ↔
        otherListenerAt cs (hostPrefixAt n L k) n aw := by
    intro n k aw
    obtain ⟨i, _, prefixEq⟩ := hostPrefixAt_eq_take n L k
    rw [prefixEq]
    constructor
    · rintro ⟨other, named, different, awaited, member, overlap⟩
      exact ⟨other, named, different, awaited,
        by rwa [← hrec_eq i other (hmem_take i other named)], overlap⟩
    · rintro ⟨other, named, different, awaited, member, overlap⟩
      exact ⟨other, named, different, awaited,
        by rwa [hrec_eq i other (hmem_take i other named)], overlap⟩
  obtain ⟨hrec, hev, hopen, huniq, hact, hlisteners, htoListen, hpw⟩ := hR
  refine ⟨fun n hn => by simp only [cs0, hn, ↓reduceIte]; exact hrec n hn,
    ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, hpw⟩
  · intro i e hi
    have connNamed (n : Nat) (x : Tagged Msg) (tag : e = .conn n x) : n ∈ names L := by
      subst e
      exact mem_names_of_getElem?_conn hi
    have tsSame (n : Nat) (named : n ∈ names L) :
        tsForNewAt cs (L.take i) n = tsForNewAt cs0 (L.take i) n := by
      simp only [tsForNewAt, cs0, named, ↓reduceIte]
    exact evOk_congr (hheld_eq i).symm
      (fun n named => (hrec_eq i n (hmem_take i n named)).symm)
      (fun n x tag => (hrec_eq i n (connNamed n x tag)).symm)
      (fun n named => tsSame n (hmem_take i n named))
      (fun n x tag => tsSame n (connNamed n x tag))
      (fun n x tag => by simp only [cs0, connNamed n x tag, ↓reduceIte]) (hev i e hi)
  · exact hopen.1
  · intro i t0 aw la hi
    obtain ⟨n, hn, c, evs, hcur, hrest⟩ := hopen.2 i t0 aw la hi
    have hnL := hmem_take i n hn
    exact ⟨n, hn, c, evs, by simp only [cs0, hnL, ↓reduceIte]; exact hcur, hrest⟩
  · intro i n1 n2 p hne hp1 hp2
    by_cases h1 : n1 ∈ names L
    · by_cases h2 : n2 ∈ names L
      · rw [hrec_eq i n1 h1] at hp1; rw [hrec_eq i n2 h2] at hp2
        exact huniq i n1 n2 p hne hp1 hp2
      · rw [recordAt_empty_of_nil cs0 _ n2 (by simp [cs0, h2])] at hp2; cases hp2
    · rw [recordAt_empty_of_nil cs0 _ n1 (by simp [cs0, h1])] at hp1; cases hp1
  · intro i n y t0 l0 b r p hi hy hp nm' hne
    by_cases hnm' : nm' ∈ names L
    · rw [hrec_eq i nm' hnm']
      have hnL : n ∈ names L := by
        have hget : HostEv.conn n y ∈ L := List.mem_of_getElem? hi
        generalize L = Ls at hget; clear *- hget
        induction Ls with
        | nil => cases hget
        | cons a rest ih =>
          rcases List.mem_cons.mp hget with rfl | hr
          · simp [names]
          · cases a <;> simp [names, ih hr]
      refine hact i n y t0 l0 b r p hi hy ?_ nm' hne
      rcases hp with h1 | ⟨c, hc, hcp⟩
      · exact Or.inl h1
      · simp only [cs0, hnL, ↓reduceIte] at hc; exact Or.inr ⟨c, hc, hcp⟩
    · rw [recordAt_empty_of_nil cs0 _ nm' (by simp [cs0, hnm'])]; simp
  · intro i n1 n2 aw1 aw2 different member1 member2
    by_cases named1 : n1 ∈ names L
    · by_cases named2 : n2 ∈ names L
      · rw [hrec_eq i n1 named1] at member1
        rw [hrec_eq i n2 named2] at member2
        exact hlisteners i n1 n2 aw1 aw2 different member1 member2
      · rw [recordAt_empty_of_nil cs0 _ n2 (by simp [cs0, named2])] at member2
        cases member2
    · rw [recordAt_empty_of_nil cs0 _ n1 (by simp [cs0, named1])] at member1
      cases member1
  · change ToListenOk L cs0
    intro n named idx current member ended next
    change (cs0 n)[idx]? = some current at member
    have same : cs0 n = cs n := by simp [cs0, named]
    rw [same] at member ⊢
    have original := htoListen n named idx current member ended next
    simpa only [other_eq] using original

theorem arrive_listen_syn_host_and_ontime {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s2 : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (_bytes : Slice U8) (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (rx : Rx) (more : RecvMore) (agreed' : Agreed)
    (hRel : TcpTopRel mem laws config key s l h)
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ row) (hlis : row.state = .Listen)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hclean : ListenClean l (slotRecordId at_ row) row.bound inc)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hnet_of : network_of srcA dstA = ok (some net))
    (heff : eff.val = max s.clock.val now.val)
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (hrx_t : rx.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hrx_arr : rx.arrival =
      ({ segment := seg, broadcastDestination := segIn.facts.broadcastDestination,
         sourceValid := segIn.facts.sourceValid, more := segIn.facts.more,
         ce := segIn.facts.ce, returnRoute := segIn.facts.returnRoute,
         sourceUnspecified := unspecifiedSource (tcpToAddr srcA) } : TcpProtoSpec.Arrival))
    (hrx_bytes : rx.bytes = segIn.bytes)
    (hrx_act : rx.d.action = .process) (hrx_ver : rx.d.verdict = .accept)
    (hmore_loc : more.localAddress = tcpToAddr dstA)
    (hmore_opts : more.ipOptions = [])
    (hsegIn_loc : segIn.ip.localAddress = tcpToAddr dstA)
    (hsegIn_opts : segIn.ip.ipOptions = [])
    (hsourceMatch : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hdisc_false : TcpProtoSpec.discardsSyn rx.arrival = false)
    (hnotGroup : segIn.facts.broadcastDestination = false)
    (hrst : seg.header.flags.rst = false) (hack : seg.header.flags.ack = false) (hsyn : seg.header.flags.syn = true)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hinc'_ok : ({ inc with
      pair := ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
               ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩
      agreed := agreed'
      own := inc.own ++ [.entry (.received rx more)] } : Inc Msg).Ok
      (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig)
    (hs2_o : s2.owed = s.owed) (hs2_os : s2.owed_start = s.owed_start) (hs2_ol : s2.owed_len = s.owed_len)
    (hs2_k : s2.key = s.key) (hs2_t : s2.turn = s.turn) (hs2_rep : s2.reports_owed = s.reports_owed)
    (hs2_adv : s2.advice_owed = s.advice_owed)
    (hs2_dm : s2.deferred_mask = s.deferred_mask) (hs2_da : s2.deferred_at = s.deferred_at)
    (hs2_clk : s2.clock = eff)
    (hs2_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs2_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows at_ = ok (some row'))
    (hs2_ne : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hr'_st : row'.state = .SynReceived)
    (hr'_gen : row'.generation = row.generation) (hr'_now : row'.now = eff)
    (hr'_rst : row'.reset = .None) (hr'_rep : row'.reports = row.reports)
    (hr'_cm_def : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hr'_nega : row'.retrans.negative_advice_owed = false)
    (hr'_hold : row'.ecn.timer_hold = false) :
    let pair' : Lookup.Pair AddressesRoutes.Address :=
      ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩
    let nm := slotRecordId at_ row
    let he : HostEv Msg := .conn nm ⟨some pair', none, .entry (.received rx more)⟩
    let cs' : Nat → List (Inc Msg) :=
      fun n => if n = nm then init ++ [{ inc with
        pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] }]
        else if n ∈ names (toHostLog l) then cs n else []
    let xs : List LayerEv := .below (.Upward (.Transport proto dg)) :: answer .Done
    Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [.host he]) (h ++ xs) ∧
    ClockInv mem laws config.receive_bytes key s2 (l ++ [.host he]) ∧
    HostQueueInv mem laws s2 (l ++ [.host he]) ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ [.host he])) cs' ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) [.host he] ∧
    (RowsInv mem laws config key s2 cs' (l ++ [.host he]) →
      OnTime (tcpHostForm config.receive_bytes key) l [.host he]
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now)) := by
  intro pair' nm he cs' xs
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let cs0 : Nat → List (Inc Msg) := fun n => if n ∈ names (toHostLog l) then cs n else []
  have hreads0 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs0 :=
    hostReads_normalize hreads
  have hle_lat : r.latest l ≤ t := Nat.le_max_right _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have htime_ev : (CallsEv.host he).time = some t := by
    simp [CallsEv.time, HostEv.time, he, Ev.time, Entry.time, Event.time, hrx_t, t, r]
  have hnd' : NonDecreasing (l ++ [.host he]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing htime_ev hle_lat
  have hlat_eq : r.latest (l ++ [.host he]) = t := latest_append_eq_clock l (.host he) now htime_ev
  have hclk_eq : eff.val = r.latest (l ++ [.host he]) := by
    rw [hlat_eq, heff, hRel.clock_inv.clock_eq]
    show max (r.latest l) now.val = max now.val (r.latest l); exact Nat.max_comm _ _
  have hthl : toHostLog (l ++ [.host he]) = toHostLog l ++ [he] := by
    rw [toHostLog_append]; rfl
  have hrm_old : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc := by
    obtain ⟨-, inc0, hlast0, hrm0, -⟩ := (hrows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
    rw [hcs_nm, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton, Option.some.injEq] at hlast0
    subst hlast0; exact hrm0
  have hcs0_nm : cs0 nm = init ++ [inc] := by
    simp only [cs0, hrm_old.in_names, ↓reduceIte]; exact hcs_nm
  have ⟨n_s, hn_s, hlt_s, hrow_at⟩ := hslot
  have hslot2_cases : ∀ j rj, SlotSome mem s2 j rj →
      (j = at_ ∧ rj = row' ∧ SlotSome mem s at_ row) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj ⟨n1, hn1, hlt1, hr1⟩
    by_cases hja : j = at_
    · subst hja; rw [hs2_at] at hr1; obtain rfl := Option.some.inj (ok_inj hr1)
      exact Or.inl ⟨rfl, rfl, n1, hs2_cnt.symm.trans hn1, hlt1, hrow_at⟩
    · rw [hs2_ne j hja] at hr1
      exact Or.inr ⟨hja, n1, hs2_cnt.symm.trans hn1, hlt1, hr1⟩
  have hslot_to_s2 : ∀ j rj, SlotSome mem s j rj →
      (j = at_ ∧ rj = row ∧ SlotSome mem s2 at_ row') ∨ (j ≠ at_ ∧ SlotSome mem s2 j rj) := by
    intro j rj ⟨n1, hn1, hlt1, hr1⟩
    by_cases hja : j = at_
    · subst hja; rw [hrow_at] at hr1; obtain rfl := Option.some.inj (ok_inj hr1)
      exact Or.inl ⟨rfl, rfl, n1, hs2_cnt.trans hn1, hlt1, hs2_at⟩
    · rw [← hs2_ne j hja] at hr1
      exact Or.inr ⟨hja, n1, hs2_cnt.trans hn1, hlt1, hr1⟩
  have hrid : slotRecordId at_ row' = nm := by simp [slotRecordId, nm, hr'_gen]
  -- `Dispatch` and `Holds` for `EvOk` on `cs0`
  let w : Lookup.Awaits AddressesRoutes.Address :=
    ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
  obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
  obtain ⟨res, hres, hsome, -⟩ := find_for_spec laws.rows s n_cnt hcnt net
    decoded.fields.source_port decoded.fields.destination_port
  rw [hfind] at hres; obtain rfl := ok_inj hres
  obtain ⟨row_f, ⟨_, _, _, hrf_at⟩, hm_f⟩ := hsome at_ rfl
  have hrf_eq : row_f = row := Option.some.inj (ok_inj (hrf_at.symm.trans hrow_at))
  rw [hrf_eq] at hm_f
  have hml : MatchesPeerListen row net decoded.fields.destination_port ∧
      ∀ j r', SlotSome mem s j r' → ¬ MatchesPeerConn r' net decoded.fields.source_port decoded.fields.destination_port := by
    rcases hm_f with hc | hl
    · exact False.elim (by simp [MatchesPeerConn, HasFourTuple, hlis] at hc)
    · exact hl
  have hwtk : w.takes pair' := ((matchesPeerListen_iff_takes row srcA dstA net _ _ hnet_of).mp hml.1).2
  have hnt : pair' ∉ (held cs (toHostLog l)).tcbs := by
    intro hmem
    obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads hrows pair').mp hmem
    exact hml.2 j rj hsj ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hpeq⟩)
  have hw_mem : w ∈ (held cs (toHostLog l)).listening :=
    (mem_held_listening_iff hreads hrows w).mpr ⟨at_, row, hslot, hlis, rfl⟩
  have hheld0 : held cs0 (toHostLog l) = held cs (toHostLog l) := by
    unfold held
    congr 1
    · apply List.flatMap_congr; intro n hn; unfold recordAt; simp [cs0, hn]
    · apply List.flatMap_congr; intro n hn; unfold recordAt; simp [cs0, hn]
  have hrec0_nm : recordAt cs0 (toHostLog l) nm = recordAt cs (toHostLog l) nm := by
    unfold recordAt; simp [cs0, hrm_old.in_names]
  have hholds0 : Holds cs0 (toHostLog l) nm (.listen w) := by
    show (recordAt cs0 (toHostLog l) nm).listening = [w]
    rw [hrec0_nm]
    exact congrArg Lookup.Records.listening (recordAt_listen hreads hrows hslot hlis)
  have hpairOf_eq : pairOf pair' rx = pair' := by
    simp [pairOf, pair', Rx.seg, hrx_arr, hseg_hdr]
  have hevok0 : EvOk cs0 (toHostLog l) he := by
    simp only [EvOk, he]
    refine ⟨.listen w, ?_, hholds0, fun l0 _ => ?_⟩
    · rw [hpairOf_eq, hheld0]
      refine ⟨?_, hnt, hw_mem, hwtk⟩
      simp only [Lookup.discardsIngress, discardsBroadcast, hdisc_false]
      rw [hrx_arr]
      exact Bool.or_eq_false_iff.mpr ⟨hnotGroup, rfl⟩
    · exact ⟨hrx_act, hdisc_false, by simp only [discardsBroadcast, hrx_arr]; exact hnotGroup,
        by rw [hrx_arr]; exact hrst,
        by rw [hrx_arr]; exact hack, by rw [hrx_arr]; exact hsyn⟩
  have htag : TagOk pair' (⟨some pair', none, .entry (.received rx more)⟩ : Tagged Msg) := by
    unfold TagOk Fits
    refine ⟨fun q hq => (Option.some.inj hq).symm, fun _ => rfl, ?_, trivial⟩
    intro lp rp la h
    simp only [Ev.ends, Rx.seg, hrx_arr, hseg_hdr, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, by simp [pair', hmore_loc]⟩
  have huniq_tcb0 : ∀ nm', nm' ≠ nm → pair' ∉ (recordAt cs0 (toHostLog l) nm').tcbs := by
    intro nm' _ hmem
    by_cases hnm' : nm' ∈ names (toHostLog l)
    · rw [← hheld0] at hnt
      exact hnt (List.mem_flatMap.mpr ⟨nm', hnm', hmem⟩)
    · rw [recordAt_empty_of_nil cs0 _ nm' (by simp [cs0, hnm'])] at hmem; cases hmem
  have hproto_inc' : ({ inc with
      pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] } : Inc Msg).proto = [.received rx] := by
    show proj (entries (inc.carried ++ (inc.own ++ [.entry (.received rx more)]))) = _
    rw [← List.append_assoc, entries_append_ev, proj_append_entry]
    have h0 : proj (entries inc.log) = [] := hclean.1
    change proj (entries inc.log) ++ [.received rx] = [.received rx]
    rw [h0, List.nil_append]
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.host he])) cs' := by
    rw [hthl]
    exact hostReads_snoc_listen_syn hreads0 nm row.bound pair' agreed' rx more init inc
      hrm_old.in_names hcs0_nm hclean.1 hclean.2.1 hclean.2.2.1 hclean.2.2.2
      (by rw [hproto_inc']; simp [ended, withPrefix, withPrefixAux, hrx_act]) htag hinc'_ok hevok0
      (fun a ha ta hta => by rw [hrx_t]; exact hhost_le a ha ta hta)
      huniq_tcb0
  have howed_eq : owedState (l ++ [.host he]) = owedState l := by
    unfold owedState; rw [owedFrom_append]; cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ [.host he]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]; cases pendingReportsFrom [] l <;> rfl
  -- `Kept`
  have hrx_input : rx.input more = segIn := by
    cases hsi : segIn with
    | mk b f ip =>
      cases hip : ip with
      | mk la io =>
        cases hmo : more with
        | mk mla mio =>
          simp only [hsi, hip, hmo] at hrx_bytes hrx_arr hsegIn_loc hsegIn_opts hmore_loc hmore_opts hsourceMatch
          subst hsegIn_loc; subst hsegIn_opts; subst hmore_loc; subst hmore_opts
          unfold Rx.input
          simp only [hrx_bytes, hrx_arr]
          cases f with
          | mk payload group source more ce route unspecified =>
            cases payload
            change unspecified = unspecifiedSource (tcpToAddr srcA) at hsourceMatch
            subst unspecified
            rfl
  have hkept' : Kept r tcpReading (l ++ [.host he]) (h ++ xs) := by
    obtain ⟨_, h2, h3, _, unmatched, _⟩ := hRel.kept.allowed
    refine ⟨⟨⟨cs', hreads'⟩, by rwa [howed_eq], by rwa [hrep_eq], hnd',
      unmatchedIcmpOk_append unmatched (by simp [he]),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hRel.kept.below, tookBelow_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, xs, answer, CallsEv.below, HostEv.below,
        Tagged.below, TcpProtoSpec.Ev.below, hostBelowToCalls, tookBelow, he, pair', hrx_input, hbelow_eq]
    · rw [List.flatMap_append, hRel.kept.above, tookAbove_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, xs, answer, CallsEv.above, HostEv.above,
        Tagged.above, TcpProtoSpec.Ev.above, tookAbove, he]
    · change List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [CallsEv.host he]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact forall₂_append hRel.kept.up (by
        simp [xs, answer, ups, Calls.Ev.asUp, CallsEv.up, HostEv.up, Tagged.up,
          TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen, he])
    · change List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [CallsEv.host he]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by
        simp [xs, answer, downs, Calls.Ev.asDown, CallsEv.down, HostEv.down, Tagged.down,
          TcpProtoSpec.Ev.down, he])
  -- `ClockInv`
  have hclk_inv' : ClockInv mem laws config.receive_bytes key s2 (l ++ [.host he]) :=
    { key_eq := by rw [hs2_k]; exact hRel.clock_inv.key_eq
      non_decreasing := hnd'
      clock_eq := by rw [hs2_clk]; exact hclk_eq
      host_time_le := by
        intro e he_m ta hta
        rw [hthl, List.mem_append, List.mem_singleton] at he_m
        rcases he_m with h1 | rfl
        · rw [hs2_clk, heff]
          have := hRel.clock_inv.host_time_le e h1 ta hta; omega
        · have hta_eq : ta = t := by
            simp only [HostEv.time, he, Ev.time, Entry.time, Event.time, hrx_t] at hta
            exact (Option.some.inj hta).symm
          rw [hs2_clk, hclk_eq, hlat_eq, hta_eq]
      owed_cap_pos := by rw [hs2_o]; exact hRel.clock_inv.owed_cap_pos
      owed_cap_ok := by rw [hs2_o]; exact hRel.clock_inv.owed_cap_ok
      owed_len_le := by rw [hs2_ol, hs2_o]; exact hRel.clock_inv.owed_len_le
      owed_start_lt := by rw [hs2_os, hs2_o]; exact hRel.clock_inv.owed_start_lt
      turn_bound := fun n hn => by rw [hs2_t]; exact hRel.clock_inv.turn_bound n (by rwa [← hs2_cnt])
      deferred_clock := by
        rw [hs2_dm, hs2_da, hs2_clk]
        intro hne
        exact Nat.le_trans (hRel.clock_inv.deferred_clock hne) hclk_le
      row_now_le := fun j rj hs => by
        rw [hs2_clk]
        rcases hslot2_cases j rj hs with ⟨hja, hrjeq, -⟩ | ⟨-, hs_old⟩
        · rw [hrjeq, hr'_now]
        · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hs_old) hclk_le
      row_ecn_hold_clock := fun j rj hs => by
        rw [hs2_clk]
        rcases hslot2_cases j rj hs with ⟨hja, hrjeq, -⟩ | ⟨-, hs_old⟩
        · rw [hrjeq]
          intro _ _ hh _
          rw [hr'_hold] at hh
          cases hh
        · exact (hRel.clock_inv.row_ecn_hold_clock j rj hs_old).clock_mono hclk_le }
  -- `HostQueueInv`
  have hqueue' : HostQueueInv mem laws s2 (l ++ [.host he]) :=
    { owed_match := by
        obtain ⟨ost, host, hl, hg, hnd, hab1, hab2⟩ := hRel.host_queue.owed_match
        refine ⟨ost, by rw [howed_eq]; exact host, by rw [hs2_ol]; exact hl,
          fun k hk => by rw [hs2_o, hs2_os]; exact hg k (by rwa [← hs2_ol]), hnd, ?_, ?_⟩
        · intro nm0 e hm
          obtain ⟨j, rj, en, sq, ts, hp, tp, tv, te, hsj, hid, hrstj, hm'⟩ := hab1 nm0 e hm
          rcases hslot_to_s2 j rj hsj with ⟨hja, hrjeq, hs2j⟩ | ⟨-, hs2j⟩
          · have hr0 : row.reset = .None := hrows.live_no_reset at_ row hslot (by rw [hlis]; intro hc; cases hc)
            rw [hrjeq, hr0] at hrstj; cases hrstj
          · exact ⟨j, rj, en, sq, ts, hp, tp, tv, te, hs2j, hid, hrstj, hm'⟩
        · intro j rj en sq ts hp tp tv te hsj hrstj
          rcases hslot2_cases j rj hsj with ⟨hja, hrjeq, -⟩ | ⟨-, hs_old⟩
          · rw [hrjeq, hr'_rst] at hrstj; cases hrstj
          · exact hab2 j rj en sq ts hp tp tv te hs_old hrstj
      deferred_rows_sync := fun ⟨j, rj, hsj, hne, hcd⟩ => by
        rw [hs2_dm]
        rcases hslot2_cases j rj hsj with ⟨hja, hrjeq, -⟩ | ⟨-, hs_old⟩
        · rw [hrjeq] at hcd; exact absurd hr'_cm_def hcd
        · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hs_old, hne, hcd⟩
      deferred_row_logged := fun j rj hsj hne hcd => by
        rw [hs2_da]
        rcases hslot2_cases j rj hsj with ⟨hja, hrjeq, -⟩ | ⟨-, hs_old⟩
        · rw [hrjeq] at hcd; exact absurd hr'_cm_def hcd
        · exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged j rj hs_old hne hcd)
      deferred_owed_imp := by rw [hs2_dm, hs2_ol]; exact hRel.host_queue.deferred_owed_imp
      deferred_mask_bits := by rw [hs2_dm]; exact hRel.host_queue.deferred_mask_bits
      deferred_at_far := by rw [hs2_dm, hs2_da]; exact hRel.host_queue.deferred_at_far
      reports_owed_sound := fun hf j rj hsj => by
        rcases hslot2_cases j rj hsj with ⟨hja, hrjeq, hs_old⟩ | ⟨-, hs_old⟩
        · rw [hrjeq, hr'_rep]; exact hRel.host_queue.reports_owed_sound (by rwa [← hs2_rep]) at_ row hs_old
        · exact hRel.host_queue.reports_owed_sound (by rwa [← hs2_rep]) j rj hs_old
      advice_owed_sound := fun hf j rj hsj => by
        rcases hslot2_cases j rj hsj with ⟨hja, hrjeq, -⟩ | ⟨-, hs_old⟩
        · rw [hrjeq]; exact hr'_nega
        · exact hRel.host_queue.advice_owed_sound (by rwa [← hs2_adv]) j rj hs_old
      pending_reports_match := by
        obtain ⟨prs, hprs, hnd, hi1, hi2⟩ := hRel.host_queue.pending_reports_match
        refine ⟨prs, by rw [hrep_eq]; exact hprs, hnd, fun j rj hsj => ?_,
          fun nm0 rep => (hi2 nm0 rep).trans ⟨?_, ?_⟩⟩
        · rcases hslot2_cases j rj hsj with ⟨hja, hrjeq, hs_old⟩ | ⟨-, hs_old⟩
          · have hpr : rowPendingReports row' = rowPendingReports row := by simp [rowPendingReports, hr'_rep]
            rw [hrjeq, hr'_rep, hpr]; exact hi1 at_ row hs_old
          · exact hi1 j rj hs_old
        · rintro ⟨j, rj, hsj, hid, hmem⟩
          rcases hslot_to_s2 j rj hsj with ⟨hja, hrjeq, hs2j⟩ | ⟨-, hs2j⟩
          · exact ⟨at_, row', hs2j, by rw [hrid]; rw [hja, hrjeq] at hid; exact hid,
              by rw [hrjeq] at hmem; simpa [rowPendingReports, hr'_rep] using hmem⟩
          · exact ⟨j, rj, hs2j, hid, hmem⟩
        · rintro ⟨j, rj, hs2j, hid, hmem⟩
          rcases hslot2_cases j rj hs2j with ⟨hja, hrjeq, hs_old⟩ | ⟨-, hs_old⟩
          · exact ⟨at_, row, hs_old, by rw [hja, hrjeq, hrid] at hid; exact hid,
              by rw [hrjeq] at hmem; simpa [rowPendingReports, hr'_rep] using hmem⟩
          · exact ⟨j, rj, hs_old, hid, hmem⟩ }
  have hAt : r.At t [.host he] := by
    intro e hm t' ht'
    rw [List.mem_singleton] at hm; subst hm
    change (CallsEv.host he).time = some t' at ht'
    rw [htime_ev] at ht'
    exact (Option.some.inj ht').symm
  refine ⟨hkept', hclk_inv', hqueue', hreads', hAt, ?_⟩
  -- `OnTime` given `RowsInv` on `s2, cs', l ++ [.host he]`
  intro hrows' hrec_t
  have hclk_le_t : s.clock.val ≤ t := by rw [← hlat_eq, ← hclk_eq]; exact hclk_le
  obtain ⟨hack_all, hfin_closed, hlive_t⟩ :=
    TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable hRel.clock_inv hreads hrows hclk_le_t hrec_t
  have hnames' : ∀ n, n ∈ names (toHostLog (l ++ [.host he])) ↔ n ∈ names (toHostLog l) := by
    intro n
    rw [hthl, TcpLayerTopHandshakeHostSpecs.names_append]
    simp only [names, he, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h1 => h1.elim id (fun h2 => by rw [h2]; exact hrm_old.in_names), Or.inl⟩
  have hcs'_sub : ∀ n c, n ∈ names (toHostLog l) → c ∈ cs' n →
      (n = nm ∧ c = { inc with pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] }) ∨
      c ∈ cs n := by
    intro n c hn hc
    by_cases hnn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc
      rcases hc with h1 | rfl
      · right; rw [hcs_nm]; exact List.mem_append_left _ h1
      · left; exact ⟨rfl, rfl⟩
    · simp only [cs', hnn, hn, ↓reduceIte] at hc; exact Or.inr hc
  apply TcpLayerTopRecoverable.recoverable_of_rel_at hclk_inv' hqueue' hreads' hrows'
    (by rw [hs2_clk, hclk_eq, hlat_eq])
  · -- `AckDeadlinesOkCalls` for every `c ∈ cs' n`
    intro n hn c hc
    have hn_l := (hnames' n).mp hn
    rcases hcs'_sub n c hn_l hc with ⟨rfl, rfl⟩ | hc_old
    · intro idx j r0 _ hi hna _
      rw [hproto_inc'] at hi
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq] at hi
        subst hi
        have hnf := needsAck_listen_syn agreed' rx hrx_act hrx_ver
        simp only [List.take_zero] at hna; rw [hnf] at hna; cases hna
      | succ k => simp at hi
    · exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right (hack_all n hn_l c hc_old)
  · -- `FinishedAckOkCalls` for every closed `c ∈ cs' n`
    intro n hn c hc hna
    have hn_l := (hnames' n).mp hn
    rcases hcs'_sub n c hn_l hc with ⟨rfl, rfl⟩ | hc_old
    · exfalso
      have hslot2_at : SlotSome mem s2 at_ row' := ⟨n_s, hs2_cnt.trans hn_s, hlt_s, hs2_at⟩
      have hwf' := (hrows'.slot_wf at_ row' hslot2_at).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        (by simp [HasFourTuple, hr'_st])
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
          inc1, hlast1, hrm1, -⟩ := hwf'
      rw [hrid] at hlast1 hrm1
      simp only [cs', ↓reduceIte, List.getLast?_append_of_ne_nil init (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hlast1
      subst hlast1
      exact hna ⟨at_, row', hslot2_at, (by rw [hr'_st]; intro hc0; cases hc0), hrid, hrm1⟩
    · have hna_old : ¬ ActiveRowOwns mem laws s l n c := by
        rintro ⟨j, rj, hsj, hne_cl, hid, hrmj⟩
        rcases hslot_to_s2 j rj hsj with ⟨hja, hrjeq, -⟩ | ⟨hja, hs2j⟩
        · have hn_eq : n = nm := by rw [← hid, hja, hrjeq]
          have hinc_eq : c = inc := by
            have hrec_nm := hreads.1 nm hrm_old.in_names
            rw [hn_eq, hcs_nm] at hc_old
            rcases List.mem_append.mp hc_old with hin_init | hin_last
            · exfalso
              have hlk := hrec_nm.2.1; rw [hcs_nm] at hlk
              have := ended_of_mem_init_linked init inc hlk c hin_init
              rw [hrmj.not_ended] at this; cases this
            · exact List.mem_singleton.mp hin_last
          subst hinc_eq
          rw [hn_eq] at hc
          simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc
          rcases hc with hin_init | heq_inc
          · have hrec_nm := hreads.1 nm hrm_old.in_names
            have hlk := hrec_nm.2.1; rw [hcs_nm] at hlk
            have := ended_of_mem_init_linked init c hlk c hin_init
            rw [hrmj.not_ended] at this; cases this
          · have hlen := congrArg (fun x : Inc Msg => x.own.length) heq_inc
            simp at hlen
        · -- `j ≠ at_`: `rj` is still active in `s2` at `j`!
          have hwf2 := hrows'.slot_wf j rj hs2j
          cases hstj : rj.state with
          | Closed => exact absurd hstj hne_cl
          | Listen =>
            obtain ⟨-, inc2, hlast2, hrm2, -⟩ := hwf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hstj
            have hnm_ne : slotRecordId j rj ≠ nm := by
              intro heq_id
              have h2 := tcpNameId_inj heq_id
              exact hja (congrArg fictionet_interface_streams.tcp.TcpName.row h2)
            rw [hid] at hnm_ne
            have hcs'_eq : cs' n = cs n := by simp [cs', hnm_ne, hn_l]
            have hrec_n := hreads.1 n hn_l
            have hc_last : (cs n).getLast? = some c := by
              have hne_cs : cs n ≠ [] := by intro h0; rw [h0] at hc_old; cases hc_old
              have hsp : cs n = (cs n).dropLast ++ [(cs n).getLast hne_cs] := (List.dropLast_append_getLast hne_cs).symm
              rw [hsp, List.mem_append, List.mem_singleton] at hc_old
              rcases hc_old with hdl | rfl
              · exfalso
                have hlk := hrec_n.2.1; rw [hsp] at hlk
                have := ended_of_mem_init_linked (cs n).dropLast ((cs n).getLast hne_cs) hlk c hdl
                rw [hrmj.not_ended] at this; cases this
              · exact List.getLast?_eq_some_getLast hne_cs
            rw [hid, hcs'_eq, hc_last] at hlast2
            obtain rfl := Option.some.inj hlast2
            exact hna ⟨j, rj, hs2j, hne_cl, hid, by rwa [hid] at hrm2⟩
          | _ =>
            have hftj : HasFourTuple rj.state := by simp [HasFourTuple, hstj]
            obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
                inc2, hlast2, hrm2, -⟩ := hwf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hftj
            have hnm_ne : slotRecordId j rj ≠ nm := by
              intro heq_id
              have h2 := tcpNameId_inj heq_id
              exact hja (congrArg fictionet_interface_streams.tcp.TcpName.row h2)
            rw [hid] at hnm_ne
            have hcs'_eq : cs' n = cs n := by simp [cs', hnm_ne, hn_l]
            have hrec_n := hreads.1 n hn_l
            have hc_last : (cs n).getLast? = some c := by
              have hne_cs : cs n ≠ [] := by intro h0; rw [h0] at hc_old; cases hc_old
              have hsp : cs n = (cs n).dropLast ++ [(cs n).getLast hne_cs] := (List.dropLast_append_getLast hne_cs).symm
              rw [hsp, List.mem_append, List.mem_singleton] at hc_old
              rcases hc_old with hdl | rfl
              · exfalso
                have hlk := hrec_n.2.1; rw [hsp] at hlk
                have := ended_of_mem_init_linked (cs n).dropLast ((cs n).getLast hne_cs) hlk c hdl
                rw [hrmj.not_ended] at this; cases this
              · exact List.getLast?_eq_some_getLast hne_cs
            rw [hid, hcs'_eq, hc_last] at hlast2
            obtain rfl := Option.some.inj hlast2
            exact hna ⟨j, rj, hs2j, hne_cl, hid, by rwa [hid] at hrm2⟩
      exact TcpLayerTopRecoverable.finishedAckOkCalls_append_right (hfin_closed n hn_l c hc_old hna_old)
  · -- `hno_missed` for every active row in `s2`
    intro j rj incj ⟨hs2j, hne_cl, hlastj, hrmj⟩ idx r0 hi hna
    rcases hslot2_cases j rj hs2j with ⟨hja, hrjeq, -⟩ | ⟨hja, hs_old⟩
    · rw [hja, hrjeq, hrid] at hlastj
      simp only [cs', ↓reduceIte, List.getLast?_append_of_ne_nil init (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hlastj
      subst hlastj
      rw [hproto_inc'] at hi
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq] at hi
        subst hi
        have hnf := needsAck_listen_syn agreed' rx hrx_act hrx_ver
        simp only [List.take_zero] at hna; rw [hnf] at hna; cases hna
      | succ k => simp at hi
    · have hnm_ne : slotRecordId j rj ≠ nm := by
        intro heq_id; exact hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq_id))
      have hnm_l : slotRecordId j rj ∈ names (toHostLog l) := (hnames' _).mp hrmj.in_names
      have hcs'_eq : cs' (slotRecordId j rj) = cs (slotRecordId j rj) := by simp [cs', hnm_ne, hnm_l]
      rw [hcs'_eq] at hlastj
      have hwf_old := hrows.slot_wf j rj hs_old
      have hrm_old_j : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId j rj) rj incj := by
        cases hstj : rj.state with
        | Closed => exact absurd hstj hne_cl
        | Listen =>
          obtain ⟨-, inc0, hlast0, hrm0, -⟩ := hwf_old.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hstj
          rw [hlastj] at hlast0; obtain rfl := Option.some.inj hlast0; exact hrm0
        | _ =>
          have hftj : HasFourTuple rj.state := by simp [HasFourTuple, hstj]
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
              inc0, hlast0, hrm0, -⟩ := hwf_old.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hftj
          rw [hlastj] at hlast0; obtain rfl := Option.some.inj hlast0; exact hrm0
      rcases hlive_t j rj incj ⟨hs_old, hne_cl, hlastj, hrm_old_j⟩ idx r0 hi hna with
        ⟨k, tx, hik, hk, htime, hacks⟩ | hlt | hdb
      · exact Or.inl ⟨k, tx, hik, hk, htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
      · exact Or.inr (Or.inl hlt)
      · exact Or.inr (Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdb))
  · exact hkept'.allowed.2.2.2.2.1

/-! ## Part 5: Complete `ArriveObl` for `Listen + SYN → SynReceived` -/

theorem listen_syn_not_before {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s s2 : Tcp M Bf Rn Rw Ow}
    {cs cs' : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {he : HostEv Msg}
    {at_ : Usize} {finalRow : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hnb : NotBeforeInv mem laws s cs l)
    (clock : s.clock.val ≤ s2.clock.val)
    (hact_cases : ∀ j rj c0, ActiveRowInc mem laws s2 cs' (l ++ [.host he]) j rj c0 →
      (at_ = j ∧ finalRow = rj ∧ inc' = c0) ∨ (j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0))
    (hslot2_cases : ∀ j rj, SlotSome mem s2 j rj ↔
      (at_ = j ∧ finalRow = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj))
    (hr'_st : finalRow.state = .SynReceived)
    (hnb_row' : AcceptedSynTimers finalRow) : NotBeforeInv mem laws s2 cs' (l ++ [.host he]) :=
    { rto_floor := fun j rj c0 ha hrt => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact absurd hnb_row'.1 hrt
        · exact hnb.rto_floor j rj c0 ha0 hrt
      persist_floor := fun j rj c0 ha hpt => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact absurd hnb_row'.2.1 hpt
        · exact hnb.persist_floor j rj c0 ha0 hpt
      persist_at_una := fun j rj c0 ha hpt => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact (hpt hnb_row'.2.1).elim
        · exact (hnb.persist_at_una j rj c0 ha0).clock_mono clock hpt
      time_wait_exact := fun j rj c0 ha htw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hr'_st] at htw; cases htw
        · exact hnb.time_wait_exact j rj c0 ha0 htw
      time_wait_only := fun j rj hsj hne => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact ⟨hnb_row'.2.2.1, hnb_row'.2.2.2.2.2.2.2.2.1⟩
        · exact hnb.time_wait_only j rj hs_old hne
      user_timeout_valid := fun j rj hsj hut => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact absurd hnb_row'.2.2.2.2.2.2.1 hut
        · exact hnb.user_timeout_valid j rj hs_old hut
      idle_positive_and_eligible := fun j rj hsj hid => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact absurd hnb_row'.2.2.2.2.1 hid
        · exact hnb.idle_positive_and_eligible j rj hs_old hid
      idle_deadlines_exact := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · refine ⟨by rw [hnb_row'.2.2.2.2.1, hnb_row'.2.2.2.2.2.1, hnb_row'.2.2.2.2.2.2.1]; simp,
                  fun _ => hnb_row'.2.2.2.2.2.2.2.1,
                  fun _ => ⟨hnb_row'.2.2.2.2.2.1, hnb_row'.2.2.2.2.2.2.1, hnb_row'.2.2.2.2.2.2.2.1⟩,
                  fun _ => ⟨by
                              rw [hnb_row'.2.2.2.2.2.1]
                              exact hnb_row'.2.2.2.2.2.2.2.2.2.2.1.symm,
                            by
                              rw [hnb_row'.2.2.2.2.2.2.1]
                              exact hnb_row'.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩⟩
        · exact hnb.idle_deadlines_exact j rj hs_old
      rtt_min_floor := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact ⟨hnb_row'.2.2.2.2.2.2.2.2.2.2.2.2.1, hnb_row'.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        · exact hnb.rtt_min_floor j rj hs_old
      timers_wake_eq := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact hnb_row'.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        · exact hnb.timers_wake_eq j rj hs_old }

theorem dueInv_after_listen_syn
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s s2 : Tcp M Bf Rn Rw Ow}
    {cs cs' : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {he : HostEv Msg}
    {at_ : Usize} {finalRow : conn.Conn Bf Rn} {inc' : Inc Msg} {rx : Rx}
    {eff : U64}
    (hdue : DueInv mem laws s cs l)
    (hact_cases : ∀ j rj c0, ActiveRowInc mem laws s2 cs' (l ++ [.host he]) j rj c0 →
      (at_ = j ∧ finalRow = rj ∧ inc' = c0) ∨
        (j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0))
    (hslot2_cases : ∀ j rj, SlotSome mem s2 j rj ↔
      (at_ = j ∧ finalRow = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj))
    (hr'_owes : finalRow.owes = true)
    (hr'_rst : finalRow.reset = conn.Reset.None)
    (noPending : NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
      (entries inc'.log) inc'.start.isReopened)
    (hproto' : inc'.proto = [.received rx])
    (noAck : needsAck inc'.agreed [] rx = false)
    (finalClock : s2.clock = eff) (hclk_le : s.clock.val ≤ eff.val)
    (finalReports : s2.reports_owed = s.reports_owed)
    (finalFlight : finalRow.send.una = finalRow.send.max) :
    DueInv mem laws s2 cs' (l ++ [.host he]) := by
  have rowReady : RowReadyOrDeferred finalRow := Or.inl hr'_owes
  exact
    { owed_conn_replies := fun j rj c0 ha how => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact Or.inl hr'_owes
        · exact hdue.owed_conn_replies j rj c0 ha0 how
      active_open_syn_due := fun j rj c0 ha hst hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact Or.inl (Or.inl hr'_owes)
        · exact (hdue.active_open_syn_due j rj c0 ha0 hst hne).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by rw [finalClock]; omega)⟩)
      ack_deadline_armed := fun j rj c0 idx r0 ha hi hna hno => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hproto'] at hi
          cases idx with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq] at hi
            subst hi
            have hnf := noAck
            simp only [List.take_zero] at hna; rw [hnf] at hna; cases hna
          | succ _ => simp at hi
        · rcases hdue.ack_deadline_armed j rj c0 idx r0 ha0 hi hna hno with ⟨h1, h2, h3, h4⟩
          refine ⟨h1, h2, h3, ?_⟩
          rcases h4 with h4a | ⟨h4b1, h4b2, h4b3⟩ | h4c
          · exact Or.inl h4a
          · refine Or.inr (Or.inl ⟨h4b1, h4b2, ?_⟩)
            rcases h4b3 with hdb | hle
            · exact Or.inl (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdb)
            · exact Or.inr (by rw [finalClock]; exact Nat.le_trans hle hclk_le)
          · exact Or.inr (Or.inr h4c)
      unacked_rto_armed := fun j rj c0 t0 ha heo => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hproto'] at heo
          simp [earliestOutstanding, sndState, SndState.init, withPrefix, withPrefixAux, sndStep] at heo
        · obtain ⟨h1, h2⟩ := hdue.unacked_rto_armed j rj c0 t0 ha0 heo
          refine ⟨h1, ?_⟩
          rcases h2 with h2a | h2b | h2c
          · exact Or.inl h2a
          · exact Or.inr (Or.inl h2b)
          · exact Or.inr (Or.inr (h2c.clock_mono (by rw [finalClock]; exact hclk_le)))
      unacked_retransmit_armed := fun j rj c0 ha hlt => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [finalFlight] at hlt; exact absurd hlt (Nat.lt_irrefl _)
        · exact (hdue.unacked_retransmit_armed j rj c0 ha0 hlt).imp id
            (fun h => h.imp (fun hfar => hfar.clock_mono (by rw [finalClock]; exact hclk_le)) id)
      zwp_armed := fun j rj c0 b ha hpw hb => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact ⟨fun _ => Or.inl rowReady, fun _ => Or.inl rowReady⟩
        · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hb
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rcases h1 h with ha1 | hb1 | hrt_zwp | hc1
            · exact Or.inl ha1
            · exact Or.inr (Or.inl hb1)
            · exact Or.inr (Or.inr (Or.inl hrt_zwp))
            · exact Or.inr (Or.inr (Or.inr (hc1.clock_mono (by rw [finalClock]; exact hclk_le))))
          · rcases h2 h with ha1 | hb1 | hc1
            · exact Or.inl ha1
            · exact Or.inr (Or.inl hb1)
            · exact Or.inr (Or.inr (hc1.clock_mono (by rw [finalClock]; exact hclk_le)))
      fin_queued_progress := fun j rj c0 ha hfq => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact Or.inl rowReady
        · rcases hdue.fin_queued_progress j rj c0 ha0 hfq with h1 | h2 | h3 | h4
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr (by rw [finalClock]; omega)))
      fin_queued_ready := fun j rj c0 ha queued acknowledged empty hfree => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact Or.inl hr'_owes
        · exact hdue.fin_queued_ready j rj c0 ha0 queued acknowledged empty hfree
      unsent_progress := fun j rj c0 ha hft hns hb hu => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact Or.inl rowReady
        · rcases hdue.unsent_progress j rj c0 ha0 hft hns hb hu with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (by rw [finalClock]; omega))
      pending_reset_tracked := fun j rj hsj hrstj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact absurd hr'_rst hrstj
        · exact hdue.pending_reset_tracked j rj hs_old hrstj
      pending_report_pullable := fun j rj c0 ha hnp => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact False.elim (hnp noPending)
        · rw [finalReports]; exact hdue.pending_report_pullable j rj c0 ha0 hnp }

/-- The selected listener's native acceptance and the exact record replacement. -/
def ListenSynAcceptFacts {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s s' : Tcp M Bf Rn Rw Ow) (cs cs' : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (at_ : Usize) (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) : Prop :=
  ∃ (row' : conn.Conn Bf Rn) (sg : arrive.Seg) (ends : conn.Ends) (eff : U64) (tsOff : U32)
    (init : List (Inc Msg)) (inc inc' : Inc Msg) (rx : Rx) (more : RecvMore),
    user.Conn.accept_syn mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff }
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff =
      ok row' ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
    (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some { row' with incarnation.send_cold := { row'.send_cold with ts_offset := tsOff } }) ∧
    cs (slotRecordId at_ row) = init ++ [inc] ∧
    cs' (slotRecordId at_ row) = init ++ [inc'] ∧
    (∀ n, n ≠ slotRecordId at_ row → n ∈ names (toHostLog l) → cs' n = cs n) ∧
    (∀ e ∈ entries inc.log, ListenEntryOk row.bound e) ∧
    inc.proto = [] ∧ entries inc'.log = entries inc.log ++ [.received rx more] ∧
    inc'.proto = [.received rx] ∧
    (row.now.val ≤ eff.val ∧ row'.now = eff) ∧
    row'.agreed.send_mss ≠ 0#u64

/-- The taken listener arrival carries the exact post-step witness for the
selected record update. -/
def ListenSynAcceptResult {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) (at_ : Usize) (row : conn.Conn Bf Rn)
    (decoded : fictionet_proto_tcp.segment.Decoded) : Prop :=
  let r := tcpHostForm config.receive_bytes key
  ∃ s' es cs', (tcpTakes mem).arrive s now b = ok (.Done, s') ∧
    TcpTopRel mem laws config key s' (l ++ es) (h ++ .below b :: answer .Done) ∧
    r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
    (HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key s' cs' (l ++ es) ∧
      NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es)) ∧
    ListenSynAcceptFacts mem s s' cs cs' l at_ row decoded

theorem ListenSynAcceptResult.arriveObl {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    (accepted : ListenSynAcceptResult mem laws config key s cs l h now b at_ row decoded) :
    ArriveObl mem laws config key s l h now b := by
  obtain ⟨s', es, _, arrived, rel, atTime, onTime, _, _⟩ := accepted
  refine ⟨.Done, s', arrived, trivial, Or.inl ⟨es, rel, atTime, onTime, ?_, ?_⟩⟩
  · intro impossible
    cases impossible
  · intro _ impossible
    cases impossible

theorem arrive_transport_listen_syn_with_records {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hrst : seg.header.flags.rst = false)
    (hack : seg.header.flags.ack = false)
    (hsyn : seg.header.flags.syn = true)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hmss_oc : TcpProtoSpec.OptionChoice seg.mssValues (decoded.options.mss.map (·.val)))
    (hws_oc : TcpProtoSpec.OptionChoice seg.wsValues (decoded.options.window_scale.map (·.val)))
    (hts_oc : TcpProtoSpec.OptionChoice seg.tsValues
      (decoded.options.timestamps.map fun ts => (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)))
    (hsp_oc : TcpSegmentRfc.isYes decoded.options.sack_permitted = seg.hasSackPermitted)
    (hsegIn_bytes : segIn.bytes = tcpOcts bytes.val)
    (hsegIn_loc : segIn.ip.localAddress = tcpToAddr dstA)
    (hsegIn_opts : segIn.ip.ipOptions = [])
    (hsourceMatch : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA))
    (hsegIn_ret : segIn.facts.returnRoute = none)
    (hdisc_false : TcpProtoSpec.discardsSyn
      ({ segment := seg, broadcastDestination := segIn.facts.broadcastDestination,
         sourceValid := segIn.facts.sourceValid, more := segIn.facts.more,
         ce := segIn.facts.ce, returnRoute := segIn.facts.returnRoute,
         sourceUnspecified := unspecifiedSource (tcpToAddr srcA) } : TcpProtoSpec.Arrival) = false)
    (hnotGroup : segIn.facts.broadcastDestination = false)
    (hloc_grp_false : (netSwap (netOf net)).localGroup = false)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (usableMss : ListenSynMssUsable row decoded)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (pre : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
      RowsInv mem laws config key s cs l ∧ NotBeforeInv mem laws s cs l ∧ DueInv mem laws s cs l) :
    ListenSynAcceptResult mem laws config key s cs l h now (.Upward (.Transport proto dg)) at_ row decoded := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  have hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := by
    intro entry member time recorded
    have before := hRel.clock_inv.host_time_le entry member time recorded
    rw [hRel.clock_inv.clock_eq] at before
    exact Nat.le_trans before (Nat.le_max_right _ _)
  obtain ⟨eff, ts_off, s2, row', sg, ends, heff, harr, -, hsg_seq, hsg_flags, hsg_window, hsg_stamps, -, hhel, hher,
      hhen, htsOffset, hacc, finalOwed, finalOwedStart, finalOwedLen, finalKey, finalTurn, finalReports,
      finalAdvice, finalDeferred, finalDeferredAt, finalClock, finalCount, finalSelected, finalOther⟩ :=
    arrive_listen_syn_step now proto dg net bytes syns ce decoded seg at_ row hRel hdec hign hfind hslot hlis
      hrst hack hsyn hrec_raw hseg_hdr usableMss htake_arr
  obtain ⟨hreads, hrows, hnb, hdue⟩ := pre
  have hwf_at := hrows.slot_wf at_ row hslot
  obtain ⟨-, inc, hlast_inc, hrm_old, hgen_pos⟩ := hwf_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hlast_inc
  have hrec_nm := hreads.1 (slotRecordId at_ row) hrm_old.in_names
  rw [hcs_nm] at hrec_nm
  have hfl : inc.start = .fresh ∨ inc.start = .listen :=
    inc_start_fresh_or_listen hrec_nm (hrm_old.listen_sync hlis).2.2.1
  have hnot_reop : inc.start ≠ .reopened := by rcases hfl with h1 | h1 <;> rw [h1] <;> decide
  have hinc_ok : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    hrec_nm.2.2.2.2.2.2.2.2 inc (by simp)
  have hls := hrm_old.listen_sync hlis
  have hent_ok : ∀ e ∈ entries inc.log, ListenEntryOk row.bound e := by
    intro e he
    have known := hls.2.2.2.2.1 e he
    cases e with
    | user _ call =>
      cases call with
      | receive data => cases data <;> exact known
      | _ => exact known
    | refused _ call _ => cases call <;> exact known
    | _ => exact known
  have hno_addr : ∀ e ∈ inc.own, e.addressed = false ∧ e.ends = none := by
    intro e member
    let tagged := subLog (slotRecordId at_ row) (toHostLog l)
    let prior := (init.map fun c => c.own).flatten
    have events : tagged.map Tagged.ev = prior ++ inc.own := by
      simpa [tagged, prior, List.map_append, List.flatten_append] using hrec_nm.2.2.2.2.2.1
    obtain ⟨k, inOwn, indexed⟩ := List.getElem_of_mem member
    let i := prior.length + k
    have inLog : i < tagged.length := by
      have lengths := congrArg List.length events
      simp [i] at lengths ⊢
      omega
    have read : tagged[i]? = some tagged[i] := List.getElem?_eq_getElem inLog
    obtain ⟨_, _, tagOk⟩ := hrec_nm.2.2.2.2.2.2.2.1 i _ read
    have same : tagged[i].ev = e := by
      have mapped : (tagged.map Tagged.ev)[i]? = some tagged[i].ev := by
        rw [List.getElem?_map, read]; rfl
      rw [events, List.getElem?_append_right (by dsimp [i]; omega)] at mapped
      simp only [i, Nat.add_sub_cancel_left] at mapped
      rw [List.getElem?_eq_getElem inOwn, indexed, Option.some.injEq] at mapped
      exact mapped.symm
    have noPair : tagged[i].pair = none := by
      apply hls.2.2.2.2.2
      have offset : tagged.length - inc.own.length = prior.length := by
        have lengths := congrArg List.length events
        simp at lengths
        omega
      change tagged[i] ∈ tagged.drop (tagged.length - inc.own.length)
      rw [offset]
      apply List.mem_of_getElem? (i := k)
      rw [List.getElem?_drop]
      exact read
    have unaddressed : e.addressed = false := by
      cases addressed : e.addressed with
      | false => rfl
      | true =>
        have hp := tagOk.2.1 (by rwa [same])
        rw [noPair] at hp
        cases hp
    refine ⟨unaddressed, ?_⟩
    cases e with
    | entry x => cases x <;> simp_all [Ev.addressed, Ev.ends]
    | dropped _ _ _ => simp [Ev.addressed] at unaddressed
    | reset _ _ _ => simp [Ev.addressed] at unaddressed
  have hclean : ListenClean l (slotRecordId at_ row) row.bound inc :=
    ⟨hls.2.2.1, hno_addr, hent_ok, hls.2.2.2.2.2⟩
  -- The carried listener events keep their original host times.
  have ht_le : ∀ e ∈ entries inc.log, e.time ≤ t :=
    TcpLayerTopDataRelOnTime.inc_entries_time_le_of_host_le hreads hhost_le hrm_old.in_names
      inc (by rw [hcs_nm]; simp)
  -- `hloc_bound` from `find_for` matching `at_`
  obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
  obtain ⟨res_f, hres_f, hsome_f, -⟩ := find_for_spec laws.rows s n_cnt hcnt net
    decoded.fields.source_port decoded.fields.destination_port
  rw [hfind] at hres_f; obtain rfl := ok_inj hres_f
  obtain ⟨row_f, ⟨_, _, _, hrf_at⟩, hm_f⟩ := hsome_f at_ rfl
  have hrow_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hrf_eq : row_f = row := Option.some.inj (ok_inj (hrf_at.symm.trans hrow_at))
  rw [hrf_eq] at hm_f
  have hml : MatchesPeerListen row net decoded.fields.destination_port ∧
      ∀ j r', SlotSome mem s j r' → ¬ MatchesPeerConn r' net decoded.fields.source_port decoded.fields.destination_port := by
    rcases hm_f with hc | hl
    · exact False.elim (by simp [MatchesPeerConn, HasFourTuple, hlis] at hc)
    · exact hl
  have hloc_bound : ∀ a, boundToAddr row.bound = some a → (netSwap (netOf net)).localAddress = a := by
    intro a ha
    have hbd := hml.1.2.2
    cases hrb : row.bound with
    | Any => rw [hrb] at ha; cases ha
    | V4 b4 =>
      rw [hrb] at ha hbd
      cases hnn : net with
      | V4 s4 d4 =>
        rw [hnn] at hbd
        simp [boundToAddr] at ha
        subst a
        simp only [hbd, netSwap, netOf, TcpProtoSpec.Network.localAddress, boundToAddr]
      | V6 _ _ => rw [hnn] at hbd; cases hbd
    | V6 b6 =>
      rw [hrb] at ha hbd
      cases hnn : net with
      | V4 _ _ => rw [hnn] at hbd; cases hbd
      | V6 s6 d6 =>
        rw [hnn] at hbd
        simp [boundToAddr] at ha
        subst a
        simp only [hbd, netSwap, netOf, TcpProtoSpec.Network.localAddress, boundToAddr]
  -- Build `arr`, `rx`, `more`, `agreed'`, `inc'`, `he`, `cs'`
  let pair' : Lookup.Pair AddressesRoutes.Address :=
    ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
     ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩
  let arr : HostForm.Arriving :=
    { source := tcpToAddr srcA, destination := tcpToAddr dstA, s := segIn, seg := seg }
  have ht_eff : t = eff.val := by
    rw [heff, hRel.clock_inv.clock_eq]
    show max now.val (r.latest l) = max (r.latest l) now.val; exact Nat.max_comm _ _
  have rowFacts :=
    @accept_syn_row_wf M Bf Rn Rw Ow mem laws config key s cs l at_ row row'
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff hrows hnb hslot hlis hacc
  have hcms' := rowFacts.1
  have hr'_st := rowFacts.2.1
  have hr'_gen := rowFacts.2.2.1
  have hr'_rst := rowFacts.2.2.2.1
  have hr'_rep := rowFacts.2.2.2.2.1
  have hr'_rep_cl := rowFacts.2.2.2.2.2.1
  have hr'_owes := rowFacts.2.2.2.2.2.2.1
  have hr'_cm_def := rowFacts.2.2.2.2.2.2.2.1
  have hr'_nega := rowFacts.2.2.2.2.2.2.2.2.1
  have bufferFacts := rowFacts.2.2.2.2.2.2.2.2.2
  have hr'_rxsh := bufferFacts.1
  have hr'_smax := bufferFacts.2.1
  have hring_r' := bufferFacts.2.2.1
  have hring_s' := bufferFacts.2.2.2.1
  have hrb_len' := bufferFacts.2.2.2.2.1
  have hsb_len' := bufferFacts.2.2.2.2.2.1
  have her_len' := bufferFacts.2.2.2.2.2.2.1
  have hsk_len' := bufferFacts.2.2.2.2.2.2.2.1
  have hsk_inv' := bufferFacts.2.2.2.2.2.2.2.2.1
  have her_inv' := bufferFacts.2.2.2.2.2.2.2.2.2.1
  have timerFacts := bufferFacts.2.2.2.2.2.2.2.2.2.2
  have had' := timerFacts.1
  have hch' := timerFacts.2.1
  have hka_b' := timerFacts.2.2.1
  have hut_b' := timerFacts.2.2.2.1
  have hidle_iff' := timerFacts.2.2.2.2.1
  have hft_wf' := timerFacts.2.2.2.2.2.1
  have hnb_row' := timerFacts.2.2.2.2.2.2.1
  have retransLimits := timerFacts.2.2.2.2.2.2.2.1
  have receiveShift := timerFacts.2.2.2.2.2.2.2.2
  let rx : Rx :=
    { t := t, arrival := arr.arrival, bytes := tcpOcts bytes.val,
      d := { action := .process, verdict := .accept, inWindow := true, invalidate := false,
             queued := [], rttSampleTicks := none,
             tsVal := decoded.options.timestamps.map (fun ts => UInt32.ofNat ts.value.val),
             rstEcho := none, ceHonored := false, rcvNxt := 0, rcvWnd := 0 } }
  let more : RecvMore := { localAddress := tcpToAddr dstA, ipOptions := [] }
  let net' : TcpProtoSpec.Network := netSwap (netOf net)
  let agreed' : Agreed :=
    { sendMss := match decoded.options.mss with | none => defaultSendMss net'.version | some m => m.val
      rcvShift := row'.agreed.receive_shift.val
      sndShift := row'.agreed.send_shift.val
      tsOk := match row'.agreed.stamps with | .On => true | .Off => false
      pawsEnabled := true }
  let inc' : Inc Msg := { inc with pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] }
  let nm := slotRecordId at_ row
  let he : HostEv Msg := .conn nm ⟨some pair', none, .entry (.received rx more)⟩
  have pairEq : arr.pair = pair' := by
    simp [arr, pair', HostForm.Arriving.pair, hseg_hdr]
  have acceptedIncarnation :
      inc'.proto = [.received rx] ∧
      inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig ∧
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) nm row' inc' := by
    have matched :=
      accept_syn_rowMatchesInc_core (mem := mem) (laws := laws) (config := config)
        (key := key) (arr := arr) hrm_old hclean hlis hnet_of
        hhel (hhel.trans hml.1.2.1.symm) hher hhen hsg_seq hsg_flags hsg_stamps hsg_window hacc
        hinc_ok hnot_reop hfl ht_le hloc_bound ⟨rfl, hsegIn_ret⟩
        pairEq hrec_raw hseg_hdr hmss_oc hws_oc hts_oc hsp_oc
        hdisc_false hloc_grp_false hrst hack hsyn ht_eff
    dsimp only at matched
    rw [pairEq] at matched
    exact matched
  obtain ⟨hproto', hinc'_ok, hrm_new⟩ := acceptedIncarnation
  let cs' : Nat → List (Inc Msg) :=
    fun n => if n = nm then init ++ [inc'] else if n ∈ names (toHostLog l) then cs n else []
  let xs : List LayerEv := .below (.Upward (.Transport proto dg)) :: answer .Done
  have acceptedFacts : row'.now = eff ∧ row'.ends = ends := by
    obtain ⟨actual, accepted, -, -, endsEq, -, nowEq, -⟩ :=
      accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        (bufLaw laws) { row with now := eff } decoded.options.mss decoded.options.window_scale
        decoded.options.sack_permitted sg ends eff
    rw [hacc] at accepted
    have same : row' = actual := ok_inj accepted
    rw [same]
    exact ⟨nowEq, endsEq⟩
  obtain ⟨hr'_now, hr'_ends⟩ := acceptedFacts
  let finalRow : conn.Conn Bf Rn :=
    { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
  have matchedFinalRow : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) nm finalRow inc' := by
    cases hrm_new
    constructor <;> assumption
  have offsetValue : ts_off.val = (tcpTsOffset key
      (match ends.network with
        | .V4 source destination => TcpProtoSpec.Network.ipv4 source.bv destination.bv
        | .V6 source destination => TcpProtoSpec.Network.ipv6 source.bv destination.bv)
      (UInt16.ofNat ends.local_port.val) (UInt16.ofNat ends.remote_port.val)) % 4294967296 := by
    obtain ⟨computed, evaluated, value⟩ := TcpLayerTopTimersEmitRow.ts_offset_spec s.key ends
    rw [htsOffset] at evaluated
    have equal := ok_inj evaluated
    rw [equal, ← hRel.clock_inv.key_eq]
    calc
      computed.val = computed.val % 4294967296 :=
        (Nat.mod_eq_of_lt (show computed.val < 4294967296 from computed.hBounds)).symm
      _ = _ := congrArg (fun n => n % 4294967296) value
  obtain ⟨hkept', hclk_inv', hqueue', hreads', hAt, hOnTime_of_rows⟩ :=
    arrive_listen_syn_host_and_ontime (s2 := s2) (row' := finalRow) now eff proto dg srcA dstA net bytes segIn decoded seg rx more agreed'
      hRel hreads hrows hslot hlis hcs_nm hclean hfind hnet_of heff hhost_le rfl rfl hsegIn_bytes.symm rfl rfl
      rfl rfl hsegIn_loc hsegIn_opts hsourceMatch hseg_hdr hdisc_false hnotGroup hrst hack hsyn hbelow_eq hinc'_ok
      finalOwed finalOwedStart finalOwedLen finalKey finalTurn finalReports finalAdvice finalDeferred finalDeferredAt finalClock finalCount finalSelected finalOther
      hr'_st hr'_gen hr'_now hr'_rst hr'_rep hr'_cm_def hr'_nega
      (by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
          -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr'_hold, -⟩ :=
          accept_syn_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            (bufLaw laws) { row with now := eff } row' decoded.options.mss decoded.options.window_scale
            decoded.options.sack_permitted sg ends eff hlis hacc
        exact hr'_hold)
  -- Helper lemmas for `RowsInv`, `NotBeforeInv`, `DueInv` on `s2`
  have ⟨n_s, hn_s, hlt_s, _⟩ := hslot
  have hslot2_cases : ∀ j rj, SlotSome mem s2 j rj ↔
      (at_ = j ∧ finalRow = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n1, hn1, hlt1, hr1⟩
      by_cases hja : j = at_
      · subst hja; rw [finalSelected] at hr1; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr1)⟩
      · rw [finalOther j hja] at hr1; exact Or.inr ⟨hja, n1, finalCount.symm.trans hn1, hlt1, hr1⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n1, hn1, hlt1, hr1⟩)
      · exact ⟨n_s, finalCount.trans hn_s, hlt_s, finalSelected⟩
      · exact ⟨n1, finalCount.trans hn1, hlt1, by rw [finalOther j hne]; exact hr1⟩
  have hrid : slotRecordId at_ finalRow = nm := by simp [slotRecordId, nm, finalRow, hr'_gen]
  have hslot_ne_nm : ∀ j rj, j ≠ at_ → SlotSome mem s j rj → slotRecordId j rj ≠ nm := fun j rj hja _ heq =>
    hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hthl : toHostLog (l ++ [.host he]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  have hnames' : ∀ n, n ∈ names (toHostLog (l ++ [.host he])) ↔ n ∈ names (toHostLog l) := by
    intro n; rw [hthl, TcpLayerTopHandshakeHostLog.names_append]
    simp only [names, he, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h1 => h1.elim id (fun h2 => by rw [h2]; exact hrm_old.in_names), Or.inl⟩
  have hostSuffix : toHostLog (l ++ [.host he]) = toHostLog l ++
      ([⟨some pair', none, .entry (.received rx more)⟩] : List (Tagged Msg)).map (HostEv.conn nm) :=
    hthl
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) n r0 c0 :=
    fun _ _ _ different matched =>
      TcpLayerTopCloseHelpers.rmi_other_slot (laws := laws) different hostSuffix matched
  have hrm_other_back : ∀ n r0 c0, n ≠ nm →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 :=
    fun _ _ _ different matched =>
      TcpLayerTopCloseHelpers.rmi_other_slot_back (laws := laws) different hostSuffix matched
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s2 cs' (l ++ [.host he]) j rj c0 →
      (at_ = j ∧ finalRow = rj ∧ inc' = c0) ∨ (j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0) := by
    clear *- hslot2_cases hrid hslot_ne_nm hnames' hrm_other_back
    intro j rj c0 ⟨hsj, hne, hgl, hm⟩
    rcases (hslot2_cases j rj).mp hsj with ⟨sameSlot, sameRow⟩ | ⟨hja, hs_old⟩
    · have sameName : slotRecordId j rj = nm := by rw [← sameSlot, ← sameRow, hrid]
      rw [sameName] at hgl
      simp only [cs', ↓reduceIte, List.getLast?_append_of_ne_nil init (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hgl
      exact Or.inl ⟨sameSlot, sameRow, hgl⟩
    · have hnm_ne := hslot_ne_nm j rj hja hs_old
      have hnm_l := (hnames' _).mp hm.in_names
      simp only [cs', hnm_ne, hnm_l, ↓reduceIte] at hgl
      exact Or.inr ⟨hja, hs_old, hne, hgl, hrm_other_back _ _ _ hnm_ne hm⟩
  have reopenNoSynData : ∀ n ∈ names (toHostLog (l ++ [.host he])), ∀ c ∈ cs' n,
      ∀ y m, (c.start = .reopened ∧
        c.carried.getLast? = some (.entry (.received y m))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro n hn c0 hc0 y m hcar
    have hn_l := (hnames' n).mp hn
    by_cases hnn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with h1 | rfl
      · exact hrows.reopen_no_syn_data nm hn_l c0 (by rw [hcs_nm]; exact List.mem_append_left _ h1) y m hcar
      · exact hrows.reopen_no_syn_data nm hn_l inc (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)) y m hcar
    · simp only [cs', hnn, hn_l, ↓reduceIte] at hc0
      exact hrows.reopen_no_syn_data n hn_l c0 hc0 y m hcar
  have listenStartClean : ∀ n ∈ names (toHostLog (l ++ [.host he])), ∀ c ∈ cs' n,
      nextStart c.toConn = .listen → proj (entries (startPrefix c.agreed c.log)) = [] := by
    intro n hn c0 hc0 next
    have named := (hnames' n).mp hn
    by_cases same : n = nm
    · subst n
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with prior | rfl
      · exact hrows.listen_start_clean nm named c0
          (by rw [hcs_nm]; exact List.mem_append_left _ prior) next
      · have proto : inc'.toConn.proto = [.received rx] := hproto'
        simp [nextStart, proto, rx] at next
    · simp only [cs', same, named, ↓reduceIte] at hc0
      exact hrows.listen_start_clean n named c0 hc0 next
  have allSynsWindowScale : ∀ n ∈ names (toHostLog (l ++ [.host he])), ∀ c ∈ cs' n,
      crossingSyns c.proto = false →
      (∀ a ∈ ourSyns c.proto, ∀ b ∈ ourSyns c.proto, a.wsValues.isEmpty = b.wsValues.isEmpty) ∧
      (∀ a ∈ peerSyns c.proto, ∀ b ∈ peerSyns c.proto, a.wsValues.isEmpty = b.wsValues.isEmpty) := by
    intro n hn c0 hc0 hnc
    have hn_l := (hnames' n).mp hn
    by_cases hnn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with h1 | rfl
      · exact hrows.all_syns_ws nm hn_l c0 (by rw [hcs_nm]; exact List.mem_append_left _ h1) hnc
      · have emptySent : ourSyns inc'.proto = [] := by rw [hproto']; rfl
        have peer : peerSyns inc'.proto = [seg] := by
          rw [hproto']
          have rxSeg : rx.seg = seg := rfl
          have initial : rx.seg.isInitialSyn = true := by
            rw [rxSeg]
            simp [Segment.isInitialSyn, Segment.isSyn, hsyn, hrst, hack]
          have notAck : rx.seg.isSynAck = false := by
            rw [rxSeg]
            simp [Segment.isSynAck, Segment.isSyn, hsyn, hrst, hack]
          simp only [rxSeg] at initial notAck
          have action : rx.d.action = .process := rfl
          simp [peerSyns, withPrefix, withPrefixAux, rxs, Event.rx?,
            initial, notAck, rxSeg, action]
        constructor
        · intro sent member
          rw [emptySent] at member
          cases member
        · intro first firstMember second secondMember
          rw [peer, List.mem_singleton] at firstMember secondMember
          rw [firstMember, secondMember]
    · simp only [cs', hnn, hn_l, ↓reduceIte] at hc0
      exact hrows.all_syns_ws n hn_l c0 hc0 hnc
  have hrows' : RowsInv mem laws config key s2 cs' (l ++ [.host he]) :=
    { count_ok := by obtain ⟨n0, h1, h2⟩ := hrows.count_ok; exact ⟨n0, finalCount.trans h1, h2⟩
      gen_mono := fun j rj g hsj hmem => by
        have hmem_l := (hnames' _).mp hmem
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · rw [hr'_gen]; exact hrows.gen_mono at_ row g hslot hmem_l
        · exact hrows.gen_mono j rj g hs_old hmem_l
      cold_mask_sound := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact hcms'
        · exact hrows.cold_mask_sound j rj hs_old
      live_no_reset := fun j rj hsj hne => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact hr'_rst
        · exact hrows.live_no_reset j rj hs_old hne
      live_no_close_report := fun j rj hsj hne => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact hr'_rep_cl
        · exact hrows.live_no_close_report j rj hs_old hne
      est_fin_none := fun j rj hsj established => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · rw [hr'_st] at established; cases established
        · exact hrows.est_fin_none j rj hs_old established
      est_recv_fin := fun j rj hsj established => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · rw [hr'_st] at established; cases established
        · exact hrows.est_recv_fin j rj hs_old established
      rx_shift_eq := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact hr'_rxsh
        · exact hrows.rx_shift_eq j rj hs_old
      pre_sync_clean := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rw [hr'_st] at h <;> cases h
        · exact hrows.pre_sync_clean j rj hs_old
      send_max_le_buf := fun j rj hsj hft => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact hr'_smax
        · exact hrows.send_max_le_buf j rj hs_old hft
      retrans_limits_wf := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, prior⟩
        · exact retransLimits
        · exact hrows.retrans_limits_wf j rj prior
      ts_offset_sync := fun j rj hsj hft => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, prior⟩
        · dsimp only [finalRow]
          rw [hr'_ends]
          exact offsetValue
        · exact hrows.ts_offset_sync j rj prior hft
      receive_shift_sync := fun j rj hsj hft => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, prior⟩
        · dsimp only [finalRow]
          rw [hr'_st]
          cases scaling : row'.agreed.scaling <;>
            simpa only [scaling] using receiveShift
        · exact hrows.receive_shift_sync j rj prior hft
      syn_una_iss_sync := fun j rj hsj hft => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · have seated : finalRow.send.una = finalRow.send.iss := by
            obtain ⟨actual, accepted, -, -, -, -, -, -, -, -, -, -, -, -, iss, una, -⟩ :=
              accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst
                (bufLaw laws) { row with now := eff } decoded.options.mss
                decoded.options.window_scale decoded.options.sack_permitted sg ends eff
            rw [hacc] at accepted
            have same : row' = actual := ok_inj accepted
            change row'.send.una = row'.send.iss
            rw [same]
            exact una.trans iss.symm
          exact ⟨fun _ => seated, fun _ => Or.inr (Or.inl hr'_st)⟩
        · exact hrows.syn_una_iss_sync j rj hs_old hft
      reopen_no_syn_data := reopenNoSynData
      listen_start_clean := listenStartClean
      all_syns_ws := allSynsWindowScale
      slot_wf := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hs_old⟩
        · have noClosed : finalRow.state ≠ .Closed := fun closed => by rw [hr'_st] at closed; cases closed
          have noListen : finalRow.state ≠ .Listen := fun listen => by rw [hr'_st] at listen; cases listen
          refine ⟨hring_r', hring_s', hrb_len', hsb_len', her_len', hsk_len', hsk_inv', her_inv',
            had', hch', hka_b', hut_b', hidle_iff',
            fun hcl => (noClosed hcl).elim, fun hl => (noListen hl).elim, fun _ => ?_⟩
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29⟩ := hft_wf'
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
            a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
            inc', by rw [hrid]; simp [cs'], (by simpa only [hrid] using matchedFinalRow), by rw [hr'_gen]; exact hgen_pos⟩
        · have hw := hrows.slot_wf j rj hs_old
          have hnm_ne := hslot_ne_nm j rj hja hs_old
          refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
          · intro hl
            obtain ⟨hwk, c0, hgl, hm, hg⟩ := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl
            exact ⟨hwk, c0, by simp [cs', hnm_ne, hm.in_names, hgl], hrm_other _ _ _ hnm_ne hm, hg⟩
          · intro hft
            obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
                a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hgl, hm, hg⟩ :=
              hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
              c0, by simp [cs', hnm_ne, hm.in_names, hgl], hrm_other _ _ _ hnm_ne hm, hg⟩
      closed_inc_ended := fun n hn c0 hc0 hnot => by
        have hn_l := (hnames' n).mp hn
        have hc_old : c0 ∈ cs n := by
          by_cases hnn : n = nm
          · subst n
            simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with h1 | rfl
            · rw [hcs_nm]; exact List.mem_append_left _ h1
            · apply False.elim
              apply hnot
              refine ⟨at_, finalRow, (hslot2_cases at_ finalRow).mpr (Or.inl ⟨rfl, rfl⟩),
                ?_, hrid, matchedFinalRow⟩
              rw [hr'_st]
              intro impossible
              cases impossible
          · simp only [cs', hnn, hn_l, ↓reduceIte] at hc0; exact hc0
        have hnot_old : ¬ ActiveRowOwns mem laws s l n c0 := by
          rintro ⟨j, rj, hsj, hne_cl, hid, hrmj⟩
          by_cases hja : j = at_
          · subst hja
            have rj_eq : rj = row := by
              obtain ⟨_, _, _, h1⟩ := hsj; exact Option.some.inj (ok_inj (h1.symm.trans hrow_at))
            subst rj_eq
            have hn_eq : n = nm := hid.symm
            subst hn_eq
            simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with h1 | rfl
            · have hlk := hrec_nm.2.1
              have := ended_of_mem_init_linked init inc hlk c0 h1
              rw [hrmj.not_ended] at this; cases this
            · have differentLength : inc'.own.length ≠ inc.own.length := by simp [inc']
              have incarnationEq : inc' = inc := by
                rw [hcs_nm] at hc_old
                rcases List.mem_append.mp hc_old with previous | last
                · have endedOld := ended_of_mem_init_linked init inc hrec_nm.2.1 inc' previous
                  rw [hrmj.not_ended] at endedOld
                  cases endedOld
                · exact List.mem_singleton.mp last
              exact differentLength (congrArg (fun z : Inc Msg => z.own.length) incarnationEq)
          · have hnm_ne := hslot_ne_nm j rj hja hsj
            rw [hid] at hnm_ne
            exact hnot ⟨j, rj, (hslot2_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne_cl, hid,
              hrm_other n rj c0 hnm_ne hrmj⟩
        obtain ⟨ended, endpointTrace, -⟩ := hrows.closed_inc_ended n hn_l c0 hc_old hnot_old
        refine ⟨ended, endpointTrace, fun recoverable => ?_⟩
        exact TcpLayerTopCloseHelpers.closed_inc_ack_of_recoverable hreads'
          (reopenNoSynData n hn) (listenStartClean n hn)
          (allSynsWindowScale n hn c0 hc0)
          (fun e member t time => by
            rw [← hclk_inv'.clock_eq]
            exact hclk_inv'.host_time_le e member t time)
          recoverable hn hc0 ended
      unique_tcb := fun i j r1 r2 hij hs1 hs2 hft1 hft2 => by
        have hno_match_ends : ∀ k rk, SlotSome mem s k rk → HasFourTuple rk.state → rk.ends ≠ ends := by
          intro k rk hsk hftk heq
          apply hml.2 k rk hsk
          refine ⟨hftk, by rw [heq, hhel], by rw [heq, hher], ?_⟩
          rw [heq, hhen]; cases net <;> simp [swapNet]
        rcases (hslot2_cases i r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1'⟩ <;>
        rcases (hslot2_cases j r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2'⟩
        · exact False.elim (hij rfl)
        · rw [hr'_ends]; exact (hno_match_ends j r2 hs2' hft2).symm
        · rw [hr'_ends]; exact hno_match_ends i r1 hs1' hft1
        · exact hrows.unique_tcb i j r1 r2 hij hs1' hs2' hft1 hft2
      unique_listen := fun i j r1 r2 hij hs1 hs2 hl1 hl2 hp => by
        rcases (hslot2_cases i r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1'⟩ <;>
        rcases (hslot2_cases j r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2'⟩
        · exact False.elim (hij rfl)
        · rw [hr'_st] at hl1; cases hl1
        · rw [hr'_st] at hl2; cases hl2
        · exact hrows.unique_listen i j r1 r2 hij hs1' hs2' hl1 hl2 hp
      reopen_saved_sync := fun j rj c0 ha hftw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨hja, ha0⟩
        · rw [hnb_row'.2.2.2.2.2.2.2.2.2.1] at hftw; cases hftw
        · have h0 := hrows.reopen_saved_sync j rj c0 ha0 hftw
          have hnm_ne := hslot_ne_nm j rj hja ha0.1
          have hnm_l := (hnames' _).mp (hrm_other _ _ _ hnm_ne ha0.2.2.2).in_names
          simpa [cs', hnm_ne, hnm_l] using h0 }
  have hnb' := listen_syn_not_before hnb (by rw [finalClock]; exact hclk_le)
    hact_cases hslot2_cases hr'_st hnb_row'
  have hdue' : DueInv mem laws s2 cs' (l ++ [.host he]) :=
    dueInv_after_listen_syn hdue hact_cases hslot2_cases hr'_owes hr'_rst
      matchedFinalRow.no_pending_obl hproto' (needsAck_listen_syn agreed' rx rfl rfl)
      finalClock hclk_le finalReports
      (by
        obtain ⟨actual, accepted, -, -, -, -, -, -, -, -, -, -, -, -, -, una, -, maxEq, -⟩ :=
          accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            (bufLaw laws) { row with now := eff } decoded.options.mss
            decoded.options.window_scale decoded.options.sack_permitted sg ends eff
        rw [hacc] at accepted
        have same : row' = actual := ok_inj accepted
        change row'.send.una = row'.send.max
        rw [same]
        exact una.trans maxEq.symm)
  have hRel2 : TcpTopRel mem laws config key s2 (l ++ [.host he]) (h ++ xs) :=
    ⟨hkept', hclk_inv', hqueue', ⟨cs', hreads', hrows', hnb', hdue'⟩,
      hRel.no_wire_close.appendCalls (NoWireClose.conn (by intro _ equal; cases equal)),
      hRel.open_first.appendCalls (NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal))⟩
  refine ⟨s2, [.host he], cs', harr, hRel2, hAt, hOnTime_of_rows hrows',
    ⟨hreads', hrows', hnb', hdue'⟩, ?_⟩
  refine ⟨row', sg, ends, eff, ts_off, init, inc, inc', rx, more, hacc, finalCount, finalOther,
    finalSelected, hcs_nm, by simp [cs', nm], ?_, hent_ok, hls.2.2.1, ?_, hproto',
    ⟨Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) hclk_le, hr'_now⟩,
    accept_syn_send_mss_ne_zero _ _ _ _ _ _ _ _ _ sg ends eff hacc
      (by rw [hsg_stamps, Option.isSome_map]; exact usableMss)⟩
  · intro n different named
    simp [cs', nm, different, named]
  · show entries (inc.carried ++ (inc.own ++ [.entry (.received rx more)])) = _
    rw [← List.append_assoc, entries_append_ev]
    rfl

theorem arrive_transport_listen_syn {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hrst : seg.header.flags.rst = false)
    (hack : seg.header.flags.ack = false)
    (hsyn : seg.header.flags.syn = true)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hmss_oc : TcpProtoSpec.OptionChoice seg.mssValues (decoded.options.mss.map (·.val)))
    (hws_oc : TcpProtoSpec.OptionChoice seg.wsValues (decoded.options.window_scale.map (·.val)))
    (hts_oc : TcpProtoSpec.OptionChoice seg.tsValues
      (decoded.options.timestamps.map fun ts => (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)))
    (hsp_oc : TcpSegmentRfc.isYes decoded.options.sack_permitted = seg.hasSackPermitted)
    (hsegIn_bytes : segIn.bytes = tcpOcts bytes.val)
    (hsegIn_loc : segIn.ip.localAddress = tcpToAddr dstA)
    (hsegIn_opts : segIn.ip.ipOptions = [])
    (hsourceMatch : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA))
    (hsegIn_ret : segIn.facts.returnRoute = none)
    (hdisc_false : TcpProtoSpec.discardsSyn
      ({ segment := seg, broadcastDestination := segIn.facts.broadcastDestination,
         sourceValid := segIn.facts.sourceValid, more := segIn.facts.more,
         ce := segIn.facts.ce, returnRoute := segIn.facts.returnRoute,
         sourceUnspecified := unspecifiedSource (tcpToAddr srcA) } : TcpProtoSpec.Arrival) = false)
    (hnotGroup : segIn.facts.broadcastDestination = false)
    (hloc_grp_false : (netSwap (netOf net)).localGroup = false)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (usableMss : ListenSynMssUsable row decoded)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := hRel.witness
  exact (arrive_transport_listen_syn_with_records now proto dg srcA dstA net bytes syns ce
    segIn decoded seg at_ row hRel hnet_of hdec hign hfind hslot hlis hrst hack hsyn hrec_raw
    hseg_hdr hmss_oc hws_oc hts_oc hsp_oc hsegIn_bytes hsegIn_loc hsegIn_opts hsourceMatch
    hsegIn_ret hdisc_false hnotGroup hloc_grp_false hbelow_eq usableMss htake_arr
    (cs := cs) ⟨reads, rows, notBefore, due⟩).arriveObl


/-- The first decoded MSS is a wire option. If that option leaves no room
under the listener's current Timestamp offer, the listener may reset the SYN. -/
theorem listen_zero_mss_reply_ok {B E : Type}
    (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (incoming : Arrival) (reply : Segment) (offer : Bool)
    (rejected : ¬ ListenSynMssUsable row decoded)
    (options : TcpSegmentRfc.Rep decoded.options incoming.segment.options)
    (offerRead : row.settings.offer_timestamps = offer)
    (admitted : discardsSyn incoming = false)
    (unicast : discardsBroadcast incoming = false)
    (syn : incoming.segment.header.flags.syn = true)
    (rst : incoming.segment.header.flags.rst = false)
    (reset : RstFormOk incoming.segment reply) :
    ListenOk offer incoming (.reply reply) := by
  refine ⟨admitted, unicast, rst, Or.inr ⟨syn, ?_⟩, reset⟩
  have timestamps : decoded.options.timestamps.isSome = !incoming.segment.tsValues.isEmpty := by
    have present := congrArg Option.isSome options.ts
    simp only [Option.isSome_map] at present
    change decoded.options.timestamps.isSome = incoming.segment.tsValues.head?.isSome at present
    rw [present]
    cases incoming.segment.tsValues <;> rfl
  unfold ListenSynMssUsable at rejected
  rw [offerRead, timestamps] at rejected
  cases mss : decoded.options.mss with
  | none =>
    rw [mss] at rejected
    exact (rejected rfl).elim
  | some m =>
    have firstMss := options.mss
    rw [mss] at firstMss
    have member : m.val ∈ incoming.segment.mssValues :=
      List.mem_of_mem_head? firstMss.symm
    unfold noSendRoom
    apply List.any_eq_true.mpr
    refine ⟨m.val, member, ?_⟩
    change decide (m.val + 20 ≤ synHdrSize (offer && !incoming.segment.tsValues.isEmpty)) = true
    rw [mss] at rejected
    change decide (m.val + 20 ≤ synHdrSize (offer && !incoming.segment.tsValues.isEmpty)) ≠ false at rejected
    cases read : decide (m.val + 20 ≤ synHdrSize (offer && !incoming.segment.tsValues.isEmpty))
    · exact (rejected read).elim
    · rfl

/-- A selected passive listener with queue space rejects a zero-MSS SYN
through the native reset and places the actual response in the owed ring. -/
theorem take_listener_zero_mss_with_room
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (host clocked : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns)
    (ce : Bool) (now eff : U64) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (wire : Segment) (slot : Usize) (row : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (wouldReset present : Bool) (echo : U32)
    (take : TcpLayerTopHandshakeTakeRow.TakeOut mem laws host net bytes sy ce now eff decoded sg
      slot clocked row back ends wouldReset present echo)
    (endsRead : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (room : clocked.owed_len.val < ((owedLaw laws).view clocked.owed).length)
    (capacity : ((owedLaw laws).view clocked.owed).length ≤ Usize.max / 2)
    (start : clocked.owed_start.val < ((owedLaw laws).view clocked.owed).length)
    (rowTime : row.now.val ≤ eff.val) (wake : row.timers.wake = seq.FAR)
    (listening : row.incarnation.state = .Listen) (passive : row.incarnation.opened = .Passive)
    (ordinary : row.reopen.from_tw = false)
    (rejected : ¬ ListenSynMssUsable row decoded)
    (stamps : sg.stamps = decoded.options.timestamps.map (fun timestamp => (timestamp.value, timestamp.echo)))
    (flags : wire.header.flags = Flags.ofNat sg.flags.val)
    (sequence : wire.header.seq = UInt32.ofNat sg.seq.val)
    (text : sg.text.val = wire.data.length) (textBound : sg.text.val < 4294967296)
    (noRst : wire.header.flags.rst = false) (noAck : wire.header.flags.ack = false)
    (syn : wire.header.flags.syn = true) :
    ∃ (next : Tcp M Bf Rn Rw Ow) (listener : conn.Conn Bf Rn) (ack : U32) (item : Owed),
      Tcp.take_general mem host net bytes sy ce now = ok (.Row slot, next) ∧
      next.rows = back (some listener) ∧
      listener.incarnation.state = .Listen ∧ listener.settings = row.settings ∧
      listener.now = eff ∧ listener.generation = row.generation ∧
      listener.bound = row.bound ∧ listener.reports = row.reports ∧ listener.incarnation.ends = ends ∧
      listener.incarnation.timers.wake = seq.FAR ∧ ColdMaskSound listener ∧
      next.owed_len.val = clocked.owed_len.val + 1 ∧
      ((owedLaw laws).view next.owed).val[
        (clocked.owed_start.val + clocked.owed_len.val) % ((owedLaw laws).view clocked.owed).length]? =
        some item ∧
      item.ends = ends ∧ item.seq = 0#u32 ∧ item.ack = ack ∧
      item.flags = (arrive.RST ||| arrive.ACK) ∧
      item.ts_present = present ∧ item.ts_val = 0#u32 ∧ item.ts_ecr = echo ∧
      UInt32.ofNat ack.val = wire.header.seq + UInt32.ofNat wire.segLen ∧
      arrive.reset_for sg = ok (.ResetAck ack) ∧
      ∃ accepted restored : conn.Conn Bf Rn, ∃ offset : U32, ∃ mask : U8,
        user.Conn.accept_syn mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg ends eff = ok accepted ∧
        arrive.Conn.listen_again mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := offset } } = ok restored ∧
        listener = { restored with incarnation.cold_mask := mask, changed := true } ∧
        (mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
        Tcp.owe_with_ts mem
          { clocked with rows := back (some listener), reports_owed := listener.reports.pending || clocked.reports_owed }
          ends (.ResetAck ack) 0#u8 none present 0#u32 echo = ok next := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  let atClock : conn.Conn Bf Rn := { row with now := eff }
  obtain ⟨accepted, acceptedRun, acceptedState, generation, endpoints, bound, clock, _, _, _, _, _, _, reports, _⟩ :=
    accept_syn_spec bR bM eR eM (bufLaw laws) atClock decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg ends eff
  have chosen := accept_syn_with_estimator_spec bR bM eR eM (bufLaw laws) atClock accepted
    decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff listening acceptedRun
  obtain ⟨initFacts, _, settings, _⟩ := chosen
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, opened, reopen, _⟩ := initFacts
  have zero : accepted.agreed.send_mss = 0#u64 := by
    unfold ListenSynMssUsable at rejected
    cases mss : decoded.options.mss with
    | none =>
      rw [mss] at rejected
      exact (rejected rfl).elim
    | some value =>
      rw [mss] at rejected
      change decide (value.val + 20 ≤
        synHdrSize (row.settings.offer_timestamps && decoded.options.timestamps.isSome)) ≠ false at rejected
      have small : value.val + 20 ≤
          synHdrSize (row.settings.offer_timestamps && decoded.options.timestamps.isSome) := by
        by_contra notSmall
        exact rejected (decide_eq_false notSmall)
      rw [mss] at acceptedRun
      apply accept_syn_zero_of_header bR bM eR eM (bufLaw laws) atClock accepted value
        decoded.options.window_scale decoded.options.sack_permitted sg ends eff listening _ acceptedRun
      rw [stamps, Option.isSome_map]
      exact small
  have rstBit : (sg.flags &&& arrive.RST) = 0#u8 := by
    by_contra nonzero
    have flag := (flag_test_iff sg.flags arrive.RST 2 (by simp [arrive.RST]) (by decide)).mp
      (by simp [nonzero])
    change (Flags.ofNat sg.flags.val).rst = true at flag
    rw [← flags, noRst] at flag
    cases flag
  have ackBit : (sg.flags &&& arrive.ACK) = 0#u8 := by
    by_contra nonzero
    have flag := (flag_test_iff sg.flags arrive.ACK 4 (by simp [arrive.ACK]) (by decide)).mp
      (by simp [nonzero])
    change (Flags.ofNat sg.flags.val).ack = true at flag
    rw [← flags, noAck] at flag
    cases flag
  have synBit : (sg.flags &&& arrive.SYN) != 0#u8 := by
    apply (flag_test_iff sg.flags arrive.SYN 1 (by simp [arrive.SYN]) (by decide)).mpr
    change (Flags.ofNat sg.flags.val).syn = true
    rwa [← flags]
  obtain ⟨reply, resetRun, _, _, answer⟩ :=
    TcpLayerDispatch.reset_for_spec sg wire sequence flags text textBound
  obtain ⟨ack, rfl, ackValue⟩ := answer noRst noAck
  obtain ⟨offset, offsetRun, _⟩ := TcpLayerTopTimersEmitRow.ts_offset_spec clocked.key ends
  have acceptedEmpty : accepted.send_buffer.len = 0#usize := by
    obtain ⟨c', run', facts⟩ := TcpLayerTopHandshakeConnOps.accept_syn_spec bR bM eR eM (bufLaw laws)
      atClock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff
    rw [acceptedRun] at run'
    rw [TcpLayerArrive.ok_inj run']
    exact facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨listener, returned, state, keepSettings, keepClock, keepGen, keepBound, keepReports,
      keepEnds, _, listenerWake, cold, _, _, restored, mask, restoreRun, restoredShape, clearDeferred⟩ :=
    listen_zero_mss_readback bR bM eR eM atClock accepted clocked.key decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff offset (.ResetAck ack)
      rstBit ackBit synBit offsetRun acceptedRun acceptedState (opened.trans passive)
      (by rw [reopen]; exact ordinary) zero acceptedEmpty resetRun
  have step :
      arrive_row_with bR bM eR eM row clocked.key decoded sg bytes net
        decoded.fields.source_port decoded.fields.destination_port ce eff = ok (.ResetAck ack, listener) := by
    unfold arrive_row_with
    have current : (if eff > row.now then ok eff else ok row.now) = ok eff := by
      split
      · rfl
      · rename_i notLater
        exact congrArg Result.ok (UScalar.eq_of_val_eq (Nat.le_antisymm rowTime (Nat.le_of_not_gt notLater)))
    have idle : seq.reached row.incarnation.timers.wake eff = ok false := by
      unfold seq.reached
      rw [wake]
      simp
    simp only [current, bind_ok, idle, Bool.false_eq_true, ↓reduceIte, listening, endsRead]
    exact returned
  have notFull : clocked.owed_len ≠ Slice.len ((owedLaw laws).view clocked.owed) := by
    intro full
    have lengthEq := congrArg UScalar.val full
    rw [Slice.len_val] at lengthEq
    exact (Nat.ne_of_lt room) lengthEq
  let writesRow : Tcp M Bf Rn Rw Ow :=
    { clocked with
      rows := back (some listener)
      reports_owed := listener.reports.pending || clocked.reports_owed }
  obtain ⟨next, enqueue, written, _, _, _, _, _, _, _, _, _, _, _, queued⟩ :=
    owe_with_ts_spec laws writesRow (Nat.zero_lt_of_lt room) capacity start room ends (.ResetAck ack)
      0#u8 none present 0#u32 echo
  have notNone : arrive.Reply.ResetAck ack ≠ .None := by intro impossible; cases impossible
  obtain ⟨len, _, item, stored, itemEnds, _, _, itemPresent, itemValue, itemEcho, itemSeq, itemAck, itemFlags⟩ :=
    queued notNone
  have listenZero : TcpLayerTopCloseSpec.resetTimestampValue listener = 0#u32 := by
    unfold TcpLayerTopCloseSpec.resetTimestampValue
    rw [state]
  have done := (take.2 (fun full => notFull full.1) (.ResetAck ack) listener 0#u8 none step
    ⟨fun _ => ⟨rfl, rfl⟩, fun states => (states.2 state).elim⟩).2 next notNone
    (by rw [listenZero]; exact enqueue)
  exact ⟨next, listener, ack, item, done, written, state, keepSettings.trans settings,
    keepClock.trans clock, keepGen.trans generation, keepBound.trans bound, keepReports.trans reports,
    keepEnds.trans endpoints, listenerWake, cold, len, stored, itemEnds, itemSeq, itemAck, itemFlags,
    itemPresent, itemValue, itemEcho, ackValue, resetRun,
    accepted, restored, offset, mask, acceptedRun, restoreRun, restoredShape, clearDeferred, enqueue⟩

/-- With room for a reply, the ordinary selector keeps the listening slot
through its quiet tick and enters the native receive path. -/
theorem take_listen_room
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (decoded : fictionet_proto_tcp.segment.Decoded)
    (slot : Usize) (row : conn.Conn Bf Rn)
    (rel : TcpTopRel mem laws config key host log events)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (room : host.owed_len.val < ((owedLaw laws).view host.owed).length) :
    ∃ (eff : U64) (start clocked : Tcp M Bf Rn Rw Ow)
      (back : Option (conn.Conn Bf Rn) → Rw) (sg : arrive.Seg) (ends : conn.Ends)
      (present : Bool) (echo : U32),
      let stepped : conn.Conn Bf Rn := { row with now := eff }
      eff.val = max host.clock.val now.val ∧
      TcpRowsEquiv mem start { host with clock := eff } ∧
      TcpLayerTopTimersTickFrame.SlotUpdate mem start clocked slot stepped ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut clocked.rows slot =
        ok (some stepped, back) ∧
      (if ce then Tcp.take_with_ce mem host net bytes sy true now
        else Tcp.take mem host net bytes sy now) = Tcp.take_general mem start net bytes sy ce eff ∧
      arrive.seg_of decoded (Slice.len bytes) = ok sg ∧
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      TcpLayerTopHandshakeSynRecvTake.StampMarks sg present echo ∧
      clocked.reports_owed = start.reports_owed ∧ clocked.advice_owed = start.advice_owed ∧
      TcpLayerTopHandshakeTakeRow.TakeOut mem laws start net bytes sy ce eff eff decoded sg
        slot clocked stepped back ends false present echo := by
  obtain ⟨wire, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have raw : Received (netOf net) (tcpOcts bytes.val) (.accept wire) := by
    cases net <;> exact received
  have read := selected
  obtain ⟨_, _, _, read⟩ := read
  have notEstablished : ∀ i r, Tcp.find_for mem host net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) → SlotSome mem host i r → r.state ≠ .Established := by
    intro i r found atRow
    obtain rfl := Option.some.inj (ok_inj (find.symm.trans found))
    obtain ⟨_, _, _, atRow⟩ := atRow
    obtain rfl := Option.some.inj (ok_inj (read.symm.trans atRow))
    simp [state]
  obtain ⟨eff, start, clock, equiv, takeEq⟩ :=
    take_eq_take_general_of_phase1 now net bytes sy ce decoded wire rel notEstablished raw header
  obtain ⟨actual, actualClock, effVal, clockLe, _⟩ := step_clock_spec mem host now
  have clockEq := (Prod.mk.inj (ok_inj (actualClock.symm.trans clock))).1
  subst actual
  have fields := equiv
  obtain ⟨owed, _, len, _, _, _, _, reports, advice, _, _, startClock, startCount, startRows⟩ := fields
  have startRead := (startRows slot).trans read
  have startFind := TcpLayerTopDataTake.find_for_congr mem host start net _ _ startCount startRows _ find
  obtain ⟨_, first, readFirst, writeFirst⟩ := laws.rows.1 start.rows slot
  rw [startRead] at readFirst
  obtain rfl := ok_inj readFirst
  let stepped : conn.Conn Bf Rn := { row with now := eff }
  let clocked : Tcp M Bf Rn Rw Ow := { start with rows := first (some stepped) }
  obtain ⟨postCount, postRows⟩ := laws.rows.2.1 start.rows slot row first writeFirst stepped
  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem start clocked slot stepped := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, postCount, ?_, ?_⟩
    · intro j different
      exact (postRows j).trans (ite_eq_right different)
    · exact (postRows slot).trans (ite_eq_left rfl)
  obtain ⟨_, second, readSecond, writeSecond⟩ := laws.rows.1 clocked.rows slot
  rw [update.at_row] at readSecond
  obtain rfl := ok_inj readSecond
  obtain ⟨_, _, rows, notBefore, _⟩ := rel.witness
  have wake := ((rows.slot_wf slot row selected).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 state).1
  have twFar : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only slot row selected (by simp [state])).2
  have clockBound := Nat.le_trans (rel.clock_inv.row_now_le slot row selected) clockLe
  have rowNow : (if eff > row.now then eff else row.now) = eff := by
    split
    · rfl
    · rename_i notLater
      exact UScalar.eq_of_val_eq (Nat.le_antisymm clockBound (Nat.le_of_not_gt notLater))
  have reportFlag : (row.reports.pending || start.reports_owed) = start.reports_owed := by
    cases h : start.reports_owed
    · simp [rel.host_queue.reports_owed_sound (reports.symm.trans h) slot row selected]
    · simp
  have adviceFlag : (row.retrans.negative_advice_owed || start.advice_owed) = start.advice_owed := by
    cases h : start.advice_owed
    · simp [rel.host_queue.advice_owed_sound (advice.symm.trans h) slot row selected]
    · simp
  have tick : Tcp.tick_row_for_take mem start slot eff = ok (false, clocked) := by
    rw [TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem start slot eff row first writeFirst
      (by rw [wake]; simp) (by rw [twFar]; simp) (by change row.state ≠ .Closed; rw [state]; exact conn.State.noConfusion)]
    simp only [rowNow, reportFlag, adviceFlag, stepped, clocked]
  have startClock : start.clock = eff := startClock
  have sameClock : ({ start with clock := eff } : Tcp M Bf Rn Rw Ow) = start := by
    rw [← startClock]
  have clockStart : Tcp.step_clock mem start eff = ok (eff, start) := by
    unfold Tcp.step_clock
    simp [startClock]
  have headerFits : 4 * decoded.fields.data_offset.val ≤ (Slice.len bytes).val := by
    have fits := raw.2.2.2.1
    rw [← raw.2.2.2.2.2.1, header] at fits
    simpa [Slice.len_val, Slice.length, tcpOcts] using fits
  have offsetFits : decoded.fields.data_offset.val ≤ 15 := by
    have offset := congrArg Header.dataOffset (raw.2.2.2.2.2.1.symm.trans header)
    dsimp only [parseHeader, byteAt] at offset
    have byteFits : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, segRead, _, _, flags, _, _, _, _, _⟩ :=
    seg_of_spec decoded (Slice.len bytes) offsetFits headerFits
  obtain ⟨ends, endsRead, _, _, _⟩ :=
    ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  have notFull : clocked.owed_len ≠ Slice.len ((owedLaw laws).view clocked.owed) := by
    intro full
    have fullLen := congrArg UScalar.val full
    rw [Slice.len_val, update.owed, update.owed_len, owed, len] at fullLen
    exact (Nat.ne_of_lt room) fullLen
  refine ⟨eff, start, clocked, second, sg, ends, present, echo, effVal, equiv, update,
    writeSecond, takeEq, segRead, endsRead, stamps, rfl, rfl, ?_⟩
  exact TcpLayerTopHandshakeTakeRow.take_general_listen_spec mem laws start net bytes sy ce eff eff
    decoded sg slot clocked stepped second ends false present echo (by rwa [sameClock]) decode
    segRead (by rwa [flags]) stamps (by rwa [sameClock]) (by rwa [sameClock]) writeSecond state endsRead
    (fun full => (notFull full).elim) (fun full => (notFull full).elim)

/-- A rejected SYN can replace the listener's native row while the
application record, listening address, and settings stay the same. -/
theorem rowMatchesInc_listener_replacement {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {history : List (CallsEv Msg)} {nm : Nat} {old row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc lwB lwE history nm old inc)
    (oldListen : old.state = .Listen) (listening : row.state = .Listen)
    (sameBound : row.bound = old.bound) (samePort : row.ends.local_port = old.ends.local_port)
    (sameSettings : row.settings = old.settings) (sameOpen : row.opened = old.opened) :
    RowMatchesInc lwB lwE history nm row inc := by
  have clean := matched.listen_sync oldListen
  have empty := clean.2.2.1
  have noTuple : ¬ HasFourTuple row.state := by
    rw [listening]
    exact id
  refine
    { in_names := matched.in_names
      not_ended := matched.not_ended
      not_awaiting_rst := matched.not_awaiting_rst
      not_pending_abort := matched.not_pending_abort
      no_abort_call := matched.no_abort_call
      no_owed_rst := matched.no_owed_rst
      no_pending_obl := matched.no_pending_obl
      sent_le_now := fun _ _ => by rw [empty]; rfl
      phase_eq := by
        rw [matched.phase_eq]
        unfold rowPhase
        rw [oldListen, listening]
      listening_eq := by rw [matched.listening_eq, oldListen, listening]
      listen_sync := fun _ => by rw [sameBound, samePort]; exact clean
      fin_in_closing := by rw [listening]; simp
      our_syns_ws := matched.our_syns_ws
      path_room := matched.path_room
      crossing_offers := fun four => by rw [listening] at four; simp [HasFourTuple] at four
      settings_sync := by
        simp only [conn.Conn.nagle, conn.Conn.keep_alive_ms, conn.Conn.user_timeout_ms,
          conn.Conn.tos, conn.Conn.hop_limit, sameSettings, sameOpen]
        exact matched.settings_sync
      pair_eq := ?_
      syn_sent_syns := ?_
      syn_recv_passive := ?_
      syn_recv_reopened := ?_
      syn_recv_not_resumed := ?_
      syn_recv_crossing_offer := ?_
      syn_recv_listen_carried := ?_
      agreed_scaling_sync := ?_
      agreed_sack_sync := ?_
      repair_sack_sync := fun four => (noTuple four).elim
      live_sync := ?_
      state_sync := ?_
      fin_called_iff := ?_
      fin_sent_iff := ?_
      snd_sync := ?_
      unsent_syn_no_syns := ?_
      rcv_sync := ?_
      rx_ack_window_sync := ?_
      rx_urgent_sync := ?_
      agreed_sync := ?_
      ts_sync := ?_
      cong_sync := ?_
      cubic_sync := fun four => (noTuple four).elim
      ecn_sync := ?_
      owed_sync := ?_
      receive_mss_ok := ?_
      syn_unacked_no_text := ?_
      syn_ack_peer_sync := ?_
      ecn_setup_syn_ack := ?_
      urgent_sync := ?_
      alive_sync := ?_
      ack_allowance_sync := ?_
      ack_timer_unacked := ?_
      syn_probe_unanswered := ?_
      tw_una_max := ?_
      tw_probe_clear := ?_
      tw_retransmit_clear := ?_
      settings_reads := by
        simp only [sameSettings]
        exact matched.settings_reads
      retrans_sync := ?_
      rto_sync := ?_
      retrans_timer_ge_lastSend := ?_
      last_send_rto := ?_
      karn_sync := ?_
      sent_before := ?_
      written_eq := ?_
      send_buf_bytes := ?_
      recv_buf_bytes := ?_
      recv_early_bytes := ?_
      early_above_next := ?_
      kept_fin_backed := ?_
      rx_urgent_floor := ?_ }
  all_goals first
    | exact fun impossible => (noTuple impossible).elim
    | intro state
      rw [listening] at state
      cases state

/-- The row from rejecting the provisional SYN meets the listener slot
invariant for the original application record. -/
theorem listener_slot_wf_after_zero_mss
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {log : List (CallsEv Msg)}
    {slot : Usize} {row accepted restored listener : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ends : conn.Ends}
    {eff : U64} {offset : U32} {mask : U8}
    (rows : RowsInv mem laws config key host cs log) (notBefore : NotBeforeInv mem laws host cs log)
    (selected : SlotSome mem host slot row) (listening : row.state = .Listen)
    (port : ends.local_port = row.ends.local_port)
    (accepts : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff = ok accepted)
    (restore : arrive.Conn.listen_again
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := offset } } = ok restored)
    (shape : listener = { restored with incarnation.cold_mask := mask, changed := true }) :
    TcpLayerTopCloseFrame.SlotWf laws config cs log slot listener := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, recvRing, sendRing, recvCap, sendCap,
      earlyCap, sackCap, sack, _, ackDelay, _, keepBound, timeoutBound, idle, _⟩ :=
    accept_syn_row_wf rows notBefore selected listening accepts
  obtain ⟨actual, actualRun, _, generation, endpoints, bound, _⟩ :=
    accept_syn_spec bR bM eR eM (bufLaw laws) { row with now := eff } decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff
  rw [accepts] at actualRun
  obtain rfl := ok_inj actualRun
  obtain ⟨initial, _, keepSettings, _⟩ := accept_syn_with_estimator_spec
    bR bM eR eM (bufLaw laws) { row with now := eff } accepted decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff listening accepts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, opened, _⟩ := initial
  obtain ⟨_, actual, _, restoreRun, layout, _, wake, _, _⟩ :=
    TcpLayerTopTimersTickRto.listen_again_spec bR bM eR eM
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := offset } }
  rw [restore] at restoreRun
  obtain rfl := ok_inj restoreRun
  obtain ⟨_, inc, historical, oldMatches, oldGen⟩ :=
    (rows.slot_wf slot row selected).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 listening
  have newState : listener.state = .Listen := by rw [shape, layout]
  have newGen : listener.generation = row.generation := by rw [shape, layout]; exact generation
  have sameOwner : slotRecordId slot listener = slotRecordId slot row := by simp [slotRecordId, newGen]
  have matched := rowMatchesInc_listener_replacement oldMatches listening newState
    (by rw [shape, layout]; exact bound)
    (by rw [shape, layout]; exact (congrArg conn.Ends.local_port endpoints).trans port)
    (by rw [shape, layout]; exact keepSettings)
    (by rw [shape, layout]; exact opened)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [shape, layout]; exact TcpLayerTopCloseHelpers.ringWf_clear recvRing
  · rw [shape, layout]; exact TcpLayerTopCloseHelpers.ringWf_clear sendRing
  · rw [shape, layout]; exact recvCap
  · rw [shape, layout]; exact sendCap
  · rw [shape, layout]; exact earlyCap
  · rw [shape, layout]; exact sackCap
  · rw [shape, layout]; exact sack
  · rw [shape, layout]
    exact TcpLayerSackInv.runs_clear_inv (runsLaw laws) accepted.early _ _ _ rfl
  · rw [shape, layout]; exact ackDelay
  · rw [shape, layout]; exact Nat.zero_le _
  · rw [shape, layout]; exact keepBound
  · rw [shape, layout]; exact timeoutBound
  · rw [shape, layout]; exact idle
  · rw [newState]; exact conn.State.noConfusion
  · intro _
    rw [sameOwner]
    exact ⟨by rw [shape]; exact wake, inc, historical, matched, by rwa [newGen]⟩
  · rw [newState]; exact False.elim

/-- Every row-local obligation still holds after the rejected SYN
returns the selected slot to LISTEN. -/
theorem listener_slot_inv_after_zero_mss
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {log : List (CallsEv Msg)}
    {slot : Usize} {row accepted restored listener : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ends : conn.Ends}
    {eff : U64} {offset : U32} {mask : U8}
    (rows : RowsInv mem laws config key host cs log) (notBefore : NotBeforeInv mem laws host cs log)
    (selected : SlotSome mem host slot row) (listening : row.state = .Listen)
    (port : ends.local_port = row.ends.local_port) (clock : host.clock = eff)
    (accepts : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff = ok accepted)
    (restore : arrive.Conn.listen_again
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := offset } } = ok restored)
    (shape : listener = { restored with incarnation.cold_mask := mask, changed := true })
    (cold : ColdMaskSound listener)
    (old : TcpLayerTopTimersTickSlot.SlotInv laws config key cs log host.clock
      host.reports_owed host.advice_owed slot row) :
    TcpLayerTopTimersTickSlot.SlotInv laws config key cs log host.clock
      host.reports_owed host.advice_owed slot listener := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  obtain ⟨_, _, reset, advice, shift, window, timers, r2⟩ :
      accepted.state = .SynReceived ∧ accepted.generation = row.generation ∧
      accepted.reset = .None ∧ accepted.retrans.negative_advice_owed = false ∧
      tcpShiftFor ((bufLaw laws).view accepted.recv_buffer.storage).length =
        tcpShiftFor config.receive_bytes.val ∧
      accepted.recv.edge.val - accepted.recv.next.val ≤ 1073741824 ∧
      AcceptedSynTimers accepted ∧ accepted.retrans.r2_syn_ms = 180000#u64 := by
    obtain ⟨_, state, generation, reset, _, _, _, _, advice, shift, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounded,
      timers, r2, _⟩ := accept_syn_row_wf rows notBefore selected listening accepts
    exact ⟨state, generation, reset, advice, shift, bounded.2.2.2.2.2.2.2.2.2.2.2.2.2.1, timers, r2⟩
  obtain ⟨actual, actualRun, _, gen, endpoints, bound, now, _, _, _, _, _, _, reports, _,
      acceptedUna, _, acceptedMax, _⟩ :=
    accept_syn_spec bR bM eR eM (bufLaw laws) { row with now := eff } decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff
  rw [accepts] at actualRun
  obtain rfl := ok_inj actualRun
  obtain ⟨initial, _, settings, _⟩ := accept_syn_with_estimator_spec
    bR bM eR eM (bufLaw laws) { row with now := eff } accepted decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff listening accepts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, opened, _⟩ := initial
  obtain ⟨_, actual, _, actualRestore, layout, _, _, noReopen, _⟩ :=
    TcpLayerTopTimersTickRto.listen_again_spec bR bM eR eM
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := offset } }
  rw [restore] at actualRestore
  obtain rfl := ok_inj actualRestore
  have wf := listener_slot_wf_after_zero_mss rows notBefore selected listening port accepts restore shape
  have state : listener.state = .Listen := by rw [shape, layout]
  have noTuple : ¬ HasFourTuple listener.state := by rw [state]; exact id
  have newGen : listener.generation = row.generation := by rw [shape, layout]; exact gen
  have flight : listener.send.una = listener.send.max := by
    rw [shape, layout]; exact acceptedUna.trans acceptedMax.symm
  have owner : slotRecordId slot listener = slotRecordId slot row := by simp [slotRecordId, newGen]
  have newPort : listener.ends.local_port = row.ends.local_port := by
    rw [shape, layout]
    exact (congrArg conn.Ends.local_port endpoints).trans port
  have oldActive (inc : Inc Msg) (this : TcpLayerTopTimersTickSlot.ActiveAt laws cs log slot listener inc) :
      TcpLayerTopTimersTickSlot.ActiveAt laws cs log slot row inc := by
    obtain ⟨_, latest, matched⟩ := this
    rw [owner] at latest matched
    exact ⟨by rw [listening]; exact conn.State.noConfusion, latest,
      rowMatchesInc_listener_replacement matched state listening
        (by rw [shape, layout]; exact bound.symm) newPort.symm
        (by rw [shape, layout]; exact settings.symm)
        (by rw [shape, layout]; exact opened.symm)⟩
  have noProto (inc : Inc Msg) (this : TcpLayerTopTimersTickSlot.ActiveAt laws cs log slot listener inc) :
      inc.proto = [] := (this.2.2.listen_sync state).2.2.1
  have rtConfig := timers.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rtFloor := timers.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    { row_now_le := by rw [shape, layout]; rw [clock]; exact (congrArg UScalar.val now).le
      row_ecn_hold_clock := fun h => (noTuple h).elim
      reports_owed_sound := fun h => by rw [shape, layout]; rw [reports]; exact old.reports_owed_sound h
      advice_owed_sound := fun _ => by rw [shape, layout]; exact advice
      cold_mask_sound := cold
      live_no_reset := fun _ => by rw [shape, layout]; exact reset
      live_no_close_report := fun h => by
        rw [shape, layout]; rw [reports]
        exact old.live_no_close_report (by rw [listening]; exact conn.State.noConfusion)
      est_fin_none := fun h => by rw [state] at h; cases h
      est_recv_fin := fun h => by rw [state] at h; cases h
      rx_shift_eq := by rw [shape, layout]; exact shift
      retrans_limits_wf := by rw [shape, layout]; exact r2
      syn_una_iss_sync := fun h => (noTuple h).elim
      ts_offset_sync := fun h => (noTuple h).elim
      receive_shift_sync := fun h => (noTuple h).elim
      pre_sync_clean := ?_
      send_max_le_buf := fun h => (noTuple h).elim
      slot_wf := wf
      reopen_saved_sync := fun _ _ h => by rw [shape, layout] at h; rw [noReopen] at h; cases h
      rto_floor := ?_
      persist_floor := ?_
      persist_at_una := ?_
      time_wait_exact := fun _ _ h => by rw [state] at h; cases h
      time_wait_only := fun _ => by rw [shape, layout]; simp [conn.Timers.NONE]
      user_timeout_valid := ?_
      idle_positive_and_eligible := ?_
      idle_deadlines_exact := ?_
      rtt_min_floor := by rw [shape, layout]; exact ⟨rtConfig, rtFloor⟩
      timers_wake_eq := by rw [shape, layout]; simp [conn.Timers.NONE]
      owed_conn_replies := fun inc h owed => by rw [noProto inc h] at owed; exact (owed rfl).elim
      active_open_syn_due := fun _ _ h => by rw [state] at h; cases h
      ack_deadline_armed := fun inc _ _ h found => by rw [noProto inc h] at found; simp at found
      unacked_rto_armed := fun inc _ h found => by rw [noProto inc h] at found; cases found
      unacked_retransmit_armed := fun _ _ outstanding => by
        rw [flight] at outstanding; exact absurd outstanding (Nat.lt_irrefl _)
      zwp_armed := fun _ _ _ _ nonempty => by rw [shape, layout] at nonempty; exact (Nat.lt_irrefl 0 nonempty).elim
      fin_queued_progress := ?_
      fin_queued_ready := ?_
      unsent_progress := fun _ _ h => (noTuple h).elim
      pending_reset_tracked := fun h => by rw [shape, layout] at h; exact (h reset).elim
      pending_report_pullable := fun inc h pending => by
        have pullable := old.pending_report_pullable inc (oldActive inc h) pending
        exact ⟨by rw [shape, layout]; rw [reports]; exact pullable.1, pullable.2⟩ }
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      rw [state] at h
      cases h
    · intro _
      rw [shape, layout]
      exact ⟨rfl, rfl, rfl, window⟩
    · intro h
      rw [state] at h
      cases h
  · intro _ _ h
    rw [shape, layout] at h
    simp [conn.Timers.NONE] at h
  · intro _ _ h
    rw [shape, layout] at h
    simp [conn.Timers.NONE] at h
  · intro _ _ h
    rw [shape, layout] at h
    simp [conn.Timers.NONE] at h
  · intro h
    rw [shape, layout] at h
    simp [conn.Timers.NONE] at h
  · intro h
    rw [shape, layout] at h
    simp [conn.Timers.NONE] at h
  · have ka : listener.keep_alive_at = seq.FAR := by rw [shape, layout]
    have ut : listener.user_timeout_at = seq.FAR := by rw [shape, layout]
    have idle : listener.timers.idle = seq.FAR := by rw [shape, layout]; simp [conn.Timers.NONE]
    have owe : listener.keep_alive_owed = conn.KeepAlive.No := by rw [shape, layout]
    refine ⟨by rw [idle, ka, ut]; simp, fun _ => owe, fun _ => ⟨ka, ut, owe⟩, fun _ => ?_⟩
    simp [ka, ut, keepAliveDeadline, userTimeoutDeadline, state]
  · intro _ _ h
    rw [shape, layout] at h
    cases h
  · intro _ _ h
    rw [shape, layout] at h
    cases h

/-- Install the actually restored listener in the same record after the
host reply is recorded. -/
theorem replace_listener_after_zero_mss
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host next : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    {slot : Usize} {row accepted restored listener : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ends : conn.Ends}
    {eff : U64} {offset : U32} {mask : U8}
    (rel : TcpTopRel mem laws config key host log events)
    (selected : SlotSome mem host slot row) (listening : row.state = .Listen)
    (port : ends.local_port = row.ends.local_port) (clock : host.clock = eff)
    (accepts : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff = ok accepted)
    (restore : arrive.Conn.listen_again
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := offset } } = ok restored)
    (shape : listener = { restored with incarnation.cold_mask := mask, changed := true })
    (cold : ColdMaskSound listener) (clear : (mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (update : TcpLayerTopTimersTickFrame.SlotUpdate mem host next slot listener)
    (reports : next.reports_owed = host.reports_owed) (advice : next.advice_owed = host.advice_owed) :
    TcpTopRel mem laws config key next log events := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  obtain ⟨cs, reads, rows, notBefore, due⟩ := rel.witness
  have slotFacts := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue
    rows notBefore due selected
  have newFacts := listener_slot_inv_after_zero_mss rows notBefore selected listening port clock
    accepts restore shape cold slotFacts
  obtain ⟨actual, actualRun, _, generation, endpoints, bound, _, _, _, _, _, _, reset, report, _⟩ :=
    accept_syn_spec bR bM eR eM (bufLaw laws) { row with now := eff } decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff
  rw [accepts] at actualRun
  obtain rfl := ok_inj actualRun
  obtain ⟨initial, _, settings, _⟩ := accept_syn_with_estimator_spec
    bR bM eR eM (bufLaw laws) { row with now := eff } accepted decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff listening accepts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, opened, _⟩ := initial
  obtain ⟨_, actual, _, actualRestore, layout, _, _, _, _⟩ :=
    TcpLayerTopTimersTickRto.listen_again_spec bR bM eR eM
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := offset } }
  rw [restore] at actualRestore
  obtain rfl := ok_inj actualRestore
  have state : listener.state = .Listen := by rw [shape, layout]
  have newGen : listener.generation = row.generation := by rw [shape, layout]; exact generation
  have newBound : listener.bound = row.bound := by rw [shape, layout]; exact bound
  have newPort : listener.ends.local_port = row.ends.local_port := by
    rw [shape, layout]
    exact (congrArg conn.Ends.local_port endpoints).trans port
  have newReset : listener.reset = row.reset := by rw [shape, layout]; exact reset
  have newReports : listener.reports = row.reports := by rw [shape, layout]; exact report
  have newPending : rowPendingReports listener = rowPendingReports row := by
    unfold rowPendingReports
    rw [newReports]
  have noTuple : ¬ HasFourTuple listener.state := by rw [state]; exact id
  refine (TcpLayerTopTimersTickFrame.rel_of_slot_update_observed_with_records
    rel reads rows notBefore due selected update (fun h => reports.trans h) (fun h => advice.trans h)
    newGen (fun h => (noTuple h).elim) (fun _ => newPort) newBound
    (state.trans listening.symm) newReset (congrArg conn.Reports.pending newReports)
    newPending (fun h => ?_) (fun inc matched => ?_) (fun _ => ?_)).1
  · change (listener.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 at h
    rw [shape] at h
    exact (h clear).elim
  · exact rowMatchesInc_listener_replacement matched listening state newBound newPort
      (by rw [shape, layout]; exact settings) (by rw [shape, layout]; exact opened)
  · simpa only [update.clock, reports, advice] using newFacts

/-- With room in the host's reply queue, a rejected SYN writes the reset
and reuses the same listener record. -/
theorem arrive_transport_listener_zero_mss
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool)
    (input : SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (slot : Usize) (row : conn.Conn Bf Rn)
    (rel : TcpTopRel mem laws config key host log events)
    (network : network_of src dst = ok (some net))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admit : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (listen : row.state = .Listen)
    (localPort : decoded.fields.destination_port = row.ends.local_port)
    (room : host.owed_len.val < ((owedLaw laws).view host.owed).length)
    (rejected : ¬ ListenSynMssUsable row decoded)
    (synsRead : syns_of dg = ok sy)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (unicast : input.facts.broadcastDestination = false)
    (broadcast : input.facts.broadcastDestination =
      (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup))
    (sourceValid : input.facts.sourceValid =
      (!dg.source_directed_broadcast && !dg.source_anycast && !(netSwap (netOf net)).remoteGroup))
    (dispatch : ∀ (cs : Nat → List (Inc Msg)) (incoming : HostForm.Arriving),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs →
      RowsInv mem laws config key host cs log →
      incoming.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
                       ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ →
      discardsSyn incoming.arrival = false → discardsBroadcast incoming.arrival = false →
      ∃ listener, Lookup.Dispatch (held cs (toHostLog log)) incoming.pair incoming.arrival (.listen listener) ∧
        Holds cs (toHostLog log) (slotRecordId slot row) (.listen listener))
    (offer : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs →
      RowsInv mem laws config key host cs log →
      row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId slot row))
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (inputLocal : input.ip.localAddress = tcpToAddr dst)
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ = some (netSwap (netOf net)))
    (below : tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (finish : ∀ r next,
      (if ce then Tcp.take_with_ce mem host net bytes sy true now
        else Tcp.take mem host net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive host now (.Upward (.Transport proto dg)) = ok (.Done, next)) :
    ArriveObl mem laws config key host log events now (.Upward (.Transport proto dg)) := by
  obtain ⟨seg, rawReceive, header, options⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    cases net <;> exact rawReceive
  let incoming : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, seg⟩
  have incomingPair : incoming.pair =
      ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [incoming, Arriving.pair, header]
  have acceptedWire : incoming.Accepted := ⟨netSwap (netOf net),
    by rw [incomingPair]; exact pairNet _ _,
    by change Received _ input.bytes (.accept seg)
       rw [inputBytes]
       exact received_swap (netOf net) _ _ wire⟩
  have decodedFlags : seg.header.flags = Flags.ofNat decoded.fields.flags.val := by rw [header]
  obtain ⟨actualSyns, synsRun, guard⟩ := TcpLayerHost.syn_ignored_rfc dg net decoded.fields.flags seg decodedFlags
  have syEq := ok_inj (synsRun.symm.trans synsRead)
  subst actualSyns
  rw [admit] at guard
  have admitted : discardsSyn incoming.arrival = false := by
    have native : discardsSyn
        ({ segment := seg
           broadcastDestination := dg.directed_broadcast ||
             (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup
           sourceValid := !dg.source_directed_broadcast && !dg.source_anycast && !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : Arrival) = false := by
      cases net <;> exact (ok_inj guard).symm
    rw [netOf_source_of_network network] at native
    simpa [discardsSyn, HostForm.Arriving.arrival, incoming, broadcast, sourceValid] using native
  have notGroup : discardsBroadcast incoming.arrival = false := unicast
  obtain ⟨eff, start, clocked, back, sg, ends, present, echo, effVal, equiv, tick,
    rowMut, takeEq, segRead, endsRead, _, clockedReports, clockedAdvice, take⟩ :=
    take_listen_room now net bytes sy ce decoded slot row rel decode admit find selected listen room
  obtain ⟨sequence, acknowledgment, flags, _, _, text, _, stamps⟩ :=
    TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) sg segRead
  have sequenceWire : seg.header.seq = UInt32.ofNat sg.seq.val := by rw [header, sequence]
  have ackWire : seg.header.ack = UInt32.ofNat sg.ack.val := by rw [header, acknowledgment]
  have flagsWire : seg.header.flags = Flags.ofNat sg.flags.val := by rw [header, flags]
  have textWire : sg.text.val = seg.data.length := by
    rw [wire.2.2.2.2.2.2.1, text, Slice.len_val]
    unfold TcpProtoSpec.payload TcpProtoSpec.headerLen
    have offset := congrArg Header.dataOffset (wire.2.2.2.2.2.1.symm.trans header)
    dsimp only [parseHeader] at offset
    rw [List.length_drop, offset]
    simp only [tcpOcts, List.length_map, Slice.length]
  have textBound : sg.text.val < 4294967296 := by
    have longest := wire.2.1
    have h : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
      cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
    simp only [tcpOcts, List.length_map, Slice.length] at longest
    rw [text, Slice.len_val, Slice.length]
    omega
  obtain ⟨checkedEnds, endsRun, endsLocal, endsRemote, endsNet⟩ :=
    ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  have endsEq := ok_inj (endsRun.symm.trans endsRead)
  subst checkedEnds
  obtain ⟨initialCs, _, rows, _, _⟩ := rel.witness
  obtain ⟨wake, inc, latest, matched, _⟩ :=
    (rows.slot_wf slot row selected).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 listen
  have rowOpen : row.opened = .Passive := by
    have logListens := (matched.listen_sync listen).2.1
    unfold listening at logListens
    simp only [Bool.and_eq_true, beq_iff_eq] at logListens
    have passive : openedPassively (entries inc.log) = true := by
      unfold openedPassively
      rw [logListens.1.1.1]
      rfl
    have native := matched.settings_sync.2.2.2.2.2.2.2.2.2
    rw [passive] at native
    cases mode : row.opened with
    | Active => rw [mode] at native; cases native
    | Passive => rfl
  have ordinary : row.reopen.from_tw = false := by
    cases read : row.reopen.from_tw
    · rfl
    · have conflicting := rows.reopen_saved_sync slot row inc
        ⟨selected, by rw [listen]; exact conn.State.noConfusion, latest, matched⟩ read
      rw [listen] at conflicting
      cases conflicting.1
  obtain ⟨startOwed, startHead, startLen, startKey, startTurn, _, _, startReports, startAdvice,
    startMask, startDeferred, startClock, startCount, startRows⟩ := equiv
  have owed : clocked.owed = host.owed := tick.owed.trans startOwed
  have head : clocked.owed_start = host.owed_start := tick.owed_start.trans startHead
  have len : clocked.owed_len = host.owed_len := tick.owed_len.trans startLen
  have clock : clocked.clock = eff := tick.clock.trans startClock
  have clockedRoom : clocked.owed_len.val < ((owedLaw laws).view clocked.owed).length := by rwa [owed, len]
  let stepped : conn.Conn Bf Rn := { row with now := eff }
  have noRst : seg.header.flags.rst = false := by rw [header]; exact rst
  have noAck : seg.header.flags.ack = false := by rw [header]; exact ack
  have hasSyn : seg.header.flags.syn = true := by rw [header]; exact syn
  obtain ⟨next, listener, answerAck, item, taken, nextRows, _, _, _, _, _, sameReports,
    _, _, cold, _, stored, itemEnds, itemSeq, itemAck, itemFlags, _, _, _, _, resetRun,
    accepted, restored, offset, mask, accepts, restore, shape, clear, enqueue⟩ :=
    take_listener_zero_mss_with_room laws start clocked net bytes sy ce eff eff decoded sg seg
      slot stepped back ends false present echo take endsRead clockedRoom
      (by rw [owed]; exact rel.clock_inv.owed_cap_ok)
      (by rw [owed, head]; exact rel.clock_inv.owed_start_lt)
      (Nat.le_refl _) wake listen rowOpen ordinary rejected stamps flagsWire sequenceWire textWire textBound
      noRst noAck hasSyn
  let writes : Tcp M Bf Rn Rw Ow :=
    { clocked with rows := back (some listener), reports_owed := listener.reports.pending || clocked.reports_owed }
  obtain ⟨queued, enqueueRun, _, nextKey, nextTurn, _, _, nextReports, nextAdvice, nextMask,
    nextDeferred, nextHead, nextCap, _, queuedMarks⟩ :=
    owe_with_ts_spec laws writes (by rw [show writes.owed = host.owed from owed]; exact rel.clock_inv.owed_cap_pos)
      (by rw [show writes.owed = host.owed from owed]; exact rel.clock_inv.owed_cap_ok)
      (by rw [show writes.owed = host.owed from owed, show writes.owed_start = host.owed_start from head];
          exact rel.clock_inv.owed_start_lt)
      clockedRoom ends (.ResetAck answerAck) 0#u8 none present 0#u32 echo
  have enqueue : Tcp.owe_with_ts mem writes ends (.ResetAck answerAck) 0#u8 none present 0#u32 echo = ok next := enqueue
  have queuedEq := ok_inj (enqueueRun.symm.trans enqueue)
  subst queued
  obtain ⟨nextLen, oldItems, queuedItem, itemStored, _, itemTos, itemHop, _, _, _, _⟩ :=
    queuedMarks (by intro h; cases h)
  have itemEq := Option.some.inj (itemStored.symm.trans stored)
  subst queuedItem
  have itemPair : endsToPair item.ends = incoming.pair := by
    rw [itemEnds, incomingPair]
    cases src with
    | V4 a =>
      cases dst with
      | V4 b =>
        simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at network
        subst net
        simp [endsToPair, endsNet, endsLocal, endsRemote, tcpToAddr]
      | V6 _ => simp [network_of] at network
    | V6 a =>
      cases dst with
      | V4 _ => simp [network_of] at network
      | V6 b =>
        simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at network
        subst net
        simp [endsToPair, endsNet, endsLocal, endsRemote, tcpToAddr]
  obtain ⟨reply, wireReply, encoded, itemMatches, sp, dp, sq, ak, replyFlags, _, _⟩ :=
    build_owed_reset_seg incoming (netSwap (netOf net)) item
      (by rw [incomingPair]; exact pairNet _ _) itemPair itemTos itemHop
  have exactReset : RstFormOk seg reply :=
    rstFormOk_of_reset_for sg seg (.ResetAck answerAck) item reply sequenceWire ackWire flagsWire textWire
      textBound noRst resetRun ⟨itemSeq, itemAck, itemFlags⟩ sp dp sq ak replyFlags
  let form := tcpHostForm config.receive_bytes key
  let t := form.clock log now
  let ev : CallsEv Msg := .listenOwe t (slotRecordId slot row) incoming reply wireReply
  let he : HostEv Msg := .listen t (slotRecordId slot row) incoming (some (reply, wireReply))
  let base : Tcp M Bf Rn Rw Ow := { next with rows := host.rows }
  have nextClock := (TcpLayerTopHandshakeArriveBase.owe_with_ts_clock enqueue).trans clock
  have reports : next.reports_owed = host.reports_owed := by
    rw [nextReports]
    change (listener.reports.pending || clocked.reports_owed) = host.reports_owed
    rw [sameReports]
    by_cases enabled : host.reports_owed = true
    · have pending : clocked.reports_owed = true := by
        exact clockedReports.trans (startReports.trans enabled)
      simp [enabled, pending]
    · have disabled : host.reports_owed = false := Bool.eq_false_iff.mpr enabled
      have noReport : stepped.reports.pending = false :=
        rel.host_queue.reports_owed_sound disabled slot row selected
      have clockedDisabled : clocked.reports_owed = false := clockedReports.trans (startReports.trans disabled)
      simp [disabled, noReport, clockedDisabled]
  obtain ⟨baseRel, atTime, onTime⟩ := step_host_reply_owe
    (s' := base) (xs := [.below (.Upward (.Transport proto dg))])
    now eff ev he incoming reply wireReply item rel effVal
    rfl (fun _ _ h => by simp [he] at h) rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h => by simp [ev] at h)
    (fun cs reads rows => by
      obtain ⟨listener, routes, holds⟩ := dispatch cs incoming reads rows incomingPair admitted notGroup
      refine ⟨inputLocal, acceptedWire, encoded, listener, routes, holds, ?_⟩
      exact listen_zero_mss_reply_ok row decoded incoming.arrival reply _
        rejected options (offer cs reads rows) admitted notGroup hasSyn noRst exactReset)
    (fun _ _ _ h => by simp [he] at h)
    (by simp [ev, incoming, CallsEv.below, tookBelow, below])
    (by simp [ev, CallsEv.above, tookAbove])
    (by simp [ev, CallsEv.up, ups])
    (by simp [ev, CallsEv.down, downs])
    rfl (nextKey.trans (tick.key_eq.trans startKey)) (nextTurn.trans (tick.turn.trans startTurn))
    reports (nextAdvice.trans (clockedAdvice.trans startAdvice))
    (nextMask.trans (tick.deferred_mask.trans startMask))
    (nextDeferred.trans (tick.deferred_at.trans startDeferred)) nextClock
    (nextHead.trans head) (nextCap.trans (congrArg (fun q => ((owedLaw laws).view q).length) owed))
    (by rw [show writes.owed_len = host.owed_len from len] at nextLen; exact nextLen) room
    (fun k hk => by
      have preserved := oldItems k (by rw [show writes.owed_len = host.owed_len from len]; exact hk)
      simpa only [show writes.owed = host.owed from owed, show writes.owed_start = host.owed_start from head] using preserved)
    (by simpa only [owed, head, len] using stored) itemMatches
  obtain ⟨count, rowReads⟩ := laws.rows.2.1 clocked.rows slot stepped back rowMut listener
  have replaced : TcpLayerTopTimersTickFrame.SlotUpdate mem base next slot listener := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · rw [nextRows]; exact count.trans (tick.count.trans startCount)
    · intro j different
      rw [nextRows, rowReads j, ite_eq_right different, tick.other j different]
      exact startRows j
    · rw [nextRows, rowReads slot, ite_eq_left rfl]
  have related := replace_listener_after_zero_mss baseRel
    (show SlotSome mem base slot row from selected) listen (endsLocal.trans localPort) nextClock
    (by simpa only [stepped] using accepts) restore shape cold clear replaced rfl rfl
  exact ⟨.Done, next, finish (.Row slot) next (takeEq.trans taken), trivial,
    .inl ⟨[ev], related, atTime, onTime, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

theorem listener_timestamp_of_row_readback
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (i : Usize) (row : conn.Conn Bf Rn)
    (selected : SlotSome mem s i row) (listen : row.state = .Listen)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (offer : ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc →
      row.settings.offer_timestamps = (Settings.read {} (entries inc.log)).timestamps) :
    row.settings.offer_timestamps = tsForNewAt cs (toHostLog l) (slotRecordId i row) := by
  obtain ⟨_, inc, latest, matched, _⟩ :=
    (rows.slot_wf i row selected).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 listen
  have current := current_of_active_row reads latest matched
  unfold tsForNewAt
  rw [current]
  exact offer inc matched

theorem passive_open_timestamp_defaults {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (port : U16) (bound : conn.Bound) (time : Nat)
    (closed : row.state = .Closed)
    (run : user.Conn.open_passive bR bM eR eM row port bound = ok (.Ok (), row')) :
    row'.settings.offer_timestamps =
      (Settings.read {} ([.user time (.openPassive (boundToAddr bound))] : List (Entry Msg))).timestamps := by
  obtain ⟨_, actual, operation, completed, _, _⟩ :=
    TcpLayerTopHandshakeConnSpecs.open_passive_spec bR bM eR eM row port bound
  have output := (Prod.mk.inj (TcpLayerArrive.ok_inj (operation.symm.trans run))).2
  subst actual
  have result := completed closed
  exact result.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem listen_again_timestamp_from_history {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (agreed : Agreed) (history : List (Ev Msg))
    (run : arrive.Conn.listen_again bR bM eR eM row = ok row')
    (offer : row.settings.offer_timestamps = (Settings.read {} (entries history)).timestamps) :
    row'.settings.offer_timestamps = (Settings.read {} (entries (listenCarried agreed history))).timestamps := by
  obtain ⟨_, actual, _, actualRun, frame, _, _, _, _⟩ :=
    TcpLayerTopTimersTickRto.listen_again_spec bR bM eR eM row
  have output := TcpLayerArrive.ok_inj (actualRun.symm.trans run)
  rw [output] at frame
  rw [listenCarried_read _ agreed history, frame]
  exact offer

theorem accept_listener_timestamp_with_receive {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (laws : PoolProofs.Lawful bR bM) (row accepted : conn.Conn B E)
    (mss : Option U16) (scale : Option U8) (sack : fictionet_proto_tcp.segment.Permitted)
    (sg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (history : List (Entry Msg)) (rx : Rx) (more : RecvMore)
    (listens : row.state = .Listen)
    (run : user.Conn.accept_syn bR bM eR eM row mss scale sack sg ends now = ok accepted)
    (offer : row.settings.offer_timestamps = (Settings.read {} history).timestamps) :
    accepted.settings.offer_timestamps = (Settings.read {} (history ++ [.received rx more])).timestamps := by
  obtain ⟨_, _, settings, _⟩ := TcpLayerTopHandshakeListenSynTrace.accept_syn_with_estimator_spec
    bR bM eR eM laws row accepted mss scale sack sg ends now listens run
  rw [settings, TcpLayerTopHandshakeTickTrace.settings_read_snoc_nonUser {}
    history (.received rx more) (fun _ _ h => nomatch h)]
  exact offer

/-- Read back the selected listener's accepted records from a decoded datagram. -/
theorem arrive_transport_listen_syn_decoded_with_records
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns}
    {decoded : fictionet_proto_tcp.segment.Decoded} {at_ : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (readSyns : syns_of dg = ok syns)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admitSyn : syn_ignored decoded.fields.flags syns net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_))
    (selected : SlotSome mem s at_ row)
    (listen : row.state = .Listen)
    (unicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (usableMss : ListenSynMssUsable row decoded)
    {cs : Nat → List (Inc Msg)}
    (pre : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
      RowsInv mem laws config key s cs l ∧ NotBeforeInv mem laws s cs l ∧ DueInv mem laws s cs l) :
    ListenSynAcceptResult mem laws config key s cs l h now (.Upward (.Transport proto dg)) at_ row decoded := by
  obtain ⟨src', dst', net', bytes', syns', ce, input,
    actualAddresses, actualNetwork, actualDatagram, actualSyns, -, inputBytes, inputLocal,
    broadcast, sourceValid, -, read, _, finish⟩ := arrive_transport_setup mem proto dg h
  have pair : (src', dst') = (src, dst) := ok_inj (actualAddresses.symm.trans addresses)
  obtain ⟨sourceEq, destEq⟩ := Prod.mk.inj pair
  subst src'
  subst dst'
  have netEq : net' = net := Option.some.inj (ok_inj (actualNetwork.symm.trans network))
  have bytesEq : bytes' = bytes := ok_inj (actualDatagram.symm.trans datagram)
  have synsEq : syns' = syns := ok_inj (actualSyns.symm.trans readSyns)
  subst net'
  subst bytes'
  subst syns'
  obtain ⟨seg, received, header, options⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have receivedWire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    cases net <;> exact received
  have flags : seg.header.flags = Flags.ofNat decoded.fields.flags.val := by
    rw [header]
  have synFlag : seg.header.flags.syn = true := by rw [flags]; exact syn
  have choice {α : Type} (values : List α) : OptionChoice values values.head? := by
    cases values <;> simp [OptionChoice]
  have mssChoice : OptionChoice seg.mssValues (decoded.options.mss.map (·.val)) := by
    rw [options.mss]
    exact choice seg.mssValues
  have scaleChoice : OptionChoice seg.wsValues (decoded.options.window_scale.map (·.val)) := by
    rw [options.ws]
    exact choice seg.wsValues
  have timestampChoice : OptionChoice seg.tsValues (decoded.options.timestamps.map fun ts =>
      (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)) := by
    change OptionChoice seg.tsValues (decoded.options.timestamps.map TcpSegmentRfc.tsPair)
    rw [options.ts]
    exact choice seg.tsValues
  let metadata : CallsBelow Msg → Prop
    | .host (.segment source _ item) => item.ip.ipOptions = [] ∧ item.facts.returnRoute = none ∧
        item.facts.sourceUnspecified = unspecifiedSource source
    | _ => True
  have inputMetadata : metadata (.host (.segment (tcpToAddr src) (tcpToAddr dst) input)) := by
    rw [← read]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨ipOptions, returnRoute, sourceMatch⟩ := inputMetadata
  obtain ⟨syns'', actualSyns, validate⟩ :=
    TcpLayerHost.syn_ignored_rfc dg net decoded.fields.flags seg flags
  have sameSyns : syns'' = syns := ok_inj (actualSyns.symm.trans readSyns)
  subst syns''
  rw [admitSyn] at validate
  have admitted : discardsSyn
      ({ segment := seg
         broadcastDestination :=
           dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
             (netSwap (netOf net)).localGroup
         sourceValid := !dg.source_directed_broadcast && !dg.source_anycast &&
           !(netSwap (netOf net)).remoteGroup
         sourceUnspecified := unspecifiedSource (netOf net).localAddress } : Arrival) = false := by
    cases net <;> exact (ok_inj validate).symm
  have inputAdmitted : discardsSyn
      ({ segment := seg
         broadcastDestination := input.facts.broadcastDestination
         sourceValid := input.facts.sourceValid
         more := input.facts.more
         ce := input.facts.ce
         returnRoute := input.facts.returnRoute,
         sourceUnspecified := unspecifiedSource (tcpToAddr src) } : Arrival) = false := by
    change (seg.header.flags.syn &&
      (input.facts.broadcastDestination || !input.facts.sourceValid ||
        unspecifiedSource (tcpToAddr src))) = false
    rw [broadcast, sourceValid, ← netOf_source_of_network network]
    exact admitted
  have localUnicast : (netSwap (netOf net)).localGroup = false :=
    (Bool.or_eq_false_iff.mp unicast).2
  exact arrive_transport_listen_syn_with_records now proto dg src dst net bytes syns ce input decoded seg at_ row
    rel network decode admitSyn find selected listen
    (by rw [flags]; exact rst) (by rw [flags]; exact ack) synFlag receivedWire header
    mssChoice scaleChoice timestampChoice options.sp inputBytes inputLocal ipOptions sourceMatch
    returnRoute
    inputAdmitted (broadcast.trans unicast) localUnicast read usableMss
    (fun r s' => finish s s' now r (broadcast.trans unicast)) pre

end TcpLayerTopHandshakeArriveListenSyn
