import TcpLayerTopHandshakeListenSynTrace
import TcpLayerTopRecoverable

/-! # Phase 1 (`Handshake`): `Listen + SYN → SynReceived` arrival proof components

Pre-2G-independent components for `arrive_transport_listen_syn`:
* `arrive_listen_syn_step`: unpacks `(tcpTakes mem).arrive` → `Tcp.take` / `take_with_ce` →
  `take_general` → `tick_row_for_take` → `arrive_row_with` → `heard` → `listen` → `accept_syn`.
* `accept_syn_row_wf`: proves all `RowsInv.slot_wf`, `ColdMaskSound`, `NotBeforeInv`, and
  `DueInv` obligations for the post-`accept_syn` `.SynReceived` row `row'`.
* `accept_syn_rowMatchesInc_core`: proves all `RowMatchesInc` fields (except pre-2G
  `live_sync.2`, which Micro-Bundle 2G scopes to `row.state = .SynSent`) for `row'` and `inc'`.
* `arrive_listen_syn_host_and_ontime`: proves `Kept`, `ClockInv`, `HostQueueInv`, `HostReads`,
  `At`, and `OnTime` (via `TcpLayerTopRecoverable.recoverable_of_rel_at`).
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
open TcpLayerTopHandshakeArriveIcmp
open TcpLayerTopHandshakeListenSynTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveListenSyn

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## Local helpers -/

def listenHeardOn {B E : Type} (row : conn.Conn B E) (eff : U64) : conn.Conn B E :=
  { row with
    now := eff
    keep_alive_owed := conn.KeepAlive.No
    probes_unanswered := 0#u8
    last_heard := eff
    keep_alive_from := eff
    keep_alive_at := seq.FAR
    user_timeout_at := seq.FAR }

private theorem heard_listen_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (eff : U64)
    (hlis : row.state = .Listen)
    (hidle_far : row.timers.idle = seq.FAR)
    (hwk_eq : row.timers.wake.val =
      min row.timers.retransmit.val
        (min row.timers.ack.val
          (min row.timers.time_wait.val
            (min row.timers.persist.val row.timers.idle.val)))) :
    ∃ row2 : conn.Conn B E,
      alive.Conn.heard bR bM eR eM { row with now := eff } eff = ok row2 ∧
      (row2 = { row with now := eff } ∨ row2 = listenHeardOn row eff) := by
  unfold alive.Conn.heard alive.Conn.idle_on
  cases hid : row.idle with
  | Off =>
    have hoff : ({ row with now := eff, idle := conn.Idle.Off } : conn.Conn B E) = { row with now := eff } := by
      cases row; simp at hid; simp [hid]
    exact ⟨{ row with now := eff }, by simp [hid, hoff], Or.inl hoff.symm⟩
  | On =>
    simp only [hid, bind_ok, ↓reduceIte]
    let row_in : conn.Conn B E :=
      { row with
        now := eff
        idle := .On
        keep_alive_owed := conn.KeepAlive.No
        probes_unanswered := 0#u8
        last_heard := eff
        keep_alive_from := eff }
    obtain ⟨ka, ut, idle1, w, harm, -, hwv, hcl, -, -⟩ := arm_idle_spec bR bM eR eM row_in
    obtain ⟨hka_far, hut_far', hi1_far⟩ := hcl (Or.inr hlis)
    have hw_far' : w = row.timers.wake := by
      apply UScalar.eq_of_val_eq
      dsimp only [row_in] at hwv
      rw [hwv, hi1_far, ← hidle_far, hwk_eq]; omega
    have htm_eq : ({ row.timers with idle := idle1, wake := w } : conn.Timers) = row.timers := by
      cases hrt : row.timers; simp [hrt] at hi1_far hidle_far hw_far' ⊢
      exact ⟨hi1_far.trans hidle_far.symm, hw_far'⟩
    have hrow_eq :
        ({ row_in with timers := { row_in.timers with idle := idle1, wake := w },
                       keep_alive_at := ka, user_timeout_at := ut } : conn.Conn B E) =
        listenHeardOn row eff := by
      dsimp only [row_in, listenHeardOn]
      rw [htm_eq, hka_far, hut_far']
      cases row; simp at hid; simp [hid]
    rw [hrow_eq] at harm
    exact ⟨listenHeardOn row eff, harm, Or.inr rfl⟩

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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold nagleOn; rw [lastCall_append_received]
  · unfold cubicOn; rw [lastCall_append_received]
  · unfold r2Now; rw [lastCall_append_received]
  · unfold userTimeoutNow; rw [lastCall_append_received]
  · unfold keepAliveNow; rw [lastCall_append_received]
  · unfold reportsOn; rw [lastCall_append_received]
  · unfold diffservNow; rw [lastCall_append_received]
  · unfold ttlNow; rw [lastCall_append_received]
  · unfold openedPassively; rw [lastCall_append_received]

private theorem sendStream_nil_of_listenClean {M : Type} {bound : conn.Bound} {tr : List (Entry M)}
    (h : ∀ e ∈ tr, ListenEntryOk bound e) : sendStream tr = [] := by
  induction tr with
  | nil => rfl
  | cons e rest ih =>
    have he := h e List.mem_cons_self
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases e with
    | user _ c =>
      cases c <;> simp [ListenEntryOk] at he
      all_goals simpa [sendStream] using hr
    | refused _ c _ => simpa [sendStream] using hr
    | _ => simp [ListenEntryOk] at he

private theorem receivedStream_nil_of_listenClean {M : Type} {bound : conn.Bound} {tr : List (Entry M)}
    (h : ∀ e ∈ tr, ListenEntryOk bound e) : receivedStream tr = [] := by
  induction tr with
  | nil => rfl
  | cons e rest ih =>
    have he := h e List.mem_cons_self
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases e with
    | user _ c =>
      cases c <;> simp [ListenEntryOk] at he
      all_goals simpa [receivedStream] using hr
    | refused _ c _ => simpa [receivedStream] using hr
    | _ => simp [ListenEntryOk] at he

private theorem closeCall_false_of_listenClean {M : Type} {bound : conn.Bound} {tr : List (Entry M)}
    (h : ∀ e ∈ tr, ListenEntryOk bound e) : tr.any Entry.closeCall = false := by
  rw [List.any_eq_false]
  intro e he
  have hok := h e he
  cases e with
  | user _ c => cases c <;> simp [ListenEntryOk, Entry.closeCall] at hok ⊢
  | refused _ _ _ => simp [Entry.closeCall]
  | _ => simp [ListenEntryOk] at hok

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
        | _ => simp [ListenEntryOk] at hok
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

/-! ## Part 1: Stepping `Tcp.arrive` for `Listen + SYN → SynReceived` -/

theorem arrive_listen_syn_step {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hp1 : IsPhase1Arrival mem s (.Upward (.Transport proto dg)))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hnet_of : network_of srcA dstA = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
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
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ∃ (eff : U64) (s2 : Tcp M Bf Rn Rw Ow) (row2 row' : conn.Conn Bf Rn)
      (sg : arrive.Seg) (ends : conn.Ends),
      eff.val = max s.clock.val now.val ∧
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s2) ∧
      arrive.seg_of decoded (Slice.len bytes) = ok sg ∧
      sg.seq = decoded.fields.sequence ∧
      sg.window = decoded.fields.window ∧
      sg.stamps = (decoded.options.timestamps.map fun t => (t.value, t.echo)) ∧
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      ends.local_port = decoded.fields.destination_port ∧
      ends.remote_port = decoded.fields.source_port ∧
      ends.network = swapNet net ∧
      (row2 = { row with now := eff } ∨ row2 = listenHeardOn row eff) ∧
      user.Conn.accept_syn
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row2 decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff = ok row' ∧
      s2.owed = s.owed ∧ s2.owed_start = s.owed_start ∧ s2.owed_len = s.owed_len ∧
      s2.key = s.key ∧ s2.turn = s.turn ∧ s2.reports_owed = s.reports_owed ∧
      s2.deferred_mask = s.deferred_mask ∧ s2.deferred_at = s.deferred_at ∧
      s2.clock = eff ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows at_ = ok (some row') ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) := by
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := take_eq_take_general_of_phase1 now proto dg srcA dstA net bytes syns ce
    decoded seg hRel hp1 haddr hnet_of hbytes hdec hsyns hign hrec_raw hseg_hdr
  obtain ⟨eff', hclk', heff, -, -⟩ := step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ho0, hos0, hol0, hk0, ht0, -, -, hrep0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq⟩ := heq0
  dsimp only [s1] at ho0 hos0 hol0 hk0 ht0 hrep0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq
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
  have hwk_eq := hnb_w.timers_wake_eq at_ row hslot
  have hfar_max : ∀ x : U64, x.val ≤ seq.FAR.val := fun x => by
    have hf : seq.FAR.val = U64.max := by simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]
    rw [hf]; scalar_tac
  have hret_far : row.timers.retransmit = seq.FAR := by
    apply UScalar.eq_of_val_eq
    have := hfar_max row.timers.retransmit; rw [hwk_far] at hwk_eq; omega
  have hidle_far : row.timers.idle = seq.FAR := by
    apply UScalar.eq_of_val_eq
    have := hfar_max row.timers.idle; rw [hwk_far] at hwk_eq; omega
  have hut_far : row.user_timeout_at = seq.FAR := by
    by_contra hne
    have hft := (hnb_w.user_timeout_valid at_ row hslot hne).2.1
    simp [HasFourTuple, hlis] at hft
  have htw_at_far : row.reopen.tw_at_far = false :=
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
  obtain ⟨row2, hheard, hr2_eq⟩ :=
    heard_listen_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row eff hlis hidle_far hwk_eq
  have hr2_st : row2.state = .Listen := by rcases hr2_eq with rfl | rfl <;> exact hlis
  have hr2_rep : row2.reports = row.reports := by rcases hr2_eq with rfl | rfl <;> rfl
  obtain ⟨row', hacc_syn, hr'_st, -, -, -, -, -, -, -, -, -, -, hr'_rep, -⟩ :=
    accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row2 decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff
  have hr'_rep_eq : row'.reports = row.reports := hr'_rep.trans hr2_rep
  have hrst_iff : ((sg.flags &&& arrive.RST) != 0#u8) = true ↔ seg.header.flags.rst = true := by
    rw [flag_test_iff sg.flags arrive.RST 2 (by simp [arrive.RST]) (by omega), hseg_hdr, gfl]; rfl
  have hack_iff : ((sg.flags &&& arrive.ACK) != 0#u8) = true ↔ seg.header.flags.ack = true := by
    rw [flag_test_iff sg.flags arrive.ACK 4 (by simp [arrive.ACK]) (by omega), hseg_hdr, gfl]; rfl
  have hsyn_iff : ((sg.flags &&& arrive.SYN) != 0#u8) = true ↔ seg.header.flags.syn = true := by
    rw [flag_test_iff sg.flags arrive.SYN 1 (by simp [arrive.SYN]) (by omega), hseg_hdr, gfl]; rfl
  have hl_ok : listen mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row2 decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff = ok (.None, row') := by
    have hsp := (listen_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row2 decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff).2.2.1
      (by by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hrst] at this; cases this)
      (by by_contra hne; have := hack_iff.mp (by simp [hne]); rw [hack] at this; cases this)
      (hsyn_iff.mpr hsyn)
    rw [hsp, hacc_syn, bind_ok]
  have hrwor_false : Tcp.row_would_owe_reset mem s0 at_ sg eff = ok false := by
    unfold Tcp.row_would_owe_reset
    rw [hrow0, bind_ok]; dsimp only
    obtain ⟨br, hbr, hbr_t, -⟩ := has_ok sg.flags arrive.RST
    rw [hbr, bind_ok]
    have hbf : br = false := by
      cases br with
      | false => rfl
      | true => have := hrst_iff.mp (by simp [hbr_t.mp rfl]); rw [hrst] at this; cases this
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    have htw_f : conn.Conn.time_wait_due
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row eff = ok false := by
      unfold conn.Conn.time_wait_due; rw [hlis]; simp
    have hret_f : seq.reached row.timers.retransmit eff = ok false := by
      unfold seq.reached; rw [hret_far]; simp
    have hut_f : seq.reached row.user_timeout_at eff = ok false := by
      unfold seq.reached; rw [hut_far]; simp
    rw [htw_f, bind_ok, hret_f, bind_ok, hut_f, bind_ok]
    simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hlis]
    obtain ⟨ba, hba, hba_t, -⟩ := has_ok sg.flags arrive.ACK
    rw [hba]
    cases ba with
    | false => rfl
    | true => exfalso; have := hack_iff.mp (by simp [hba_t.mp rfl]); rw [hack] at this; cases this
  obtain ⟨o_mut, back, ho_mut, hmut⟩ := laws.rows.1 s0.rows at_
  rw [hrow0] at ho_mut; obtain rfl := ok_inj ho_mut
  obtain ⟨hcnt_b1, hrow_b1⟩ := laws.rows.2.1 s0.rows at_ row back hmut row1
  let s0_ticked : Tcp M Bf Rn Rw Ow := { s0 with rows := back (some row1) }
  obtain ⟨o_mut2, back2, ho_mut2, hmut2⟩ := laws.rows.1 s0_ticked.rows at_
  have ho_mut2_eq : o_mut2 = some row1 := by
    have h1 := hrow_b1 at_; simp only [↓reduceIte] at h1
    exact ok_inj (ho_mut2.symm.trans h1)
  subst ho_mut2_eq
  obtain ⟨hcnt_b2, hrow_b2⟩ := laws.rows.2.1 s0_ticked.rows at_ row1 back2 hmut2 row'
  have htick_take : Tcp.tick_row_for_take mem s0 at_ eff = ok (false, s0_ticked) := by
    unfold Tcp.tick_row_for_take
    rw [hmut, bind_ok, uncurry_apply_pair]; dsimp only
    rw [hi_eq, bind_ok, hwk_rch, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, htw_at_far, Bool.and_false, bind_ok, hlis, uncurry_apply_pair]
    cases hp : row.reports.pending with
    | false => simp [hp, s0_ticked, row1, hlis]
    | true =>
      have hro_t : s0.reports_owed = true := by
        cases hro : s0.reports_owed with
        | true => rfl
        | false =>
          exfalso
          have := hRel.host_queue.reports_owed_sound (by rw [← hrep0, hro]) at_ row hslot
          rw [hp] at this; cases this
      simp only [hp, ↓reduceIte, s0_ticked, row1, hlis]
      congr 2; cases s0; simp at hro_t; simp [hro_t]
  have harr_row1 :
      arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port ce eff =
        ok (.None, row') := by
    unfold arrive_row_with
    have hng : ¬ (eff > row1.now) := by dsimp only [row1]; intro h; exact Nat.lt_irrefl _ h
    simp only [hng, ↓reduceIte, bind_ok]
    have hwk1 : seq.reached row1.timers.wake eff = ok false := hwk_rch
    rw [hwk1, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hr1_id : ({ row1 with now := row1.now } : conn.Conn Bf Rn) = row1 := rfl
    rw [hr1_id, hheard, bind_ok, hr2_st]
    simp only [hends, bind_ok, hl_ok]
  have hrep_idem : (if row'.reports.pending = true then ok true else ok s0.reports_owed) = ok s0.reports_owed := by
    rw [hr'_rep_eq]
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      cases hro : s0.reports_owed with
      | true => rfl
      | false =>
        exfalso
        have := hRel.host_queue.reports_owed_sound (by rw [← hrep0, hro]) at_ row hslot
        rw [hp] at this; cases this
  obtain ⟨tos_r, htos_r⟩ : ∃ tos_r : U8,
      conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row' 0#u64 0#u64 arrive.RST = ok tos_r := by
    unfold conn.Conn.tx_tos
    cases row'.agreed.ecn <;> simp [arrive.has, arrive.RST, arrive.SYN, arrive.ACK, lift]
  let s2 : Tcp M Bf Rn Rw Ow := { s0_ticked with rows := back2 (some row'), reports_owed := s0.reports_owed }
  have htake_ok : (if ce then Tcp.take_with_ce mem s net bytes syns true now
      else Tcp.take mem s net bytes syns now) = ok (.Row at_, s2) := by
    rw [htk_eq]
    unfold Tcp.take_general
    rw [hclk0, bind_ok]; simp only [uncurry_apply_pair]
    rw [hdec, bind_ok]; dsimp only
    rw [hsg, bind_ok, gfl, hign, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hfind0, bind_ok]; dsimp only
    rw [(owedLaw laws).as_ref, bind_ok]
    by_cases hfull : s0.owed_len = Slice.len ((owedLaw laws).view s0.owed)
    · simp only [hfull, ↓reduceIte, hrwor_false, bind_ok, Bool.false_eq_true, htick_take, uncurry_apply_pair,
        hmut2, harr_row1, hr'_st, htos_r]
      dsimp only [s0_ticked, s2]; rw [hrep_idem, bind_ok]
    · simp only [hfull, ↓reduceIte, htick_take, bind_ok, Bool.false_eq_true, uncurry_apply_pair,
        hmut2, harr_row1, hr'_st, htos_r]
      dsimp only [s0_ticked, s2]; rw [hrep_idem, bind_ok]
  have harr := htake_arr (.Row at_) s2 htake_ok
  refine ⟨eff, s2, row2, row', sg, ends, heff, harr, hsg, gseq, gwnd, gstamps, hends, hel, her,
    (by cases net <;> exact hen), hr2_eq, hacc_syn, ho0, hos0, hol0, hk0, ht0, hrep0, hdm0, hda0, hclk0_eq,
    (hcnt_b2.trans hcnt_b1).trans hcnt0, ?_, ?_⟩
  · dsimp only [s2]; rw [hrow_b2 at_]; simp
  · intro j hne
    dsimp only [s2]; rw [hrow_b2 j]; simp only [hne, ↓reduceIte]
    dsimp only [s0_ticked]; rw [hrow_b1 j]; simp only [hne, ↓reduceIte]
    exact hrow0_eq j

/-! ## Part 2: Per-row well-formedness & `NotBeforeInv` for `row'` -/

theorem accept_syn_row_wf {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row row2 row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64}
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hr2_eq : row2 = { row with now := eff } ∨ row2 = listenHeardOn row eff)
    (hacc : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row2 mss ws sack_perm sg ends eff = ok row') :
    ColdMaskSound row' ∧
    row'.state = .SynReceived ∧
    row'.generation = row.generation ∧
    row'.reset = .None ∧
    row'.reports = row.reports ∧
    row'.reports.close = .None ∧
    row'.owes = true ∧
    (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
    tcpShiftFor ((bufLaw laws).view row'.recv.buffer.storage).length =
      tcpShiftFor config.receive_bytes.val ∧
    row'.send.max.val ≤ textStart row' + row'.send.buffer.len.val +
      (match row'.send.fin with | .Sent at' => if row'.send.una.val ≤ at'.val then 1 else 0 | _ => 0) ∧
    RingWf (bufLaw laws) row'.recv.buffer ∧
    RingWf (bufLaw laws) row'.send.buffer ∧
    config.receive_bytes.val ≤ ((bufLaw laws).view row'.recv.buffer.storage).length ∧
    config.send_bytes.val ≤ ((bufLaw laws).view row'.send.buffer.storage).length ∧
    config.runs.val ≤ ((runsLaw laws).view row'.recv.early.rows).length ∧
    config.runs.val ≤ ((runsLaw laws).view row'.sacked.rows).length ∧
    TcpLayerSackInv.SackBoardInv (runsLaw laws) row' ∧
    TcpLayerSackInv.RunsInv (runsLaw laws) row'.recv.early row'.recv.next.val
      (min row'.recv.edge.val
        (row'.recv.next.val +
          (((bufLaw laws).view row'.recv.buffer.storage).length - row'.recv.buffer.len.val))) ∧
    row'.ack_delay_ms.val ≤ 200 ∧
    row'.challenge.count.val ≤ row'.challenge.limit.val ∧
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
        (row'.send.una.val ≤ at'.val → at'.val = textStart row' + row'.send.buffer.len.val) ∧
        (at'.val < row'.send.una.val → row'.send.buffer.len.val = 0))) ∧
    (row'.timers.retransmit = seq.FAR ∧
      row'.timers.persist = seq.FAR ∧
      row'.timers.time_wait = seq.FAR ∧
      row'.timers.ack = seq.FAR ∧
      row'.timers.idle = seq.FAR ∧
      row'.keep_alive_at = seq.FAR ∧
      row'.user_timeout_at = seq.FAR ∧
      row'.keep_alive_owed = conn.KeepAlive.No ∧
      row'.reopen.tw_at_far = false ∧
      row'.reopen.from_tw = false ∧
      keepAliveDeadline row' = seq.FAR.val ∧
      userTimeoutDeadline row' = seq.FAR.val ∧
      1000 ≤ row'.rtt_config.minimum.val ∧
      row'.timers.wake.val =
        min row'.timers.retransmit.val
          (min row'.timers.ack.val
            (min row'.timers.time_wait.val
              (min row'.timers.persist.val row'.timers.idle.val)))) := by
  have hr2_st : row2.state = .Listen := by rcases hr2_eq with rfl | rfl <;> exact hlis
  have hr2_gen : row2.generation = row.generation := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_rep : row2.reports = row.reports := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_sb : row2.send.buffer.storage = row.send.buffer.storage := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_rb : row2.recv.buffer.storage = row.recv.buffer.storage := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_er : row2.recv.early.rows = row.recv.early.rows := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_sk : row2.sacked.rows = row.sacked.rows := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_ad : row2.ack_delay_ms = row.ack_delay_ms := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_ch : row2.challenge = row.challenge := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_ka : row2.keep_alive_ms = row.keep_alive_ms := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_ut : row2.user_timeout_ms = row.user_timeout_ms := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_id : row2.idle = row.idle := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_ro : row2.reopen = row.reopen := by rcases hr2_eq with rfl | rfl <;> rfl
  obtain ⟨r1, hacc1, h1_st, h1_gen, -, -, h1_now, h1_owes, -, h1_tx, -, -, h1_rst, h1_rep,
      h1_iss, h1_una, h1_nxt, h1_max, -, h1_fin, h1_sbs, h1_sbst, h1_sbl,
      h1_irs, h1_rnxt, h1_red, h1_rbs, h1_rbst, h1_rbl, h1_er, h1_el, -, h1_sr, h1_sl, h1_ss, h1_rs,
      h1_tr, h1_tp, h1_ttw, h1_ta, h1_tw, h1_cd⟩ :=
    accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row2 mss ws sack_perm sg ends eff
  rw [hacc] at hacc1; obtain rfl := ok_inj hacc1
  obtain ⟨hcms, hrtt_v, hrtt_b, hrto_lo, hrto_hi, hcg_wf, hmw, hwnd, hed_diff, hed_lim,
      hka_fr, huna_s, hout_s, hlh, hidle_f, hka_at, hut_at, hka_ow, hprb,
      -, hro_eq, -, hid_eq, had_eq, hka_eq, hut_eq, -, -, -, hch_eq, -,
      -, -, -, -, -, -, -, -, -, hrtt_min⟩ :=
    accept_syn_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row2 row' mss ws sack_perm sg ends eff hr2_st hacc
  have hwf := hrows.slot_wf at_ row hslot
  have hcl_rep : row.reports.close = .None :=
    hrows.live_no_close_report at_ row hslot (by rw [hlis]; intro hc; cases hc)
  have hftw_f : row.reopen.from_tw = false := by
    by_contra hne
    have hftw_t : row.reopen.from_tw = true := by cases h : row.reopen.from_tw <;> simp_all
    obtain ⟨-, inc0, hlast0, hrm0, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
    have h0 := hrows.reopen_saved_sync at_ row inc0 ⟨hslot, (by rw [hlis]; intro h; cases h), hlast0, hrm0⟩ hftw_t
    rw [hlis] at h0; cases h0.1
  have htw_at_f : row.reopen.tw_at_far = false :=
    (hnb.time_wait_only at_ row hslot (by rw [hlis]; intro h; cases h)).2
  have hring_r : RingWf (bufLaw laws) row'.recv.buffer :=
    ⟨by rw [h1_rbs, hr2_rb]; exact hwf.1.1,
     by rw [h1_rbl]; exact Nat.zero_le _,
     ⟨fun hpos => by rw [h1_rbst]; exact hpos,
      fun _ => ⟨by rw [h1_rbst]; rfl, by rw [h1_rbl]; rfl⟩⟩⟩
  have hring_s : RingWf (bufLaw laws) row'.send.buffer :=
    ⟨by rw [h1_sbs, hr2_sb]; exact hwf.2.1.1,
     by rw [h1_sbl]; exact Nat.zero_le _,
     ⟨fun hpos => by rw [h1_sbst]; exact hpos,
      fun _ => ⟨by rw [h1_sbst]; rfl, by rw [h1_sbl]; rfl⟩⟩⟩
  have hlim : seq.CYCLE.val < seq.LIMIT.val := by simp [seq.CYCLE, seq.LIMIT]
  have hkad : keepAliveDeadline row' = seq.FAR.val := by
    unfold keepAliveDeadline; simp [h1_st]
  have hutd : userTimeoutDeadline row' = seq.FAR.val := by
    unfold userTimeoutDeadline; simp [h1_st, h1_una, h1_max, hprb]
  refine ⟨hcms, h1_st, h1_gen.trans hr2_gen, h1_rst, h1_rep.trans hr2_rep,
    by rw [h1_rep, hr2_rep]; exact hcl_rep, h1_owes, h1_cd,
    by rw [h1_rbs, hr2_rb]; exact hrows.rx_shift_eq at_ row hslot,
    by unfold textStart; rw [h1_iss, h1_una, h1_max, h1_fin]; omega,
    hring_r, hring_s,
    by rw [h1_rbs, hr2_rb]; exact hwf.2.2.1,
    by rw [h1_sbs, hr2_sb]; exact hwf.2.2.2.1,
    by rw [h1_er, hr2_er]; exact hwf.2.2.2.2.1,
    by rw [h1_sr, hr2_sk]; exact hwf.2.2.2.2.2.1,
    runsInv_zero (runsLaw laws) row'.sacked _ _ h1_sl,
    runsInv_zero (runsLaw laws) row'.recv.early _ _ h1_el,
    by rw [had_eq, hr2_ad]; exact hwf.2.2.2.2.2.2.2.2.1,
    by rw [hch_eq, hr2_ch]; exact hwf.2.2.2.2.2.2.2.2.2.1,
    by rw [hka_eq, hr2_ka]; exact hwf.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hut_eq, hr2_ut]; exact hwf.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hid_eq, hka_eq, hut_eq, hr2_id, hr2_ka, hr2_ut]; exact hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ⟨by rw [h1_iss], by rw [h1_iss, h1_una], by rw [h1_una, h1_nxt], by rw [h1_nxt, h1_max],
      by rw [h1_max]; exact hlim, by rw [h1_una, h1_max]; omega, hwnd, hmw, h1_ss, h1_rs,
      by omega, by omega, h1_red, hed_diff, hed_lim, hrtt_v, hrtt_b, hrto_lo, hrto_hi,
      by rw [hka_fr, h1_now], by rw [huna_s, h1_now], by rw [hout_s, h1_now], by rw [hlh, h1_now],
      h1_tx, hcg_wf, fun at' hf => by rw [h1_fin] at hf; cases hf⟩,
    ⟨h1_tr, h1_tp, h1_ttw, h1_ta, hidle_f, hka_at, hut_at, hka_ow,
      by rw [hro_eq, hr2_ro]; exact htw_at_f,
      by rw [hro_eq, hr2_ro]; exact hftw_f,
      hkad, hutd, hrtt_min, by rw [h1_tw]; omega⟩⟩

/-! ## Part 3: `RowMatchesInc` core (modulo 2G `live_sync.2`) for `Listen + SYN → SynReceived` -/

/-- All 25 `RowMatchesInc` fields except pre-2G `live_sync.2` (`listens inc'.log = false`),
which Micro-Bundle 2G scopes to `row'.state = .SynSent`. -/
theorem accept_syn_rowMatchesInc_core {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {nm : Nat}
    {row row2 row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : TcpProtoSpec.Segment}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64}
    {arr : HostForm.Arriving} {t : Nat}
    (hrm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (hclean : ListenClean l nm row.bound inc)
    (hlis : row.state = .Listen)
    (hr2_eq : row2 = { row with now := eff } ∨ row2 = listenHeardOn row eff)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hhel : ends.local_port = decoded.fields.destination_port)
    (hher : ends.remote_port = decoded.fields.source_port)
    (hhen : ends.network = swapNet net)
    (hsg_seq : sg.seq = decoded.fields.sequence)
    (hsg_stamps : sg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)))
    (hacc : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row2 decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff = ok row')
    (hinc_ok : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig)
    (hnot_reop : inc.start ≠ .reopened)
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
    (hts_oc : TcpProtoSpec.OptionChoice seg.tsValues
      (decoded.options.timestamps.map fun ts => (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)))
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
    inc'.proto = [.received rx] ∧
    inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig ∧
    ended inc'.proto = false ∧
    awaitingRstClose inc'.proto = false ∧
    pendingAbort inc'.agreed inc'.proto = false ∧
    (entries inc'.log).any TcpProtoSpec.Entry.abortCall = false ∧
    (∀ o rest, TcpProtoSpec.owedReplies inc'.agreed inc'.proto ≠ .rst o :: rest) ∧
    TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
      (entries inc'.log) (inc'.start == .reopened) ∧
    endsToPair row'.ends = inc'.pair ∧
    phase inc'.agreed inc'.proto = rowPhase row' ∧
    listening (entries inc'.log) = false ∧
    connectionLive inc'.agreed (entries inc'.log) (inc'.start == .reopened) = true ∧
    (timeWait inc'.agreed inc'.proto = false ∧
      closing inc'.agreed inc'.proto = false ∧
      lastAck inc'.agreed inc'.proto = false ∧
      ourFinAcked inc'.agreed inc'.proto = false) ∧
    (row'.send.fin ≠ conn.Fin.None ↔ List.any (entries inc'.log) TcpProtoSpec.Entry.closeCall = true) ∧
    ((∀ at' : U64, row'.send.fin = conn.Fin.Sent at' →
        ourFinSeq inc'.proto = some (UInt32.ofNat at'.val)) ∧
      ((row'.send.fin = conn.Fin.None ∨ row'.send.fin = conn.Fin.Queued) →
        ourFinSeq inc'.proto = none)) ∧
    row'.send.max.val = row'.send.iss.val ∧
    TcpProtoSpec.ourSyns inc'.proto = [] ∧
    (∃ rs, receiveState inc'.agreed inc'.proto = some rs ∧
      rs.next = UInt32.ofNat row'.recv.next.val ∧
      rs.finDone = row'.recv.fin ∧
      (row'.recv.fin = false → rs.fin = none) ∧
      (peerFinSeq inc'.agreed inc'.proto).isSome = row'.recv.fin) ∧
    (row'.agreed.send_mss.val ≤
        min inc'.agreed.sendMss (match row'.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1440) -
          (match row'.agreed.stamps with | .On => 12 | .Off => 0) ∧
      inc'.agreed.rcvShift = row'.agreed.receive_shift.val ∧
      inc'.agreed.sndShift = row'.agreed.send_shift.val ∧
      inc'.agreed.tsOk = (match row'.agreed.stamps with | .On => true | .Off => false)) ∧
    (row'.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc'.agreed inc'.proto = some tc →
        tc.st.tsRecent = UInt32.ofNat row'.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row'.last_ack_sent.val ∧
        tc.lastRecordMs = row'.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < row'.now.val - row'.recv_cold.ts_recent_at.val) ∧
        row'.last_ack_sent.val ≤ row'.recv.next.val ∧
        row'.recv.edge.val - row'.last_ack_sent.val ≤ 1073741824) ∧
    (nagleOn tcpEndpointConfig (entries inc'.log) =
        (match row'.nagle with | .On => true | .Off => false) ∧
      cubicOn (entries inc'.log) =
        (match row'.cc.algorithm with | .Cubic => true | .Reno => false) ∧
      r2Now tcpEndpointConfig (entries inc'.log) =
        (if row'.retrans.r2_ms = seq.FAR then none else some (.elapsed row'.retrans.r2_ms.val)) ∧
      userTimeoutNow (entries inc'.log) =
        (if row'.user_timeout_ms = seq.FAR then none else some row'.user_timeout_ms.val) ∧
      (keepAliveNow tcpEndpointConfig (entries inc'.log)).1 =
        (row'.keep_alive_ms != seq.FAR) ∧
      (row'.keep_alive_ms ≠ seq.FAR →
        (keepAliveNow tcpEndpointConfig (entries inc'.log)).2 = row'.keep_alive_ms.val) ∧
      reportsOn tcpEndpointConfig (entries inc'.log) =
        (match row'.reports.enabled with | .On => true | .Off => false) ∧
      diffservNow tcpEndpointConfig (entries inc'.log) = row'.tos.val / 4 ∧
      ttlNow tcpEndpointConfig (entries inc'.log) =
        (match row'.hop_limit with | none => tcpEndpointConfig.ttl | some v => v.val) ∧
      openedPassively (entries inc'.log) =
        (match row'.opened with | .Passive => true | .Active => false)) ∧
    established inc'.agreed inc'.proto = false ∧
    (ectEver inc'.proto = false ∧ ecnMayMark inc'.proto = false ∧
      eceOn inc'.proto = false ∧ cwrPending inc'.agreed inc'.proto = false ∧
      row'.send.una = row'.ecn.reduced_until ∧ row'.ecn.timer_hold = false) ∧
    (row'.karn.active = false ∧ row'.send.una = row'.send.max) ∧
    row'.send.buffer.len = 0#usize ∧
    TcpProtoSpec.written (entries inc'.log) =
      TcpProtoSpec.sentNew inc'.agreed (entries inc'.log) +
        (textStart row' + row'.send.buffer.len.val - max row'.send.max.val (textStart row')) ∧
    (let s0 := sendStream (entries inc'.log)
     let finAcked : Nat := match row'.send.fin with | .Sent at' => if at'.val < row'.send.una.val then 1 else 0 | _ => 0
     let off := textStart row' - (row'.send.iss.val + 1) - finAcked
     s0.length = off + row'.send.buffer.len.val ∧
     ∀ k, k < row'.send.buffer.len.val →
       s0[off + k]? = some (ringByteAt (bufLaw laws) row'.send.buffer k)) ∧
    (let delivered := (receivedStream (entries inc'.log)).length
     rcvdData inc'.agreed inc'.proto = delivered + row'.recv.buffer.len.val ∧
     row'.recv.next.val - (if row'.recv.fin then 1 else 0) =
       row'.recv.irs.val + 1 + rcvdData inc'.agreed inc'.proto ∧
     (row'.recv_cold.urgent_signaled = true → row'.recv.fin = false →
       row'.recv_cold.consumed.val = row'.recv.irs.val + 1 + delivered) ∧
     ∀ k, k < row'.recv.buffer.len.val →
       let b := ringByteAt (bufLaw laws) row'.recv.buffer k
       (peerOctets inc'.agreed inc'.proto)[delivered + k]? = some (some b) ∧
       (delivered + k, b) ∈ acceptedBytes inc'.agreed inc'.proto) ∧
    row'.recv.early.len = 0#usize := by
  intro rx more net' agreed' inc'
  have hr2_st : row2.state = .Listen := by rcases hr2_eq with rfl | rfl <;> exact hlis
  have hr2_op : row2.opened = row.opened := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_nag : row2.nagle = row.nagle := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_ka : row2.keep_alive_ms = row.keep_alive_ms := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_ut : row2.user_timeout_ms = row.user_timeout_ms := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_r2 : row2.retrans.r2_ms = row.retrans.r2_ms := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_tos : row2.tos = row.tos := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_hop : row2.hop_limit = row.hop_limit := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_alg : row2.cc.algorithm = row.cc.algorithm := by rcases hr2_eq with rfl | rfl <;> rfl
  have hr2_rep : row2.reports = row.reports := by rcases hr2_eq with rfl | rfl <;> rfl
  obtain ⟨r1, hacc1, h1_st, -, h1_ends, -, -, -, -, -, -, -, -, h1_rep,
      h1_iss, h1_una, -, h1_max, -, h1_fin, -, -, h1_sbl,
      h1_irs, h1_rnxt, -, -, -, h1_rbl, -, h1_el, h1_rfin, -, -, -, -, -, -, -, -, -, -⟩ :=
    accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row2 decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff
  rw [hacc] at hacc1; obtain rfl := ok_inj hacc1
  obtain ⟨-, -, -, -, -, -, -, -, h2_edge, -, -, -, -, -, -, -, -, -, -,
      h2_op, -, h2_nag, -, -, h2_ka, h2_ut, h2_r2, h2_tos, h2_hop, -, h2_alg,
      -, -, h2_th, h2_red, h2_karn, h2_urg, h2_las, h2_smss, h2_stamps, -⟩ :=
    accept_syn_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row2 row' decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff hr2_st hacc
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
  have hreop_f : (inc.start == .reopened) = false := by
    cases hst : inc.start with
    | reopened => exact absurd hst hnot_reop
    | _ => rfl
  have hreop_f' : (inc'.start == .reopened) = false := hreop_f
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
  rw [hreop_f] at htr_old
  have hlis_tr : listening (entries inc.log) = true := (hrm.listen_sync hlis).2.1
  obtain ⟨htr', hnop'⟩ := endpointTraceUntimed_and_noPending_snoc_listen_syn
    config.receive_bytes key net_old net' inc.agreed agreed' row.bound (entries inc.log) rx more
    htr_old hproto0 hlis_tr hent_ok ht_le hloc_bound hmore_loc harr_arr.2
    rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hsyn)
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hrst)
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hack)
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hrec_sw) hdisc_false hloc_grp_false
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hmss)
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hts_opt)
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net', hnet_arr, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · have hna := (hno_addr e (List.mem_append_right _ h1)).1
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
  have hset_snoc := settings_snoc_received tcpEndpointConfig (entries inc.log) rx more
  have hset_old := hrm.settings_sync
  have hr2_to_row' :
      row'.nagle = row.nagle ∧ row'.cc.algorithm = row.cc.algorithm ∧
      row'.retrans.r2_ms = row.retrans.r2_ms ∧ row'.user_timeout_ms = row.user_timeout_ms ∧
      row'.keep_alive_ms = row.keep_alive_ms ∧ row'.reports.enabled = row.reports.enabled ∧
      row'.tos = row.tos ∧ row'.hop_limit = row.hop_limit ∧ row'.opened = row.opened :=
    ⟨h2_nag.trans hr2_nag, h2_alg.trans hr2_alg, h2_r2.trans hr2_r2, h2_ut.trans hr2_ut,
     h2_ka.trans hr2_ka, congrArg conn.Reports.enabled (h1_rep.trans hr2_rep),
     h2_tos.trans hr2_tos, h2_hop.trans hr2_hop, h2_op.trans hr2_op⟩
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
  have hrcvd0 : rcvdData agreed' [.received rx] = 0 := by
    unfold rcvdData
    have htaken : rx.taken = true := rfl
    have hest : established agreed' [.received rx] = false := by
      simp [established, sndState, withPrefix, withPrefixAux, sndStep, SndState.init]
    have hrs0 : receiveState agreed' [] = none := rfl
    simp [withPrefix, withPrefixAux, receiveArrival, htaken, hest, hrs0, hrs']
  have hrnxt_u32 : UInt32.ofNat row'.recv.next.val = rx.seg.header.seq + 1 := by
    dsimp only [rx, Rx.seg]
    rw [h1_rnxt, harr_arr.1, hseg_hdr, hsg_seq]
    apply UInt32.toNat.inj
    have hcyc : seq.CYCLE.val = 4294967296 := by simp [seq.CYCLE]
    have hsq_lt : decoded.fields.sequence.val < 4294967296 := by scalar_tac
    have h1 : (UInt32.ofNat decoded.fields.sequence.val).toNat = decoded.fields.sequence.val :=
      UInt32.toNat_ofNat_of_lt' hsq_lt
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat, h1, hcyc]
    change (4294967296 + decoded.fields.sequence.val + 1) % 4294967296 =
      (decoded.fields.sequence.val + 1 % 4294967296) % 4294967296
    omega
  refine ⟨hproto', hinc'_ok,
    by rw [hproto']; rfl,
    by rw [hproto']; simp [awaitingRstClose, lastRxTx, rx, Rx.seg, harr_arr.1, hrst],
    by rw [hproto']; rfl,
    by rw [hlog', List.any_append, hrm.no_abort_call]; rfl,
    (fun o rest => by
      dsimp only [inc']
      rw [hproto']
      have how : TcpProtoSpec.owedReplies agreed' [.received rx] = [.synAck] := by
        simp [owedReplies, withPrefix, withPrefixAux, TcpProtoSpec.owedStep, demandedReply,
          phase, established, sndState, sndStep, SndState.init, peerSyn, ourSyns, rxs, txs,
          Event.rx?, Event.tx?, rx]
      rw [how]; intro h; cases h),
    by rw [hlog', hreop_f']; exact hnop',
    hpair_ends,
    by
      dsimp only [inc']
      rw [hproto', rowPhase, h1_st]
      simp [phase, established, sndState, withPrefix, withPrefixAux, sndStep, SndState.init,
        peerSyn, ourSyns, ourFinSeq, rxs, txs, Event.rx?, Event.tx?, rx, Rx.taken, Rx.seg,
        Segment.isSyn, harr_arr.1, hsyn, hrst],
    by
      rw [hlog']
      unfold listening
      have hp_eq : proj (entries inc.log ++ [.received rx more]) = [.received rx] := by
        rw [← hlog']; exact hproto'
      rw [hp_eq]
      simp [peerSyn, rxs, Event.rx?, rx, Rx.taken, Rx.seg, Segment.isSyn, harr_arr.1, hsyn, hrst],
    by
      rw [hlog', hreop_f']
      unfold connectionLive
      have hp_eq : proj (entries inc.log ++ [.received rx more]) = [.received rx] := by
        rw [← hlog']; exact hproto'
      rw [hp_eq, List.any_append, hopen_any]; rfl,
    ⟨by dsimp only [inc']; rw [hproto']; simp [timeWait, activeClose, ourFinSeq, withPrefix, withPrefixAux, txs, Event.tx?],
     by dsimp only [inc']; rw [hproto']; simp [closing, activeClose, ourFinSeq, withPrefix, withPrefixAux, txs, Event.tx?],
     by dsimp only [inc']; rw [hproto']; simp [lastAck, activeClose, ourFinSeq, withPrefix, withPrefixAux, txs, Event.tx?],
     by dsimp only [inc']; rw [hproto']; simp [ourFinAcked, ourFinSeq, txs, Event.tx?]⟩,
    by
      rw [h1_fin, hlog', List.any_append, closeCall_false_of_listenClean hent_ok]
      simp [Entry.closeCall],
    ⟨(fun at' hf => by rw [h1_fin] at hf; cases hf),
     (fun _ => by rw [hproto']; rfl)⟩,
    by rw [h1_iss, h1_max],
    by rw [hproto']; rfl,
    ⟨{ next := rx.seg.header.seq + 1, queued := [], fin := none, finDone := false },
      by rw [hproto']; exact hrs', hrnxt_u32.symm, h1_rfin.symm, fun _ => rfl,
      by rw [hproto', h1_rfin]; unfold peerFinSeq; rw [hrs']; rfl⟩,
    ⟨by
      rw [h1_ends, hhen]
      dsimp only [inc', agreed']
      rw [hhen] at h2_smss
      revert h2_smss hacc
      cases decoded.options.mss <;> intro _ h2
      · cases net <;> (simp only [net', netSwap, netOf, defaultSendMss, swapNet, TcpProtoSpec.Network.version] at h2 ⊢; cases hst : row'.agreed.stamps <;> simp only [hst] at h2 ⊢ <;> omega)
      · exact h2, rfl, rfl, rfl⟩,
    (fun hst_on tc htc => by
      dsimp only [inc'] at htc
      rw [hproto'] at htc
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
      rw [hts_eq, Option.some.injEq] at htc
      subst htc
      refine ⟨by rw [hts_r], by rw [h2_las, hrnxt_u32], by rw [hts_at, ht_eff],
        (fun h => by cases h), by rw [h2_las], by rw [h2_las]; exact h2_edge⟩),
    ⟨by rw [hlog', hset_snoc.1, hr2_to_row'.1]; exact hset_old.1,
     by rw [hlog', hset_snoc.2.1, hr2_to_row'.2.1]; exact hset_old.2.1,
     by rw [hlog', hset_snoc.2.2.1, hr2_to_row'.2.2.1]; exact hset_old.2.2.1,
     by rw [hlog', hset_snoc.2.2.2.1, hr2_to_row'.2.2.2.1]; exact hset_old.2.2.2.1,
     by rw [hlog', hset_snoc.2.2.2.2.1, hr2_to_row'.2.2.2.2.1]; exact hset_old.2.2.2.2.1,
     (fun hne => by rw [hlog', hset_snoc.2.2.2.2.1, hr2_to_row'.2.2.2.2.1]; exact hset_old.2.2.2.2.2.1 (by rwa [← hr2_to_row'.2.2.2.2.1])),
     by rw [hlog', hset_snoc.2.2.2.2.2.1, hr2_to_row'.2.2.2.2.2.1]; exact hset_old.2.2.2.2.2.2.1,
     by rw [hlog', hset_snoc.2.2.2.2.2.2.1, hr2_to_row'.2.2.2.2.2.2.1]; exact hset_old.2.2.2.2.2.2.2.1,
     by rw [hlog', hset_snoc.2.2.2.2.2.2.2.1, hr2_to_row'.2.2.2.2.2.2.2.1]; exact hset_old.2.2.2.2.2.2.2.2.1,
     by rw [hlog', hset_snoc.2.2.2.2.2.2.2.2, hr2_to_row'.2.2.2.2.2.2.2.2]; exact hset_old.2.2.2.2.2.2.2.2.2⟩,
    by rw [hproto']; simp [established, sndState, withPrefix, withPrefixAux, sndStep, SndState.init],
    ⟨by rw [hproto']; simp [ectEver, txs, Event.tx?],
     by rw [hproto']; simp [ecnMayMark, ourSyns, txs, Event.tx?],
     by rw [hproto']; simp [eceOn, rxs, Event.rx?, rx],
     by rw [hproto']; simp [cwrPending, withPrefix, withPrefixAux, rx],
     by rw [h1_una, h2_red], h2_th⟩,
    ⟨h2_karn, by rw [h1_una, h1_max]⟩,
    h1_sbl,
    by
      unfold TcpProtoSpec.written
      rw [hss_nil, hlog', sentNew_zero_of_listenClean agreed' hent_ok rx more]
      unfold textStart
      rw [h1_iss, h1_una, h1_max, h1_sbl]
      simp,
    ⟨by rw [hss_nil, h1_fin, h1_sbl]; unfold textStart; rw [h1_iss, h1_una]; simp,
     (fun k hk => by rw [h1_sbl] at hk; exact absurd hk (Nat.not_lt_zero _))⟩,
    ⟨by rw [hrs_nil, hproto', hrcvd0, h1_rbl]; simp,
     by rw [h1_rfin, h1_rnxt, h1_irs, hproto', hrcvd0]; simp,
     (fun hu _ => by rw [h2_urg] at hu; cases hu),
     (fun k hk => by rw [h1_rbl] at hk; exact absurd hk (Nat.not_lt_zero _))⟩,
    h1_el⟩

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
  have hholds_eq : ∀ i nm w, nm ∈ names L →
      (Holds cs0 (L.take i) nm w ↔ Holds cs (L.take i) nm w) := by
    intro i nm w hnm; cases w <;> simp [Holds, hrec_eq i nm hnm]
  have hlisten_in_names : ∀ i nm l0, Holds cs (L.take i) nm (.listen l0) → nm ∈ names L := by
    intro i nm l0 hh
    apply hmem_take i nm
    by_contra hnot
    have hsub0 : subLog nm (L.take i) = [] := by
      by_contra hne
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
      have hm1 : HostEv.conn nm y ∈ L.take i := TcpLayerTopRecoverable.mem_subLog hy
      have hm2 : nm ∈ names (L.take i) := by
        generalize L.take i = Ls at hm1; clear *- hm1
        induction Ls with
        | nil => cases hm1
        | cons a rest ih =>
          rcases List.mem_cons.mp hm1 with rfl | hr
          · simp [names]
          · cases a <;> simp [names, ih hr]
      exact hnot hm2
    have haw0 : awaitsAt nm (L.take i) = none := by simp [awaitsAt, hsub0]
    simp only [Holds, recordAt, stateOf, haw0] at hh
    cases hcur : current (cs nm) (subLog nm (L.take i)).length with
    | none => simp [hcur] at hh
    | some p =>
      simp only [hcur] at hh
      split at hh
      · simp at hh
      · split at hh <;> simp at hh
  obtain ⟨hrec, hev, hopen, huniq, hact, hpw⟩ := hR
  refine ⟨fun n hn => by simp only [cs0, hn, ↓reduceIte]; exact hrec n hn, ?_, ⟨?_, ?_⟩, ?_, ?_, hpw⟩
  · intro i e hi
    have h0 := hev i e hi
    have hget : e ∈ L := List.mem_of_getElem? hi
    cases e with
    | conn nm x =>
      have hnm : nm ∈ names L := by
        generalize L = Ls at hget; clear *- hget
        induction Ls with
        | nil => cases hget
        | cons a rest ih =>
          rcases List.mem_cons.mp hget with rfl | hr
          · simp [names]
          · cases a <;> simp [names, ih hr]
      cases hxv : x.ev with
      | entry ent =>
        cases ent with
        | received rx m =>
          cases hxp : x.pair with
          | none => simp [EvOk, hxv, hxp]
          | some p =>
            simp only [EvOk, hxv, hxp] at h0 ⊢
            obtain ⟨w, hd, hh, hl⟩ := h0
            exact ⟨w, by rwa [hheld_eq i], (hholds_eq i nm w hnm).mpr hh, hl⟩
        | icmp t0 e0 =>
          simp only [EvOk, hxv] at h0 ⊢
          obtain ⟨p, h1, h2, h3, h4⟩ := h0
          exact ⟨p, h1, h2, (hholds_eq i nm (.tcb p) hnm).mpr h3, h4⟩
        | _ =>
          cases hxp : x.pair <;> simp [EvOk, hxv, hxp]
      | dropped _ _ _ =>
        cases hxp : x.pair with
        | none => simp [EvOk, hxv, hxp]
        | some p =>
          simp only [EvOk, hxv, hxp] at h0 ⊢
          exact (hholds_eq i nm (.tcb p) hnm).mpr h0
      | reset _ _ _ =>
        cases hxp : x.pair with
        | none => simp [EvOk, hxv, hxp]
        | some p =>
          simp only [EvOk, hxv, hxp] at h0 ⊢
          exact (hholds_eq i nm (.tcb p) hnm).mpr h0
    | closed _ _ _ => simp only [EvOk] at h0 ⊢; rwa [hheld_eq i]
    | listen _ nm _ _ =>
      obtain ⟨h1, h2, h3, l0, hd, hh, hl⟩ := h0
      have hnm := hlisten_in_names i nm l0 hh
      exact ⟨h1, h2, h3, l0, by rwa [hheld_eq i], (hholds_eq i nm (.listen l0) hnm).mpr hh, hl⟩
    | ignored _ _ => simp only [EvOk] at h0 ⊢; rwa [hheld_eq i]
    | discarded _ _ _ _ _ => exact h0
    | refused _ _ _ _ => exact h0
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
         ce := segIn.facts.ce, returnRoute := segIn.facts.returnRoute } : TcpProtoSpec.Arrival))
    (hrx_bytes : rx.bytes = segIn.bytes)
    (hrx_act : rx.d.action = .process) (hrx_ver : rx.d.verdict = .accept)
    (hmore_loc : more.localAddress = tcpToAddr dstA)
    (hmore_opts : more.ipOptions = [])
    (hsegIn_loc : segIn.ip.localAddress = tcpToAddr dstA)
    (hsegIn_opts : segIn.ip.ipOptions = [])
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
    (hr'_cm_def : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) :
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
    obtain ⟨j, rj, hsj, hft, hns, hpeq⟩ := (mem_held_tcbs_iff hreads hrows pair').mp hmem
    exact hml.2 j rj hsj ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hns, hpeq⟩)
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
    · rw [hpairOf_eq, hheld0]; exact ⟨hnt, hw_mem, hwtk⟩
    · exact ⟨hrx_act, hdisc_false, by rw [hrx_arr]; exact hrst,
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
          simp only [hsi, hip, hmo] at hrx_bytes hrx_arr hsegIn_loc hsegIn_opts hmore_loc hmore_opts
          subst hsegIn_loc; subst hsegIn_opts; subst hmore_loc; subst hmore_opts
          unfold Rx.input
          simp only [hrx_bytes, hrx_arr]
  have hkept' : Kept r tcpReading (l ++ [.host he]) (h ++ xs) := by
    obtain ⟨_, h2, h3, -⟩ := hRel.kept.allowed
    refine ⟨⟨⟨cs', hreads'⟩, by rwa [howed_eq], by rwa [hrep_eq], hnd'⟩, ?_, ?_, ?_, ?_⟩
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
        · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hs_old) hclk_le }
  -- `HostQueueInv`
  have hqueue' : HostQueueInv mem laws s2 (l ++ [.host he]) :=
    { owed_match := by
        obtain ⟨ost, host, hl, hg, hnd, hab1, hab2⟩ := hRel.host_queue.owed_match
        refine ⟨ost, by rw [howed_eq]; exact host, by rw [hs2_ol]; exact hl,
          fun k hk => by rw [hs2_o, hs2_os]; exact hg k (by rwa [← hs2_ol]), hnd, ?_, ?_⟩
        · intro nm0 e hm
          obtain ⟨j, rj, en, sq, ts, hp, hsj, hid, hrstj, hm'⟩ := hab1 nm0 e hm
          rcases hslot_to_s2 j rj hsj with ⟨hja, hrjeq, hs2j⟩ | ⟨-, hs2j⟩
          · have hr0 : row.reset = .None := hrows.live_no_reset at_ row hslot (by rw [hlis]; intro hc; cases hc)
            rw [hrjeq, hr0] at hrstj; cases hrstj
          · exact ⟨j, rj, en, sq, ts, hp, hs2j, hid, hrstj, hm'⟩
        · intro j rj en sq ts hp hsj hrstj
          rcases hslot2_cases j rj hsj with ⟨hja, hrjeq, -⟩ | ⟨-, hs_old⟩
          · rw [hrjeq, hr'_rst] at hrstj; cases hrstj
          · exact hab2 j rj en sq ts hp hs_old hrstj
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
      obtain ⟨inc1, hlast1, hrm1, -⟩ := hwf'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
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
            obtain ⟨inc2, hlast2, hrm2, -⟩ := (hwf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hftj).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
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
          obtain ⟨inc0, hlast0, hrm0, -⟩ := (hwf_old.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hftj).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          rw [hlastj] at hlast0; obtain rfl := Option.some.inj hlast0; exact hrm0
      rcases hlive_t j rj incj ⟨hs_old, hne_cl, hlastj, hrm_old_j⟩ idx r0 hi hna with
        ⟨k, tx, hik, hk, htime, hacks⟩ | hlt | hdb
      · exact Or.inl ⟨k, tx, hik, hk, htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
      · exact Or.inr (Or.inl hlt)
      · exact Or.inr (Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdb))

end TcpLayerTopHandshakeArriveListenSyn


