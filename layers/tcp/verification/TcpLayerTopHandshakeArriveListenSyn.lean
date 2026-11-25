import TcpLayerTopHandshakeListenSynTrace
import TcpLayerTopHandshakeOpen
import TcpLayerTopRecoverable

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
open TcpLayerTopHandshakeOpen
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

private theorem rtoAfter_listen_syn {M : Type} {bound : conn.Bound} (p : RtoProfile) (a : Agreed)
    {tr : List (Entry M)} (h : ∀ e ∈ tr, ListenEntryOk bound e) (rx : Rx) (more : RecvMore) :
    rtoAfter p a (tr ++ [.received rx more]) =
      { estimate := none, rto := p.initial, backoffs := 0, shortSyn := false } := by
  have haux : ∀ (st : RtoState) (acc rest : List (Entry M)),
      (∀ e ∈ rest, ListenEntryOk bound e ∨ e = .received rx more) →
      (prefixesAux acc rest).foldl (rtoStep p a) st = st := by
    intro st acc rest hrest
    induction rest generalizing acc st with
    | nil => rfl
    | cons e rs ih =>
      have he := hrest e List.mem_cons_self
      have hrs := ih (acc ++ [e]) st (fun x hx => hrest x (List.mem_cons_of_mem _ hx))
      simp only [prefixesAux, List.foldl_cons]
      have hstep : rtoStep p a st (acc, e) = st := by
        rcases he with hok | rfl
        · cases e with
          | user _ _ => rfl
          | refused _ _ _ => rfl
          | _ => simp [ListenEntryOk] at hok
        · rfl
      rw [hstep]; exact hrs
  unfold rtoAfter prefixes
  exact haux _ [] (tr ++ [.received rx more]) (fun e he => by
    rcases List.mem_append.mp he with h1 | h2
    · exact Or.inl (h e h1)
    · exact Or.inr (List.mem_singleton.mp h2))

private theorem urgentEndOffset_listen_syn {M : Type} {bound : conn.Bound}
    {tr : List (Entry M)} (h : ∀ e ∈ tr, ListenEntryOk bound e) (rx : Rx) (more : RecvMore) :
    urgentEndOffset (tr ++ [.received rx more]) = none := by
  have haux : ∀ (acc rest : List (Entry M)),
      (∀ e ∈ rest, ListenEntryOk bound e ∨ e = .received rx more) →
      (prefixesAux acc rest).foldl (fun u pe => match pe.2 with
        | .user _ (.send bs true) => some ((sendStream pe.1).length + bs.length)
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
        | user _ uc => cases uc <;> simp [ListenEntryOk] at hok <;> exact hrs
        | refused _ _ _ => exact hrs
        | _ => simp [ListenEntryOk] at hok
      · exact hrs
  unfold urgentEndOffset prefixes
  exact haux [] (tr ++ [.received rx more]) (fun e he => by
    rcases List.mem_append.mp he with h1 | h2
    · exact Or.inl (h e h1)
    · exact Or.inr (List.mem_singleton.mp h2))

/-! ## Part 1: Stepping `Tcp.arrive` for `Listen + SYN → SynReceived` -/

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
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ∃ (eff : U64) (ts_off : U32) (s2_pre s2 : Tcp M Bf Rn Rw Ow) (row' : conn.Conn Bf Rn)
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
      user.Conn.accept_syn
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff = ok row' ∧
      s2_pre.owed = s.owed ∧ s2_pre.owed_start = s.owed_start ∧ s2_pre.owed_len = s.owed_len ∧
      s2_pre.key = s.key ∧ s2_pre.turn = s.turn ∧ s2_pre.reports_owed = s.reports_owed ∧
      s2_pre.advice_owed = s.advice_owed ∧
      s2_pre.deferred_mask = s.deferred_mask ∧ s2_pre.deferred_at = s.deferred_at ∧
      s2_pre.clock = eff ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2_pre.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2_pre.rows at_ = ok (some row') ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2_pre.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
      s2.key = s2_pre.key ∧ s2.clock = s2_pre.clock ∧ s2.owed = s2_pre.owed ∧
      s2.owed_len = s2_pre.owed_len ∧ s2.owed_start = s2_pre.owed_start ∧ s2.turn = s2_pre.turn ∧
      s2.deferred_mask = s2_pre.deferred_mask ∧ s2.deferred_at = s2_pre.deferred_at ∧
      s2.reports_owed = s2_pre.reports_owed ∧ s2.advice_owed = s2_pre.advice_owed ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2_pre.rows ∧
      (∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j =
        if j = at_ then ok (some { row' with send_cold := { row'.send_cold with ts_offset := ts_off } })
        else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2_pre.rows j) := by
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
  obtain ⟨ts_off, hts_off⟩ := ts_offset_ok s0.key ends
  obtain ⟨row', hacc_syn, hr'_st, -, -, -, -, -, -, -, -, -, -, hr'_rep, -⟩ :=
    accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row1 decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff
  let row_ts : conn.Conn Bf Rn := { row' with send_cold := { row'.send_cold with ts_offset := ts_off } }
  have hrst_iff : ((sg.flags &&& arrive.RST) != 0#u8) = true ↔ seg.header.flags.rst = true := by
    rw [flag_test_iff sg.flags arrive.RST 2 (by simp [arrive.RST]) (by omega), hseg_hdr, gfl]; rfl
  have hack_iff : ((sg.flags &&& arrive.ACK) != 0#u8) = true ↔ seg.header.flags.ack = true := by
    rw [flag_test_iff sg.flags arrive.ACK 4 (by simp [arrive.ACK]) (by omega), hseg_hdr, gfl]; rfl
  have hsyn_iff : ((sg.flags &&& arrive.SYN) != 0#u8) = true ↔ seg.header.flags.syn = true := by
    rw [flag_test_iff sg.flags arrive.SYN 1 (by simp [arrive.SYN]) (by omega), hseg_hdr, gfl]; rfl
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
  obtain ⟨o_mut, back, ho_mut, hmut⟩ := laws.rows.1 s0.rows at_
  rw [hrow0] at ho_mut; obtain rfl := ok_inj ho_mut
  obtain ⟨hcnt_b1, hrow_b1⟩ := laws.rows.2.1 s0.rows at_ row back hmut row1
  let s0_ticked : Tcp M Bf Rn Rw Ow := { s0 with rows := back (some row1) }
  obtain ⟨o_mut2, back2, ho_mut2, hmut2⟩ := laws.rows.1 s0_ticked.rows at_
  have ho_mut2_eq : o_mut2 = some row1 := by
    have h1 := hrow_b1 at_; simp only [↓reduceIte] at h1
    exact ok_inj (ho_mut2.symm.trans h1)
  subst ho_mut2_eq
  obtain ⟨hcnt_b2_pre, hrow_b2_pre⟩ := laws.rows.2.1 s0_ticked.rows at_ row1 back2 hmut2 row'
  obtain ⟨hcnt_b2, hrow_b2⟩ := laws.rows.2.1 s0_ticked.rows at_ row1 back2 hmut2 row_ts
  have hrwor_false : Tcp.row_would_owe_reset mem s0_ticked at_ sg = ok false := by
    unfold Tcp.row_would_owe_reset
    have hrt : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0_ticked.rows at_ = ok (some row1) := by
      dsimp only [s0_ticked]; rw [hrow_b1 at_]; simp
    rw [hrt, bind_ok]; dsimp only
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
    unfold Tcp.tick_row_for_take
    rw [hmut, bind_ok, uncurry_apply_pair]; dsimp only
    rw [hi_eq, bind_ok, hwk_rch, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, htw_at_far, Bool.and_false, bind_ok, hlis, uncurry_apply_pair]
    change (do
      let b ← if row.reports.pending then ok true else ok s0.reports_owed
      if row.retrans.negative_advice_owed then ok (false, { s0 with rows := back (some row1), reports_owed := b, advice_owed := true })
      else ok (false, { s0 with rows := back (some row1), reports_owed := b })) = ok (false, s0_ticked)
    rw [hrep_row_idem, bind_ok]
    cases hna : row.retrans.negative_advice_owed with
    | false => rfl
    | true =>
      have ha := hadv_row_idem hna
      simp only [↓reduceIte, s0_ticked]
      congr 2; cases s0; simp at ha; simp [ha]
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
    have hr1_st : row1.state = .Listen := hlis
    rw [hr1_st]
    simp only [hends, bind_ok, hl_ok]
  have hrep_idem : (if row_ts.reports.pending = true then ok true else ok s0.reports_owed) = ok s0.reports_owed := by
    change (if row'.reports.pending = true then ok true else ok s0.reports_owed) = ok s0.reports_owed
    rw [hr'_rep]; exact hrep_row_idem
  obtain ⟨tos_r, htos_r⟩ : ∃ tos_r : U8,
      conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row_ts 0#u64 0#u64 arrive.RST = ok tos_r := by
    unfold conn.Conn.tx_tos
    cases row_ts.agreed.ecn <;> simp [arrive.has, arrive.RST, arrive.SYN, arrive.ACK, lift]
  let s2_pre : Tcp M Bf Rn Rw Ow := { s0_ticked with rows := back2 (some row'), reports_owed := s0.reports_owed }
  let s2 : Tcp M Bf Rn Rw Ow := { s0_ticked with rows := back2 (some row_ts), reports_owed := s0.reports_owed }
  have hst_match : ∃ seg_ts_p seg_ts_e,
      (match sg.stamps with
       | none => (ok (none, false, 0#u32) : Result (Option (U32 × U32) × Bool × U32))
       | some p => let (v, _) := p; ok (sg.stamps, true, v)) =
      ok (sg.stamps, seg_ts_p, seg_ts_e) := by
    cases hs : sg.stamps with
    | none => exact ⟨false, 0#u32, rfl⟩
    | some p => exact ⟨true, p.1, rfl⟩
  obtain ⟨seg_ts_p, seg_ts_e, hst_eq⟩ := hst_match
  have hsg_st_id : ({ sg with stamps := sg.stamps } : arrive.Seg) = sg := rfl
  have htake_ok : (if ce then Tcp.take_with_ce mem s net bytes syns true now
      else Tcp.take mem s net bytes syns now) = ok (.Row at_, s2) := by
    rw [htk_eq]
    unfold Tcp.take_general
    rw [hclk0, bind_ok]; simp only [uncurry_apply_pair]
    rw [hdec, bind_ok]; dsimp only
    rw [hsg, bind_ok, gfl, hign, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hst_eq, bind_ok]; simp only [uncurry_apply_pair, hsg_st_id]
    rw [hfind0, bind_ok]; dsimp only
    rw [htick_take, bind_ok]; simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [(owedLaw laws).as_ref, bind_ok]
    have hrts_st : row_ts.state = .SynReceived := hr'_st
    by_cases hfull : s0_ticked.owed_len = Slice.len ((owedLaw laws).view s0_ticked.owed)
    · simp only [hfull, ↓reduceIte, hrwor_false, bind_ok, Bool.false_eq_true,
        hmut2, uncurry_apply_pair, harr_row1, hrts_st, htos_r]
      dsimp only [s0_ticked, s2]; rw [hrep_idem, bind_ok]
    · simp only [hfull, ↓reduceIte, hmut2, bind_ok, uncurry_apply_pair, harr_row1, hrts_st, htos_r]
      dsimp only [s0_ticked, s2]; rw [hrep_idem, bind_ok]
  have harr := htake_arr (.Row at_) s2 htake_ok
  refine ⟨eff, ts_off, s2_pre, s2, row', sg, ends, heff, harr, hsg, gseq, gwnd, gstamps, hends, hel, her,
    (by cases net <;> exact hen), hacc_syn, ho0, hos0, hol0, hk0, ht0, hrep0, hadv0, hdm0, hda0, hclk0_eq,
    (hcnt_b2_pre.trans hcnt_b1).trans hcnt0, ?_, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hcnt_b2.trans hcnt_b2_pre.symm, ?_⟩
  · dsimp only [s2_pre]; rw [hrow_b2_pre at_]; simp
  · intro j hne
    dsimp only [s2_pre]; rw [hrow_b2_pre j]; simp only [hne, ↓reduceIte]
    dsimp only [s0_ticked]; rw [hrow_b1 j]; simp only [hne, ↓reduceIte]
    exact hrow0_eq j
  · intro j
    dsimp only [s2, s2_pre]; rw [hrow_b2 j, hrow_b2_pre j]
    by_cases hja : j = at_ <;> simp [hja, row_ts]

/-! ## Part 2: Per-row well-formedness & `NotBeforeInv` for `row'` -/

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
        (row'.send.una.val ≤ at'.val → at'.val = textStart row' + row'.send.buffer.len.val) ∧
        (at'.val < row'.send.una.val → row'.send.buffer.len.val = 0)) ∧
      row'.recv.edge.val - row'.recv.next.val ≤
        ((bufLaw laws).view row'.recv.buffer.storage).length - row'.recv.buffer.len.val ∧
      (row'.retrans.probe_since = seq.FAR ∨ row'.retrans.probe_since.val ≤ row'.now.val)) ∧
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
      row'.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } ∧
      row'.timers.wake.val =
        min row'.timers.retransmit.val
          (min row'.timers.ack.val
            (min row'.timers.time_wait.val
              (min row'.timers.persist.val row'.timers.idle.val)))) := by
  obtain ⟨r1, hacc1, h1_st, h1_gen, -, -, h1_now, h1_owes, -, h1_tx, -, -, h1_rst, h1_rep,
      h1_iss, h1_una, h1_nxt, h1_max, -, h1_fin, h1_sbs, h1_sbst, h1_sbl,
      h1_irs, h1_rnxt, h1_red, h1_rbs, h1_rbst, h1_rbl, h1_er, h1_el, -, h1_sr, h1_sl, h1_ss, h1_rs,
      h1_tr, h1_tp, h1_ttw, h1_ta, h1_tw, h1_cd⟩ :=
    accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) { row with now := eff } mss ws sack_perm sg ends eff
  rw [hacc] at hacc1; obtain rfl := ok_inj hacc1
  obtain ⟨hcms, hrtt_v, hrtt_b, hrto_lo, hrto_hi, hcg_wf, hmw, hwnd, hed_diff, hed_lim,
      hka_fr, huna_s, hout_s, hlh, hidle_f, hka_at, hut_at, hka_ow, hprb,
      -, hro_eq, -, hid_eq, had_eq, hka_eq, hut_eq, -, -, -, hch_eq, -,
      -, -, -, -, -, -, -, -, -, hrtt_min,
      hed_sh, hed_room, hps_far, hnega_f, -, -, -, hrcfg_eq, -, -, -, -, -, -, -⟩ :=
    accept_syn_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) { row with now := eff } row' mss ws sack_perm sg ends eff hlis hacc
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
    ⟨by rw [h1_rbs]; exact hwf.1.1,
     by rw [h1_rbl]; exact Nat.zero_le _,
     ⟨fun hpos => by rw [h1_rbst]; exact hpos,
      fun _ => ⟨by rw [h1_rbst]; rfl, by rw [h1_rbl]; rfl⟩⟩⟩
  have hring_s : RingWf (bufLaw laws) row'.send.buffer :=
    ⟨by rw [h1_sbs]; exact hwf.2.1.1,
     by rw [h1_sbl]; exact Nat.zero_le _,
     ⟨fun hpos => by rw [h1_sbst]; exact hpos,
      fun _ => ⟨by rw [h1_sbst]; rfl, by rw [h1_sbl]; rfl⟩⟩⟩
  have hlim : seq.CYCLE.val < seq.LIMIT.val := by simp [seq.CYCLE, seq.LIMIT]
  have hkad : keepAliveDeadline row' = seq.FAR.val := by
    unfold keepAliveDeadline; simp [h1_st]
  have hutd : userTimeoutDeadline row' = seq.FAR.val := by
    unfold userTimeoutDeadline; simp [h1_st, h1_una, h1_max, hprb]
  refine ⟨hcms, h1_st, h1_gen, h1_rst, h1_rep,
    by rw [h1_rep]; exact hcl_rep, h1_owes, h1_cd, hnega_f,
    by rw [h1_rbs]; exact hrows.rx_shift_eq at_ row hslot,
    by unfold textStart; rw [h1_iss, h1_una, h1_max, h1_fin]; omega,
    hring_r, hring_s,
    by rw [h1_rbs]; exact hwf.2.2.1,
    by rw [h1_sbs]; exact hwf.2.2.2.1,
    by rw [h1_er]; exact hwf.2.2.2.2.1,
    by rw [h1_sr]; exact hwf.2.2.2.2.2.1,
    runsInv_zero (runsLaw laws) row'.sacked _ _ h1_sl,
    runsInv_zero (runsLaw laws) row'.recv.early _ _ h1_el,
    by rw [had_eq]; exact hwf.2.2.2.2.2.2.2.2.1,
    by rw [hch_eq]; exact hwf.2.2.2.2.2.2.2.2.2.1,
    by rw [hka_eq]; exact hwf.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hut_eq]; exact hwf.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hid_eq, hka_eq, hut_eq]; exact hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ⟨by rw [h1_iss], by rw [h1_iss, h1_una], by rw [h1_una, h1_nxt], by rw [h1_nxt, h1_max],
      by rw [h1_max]; exact hlim, by rw [h1_una, h1_max]; omega, hwnd, hmw, h1_ss, h1_rs,
      by omega, by omega, h1_red, hed_diff, hed_sh, hed_lim, hrtt_v, hrtt_b, hrto_lo, hrto_hi,
      by rw [hka_fr, h1_now], by rw [huna_s, h1_now], by rw [hout_s, h1_now], by rw [hlh, h1_now],
      h1_tx, hcg_wf, (fun at' hf => by rw [h1_fin] at hf; cases hf), hed_room, Or.inl hps_far⟩,
    ⟨h1_tr, h1_tp, h1_ttw, h1_ta, hidle_f, hka_at, hut_at, hka_ow,
      by rw [hro_eq]; exact htw_at_f,
      by rw [hro_eq]; exact hftw_f,
      hkad, hutd, hrtt_min, hrcfg_eq, by rw [h1_tw]; omega⟩⟩

/-! ## Part 3: Full `RowMatchesInc` for `Listen + SYN → SynReceived` -/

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
    (hher : ends.remote_port = decoded.fields.source_port)
    (hhen : ends.network = swapNet net)
    (hsg_seq : sg.seq = decoded.fields.sequence)
    (hsg_stamps : sg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)))
    (hacc : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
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
    (hws_oc : TcpProtoSpec.OptionChoice seg.wsValues (decoded.options.window_scale.map (·.val)))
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
    let he : HostEv Msg := .conn nm ⟨some arr.pair, none, .entry (.received rx more)⟩
    inc'.proto = [.received rx] ∧
    inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig ∧
    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) nm row' inc' := by
  intro rx more net' agreed' inc' he
  obtain ⟨r1, hacc1, h1_st, -, h1_ends, -, h1_now, -, -, -, h1_ack_ow, -, -, h1_rep,
      h1_iss, h1_una, -, h1_max, -, h1_fin, -, -, h1_sbl,
      h1_irs, h1_rnxt, -, -, -, h1_rbl, -, h1_el, h1_rfin, -, -, -, -, h1_tr, -, -, -, -, -⟩ :=
    accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) { row with now := eff } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg ends eff
  rw [hacc] at hacc1; obtain rfl := ok_inj hacc1
  obtain ⟨-, -, -, -, -, -, -, -, h2_edge, -, h2_kaf, -, -, h2_lh, -, -, -, -, h2_prb,
      h2_op, -, h2_nag, -, -, h2_ka, h2_ut, h2_r2, h2_tos, h2_hop, -, h2_alg,
      h2_ece, h2_cwr, h2_th, h2_red, h2_karn, h2_urg, h2_las, h2_smss, h2_stamps, -,
      -, -, -, -, h2_pa, h2_hraw, h2_unack, -, h2_rto, h2_sst, h2_tsb, h2_tsba, h2_urga,
      h2_rurg, h2_scaling⟩ :=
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
    · intro e he0
      rcases List.mem_append.mp he0 with h1 | h2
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
  have hset_old := hrm.settings_sync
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
  have hest_f : established agreed' [.received rx] = false := by
    simp [established, sndState, withPrefix, withPrefixAux, sndStep, SndState.init]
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
  have hbytes0 : ∀ t0, bytesSent [.received rx] t0 = 0 := fun t0 => by
    simp [bytesSent, txs, Event.tx?]
  refine ⟨hproto', hinc'_ok, ?_⟩
  exact
    { in_names := by
        rw [toHostLog_append, TcpLayerTopHandshakeHostLog.names_append]
        exact List.mem_append_left _ hrm.in_names
      not_ended := by rw [hproto']; rfl
      not_awaiting_rst := by rw [hproto']; simp [awaitingRstClose, lastRxTx, rx, Rx.seg, harr_arr.1, hrst]
      not_pending_abort := by rw [hproto']; rfl
      no_abort_call := by rw [hlog', List.any_append, hrm.no_abort_call]; rfl
      no_owed_rst := fun o rest => by
        dsimp only [inc']
        rw [hproto']
        have how : TcpProtoSpec.owedReplies agreed' [.received rx] = [.synAck] := by
          simp [owedReplies, withPrefix, withPrefixAux, TcpProtoSpec.owedStep, demandedReply,
            phase, established, sndState, sndStep, SndState.init, peerSyn, ourSyns, rxs, txs,
            Event.rx?, Event.tx?, rx]
        rw [how]; intro h; cases h
      no_pending_obl := by rw [hlog', hreop_f']; exact hnop'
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
        simp [passiveOpen, ourSyns, txs, Event.tx?]
      agreed_scaling_sync := fun _ _ => by
        rw [hproto', h2_scaling, hws_iff]
        simp [peerSyns, rxs, Event.rx?, rx, Rx.seg, harr_arr.1, Segment.isSyn, hsyn, hrst]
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
      fin_sent_iff := fun _ =>
        ⟨fun at' hf => by rw [h1_fin] at hf; cases hf,
         fun _ => by rw [hproto']; rfl⟩
      snd_sync := fun _ hlt => by rw [h1_iss, h1_max] at hlt; omega
      unsent_syn_no_syns := fun _ _ => by rw [hproto']; rfl
      rcv_sync := fun _ _ =>
        ⟨{ next := rx.seg.header.seq + 1, queued := [], fin := none, finDone := false },
          by rw [hproto']; exact hrs', hrnxt_u32.symm, h1_rfin.symm, fun _ => rfl,
          by rw [hproto', h1_rfin]; unfold peerFinSeq; rw [hrs']; rfl,
          fun w hw => by dsimp only [inc'] at hw; rw [hproto'] at hw; simp [sentAcks, txs, Event.tx?] at hw,
          fun sa hsa => by dsimp only [inc'] at hsa; rw [hproto'] at hsa; simp [sentAcks, txs, Event.tx?] at hsa,
          fun y hy => by cases hy⟩
      rx_ack_window_sync := fun _ => by
        rw [hproto', h2_hraw]
        simp [rxs, Event.rx?, rx, Rx.seg, harr_arr.1, hack]
      rx_urgent_sync := fun _ _ _ => by
        dsimp only [inc']
        rw [hproto']
        have hru : rcvUpOffset agreed' [.received rx] = none := by
          simp [rcvUpOffset, withPrefix, withPrefixAux, hest_f]
        rw [hru]
        exact ⟨fun _ => ⟨h2_urg, by rw [h2_rurg, h1_rnxt, h1_irs]⟩, fun _ h => by cases h⟩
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
      settings_sync :=
        ⟨by rw [hlog', hset_snoc.1, h2_nag]; exact hset_old.1,
         by rw [hlog', hset_snoc.2.1, h2_alg]; exact hset_old.2.1,
         by rw [hlog', hset_snoc.2.2.1, h2_r2]; exact hset_old.2.2.1,
         by rw [hlog', hset_snoc.2.2.2.1, h2_ut]; exact hset_old.2.2.2.1,
         by rw [hlog', hset_snoc.2.2.2.2.1, h2_ka]; exact hset_old.2.2.2.2.1,
         fun hne => by rw [hlog', hset_snoc.2.2.2.2.1, h2_ka]; exact hset_old.2.2.2.2.2.1 (by rwa [← h2_ka]),
         by rw [hlog', hset_snoc.2.2.2.2.2.1, h1_rep]; exact hset_old.2.2.2.2.2.2.1,
         by rw [hlog', hset_snoc.2.2.2.2.2.2.1, h2_tos]; exact hset_old.2.2.2.2.2.2.2.1,
         by rw [hlog', hset_snoc.2.2.2.2.2.2.2.1, h2_hop]; exact hset_old.2.2.2.2.2.2.2.2.1,
         by rw [hlog', hset_snoc.2.2.2.2.2.2.2.2, h2_op]; exact hset_old.2.2.2.2.2.2.2.2.2⟩
      cong_sync := fun _ hest => by dsimp only [inc'] at hest; rw [hproto', hest_f] at hest; cases hest
      ecn_sync := fun _ =>
        ⟨fun h => by rw [hproto'] at h; simp [ectEver, txs, Event.tx?] at h,
         fun h => by rw [hproto'] at h; simp [ecnMayMark, ourSyns, txs, Event.tx?] at h,
         fun h => by rw [hproto'] at h; simp [ecnRequired, txs, Event.tx?] at h,
         by rw [hproto', h2_ece]; simp [eceOn, rxs, Event.rx?, rx],
         fun h => by dsimp only [inc'] at h; rw [hproto'] at h; simp [cwrPending, withPrefix, withPrefixAux, rx] at h,
         fun h _ => by rw [h2_cwr] at h; cases h,
         fun h => by rw [h1_una, h1_max, h2_red] at h; simp [seq.CYCLE] at h,
         fun _ h => by rw [h2_th] at h; cases h⟩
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
         by dsimp only [inc']; rw [hproto', h2_pa]; simp [probesAnswered, withPrefix, withPrefixAux]⟩
      ack_allowance_sync := fun _ _ =>
        ⟨by rw [h2_unack]; exact Nat.zero_le _,
         fun h => by rw [h1_ack_ow] at h; cases h⟩
      retrans_sync := fun _ hlt => by rw [h1_una, h1_max] at hlt; omega
      rto_sync := fun _ => by
        dsimp only [inc']
        rw [hlog', rtoAfter_listen_syn tcpEndpointConfig.rto agreed' hent_ok rx more, h2_rto, h2_sst]
        exact ⟨by simp [tcpEndpointConfig], rfl⟩
      retrans_timer_ge_lastSend := fun _ hne => False.elim (hne h1_tr)
      karn_sync := fun _ =>
        ⟨fun h => by rw [h2_karn] at h; cases h,
         fun _ _ _ _ _ _ _ _ _ y h1 h2 _ => by rw [h1_una] at h1; rw [h1_max] at h2; omega⟩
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
      recv_buf_bytes := fun _ _ =>
        ⟨by rw [hrs_nil, hproto', hrcvd0, h1_rbl]; simp,
         by rw [h1_rfin, h1_rnxt, h1_irs, hproto', hrcvd0]; simp,
         fun hu _ => by rw [h2_urg] at hu; cases hu,
         fun k hk => by rw [h1_rbl] at hk; exact absurd hk (Nat.not_lt_zero _)⟩
      recv_early_bytes := fun _ _ r0 hr0 => by
        simp [TcpLayerSackInv.boardOf, h1_el] at hr0
      early_above_next := fun _ r0 hr0 => by
        simp [TcpLayerSackInv.boardOf, h1_el] at hr0
      rx_urgent_floor := fun _ _ _ => by
        dsimp only [inc']
        rw [hproto']
        have hru : rcvUpOffset agreed' [.received rx] = none := by
          simp [rcvUpOffset, withPrefix, withPrefixAux, hest_f]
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
    (hr'_nega : row'.retrans.negative_advice_owed = false) :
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

/-! ## Part 5: Complete `ArriveObl` for `Listen + SYN → SynReceived` -/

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
    (hrec : ∀ {s0 l0 h0}, TcpTopRel mem laws config key s0 l0 h0 →
      (tcpHostForm config.receive_bytes key).Recoverable l0
        ((tcpHostForm config.receive_bytes key).latest l0))
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes key).clock l now)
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
    (hsegIn_bytes : segIn.bytes = tcpOcts bytes.val)
    (hsegIn_loc : segIn.ip.localAddress = tcpToAddr dstA)
    (hsegIn_opts : segIn.ip.ipOptions = [])
    (hsegIn_ret : segIn.facts.returnRoute = none)
    (hdisc_false : TcpProtoSpec.discardsSyn
      ({ segment := seg, broadcastDestination := segIn.facts.broadcastDestination,
         sourceValid := segIn.facts.sourceValid, more := segIn.facts.more,
         ce := segIn.facts.ce, returnRoute := segIn.facts.returnRoute } : TcpProtoSpec.Arrival) = false)
    (hloc_grp_false : (netSwap (netOf net)).localGroup = false)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (hno_oa_ref : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      ∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc →
        ∀ e ∈ entries inc.log, match e with | .refused _ (.openActive ..) _ => False | _ => True) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  obtain ⟨eff, ts_off, s2_pre, s2, row', sg, ends, heff, harr, -, hsg_seq, -, hsg_stamps, -, hhel, hher,
      hhen, hacc, hs2p_o, hs2p_os, hs2p_ol, hs2p_k, hs2p_t, hs2p_rep, hs2p_adv, hs2p_dm, hs2p_da, hs2p_clk,
      hs2p_cnt, hs2p_at, hs2p_ne, hs2_k, hs2_clk, hs2_o, hs2_ol, hs2_os, hs2_t, hs2_dm, hs2_da, hs2_rep,
      hs2_adv, hs2_cnt, hs2_rows⟩ :=
    arrive_listen_syn_step now proto dg net bytes syns ce decoded seg at_ row hRel hdec hign hfind hslot hlis
      hrst hack hsyn hrec_raw hseg_hdr htake_arr
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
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
    have h1 := hls.2.2.2.2.1 e he
    have h2 := hno_oa_ref cs hreads hrows inc hlast_inc e he
    cases e with
    | user _ uc => cases uc <;> simpa [ListenEntryOk] using h1
    | refused _ uc _ => cases uc <;> simp [ListenEntryOk] at h2 ⊢
    | _ => simp at h1
  have hno_addr : ∀ e ∈ inc.log, e.addressed = false ∧ e.ends = none := by
    intro e he
    have hproto0 : inc.proto = [] := hls.2.2.1
    cases e with
    | entry ent =>
      have hent_m : ent ∈ entries inc.log := by
        generalize hlg : inc.log = lg at he
        clear *- he
        induction lg with
        | nil => cases he
        | cons a rest ih =>
          rcases List.mem_cons.mp he with rfl | hr
          · simp [entries]
          · cases a <;> simp [entries]
            · exact Or.inr (ih hr)
            · exact ih hr
            · exact ih hr
      have hok := hent_ok ent hent_m
      cases ent with
      | user _ uc => cases uc <;> simp [ListenEntryOk, Ev.addressed, Ev.ends] at hok ⊢
      | refused _ _ _ => simp [Ev.addressed, Ev.ends]
      | _ => simp [ListenEntryOk] at hok
    | dropped _ _ _ =>
      exfalso
      have hcar_nil : inc.carried = [] := by
        rcases hfl with hst | hst
        · cases init with
          | nil =>
            obtain ⟨c0, rest0, heq0, -, hcr0⟩ := hrec_nm.1
            simp only [List.nil_append, List.cons.injEq] at heq0
            obtain ⟨rfl, rfl⟩ := heq0; exact hcr0
          | cons a rs =>
            have hlk := hrec_nm.2.1
            clear *- hlk hst
            induction rs generalizing a with
            | nil => simp [Linked, Follows, hst] at hlk; exact hlk.2.2
            | cons b ds ih => simp [Linked] at hlk; exact ih b hlk.2
        · cases init with
          | nil =>
            obtain ⟨c0, rest0, heq0, hst0, -⟩ := hrec_nm.1
            simp only [List.nil_append, List.cons.injEq] at heq0
            obtain ⟨rfl, rfl⟩ := heq0; rw [hst] at hst0; cases hst0
          | cons a rs =>
            have hlk := hrec_nm.2.1
            clear *- hlk hst
            induction rs generalizing a with
            | nil => simp [Linked, Follows, hst] at hlk; exact hlk.2.2
            | cons b ds ih => simp [Linked] at hlk; exact ih b hlk.2
      have he_own : Ev.dropped _ _ _ ∈ inc.own := by
        unfold Conn.log at he; rw [hcar_nil, List.nil_append] at he; exact he
      have hflat := hrec_nm.2.2.2.2.2.1
      have h1 : (subLog (slotRecordId at_ row) (toHostLog l)).map Tagged.ev =
          (init.map fun c => c.own).flatten ++ inc.own := by
        simpa [List.map_append, List.flatten_append] using hflat
      obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem he_own
      let idx := (init.map fun c => c.own).flatten.length + k
      have hidx_lt : idx < (subLog (slotRecordId at_ row) (toHostLog l)).length := by
        have hlen := congrArg List.length h1; simp at hlen; omega
      have hget_sub : (subLog (slotRecordId at_ row) (toHostLog l))[idx]? =
          some ((subLog (slotRecordId at_ row) (toHostLog l))[idx]'hidx_lt) :=
        List.getElem?_eq_getElem hidx_lt
      obtain ⟨c_at, hc_at, htag_at⟩ := hrec_nm.2.2.2.2.2.2.2.1 idx _ hget_sub
      have hy_ev : ((subLog (slotRecordId at_ row) (toHostLog l))[idx]'hidx_lt).ev = Ev.dropped _ _ _ := by
        have h2 : ((subLog (slotRecordId at_ row) (toHostLog l)).map Tagged.ev)[idx]? =
            some ((subLog (slotRecordId at_ row) (toHostLog l))[idx]'hidx_lt).ev := by
          rw [List.getElem?_map, hget_sub]; rfl
        rw [h1, List.getElem?_append_right (Nat.le_add_right _ _)] at h2
        simp only [Nat.add_sub_cancel_left] at h2
        rw [List.getElem?_eq_getElem hk_lt, hk_eq, Option.some.injEq] at h2
        exact h2.symm
      have hy_pair : ((subLog (slotRecordId at_ row) (toHostLog l))[idx]'hidx_lt).pair = none := by
        apply hls.2.2.2.2.2
        have hsub_len : (subLog (slotRecordId at_ row) (toHostLog l)).length - inc.own.length =
            (init.map fun c => c.own).flatten.length := by
          have hlen := congrArg List.length h1; simp at hlen; omega
        rw [hsub_len]
        have hget_drop : ((subLog (slotRecordId at_ row) (toHostLog l)).drop
            (init.map fun c => c.own).flatten.length)[k]? =
            some ((subLog (slotRecordId at_ row) (toHostLog l))[idx]'hidx_lt) := by
          rw [List.getElem?_drop]; exact hget_sub
        exact List.mem_of_getElem? hget_drop
      have hbad := htag_at.2.1 (by simp [hy_ev, Ev.addressed])
      rw [hy_pair] at hbad; cases hbad
    | reset _ _ _ =>
      exfalso
      have hcar_nil : inc.carried = [] := by
        rcases hfl with hst | hst
        · cases init with
          | nil =>
            obtain ⟨c0, rest0, heq0, -, hcr0⟩ := hrec_nm.1
            simp only [List.nil_append, List.cons.injEq] at heq0
            obtain ⟨rfl, rfl⟩ := heq0; exact hcr0
          | cons a rs =>
            have hlk := hrec_nm.2.1
            clear *- hlk hst
            induction rs generalizing a with
            | nil => simp [Linked, Follows, hst] at hlk; exact hlk.2.2
            | cons b ds ih => simp [Linked] at hlk; exact ih b hlk.2
        · cases init with
          | nil =>
            obtain ⟨c0, rest0, heq0, hst0, -⟩ := hrec_nm.1
            simp only [List.nil_append, List.cons.injEq] at heq0
            obtain ⟨rfl, rfl⟩ := heq0; rw [hst] at hst0; cases hst0
          | cons a rs =>
            have hlk := hrec_nm.2.1
            clear *- hlk hst
            induction rs generalizing a with
            | nil => simp [Linked, Follows, hst] at hlk; exact hlk.2.2
            | cons b ds ih => simp [Linked] at hlk; exact ih b hlk.2
      have he_own : Ev.reset _ _ _ ∈ inc.own := by
        unfold Conn.log at he; rw [hcar_nil, List.nil_append] at he; exact he
      have hflat := hrec_nm.2.2.2.2.2.1
      have h1 : (subLog (slotRecordId at_ row) (toHostLog l)).map Tagged.ev =
          (init.map fun c => c.own).flatten ++ inc.own := by
        simpa [List.map_append, List.flatten_append] using hflat
      obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem he_own
      let idx := (init.map fun c => c.own).flatten.length + k
      have hidx_lt : idx < (subLog (slotRecordId at_ row) (toHostLog l)).length := by
        have hlen := congrArg List.length h1; simp at hlen; omega
      have hget_sub : (subLog (slotRecordId at_ row) (toHostLog l))[idx]? =
          some ((subLog (slotRecordId at_ row) (toHostLog l))[idx]'hidx_lt) :=
        List.getElem?_eq_getElem hidx_lt
      obtain ⟨c_at, hc_at, htag_at⟩ := hrec_nm.2.2.2.2.2.2.2.1 idx _ hget_sub
      have hy_ev : ((subLog (slotRecordId at_ row) (toHostLog l))[idx]'hidx_lt).ev = Ev.reset _ _ _ := by
        have h2 : ((subLog (slotRecordId at_ row) (toHostLog l)).map Tagged.ev)[idx]? =
            some ((subLog (slotRecordId at_ row) (toHostLog l))[idx]'hidx_lt).ev := by
          rw [List.getElem?_map, hget_sub]; rfl
        rw [h1, List.getElem?_append_right (Nat.le_add_right _ _)] at h2
        simp only [Nat.add_sub_cancel_left] at h2
        rw [List.getElem?_eq_getElem hk_lt, hk_eq, Option.some.injEq] at h2
        exact h2.symm
      have hy_pair : ((subLog (slotRecordId at_ row) (toHostLog l))[idx]'hidx_lt).pair = none := by
        apply hls.2.2.2.2.2
        have hsub_len : (subLog (slotRecordId at_ row) (toHostLog l)).length - inc.own.length =
            (init.map fun c => c.own).flatten.length := by
          have hlen := congrArg List.length h1; simp at hlen; omega
        rw [hsub_len]
        have hget_drop : ((subLog (slotRecordId at_ row) (toHostLog l)).drop
            (init.map fun c => c.own).flatten.length)[k]? =
            some ((subLog (slotRecordId at_ row) (toHostLog l))[idx]'hidx_lt) := by
          rw [List.getElem?_drop]; exact hget_sub
        exact List.mem_of_getElem? hget_drop
      have hbad := htag_at.2.1 (by simp [hy_ev, Ev.addressed])
      rw [hy_pair] at hbad; cases hbad
  have hclean : ListenClean l (slotRecordId at_ row) row.bound inc :=
    ⟨hls.2.2.1, hno_addr, hent_ok, hls.2.2.2.2.2⟩
  -- `ht_le` for all `e ∈ entries inc.log`
  have ht_le : ∀ e ∈ entries inc.log, e.time ≤ t := by
    intro e he
    have hcar_nil : inc.carried = [] := by
      rcases hfl with hst | hst
      · cases init with
        | nil =>
          obtain ⟨c0, rest0, heq0, -, hcr0⟩ := hrec_nm.1
          simp only [List.nil_append, List.cons.injEq] at heq0
          obtain ⟨rfl, rfl⟩ := heq0; exact hcr0
        | cons a rs =>
          have hlk := hrec_nm.2.1
          clear *- hlk hst
          induction rs generalizing a with
          | nil => simp [Linked, Follows, hst] at hlk; exact hlk.2.2
          | cons b ds ih => simp [Linked] at hlk; exact ih b hlk.2
      · cases init with
        | nil =>
          obtain ⟨c0, rest0, heq0, hst0, -⟩ := hrec_nm.1
          simp only [List.nil_append, List.cons.injEq] at heq0
          obtain ⟨rfl, rfl⟩ := heq0; rw [hst] at hst0; cases hst0
        | cons a rs =>
          have hlk := hrec_nm.2.1
          clear *- hlk hst
          induction rs generalizing a with
          | nil => simp [Linked, Follows, hst] at hlk; exact hlk.2.2
          | cons b ds ih => simp [Linked] at hlk; exact ih b hlk.2
    have he_own : Ev.entry e ∈ inc.own := by
      have : Ev.entry e ∈ inc.log := by
        generalize hlg : inc.log = lg at he
        clear *- he
        induction lg with
        | nil => simp [entries] at he
        | cons a rest ih =>
          cases a with
          | entry x =>
            simp only [entries, List.mem_cons] at he
            rcases he with rfl | hr
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih hr)
          | _ => exact List.mem_cons_of_mem _ (ih (by simpa [entries] using he))
      unfold Conn.log at this; rw [hcar_nil, List.nil_append] at this; exact this
    have hflat := hrec_nm.2.2.2.2.2.1
    have hmem_map : Ev.entry e ∈ (subLog (slotRecordId at_ row) (toHostLog l)).map Tagged.ev := by
      rw [hflat, List.mem_flatten]
      exact ⟨inc.own, List.mem_map.mpr ⟨inc, by simp, rfl⟩, he_own⟩
    obtain ⟨y, hy_sub, hy_ev⟩ := List.mem_map.mp hmem_map
    have hy_in : HostEv.conn (slotRecordId at_ row) y ∈ toHostLog l := mem_conn_of_mem_subLog hy_sub
    exact hhost_le _ hy_in e.time (by simp [HostEv.time, hy_ev, Ev.time])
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
        rw [hnn] at hbd; simp only [Option.some.injEq] at ha; subst ha
        simp only [hbd, netSwap, netOf, TcpProtoSpec.Network.localAddress, boundToAddr]
      | V6 _ _ => rw [hnn] at hbd; cases hbd
    | V6 b6 =>
      rw [hrb] at ha hbd
      cases hnn : net with
      | V4 _ _ => rw [hnn] at hbd; cases hbd
      | V6 s6 d6 =>
        rw [hnn] at hbd; simp only [Option.some.injEq] at ha; subst ha
        simp only [hbd, netSwap, netOf, TcpProtoSpec.Network.localAddress, boundToAddr]
  -- Build `arr`, `rx`, `more`, `agreed'`, `inc'`, `he`, `cs'`
  let pair' : Lookup.Pair AddressesRoutes.Address :=
    ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
     ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩
  let arr : HostForm.Arriving :=
    { pair := pair'
      arrival :=
        { segment := seg, broadcastDestination := segIn.facts.broadcastDestination,
          sourceValid := segIn.facts.sourceValid, more := segIn.facts.more,
          ce := segIn.facts.ce, returnRoute := segIn.facts.returnRoute } }
  have ht_eff : t = eff.val := by
    rw [heff, hRel.clock_inv.clock_eq]
    show max now.val (r.latest l) = max (r.latest l) now.val; exact Nat.max_comm _ _
  obtain ⟨hcms', hr'_st, hr'_gen, hr'_rst, hr'_rep, hr'_rep_cl, hr'_owes, hr'_cm_def, hr'_nega,
      hr'_rxsh, hr'_smax, hring_r', hring_s', hrb_len', hsb_len', her_len', hsk_len', hsk_inv',
      her_inv', had', hch', hka_b', hut_b', hidle_iff', hft_wf', hnb_row'⟩ :=
    accept_syn_row_wf hrows hnb hslot hlis hacc
  obtain ⟨hproto', hinc'_ok, hrm_new⟩ :=
    accept_syn_rowMatchesInc_core hrm_old hclean hlis hnet_of hhel hher hhen hsg_seq hsg_stamps hacc
      hinc_ok hnot_reop ht_le hloc_bound ⟨rfl, hsegIn_ret⟩ rfl hrec_raw hseg_hdr hmss_oc hws_oc hts_oc
      hdisc_false hloc_grp_false hrst hack hsyn ht_eff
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
  let cs' : Nat → List (Inc Msg) :=
    fun n => if n = nm then init ++ [inc'] else if n ∈ names (toHostLog l) then cs n else []
  let xs : List LayerEv := .below (.Upward (.Transport proto dg)) :: answer .Done
  have hr'_now : row'.now = eff :=
    (accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) { row with now := eff } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg ends eff).choose_spec |> fun h0 => by
        obtain ⟨r1, h1, -, -, -, -, hnow1, -⟩ :=
          accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            (bufLaw laws) { row with now := eff } decoded.options.mss decoded.options.window_scale
            decoded.options.sack_permitted sg ends eff
        rw [hacc] at h1; obtain rfl := ok_inj h1; exact hnow1
  have hr'_ends : row'.ends = ends := by
    obtain ⟨r1, h1, -, -, hends1, -⟩ :=
      accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        (bufLaw laws) { row with now := eff } decoded.options.mss decoded.options.window_scale
        decoded.options.sack_permitted sg ends eff
    rw [hacc] at h1; obtain rfl := ok_inj h1; exact hends1
  obtain ⟨hkept', hclk_inv', hqueue', hreads', hAt, hOnTime_of_rows⟩ :=
    arrive_listen_syn_host_and_ontime now eff proto dg srcA dstA net bytes segIn decoded seg rx more agreed'
      hRel hreads hrows hslot hlis hcs_nm hclean hfind hnet_of heff hhost_le rfl rfl hsegIn_bytes.symm rfl rfl
      rfl rfl hsegIn_loc hsegIn_opts hseg_hdr hdisc_false hrst hack hsyn hbelow_eq hinc'_ok
      hs2p_o hs2p_os hs2p_ol hs2p_k hs2p_t hs2p_rep hs2p_adv hs2p_dm hs2p_da hs2p_clk hs2p_cnt hs2p_at hs2p_ne
      hr'_st hr'_gen hr'_now hr'_rst hr'_rep hr'_cm_def hr'_nega
  -- Helper lemmas for `RowsInv`, `NotBeforeInv`, `DueInv` on `s2_pre`
  have ⟨n_s, hn_s, hlt_s, _⟩ := hslot
  have hslot2_cases : ∀ j rj, SlotSome mem s2_pre j rj ↔
      (at_ = j ∧ row' = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n1, hn1, hlt1, hr1⟩
      by_cases hja : j = at_
      · subst hja; rw [hs2p_at] at hr1; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr1)⟩
      · rw [hs2p_ne j hja] at hr1; exact Or.inr ⟨hja, n1, hs2p_cnt.symm.trans hn1, hlt1, hr1⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n1, hn1, hlt1, hr1⟩)
      · exact ⟨n_s, hs2p_cnt.trans hn_s, hlt_s, hs2p_at⟩
      · exact ⟨n1, hs2p_cnt.trans hn1, hlt1, by rw [hs2p_ne j hne]; exact hr1⟩
  have hrid : slotRecordId at_ row' = nm := by simp [slotRecordId, nm, hr'_gen]
  have hslot_ne_nm : ∀ j rj, j ≠ at_ → SlotSome mem s j rj → slotRecordId j rj ≠ nm := fun j rj hja _ heq =>
    hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hthl : toHostLog (l ++ [.host he]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  have hnames' : ∀ n, n ∈ names (toHostLog (l ++ [.host he])) ↔ n ∈ names (toHostLog l) := by
    intro n; rw [hthl, TcpLayerTopHandshakeHostLog.names_append]
    simp only [names, he, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h1 => h1.elim id (fun h2 => by rw [h2]; exact hrm_old.in_names), Or.inl⟩
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames' n).mpr hm.in_names
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)]; exact a4, a5,
          by rw [hthl, subLog_snoc_ne (Ne.symm hne)]; exact a6⟩ }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames' n).mp hm.in_names
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)] at a4; exact a4, a5,
          by rw [hthl, subLog_snoc_ne (Ne.symm hne)] at a6; exact a6⟩ }
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s2_pre cs' (l ++ [.host he]) j rj c0 →
      (at_ = j ∧ row' = rj ∧ inc' = c0) ∨ (j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0) := by
    intro j rj c0 ⟨hsj, hne, hgl, hm⟩
    rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hs_old⟩
    · rw [hrid] at hgl
      simp only [cs', ↓reduceIte, List.getLast?_append_of_ne_nil init (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hgl
      exact Or.inl ⟨rfl, rfl, hgl⟩
    · have hnm_ne := hslot_ne_nm j rj hja hs_old
      have hnm_l := (hnames' _).mp hm.in_names
      simp only [cs', hnm_ne, hnm_l, ↓reduceIte] at hgl
      exact Or.inr ⟨hja, hs_old, hne, hgl, hrm_other_back _ _ _ hnm_ne hm⟩
  have hrows' : RowsInv mem laws config key s2_pre cs' (l ++ [.host he]) :=
    { count_ok := by obtain ⟨n0, h1, h2⟩ := hrows.count_ok; exact ⟨n0, hs2p_cnt.trans h1, h2⟩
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
      rx_shift_eq := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact hr'_rxsh
        · exact hrows.rx_shift_eq j rj hs_old
      pre_sync_clean := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact ⟨fun h => by rw [hr'_st] at h; cases h,
                 fun h => by rw [hr'_st] at h; cases h,
                 fun h => by rw [hr'_st] at h; cases h⟩
        · exact hrows.pre_sync_clean j rj hs_old
      send_max_le_buf := fun j rj hsj hft => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact hr'_smax
        · exact hrows.send_max_le_buf j rj hs_old hft
      reopen_no_syn_data := fun n hn c0 hc0 y m hcar => by
        have hn_l := (hnames' n).mp hn
        by_cases hnn : n = nm
        · subst n
          simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with h1 | rfl
          · exact hrows.reopen_no_syn_data nm hn_l c0 (by rw [hcs_nm]; exact List.mem_append_left _ h1) y m hcar
          · exact hrows.reopen_no_syn_data nm hn_l inc (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)) y m hcar
        · simp only [cs', hnn, hn_l, ↓reduceIte] at hc0
          exact hrows.reopen_no_syn_data n hn_l c0 hc0 y m hcar
      all_syns_ws := fun n hn c0 hc0 hnc => by
        have hn_l := (hnames' n).mp hn
        by_cases hnn : n = nm
        · subst n
          simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with h1 | rfl
          · exact hrows.all_syns_ws nm hn_l c0 (by rw [hcs_nm]; exact List.mem_append_left _ h1) hnc
          · refine ⟨fun s1 hs1 => by rw [hproto'] at hs1; simp [ourSyns, txs, Event.tx?] at hs1,
                    fun s1 hs1 s2 hs2 => by
                      rw [hproto'] at hs1 hs2
                      simp only [peerSyns, rxs, Event.rx?, rx, Rx.seg, List.filterMap_cons, List.filterMap_nil,
                        List.filter_cons, List.filter_nil] at hs1 hs2
                      split at hs1 <;> simp at hs1
                      split at hs2 <;> simp at hs2
                      rw [hs1, hs2]⟩
        · simp only [cs', hnn, hn_l, ↓reduceIte] at hc0
          exact hrows.all_syns_ws n hn_l c0 hc0 hnc
      slot_wf := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hs_old⟩
        · refine ⟨hring_r', hring_s', hrb_len', hsb_len', her_len', hsk_len', hsk_inv', her_inv',
            had', hch', hka_b', hut_b', hidle_iff',
            fun hcl => by rw [hr'_st] at hcl; cases hcl,
            fun hl => by rw [hr'_st] at hl; cases hl,
            fun _ => ?_⟩
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29⟩ := hft_wf'
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
            a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
            inc', by rw [hrid]; simp [cs'], hrm_new, by rw [hr'_gen]; exact hgen_pos⟩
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
            · exact False.elim (hnot ⟨at_, row', (hslot2_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩),
                by rw [hr'_st]; intro hc; cases hc, hrid, hrm_new⟩)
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
            · have hne_own : (inc.own ++ [.entry (.received rx more)]).length ≠ inc.own.length := by simp
              have hrec_eq : c0 = inc := by
                have hlk := hrec_nm.2.1; rw [hcs_nm] at hc_old
                rcases List.mem_append.mp hc_old with h1 | h2
                · have := ended_of_mem_init_linked init inc hlk c0 h1
                  rw [hrmj.not_ended] at this; cases this
                · exact List.mem_singleton.mp h2
              exact hne_own (congrArg (fun z : Inc Msg => z.own.length) hrec_eq)
          · have hnm_ne := hslot_ne_nm j rj hja hsj
            rw [hid] at hnm_ne
            exact hnot ⟨j, rj, (hslot2_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne_cl, hid,
              hrm_other n rj c0 hnm_ne hrmj⟩
        obtain ⟨h1, h2, h3⟩ := hrows.closed_inc_ended n hn_l c0 hc_old hnot_old
        refine ⟨h1, h2, fun _ => ?_⟩
        obtain ⟨ha, hf⟩ := h3 (hrec hRel)
        exact ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right ha,
               TcpLayerTopRecoverable.finishedAckOkCalls_append_right hf⟩
      unique_tcb := fun i j r1 r2 hij hs1 hs2 hft1 hft2 => by
        have hno_match_ends : ∀ k rk, SlotSome mem s k rk → HasFourTuple rk.state → rk.ends ≠ ends := by
          intro k rk hsk hftk heq
          apply hml.2 k rk hsk
          refine ⟨hftk, by rw [heq, hher], by rw [heq, hhel], ?_⟩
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
  have hnb' : NotBeforeInv mem laws s2_pre cs' (l ++ [.host he]) :=
    { rto_floor := fun j rj c0 ha hrt => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact absurd hnb_row'.1 hrt
        · exact hnb.rto_floor j rj c0 ha0 hrt
      persist_floor := fun j rj c0 ha hpt => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact absurd hnb_row'.2.1 hpt
        · exact hnb.persist_floor j rj c0 ha0 hpt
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
                  fun _ => ⟨by rw [hnb_row'.2.2.2.2.2.1, hnb_row'.2.2.2.2.2.2.2.2.2.2.1],
                            by rw [hnb_row'.2.2.2.2.2.2.1, hnb_row'.2.2.2.2.2.2.2.2.2.2.2.1]⟩⟩
        · exact hnb.idle_deadlines_exact j rj hs_old
      rtt_min_floor := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact ⟨hnb_row'.2.2.2.2.2.2.2.2.2.2.2.2.1, hnb_row'.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        · exact hnb.rtt_min_floor j rj hs_old
      timers_wake_eq := fun j rj hsj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact hnb_row'.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        · exact hnb.timers_wake_eq j rj hs_old }
  have hdue' : DueInv mem laws s2_pre cs' (l ++ [.host he]) :=
    { owed_conn_replies := fun j rj c0 ha how => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact Or.inl hr'_owes
        · exact hdue.owed_conn_replies j rj c0 ha0 how
      active_open_syn_due := fun j rj c0 ha hst hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact Or.inl hr'_owes
        · exact hdue.active_open_syn_due j rj c0 ha0 hst hne
      ack_deadline_armed := fun j rj c0 idx r0 ha hi hna hno => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hproto'] at hi
          cases idx with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq] at hi
            subst hi
            have hnf := needsAck_listen_syn agreed' rx rfl rfl
            simp only [List.take_zero] at hna; rw [hnf] at hna; cases hna
          | succ _ => simp at hi
        · rcases hdue.ack_deadline_armed j rj c0 idx r0 ha0 hi hna hno with ⟨h1, h2, h3, h4⟩
          refine ⟨h1, h2, h3, ?_⟩
          rcases h4 with h4a | ⟨h4b1, h4b2, h4b3⟩ | h4c
          · exact Or.inl h4a
          · refine Or.inr (Or.inl ⟨h4b1, h4b2, ?_⟩)
            rcases h4b3 with hdb | hle
            · exact Or.inl (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdb)
            · exact Or.inr (by rw [hs2p_clk]; exact Nat.le_trans hle hclk_le)
          · exact Or.inr (Or.inr h4c)
      unacked_rto_armed := fun j rj c0 t0 ha heo => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hproto'] at heo; simp [earliestOutstanding, txs, Event.tx?] at heo
        · obtain ⟨h1, h2⟩ := hdue.unacked_rto_armed j rj c0 t0 ha0 heo
          refine ⟨h1, ?_⟩
          rcases h2 with h2a | h2b | h2c
          · exact Or.inl h2a
          · exact Or.inr (Or.inl h2b)
          · exact Or.inr (Or.inr (by rw [hs2p_clk]; omega))
      zwp_armed := fun j rj c0 b ha hpw hb => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact ⟨fun _ => Or.inl hr'_owes, fun _ => Or.inl hr'_owes⟩
        · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hb
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rcases h1 h with ha1 | hb1 | hc1
            · exact Or.inl ha1
            · exact Or.inr (Or.inl hb1)
            · exact Or.inr (Or.inr (by rw [hs2p_clk]; omega))
          · rcases h2 h with ha1 | hb1 | hc1
            · exact Or.inl ha1
            · exact Or.inr (Or.inl hb1)
            · exact Or.inr (Or.inr (by rw [hs2p_clk]; omega))
      fin_queued_progress := fun j rj c0 ha hfq => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact Or.inl hr'_owes
        · rcases hdue.fin_queued_progress j rj c0 ha0 hfq with h1 | h2 | h3 | h4
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr (by rw [hs2p_clk]; omega)))
      unsent_progress := fun j rj c0 ha hft hns hb hu => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact Or.inl hr'_owes
        · rcases hdue.unsent_progress j rj c0 ha0 hft hns hb hu with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (by rw [hs2p_clk]; omega))
      pending_reset_tracked := fun j rj hsj hrstj => by
        rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
        · exact absurd hr'_rst hrstj
        · exact hdue.pending_reset_tracked j rj hs_old hrstj
      pending_report_pullable := fun j rj c0 ha hnp => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact False.elim (hnp hrm_new.no_pending_obl)
        · rw [hs2p_rep]; exact hdue.pending_report_pullable j rj c0 ha0 hnp }
  have hRel_pre : TcpTopRel mem laws config key s2_pre (l ++ [.host he]) (h ++ xs) :=
    ⟨hkept', hclk_inv', hqueue', ⟨cs', hreads', hrows', hnb', hdue'⟩⟩
  have hRel2 : TcpTopRel mem laws config key s2 (l ++ [.host he]) (h ++ xs) :=
    tcpTopRel_set_ts_offset ts_off hRel_pre ((hslot2_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩))
      ⟨hs2_k, hs2_clk, hs2_o, hs2_ol, hs2_os, hs2_t, hs2_dm, hs2_da, hs2_rep, hs2_adv⟩
      hs2_cnt hs2_rows
  exact ⟨.Done, s2, harr, trivial, Or.inl ⟨[.host he], hRel2, hAt, hOnTime_of_rows hrows',
    fun h => by cases h, fun _ h => by cases h⟩⟩

end TcpLayerTopHandshakeArriveListenSyn


