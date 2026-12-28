import TcpLayer.Inv.TopInv.RtoFloor
import RfcFormTcpCalls.OwedResets
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import TcpProtoSpec.WireRoundTrip
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynAckHeld
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.RowDefs.TextKept
import TcpLayer.Inv.TopInv.RowDefs.WindowWaits
import TcpLayer.Inv.TopInv.ResendKept
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.OpenedLog
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopInv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem finRoom_le_one (f : conn.Fin) : finRoom f ≤ 1 := by
  cases f <;> simp [finRoom]

/-- The `slot_wf` send-space clause from its form with a full cycle of headroom. -/
theorem sendCeil_of_cycle {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : sendEnd row + 3 + seq.CYCLE.val ≤ seq.LIMIT.val) :
    sendEnd row + 3 + isnRoom row ≤ seq.LIMIT.val := by
  have := isnRoom_le row; omega

/-- CLOSE queues the FIN on a row whose FIN was not queued: the octet kept for it stays. -/
theorem room_span_fin_queued {m u : Nat} {f : conn.Fin} (hf : f = .None)
    (h : m - u + finRoom f ≤ 1073741826) : m - u + finRoom conn.Fin.Queued ≤ 1073741826 := by
  subst hf; exact h

/-- A flight one octet below the bound leaves room for the FIN's octet. -/
theorem room_span_le {m u : Nat} (f : conn.Fin) (h : m - u ≤ 1073741825) :
    m - u + finRoom f ≤ 1073741826 := by
  have := finRoom_le_one f; omega

/-- A fresh row whose seated ISS still waits for its first SYN was selected
from `key` at its recorded clock, no later than the host clock `clock`
(RFC 9293 section 3.4.1: the ISN is chosen when the connection is initiated). -/
def FreshIsnClock {B E : Type} (key : Std.Array U8 32#usize) (row : conn.Conn B E) (clock : U64) : Prop :=
  row.reopen.from_tw = false → row.incarnation.isn = .Seated → FirstSynPending row →
    FreshIssSelected key row ∧ row.incarnation.isn_chosen_at.val / 1000 ≤ clock.val

theorem FreshIsnClock.of_step {B E : Type} {key : Std.Array U8 32#usize}
    {before after : conn.Conn B E}
    {beforeClock afterClock : U64} (prior : FreshIsnClock key before beforeClock)
    (step : after.reopen.from_tw = false → after.incarnation.isn = .Seated → FirstSynPending after →
      before.reopen.from_tw = false ∧ before.incarnation.isn = .Seated ∧ FirstSynPending before)
    (ends : after.incarnation.ends = before.incarnation.ends)
    (iss : after.incarnation.send.iss = before.incarnation.send.iss)
    (chosen : after.incarnation.isn_chosen_at = before.incarnation.isn_chosen_at)
    (clock : beforeClock.val ≤ afterClock.val) : FreshIsnClock key after afterClock := by
  intro f seated waiting
  obtain ⟨f0, s0, w0⟩ := step f seated waiting
  obtain ⟨sel, le⟩ := prior f0 s0 w0
  exact ⟨sel.frame ends iss chosen, by rw [chosen]; omega⟩

theorem FreshIsnClock.of_frame {B E : Type} {key : Std.Array U8 32#usize} {before after : conn.Conn B E}
    {beforeClock afterClock : U64} (prior : FreshIsnClock key before beforeClock)
    (fresh : after.reopen.from_tw = false → before.reopen.from_tw = false)
    (isn : after.incarnation.isn = before.incarnation.isn)
    (state : after.incarnation.state = before.incarnation.state)
    (send : after.incarnation.send = before.incarnation.send)
    (ends : after.incarnation.ends = before.incarnation.ends)
    (chosen : after.incarnation.isn_chosen_at = before.incarnation.isn_chosen_at)
    (clock : beforeClock.val ≤ afterClock.val) : FreshIsnClock key after afterClock :=
  prior.of_step (fun f seated pending => ⟨fresh f, isn ▸ seated,
      by unfold FirstSynPending at *; rw [state, send] at pending; exact pending⟩)
    ends (congrArg conn.Sending.iss send) chosen clock

theorem FreshIsnClock.of_parts {B E : Type} {key : Std.Array U8 32#usize}
    {before after : conn.Conn B E}
    {beforeClock afterClock : U64} (prior : FreshIsnClock key before beforeClock)
    (fresh : after.reopen.from_tw = before.reopen.from_tw)
    (isn : after.incarnation.isn = before.incarnation.isn)
    (state : after.incarnation.state = before.incarnation.state)
    (max : after.incarnation.send.max = before.incarnation.send.max)
    (iss : after.incarnation.send.iss = before.incarnation.send.iss)
    (ends : after.incarnation.ends = before.incarnation.ends)
    (chosen : after.incarnation.isn_chosen_at = before.incarnation.isn_chosen_at)
    (clock : beforeClock.val ≤ afterClock.val) : FreshIsnClock key after afterClock :=
  prior.of_step (fun f seated pending => ⟨fresh ▸ f, isn ▸ seated,
      by unfold FirstSynPending at *; rw [state, max, iss] at pending; exact pending⟩)
    ends iss chosen clock

theorem FreshIsnClock.clock_mono {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {beforeClock afterClock : U64} (prior : FreshIsnClock key row beforeClock)
    (clock : beforeClock.val ≤ afterClock.val) : FreshIsnClock key row afterClock :=
  prior.of_frame id rfl rfl rfl rfl rfl clock

theorem FreshIsnClock.of_due {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {clock : U64} (due : row.incarnation.isn = .Due) : FreshIsnClock key row clock := by
  intro _ seated
  rw [due] at seated
  cases seated

theorem FreshIsnClock.of_reopened {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {clock : U64} (reopened : row.reopen.from_tw = true) : FreshIsnClock key row clock := by
  intro fresh
  rw [reopened] at fresh
  cases fresh

theorem FreshIsnClock.of_not_pending {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {clock : U64} (sent : ¬ FirstSynPending row) : FreshIsnClock key row clock :=
  fun _ _ pending => (sent pending).elim

theorem FreshIsnClock.of_state {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {clock : U64} (state : row.incarnation.state ≠ .SynSent ∧ row.incarnation.state ≠ .SynReceived) :
    FreshIsnClock key row clock :=
  FreshIsnClock.of_not_pending fun pending => by
    rcases pending.1 with h | h
    · exact state.1 h
    · exact state.2 h

theorem FreshIsnClock.of_state_eq {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {clock : U64} {st : conn.State} (state : row.incarnation.state = st)
    (other : st ≠ .SynSent ∧ st ≠ .SynReceived) : FreshIsnClock key row clock :=
  FreshIsnClock.of_state (by rw [state]; exact other)

theorem FreshIsnClock.of_no_four {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {clock : U64} (none : ¬ HasFourTuple row.state) : FreshIsnClock key row clock :=
  FreshIsnClock.of_state ⟨fun h => none (show HasFourTuple row.incarnation.state by rw [h]; trivial),
    fun h => none (show HasFourTuple row.incarnation.state by rw [h]; trivial)⟩

theorem FreshIsnClock.of_takes_text {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {clock : U64}
    (text : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2) :
    FreshIsnClock key row clock := by
  rcases text with st | st | st <;> exact FreshIsnClock.of_state_eq st ⟨nofun, nofun⟩

theorem FreshIsnClock.of_closed {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {clock : U64} (closed : row.incarnation.state = .Closed) : FreshIsnClock key row clock :=
  FreshIsnClock.of_state (by rw [closed]; exact ⟨nofun, nofun⟩)

theorem FreshIsnClock.of_time_wait {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {clock : U64} (waiting : row.incarnation.state = .TimeWait) : FreshIsnClock key row clock :=
  FreshIsnClock.of_state (by rw [waiting]; exact ⟨nofun, nofun⟩)

theorem FreshIsnClock.of_sent {B E : Type} {key : Std.Array U8 32#usize} {row : conn.Conn B E}
    {clock : U64} (sent : row.incarnation.send.max ≠ row.incarnation.send.iss) :
    FreshIsnClock key row clock :=
  FreshIsnClock.of_not_pending fun pending => sent pending.2

variable {M Bf Rn Rw Ow : Type}

/-- Host monotonic clock, owed-ring geometry, and `turn` / `deferred` bounds. -/
structure ClockInv (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) : Prop where
  key_eq          : s.key = key
  non_decreasing  : NonDecreasing l
  owed_resets  : OwedResets l
  clock_eq        : s.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l
  host_time_le    : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ s.clock.val
  owed_cap_pos    : 0 < ((owedLaw laws).view s.owed).length
  owed_cap_ok     : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2
  /-- The ring has the places the settings ask for: `Tcp::new` refuses a shorter one, and no step resizes it. -/
  owed_room : config.resets.val ≤ ((owedLaw laws).view s.owed).length
  owed_len_le     : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length
  owed_start_lt   : s.owed_start.val < ((owedLaw laws).view s.owed).length
  turn_bound      : ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n →
                      0 < n.val → s.turn.val < n.val
  deferred_clock  : s.deferred_mask ≠ 0#u8 → s.deferred_at.val ≤ s.clock.val
  row_now_le      : ∀ i row, SlotSome mem s i row → row.now.val ≤ s.clock.val
  row_ecn_hold_clock : ∀ i row, SlotSome mem s i row → EcnHoldClock row s.clock
  row_fresh_isn : ∀ i row, SlotSome mem s i row → FreshIsnClock key row s.clock
  /-- The host clock stays below `FAR`: `step_clock` reads every call at `callTime now`, which
  is below `FAR` (`seq::clock_at`), so the clock never takes the value that reads as no clock. -/
  clock_lt_far : s.clock.val < seq.FAR.val
  /-- The host's cookie codec is the one `set_cookie_key` installed for the
  relation's cookie key, none without one (RFC 4987 3.6): only `set_cookie_key`
  writes `cookies`, and it is called once, on the new host, before any call. -/
  cookie_key_sync : s.cookies = tcpCodecs cookieKey
  /-- The device MTU stashed for a cookie's seating is 0 between calls:
  `Tcp::new` sets 0, and only `take_cookie_ack` writes it, around its call to
  `take`, putting 0 back before it returns. -/
  cookie_ack_mtu_zero : s.cookie_ack_mtu = 0#u32
  /-- The device MTU TCP reads segments and opens connections at is the one
  the host was put on: only `set_device_mtu` writes it, once, before any call
  of the host form. -/
  device_mtu_eq : s.device_mtu = deviceMtu
  /-- The device MTU is 0 (TCP standalone) or one a link carries: 68 to 65535
  octets, what `Link::new` accepts (`MIN_DEVICE_MTU`, RFC 791 section 3.2's
  68 octets every module forwards; `MAX_DEVICE_MTU`, the 16-bit length). -/
  device_mtu_range : deviceMtu = 0#u32 ∨ (68 ≤ deviceMtu.val ∧ deviceMtu.val ≤ 65535)

/-- Host-level two-stage pending `<RST>` queues (`self.owed` + per-row
`Reset::Owed`), Form 2 `deferred_mask` (`DEFERRED_ROWS` / `DEFERRED_OWED`), and
asynchronous upward report synchronization (`reports_owed` + `pendingReports`).
NOTE: `s.prepared` is intentionally NOT constrained here. -/
abbrev HostOwedMatch (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (l : List (CallsEv Msg)) : Prop :=
  ∃ ost, owedState l = some ost ∧
    ost.replies.length = s.owed_len.val ∧
    (∀ k, k < s.owed_len.val →
      let cap := ((owedLaw laws).view s.owed).length
      let idx := (s.owed_start.val + k) % cap
      ∃ item entry,
        ((owedLaw laws).view s.owed).val[idx]? = some item ∧
        ost.replies[k]? = some entry ∧
        OwedItemMatches item entry) ∧
    (ost.aborts.map Prod.fst).Nodup ∧
    (∀ nm entry, (nm, entry) ∈ ost.aborts →
      ∃ i row ends seqNo tos hop ts_p ts_v ts_e,
        SlotSome mem s i row ∧ slotRecordId i row = nm ∧
        row.reset = conn.Reset.Owed ends seqNo tos hop ts_p ts_v ts_e ∧
        OwedItemMatches (abortResetOwed ends seqNo tos hop ts_p ts_v ts_e) entry) ∧
    (∀ i row ends seqNo tos hop ts_p ts_v ts_e,
      SlotSome mem s i row →
      row.reset = conn.Reset.Owed ends seqNo tos hop ts_p ts_v ts_e →
      ∃ entry, (slotRecordId i row, entry) ∈ ost.aborts ∧
        OwedItemMatches (abortResetOwed ends seqNo tos hop ts_p ts_v ts_e) entry)

structure HostQueueInv (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (l : List (CallsEv Msg)) : Prop where
  owed_match : HostOwedMatch mem laws s l
  deferred_rows_sync :
    (∃ i row, SlotSome mem s i row ∧
      row.state ≠ .Closed ∧ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0) →
    (s.deferred_mask &&& DEFERRED_ROWS) ≠ 0#u8
  deferred_row_logged : ∀ i row, SlotSome mem s i row →
    row.state ≠ .Closed → (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
    CallsEv.deferred s.deferred_at.val (slotRecordId i row) ∈ l
  deferred_timers : ∀ i row, SlotSome mem s i row →
    row.state ≠ .Closed → (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
    TimersPast s.deferred_at row
  /-- A reply waits only since a time before the clock's ceiling: there `deferred` drops it. -/
  deferred_owed_imp : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 →
    0 < s.owed_len.val ∧ s.deferred_at.val < seq.FAR.val - 1
  deferred_mask_bits :
    (s.deferred_mask &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8
  deferred_at_far :
    s.deferred_mask = 0#u8 → s.deferred_at = seq.FAR
  reports_owed_sound :
    s.reports_owed = false →
      ∀ i row, SlotSome mem s i row → row.reports.pending = false
  advice_owed_sound :
    s.advice_owed = false →
      ∀ i row, SlotSome mem s i row → row.retrans.negative_advice_owed = false
  pending_reports_match : ∃ prs, pendingReports l = some prs ∧
    prs.Nodup ∧
    (∀ i row, SlotSome mem s i row →
      (row.reports.pending = true ↔ rowPendingReports row ≠ [])) ∧
    (∀ nm r, (nm, r) ∈ prs ↔
      ∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ r ∈ rowPendingReports row)

/-- A row was put off no later than the host's clock. -/
theorem HostQueueInv.put_off_le {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
    {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn}
    (queue : HostQueueInv mem laws s l) (clock : ClockInv mem laws config key cookieKey deviceMtu s l)
    (slot : SlotSome mem s i row) (live : row.state ≠ .Closed)
    (put : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0) : s.deferred_at.val ≤ s.clock.val :=
  clock.deferred_clock fun none_ => queue.deferred_rows_sync ⟨i, row, slot, live, put⟩ (by
    rw [none_]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp)

/-- Established connections using SACK repair have SACK permission in both SYNs. -/
theorem RowMatchesInc.sack_agreed_of_repair {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matching : RowMatchesInc deviceMtu lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (sent : row.state ≠ .SynSent) (live : row.state ≠ .TimeWait)
    (est : established inc.agreed inc.proto = true) (repair : row.congestion.repair = .Sack) :
    sackAgreed inc.proto = true := by
  have acknowledged : (sndState inc.agreed inc.proto).synAcked = true :=
    ((Bool.and_eq_true _ _).mp est).2
  have ours : ourSyns inc.proto ≠ [] := by
    intro empty
    rw [sndState_synAcked_false_of_ourSyns_nil inc.agreed inc.proto empty] at acknowledged
    cases acknowledged
  have sack := matching.repair_sack_sync four repair
  obtain ⟨peer, localPermitted⟩ := matching.agreed_sack_sync four sent live
  exact (Bool.and_eq_true _ _).mpr ⟨localPermitted sack ours, peer.mp sack⟩

/-- `reduced_window_guard` for a matched row: with ECN agreed, a reduced
window (`reducedThisWindow`) has SND.UNA below `reduced_until` or the data
end (`TcpLayerTier1.eceDataEnd`) at most `reduced_until`, given the data
sent is at most the data acknowledged plus the octets from SND.UNA to the
data end. -/
theorem RowMatchesInc.reduced_window_guard {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hon : row.agreed.ecn = .On)
    (hsent : sentNew inc.agreed (entries inc.log) ≤ ackedStreamOffset inc.agreed inc.proto +
      ((TcpLayerTier1.eceDataEnd row.send).val - row.send.una.val))
    (hred : reducedThisWindow inc.agreed (entries inc.log) = true) :
    row.send.una.val < row.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd row.send).val ≤ row.ecn.reduced_until.val := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h11⟩ := hm.ecn_sync hft
  have hp : proj (entries inc.log) = inc.proto := rfl
  unfold reducedThisWindow at hred
  rw [hp] at hred
  exact TcpLayerTopInv.reduced_window_guard h11 (Or.inl hon) hsent hred

end TcpLayerTopInv

namespace TcpLayerTopInv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- Frame lemma: a step that keeps every part of a connected row the
invariant reads, except the RTT estimate, the congestion state, the clock and
the keep-alive origin, keeps `ConnectedRowWfWith`; the step states only those
four, and the incarnation clause for the new row. -/
theorem ConnectedRowWfWith.frame
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {matched matched' : Prop}
    {row row' : conn.Conn Bf Rn} (h : ConnectedRowWfWith laws matched row)
    (send : row'.send = row.send) (recv : row'.recv = row.recv) (agreed : row'.agreed = row.agreed)
    (send_buffer : row'.send_buffer = row.send_buffer)
    (recv_buffer : row'.recv_buffer = row.recv_buffer)
    (isn : row'.incarnation.isn = row.incarnation.isn) (ends : row'.ends = row.ends)
    (tx_base_sum : row'.tx_base_sum = row.tx_base_sum) (tx_max_len : row'.tx_max_len = row.tx_max_len)
    (rtt_config : row'.rtt_config = row.rtt_config)
    (una_since : row'.retrans.una_since = row.retrans.una_since)
    (probe_since : row'.retrans.probe_since = row.retrans.probe_since)
    (retry_since : row'.retrans.retry_since = row.retrans.retry_since)
    (last_heard : row'.last_heard = row.last_heard)
    (now : row.now.val ≤ row'.now.val)
    (estimate_bounded : (RttProofs.tcp row'.rtt).Bounded)
    (rto_min : 1000 ≤ row'.rtt.rto.val) (rto_max : row'.rtt.rto.val ≤ 60000)
    (keep_alive_from : row'.keep_alive_from.val ≤ row'.now.val)
    (congestion_wf : CongestionWf row'.congestion row'.cc.cubic)
    (hmatched : matched') :
    ConnectedRowWfWith laws matched' row' where
  iss_min := by rw [send]; exact h.iss_min
  iss_le_una := by rw [send]; exact h.iss_le_una
  una_le_next := by rw [send]; exact h.una_le_next
  next_le_max := by rw [send]; exact h.next_le_max
  max_lt_limit := by rw [send]; exact h.max_lt_limit
  send_room := slotSpan_of_eqs h.send_room send (by rw [send_buffer]) isn
  send_window_limit := by rw [send]; exact h.send_window_limit
  max_window_limit := by rw [send]; exact h.max_window_limit
  send_shift_le := by rw [agreed]; exact h.send_shift_le
  receive_shift_le := by rw [agreed]; exact h.receive_shift_le
  irs_min := by rw [recv]; exact h.irs_min
  irs_le_next := by rw [recv]; exact h.irs_le_next
  next_le_edge := by rw [recv]; exact h.next_le_edge
  window_limit := by rw [recv]; exact h.window_limit
  window_fits_shift := by rw [recv, agreed]; exact h.window_fits_shift
  edge_lt_limit := by rw [recv]; exact h.edge_lt_limit
  config_valid := by rw [rtt_config]; exact h.config_valid
  estimate_bounded := estimate_bounded
  rto_min := rto_min
  rto_max := rto_max
  keep_alive_from := keep_alive_from
  una_since := by rw [una_since]; exact h.una_since.trans now
  retry_since := by rw [retry_since]; exact h.retry_since.trans now
  last_heard := by rw [last_heard]; exact h.last_heard.trans now
  tx_checksum_mtu := by
    simpa only [TxChecksumAndMtuOk, ends, tx_base_sum, tx_max_len] using h.tx_checksum_mtu
  congestion_wf := congestion_wf
  fin_sent := by simpa only [textStart, send, send_buffer] using h.fin_sent
  window_storage := by rw [recv, recv_buffer]; exact h.window_storage
  probe_since := by rw [probe_since]; exact h.probe_since.imp id (fun le => le.trans now)
  matched := hmatched

abbrev ConnectedRowWf (deviceMtu : Aeneas.Std.U32)
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (last : Option (Inc Msg)) (l : List (CallsEv Msg)) (nm : Nat)
    (row : conn.Conn Bf Rn) : Prop :=
  ConnectedRowWfWith laws (LastIncMatched deviceMtu laws last l nm row) row

/-- The connected-row facts of slot `i`. -/
theorem RowsInv.connected
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem s i row) (four : HasFourTuple row.state) :
    ConnectedRowWf deviceMtu laws (cs (slotRecordId i row)).getLast? l (slotRecordId i row) row :=
  (rows.slot_wf i row slot).connected four

/-- Group 2 (`notBefore`): Lower bounds on armed timers (RTO floor, persist floor,
exact `TIME-WAIT = min (anchor + 2 * mslMs) FAR`, positive eligible idle timer,
and exact `timers.wake = min` across all 5 deadlines). -/
structure NotBeforeInv (deviceMtu : Aeneas.Std.U32) (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) : Prop where
  rto_floor : ∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
    row.timers.retransmit ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row.now.val ∧
      min (t_arm + rtoFloorOf row) seq.FAR.val ≤ row.timers.retransmit.val
  persist_floor : ∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
    row.timers.persist ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row.now.val ∧
      min (t_arm + 1) seq.FAR.val ≤ row.timers.persist.val
  persist_at_una : ∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
    PersistWake s.clock row
  time_wait_exact : ∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
    row.state = .TimeWait →
    row.timers.time_wait.val =
      min (TcpProtoSpec.twAnchor inc.agreed inc.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
    row.tw_at_far =
      decide (TcpProtoSpec.twAnchor inc.agreed inc.proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val)
  time_wait_only : ∀ i row, SlotSome mem s i row →
    ClosingTimerInactive row →
    row.timers.time_wait = seq.FAR ∧ row.tw_at_far = false
  user_timeout_valid : ∀ i row, SlotSome mem s i row →
    row.user_timeout_at ≠ seq.FAR →
    row.user_timeout_ms ≠ seq.FAR ∧
    HasFourTuple row.state ∧
    (TcpEffect.undelivered row = true ∨
     (row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val))
  idle_positive_and_eligible : ∀ i row, SlotSome mem s i row →
    row.timers.idle ≠ seq.FAR →
    IdleEligibleOrUserTimeoutActive row ∧
    ∃ t_arm, t_arm ≤ row.now.val ∧ t_arm < row.timers.idle.val
  idle_deadlines_exact : ∀ i row, SlotSome mem s i row →
    row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
    (row.keep_alive_ms = seq.FAR → row.keep_alive_owed = conn.KeepAlive.No) ∧
    (row.idle = conn.Idle.Off →
      row.keep_alive_at = seq.FAR ∧
      row.user_timeout_at = seq.FAR ∧
      row.keep_alive_owed = conn.KeepAlive.No) ∧
    (row.idle = conn.Idle.On →
      row.keep_alive_at.val = keepAliveDeadline row ∧
      row.user_timeout_at.val = userTimeoutDeadline row) ∧
    KaOwedDue row
  rtt_min_floor : ∀ i row, SlotSome mem s i row →
    1000 ≤ row.rtt_config.minimum.val ∧
    row.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 }
  timers_wake_eq : ∀ i row, SlotSome mem s i row →
    row.timers.wake.val =
      min row.timers.retransmit.val
        (min row.timers.ack.val
          (min row.timers.time_wait.val
            (min row.timers.persist.val row.timers.idle.val)))

/-! ## Group 3 (`DueInv`): Liveness & obligation tracking -/

/-- Group 3 (`due`): Every pending RFC obligation (owed replies, active-open
initial `<SYN>`, delayed ACK deadline `< rx.t + 500` or `AckDeferredBelow`,
unacked RTO, gated ZWP persist/RTO, queued FIN, pending abort reset, pending
upward report) is armed or immediately ready to emit (`row.plan ≠ Nothing`). -/
structure DueInv (deviceMtu : Aeneas.Std.U32) (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) : Prop where
  owed_conn_replies : ∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
    TcpProtoSpec.owedReplies inc.agreed inc.proto ≠ [] →
    RowReadyOrDeferred row ∨ SynAckHeld row inc s.clock
  active_open_syn_due : ∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
    row.state = .SynSent → row.send.next = row.send.iss →
    RowReadyOrDeferred row ∨
    (row.send.una.val < row.send.max.val ∧
      (row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ s.clock.val + max 1000 row.rtt.rto.val))
  ack_deadline_armed : ∀ i row inc idx rx, ActiveRowInc deviceMtu mem laws s cs l i row inc →
    inc.proto[idx]? = some (.received rx) →
    TcpProtoSpec.needsAck inc.agreed (inc.proto.take idx) rx = true →
    (∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
      TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx tx = false) →
    row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .SynSent ∧
    ((row.ack_owed = true ∧ row.owes = true) ∨
     (row.ack_owed = true ∧ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
       (AckDeferredBelow l (slotRecordId i row) rx ∨ rx.t + TcpProtoSpec.ackDelayMs ≤ s.clock.val)) ∨
     (row.timers.ack ≠ seq.FAR ∧ row.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs))
  unacked_rto_armed : ∀ i row inc t0, ActiveRowInc deviceMtu mem laws s cs l i row inc →
    TcpProtoSpec.earliestOutstanding inc.agreed inc.proto = some t0 →
    row.send.una.val < row.send.max.val ∧
    (RowReadyOrDeferred row ∨ row.timers.retransmit ≠ seq.FAR ∨
      RtoProgressClock row s.clock)
  /-- While data is outstanding the retransmission timer runs (RFC 6298 5.1): a FAR
  deadline is the saturated one (`RtoProgressClock`, ECN hold included), or a FIN is queued
  on an owed row. A LISTEN row keeps the SND.UNA / SND.MAX of the connection it left
  (`listen_again`, arrive.rs:874) with its timers stopped. -/
  unacked_retransmit_armed : ∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
    row.send.una.val < row.send.max.val →
    row.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row s.clock ∨
      row.state = .Listen
  zwp_armed : ∀ i row inc b, ActiveRowInc deviceMtu mem laws s cs l i row inc →
    TcpProtoSpec.peerAckWindow inc.agreed inc.proto = some (b, 0) →
    0 < row.send_buffer.len.val →
    (row.send.una = row.send.next →
      RowReadyOrDeferred row ∨ row.timers.persist ≠ seq.FAR ∨
        (row.send.una.val < row.send.max.val ∧ row.timers.retransmit ≠ seq.FAR) ∨
        RtoProgressClock row s.clock) ∧
    (row.send.una.val < row.send.next.val →
      RowReadyOrDeferred row ∨ row.timers.retransmit ≠ seq.FAR ∨
        RtoProgressClock row s.clock)
  /-- What waits for the window goes when its timeout is over (`WindowWaits`). -/
  window_waits : ∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
    WindowWaits row inc.agreed (entries inc.log)
  fin_queued_progress : ∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
    row.send.fin = conn.Fin.Queued →
    RowReadyOrDeferred row ∨
    row.send.una.val < row.send.max.val ∨
    QueuedOutputTimer row s.clock
  /-- A queued FIN with nothing before it is owed, unless the peer's window takes none:
  there it waits for the persist timer (`fin_queued_progress`). -/
  fin_queued_ready : ∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
    row.send.fin = conn.Fin.Queued →
    row.send.una = row.send.max →
    row.send_buffer.len = 0#usize →
    row.ecn.timer_hold = false →
    RowReadyOrDeferred row ∨ WindowShut row.send
  /-- Text that may go is owed (`TextKept`). -/
  text_kept : ∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc → TextKept row
  /-- A SYN,ACK due again goes, or R2 keeps it back (`ResendKept`). -/
  resend_kept : ∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc → ResendKept row inc s.clock
  unsent_progress : ∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
    HasFourTuple row.state →
    row.state ≠ .SynSent →
    0 < row.send_buffer.len.val →
    row.send.una = row.send.max →
    RowReadyOrDeferred row ∨
    QueuedOutputTimer row s.clock
  pending_reset_tracked : ∀ i row, SlotSome mem s i row →
    row.reset ≠ conn.Reset.None → row.owes = true
  pending_report_pullable : ∀ i row inc, ActiveRowInc deviceMtu mem laws s cs l i row inc →
    ¬ TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log) inc.start.isReopened (inc.own.any Ev.isRebuilt) →
    row.reports.pending = true ∧ s.reports_owed = true

/-- The 4-group relational invariant for `Tcp` over `HostCalls.form`. -/
structure TcpTopInv (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) : Prop where
  kept       : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h
  clock_inv  : ClockInv mem laws config key cookieKey deviceMtu s l
  host_queue : HostQueueInv mem laws s l
  witness    : ∃ cs,
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) ∧
    RowsInv mem laws config key cookieKey deviceMtu s cs l ∧
    NotBeforeInv deviceMtu mem laws s cs l ∧
    DueInv deviceMtu mem laws s cs l
  only_logged : OnlyLogged (toHostLog l)
  opened : OpenedLog (toHostLog l)

/-- Relation alias passed to `MeetsRfc`. -/
abbrev TcpTopRel (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) :
    Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop :=
  TcpTopInv mem laws config key cookieKey deviceMtu

/-! ## Convenience projections for Phases 1–4 -/

/-- An ESTABLISHED slot cannot have a sent FIN. -/
theorem RowsInv.est_fin_unsent
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (i : Usize) (row : conn.Conn Bf Rn)
    (slot : SlotSome mem s i row) (established : row.state = .Established)
    (at' : U64) : row.send.fin ≠ conn.Fin.Sent at' := by
  rw [rows.est_fin_none i row slot established]
  intro sent
  cases sent

/-- A row with no FIN marker has no application CLOSE in its matched log. -/
theorem RowMatchesInc.no_close_call_of_fin_none {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (live : HasFourTuple row.state) (fin : row.send.fin = .None) :
    (entries inc.log).any Entry.closeCall = false := by
  cases closeCall : (entries inc.log).any Entry.closeCall with
  | false => rfl
  | true => exact False.elim (((matched.fin_called_iff live).mpr closeCall) fin)

/-- In a matched log that records CLOSE using the application entry, the
absence of a FIN marker excludes every protocol CLOSE request. -/
theorem RowMatchesInc.no_close_requested_of_fin_none {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (live : HasFourTuple row.state) (fin : row.send.fin = .None)
    (wire : ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log) :
    ∀ t, Event.closeRequested t ∉ inc.proto := by
  intro t requested
  change Event.closeRequested t ∈ proj (entries inc.log) at requested
  obtain ⟨entry, member, project⟩ := List.mem_filterMap.mp requested
  cases entry <;> simp [Entry.event?] at project
  case wire event =>
    subst event
    exact wire t member
  case user time call =>
    cases call <;> simp [Entry.event?] at project
    have closed : (entries inc.log).any Entry.closeCall = true :=
      List.any_eq_true.mpr ⟨Entry.user time .close, member, rfl⟩
    rw [matched.no_close_call_of_fin_none live fin] at closed
    cases closed

/-- Extract `hlost` directly from `RowsInv` for any present slot `i`. -/
theorem hlost_of_rowsInv {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) :
    row.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view row.sacked.rows) row.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view row.sacked.rows) row.sacked.len,
          r.2 ≤ row.send.max.val :=
  TcpLayerSackInv.hlost_of_sack_inv (runsLaw laws) (hrows.slot_wf i row hslot).sack_board

/-- Replacing `s.too_big` leaves `ClockInv` unchanged. -/
theorem ClockInv.with_too_big {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (h : ClockInv mem laws config key cookieKey deviceMtu s l)
    (tb : Option fictionet_interface_datagrams.TooBig) :
    ClockInv mem laws config key cookieKey deviceMtu { s with too_big := tb } l := by
  cases h; constructor <;> assumption

/-- Replacing `s.too_big` leaves `HostQueueInv` unchanged. -/
theorem HostQueueInv.with_too_big {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (h : HostQueueInv mem laws s l) (tb : Option fictionet_interface_datagrams.TooBig) :
    HostQueueInv mem laws { s with too_big := tb } l := by
  cases h; constructor <;> assumption

/-- Replacing `s.too_big` leaves `RowsBody` unchanged. -/
theorem RowsBody.with_too_big {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (h : RowsBody mem laws config key cookieKey deviceMtu s cs l) (tb : Option fictionet_interface_datagrams.TooBig) :
    RowsBody mem laws config key cookieKey deviceMtu { s with too_big := tb } cs l := by
  cases h; constructor <;> assumption

/-- Replacing `s.too_big` leaves `RowsInv` unchanged. -/
theorem RowsInv.with_too_big {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (h : RowsInv mem laws config key cookieKey deviceMtu s cs l) (tb : Option fictionet_interface_datagrams.TooBig) :
    RowsInv mem laws config key cookieKey deviceMtu { s with too_big := tb } cs l :=
  { toRowsBody := h.toRowsBody.with_too_big tb
    names_given := h.names_given
    gen_given := h.gen_given
    handOffs_complete := h.handOffs_complete
    handoff_recipient := h.handoff_recipient
    handoff_isn_floor := h.handoff_isn_floor
    paws_used := h.paws_used
    sends_covered := h.sends_covered
    first_values := h.first_values }

/-- Replacing `s.too_big` leaves `NotBeforeInv` unchanged. -/
theorem NotBeforeInv.with_too_big {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)}
    (h : NotBeforeInv deviceMtu mem laws s cs l) (tb : Option fictionet_interface_datagrams.TooBig) :
    NotBeforeInv deviceMtu mem laws { s with too_big := tb } cs l := by
  cases h; constructor <;> assumption

/-- Replacing `s.too_big` leaves `DueInv` unchanged. -/
theorem DueInv.with_too_big {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)}
    (h : DueInv deviceMtu mem laws s cs l) (tb : Option fictionet_interface_datagrams.TooBig) :
    DueInv deviceMtu mem laws { s with too_big := tb } cs l := by
  cases h; constructor <;> assumption

/-- Replacing `s.too_big` leaves `TcpTopRel` unchanged. -/
theorem TcpTopInv.with_too_big {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hRel : TcpTopInv mem laws config key cookieKey deviceMtu s l h)
    (tb : Option fictionet_interface_datagrams.TooBig) :
    TcpTopInv mem laws config key cookieKey deviceMtu { s with too_big := tb } l h := by
  obtain ⟨hk, hc, hq, ⟨cs, hr, hro, hnb, hdu⟩, logged, hof⟩ := hRel
  exact ⟨hk, hc.with_too_big tb, hq.with_too_big tb,
    ⟨cs, hr, hro.with_too_big tb, hnb.with_too_big tb, hdu.with_too_big tb⟩, logged, hof⟩

end TcpLayerTopInv
