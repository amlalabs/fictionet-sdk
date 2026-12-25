import TcpLayer.Lemmas.OurSynsWs
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Flight.Clear
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.NoTuple
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.SynRecv.ToListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Log.ReleasedIn

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvToListen

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEndNextListen

theorem nagleOn_listenCarried {M : Type} (cfg : EndpointConfig) (a : Agreed) (l : List (Ev M)) :
    nagleOn cfg (entries (listenCarried a l)) = nagleOn cfg (entries l) := by
  unfold nagleOn
  rw [show settingsNow cfg (entries (listenCarried a l)) = settingsNow cfg (entries l) from
    listenCarried_read _ a l]

theorem cubicOn_listenCarried {M : Type} (a : Agreed) (l : List (Ev M)) :
    cubicOn (entries (listenCarried a l)) = cubicOn (entries l) := by
  unfold cubicOn
  rw [listenCarried_read ({} : Settings) a l]

theorem r2Now_listenCarried {M : Type} (cfg : EndpointConfig) (a : Agreed) (l : List (Ev M)) :
    r2Now cfg (entries (listenCarried a l)) = r2Now cfg (entries l) := by
  unfold r2Now
  rw [show settingsNow cfg (entries (listenCarried a l)) = settingsNow cfg (entries l) from
    listenCarried_read _ a l]

theorem userTimeoutNow_listenCarried {M : Type} (a : Agreed) (l : List (Ev M)) :
    userTimeoutNow (entries (listenCarried a l)) = userTimeoutNow (entries l) := by
  unfold userTimeoutNow
  rw [listenCarried_read ({} : Settings) a l]

theorem keepAliveNow_listenCarried {M : Type} (cfg : EndpointConfig) (a : Agreed) (l : List (Ev M)) :
    keepAliveNow cfg (entries (listenCarried a l)) = keepAliveNow cfg (entries l) := by
  unfold keepAliveNow
  rw [show settingsNow cfg (entries (listenCarried a l)) = settingsNow cfg (entries l) from
    listenCarried_read _ a l]

theorem reportsOn_listenCarried {M : Type} (cfg : EndpointConfig) (a : Agreed) (l : List (Ev M)) :
    reportsOn cfg (entries (listenCarried a l)) = reportsOn cfg (entries l) := by
  unfold reportsOn
  rw [show settingsNow cfg (entries (listenCarried a l)) = settingsNow cfg (entries l) from
    listenCarried_read _ a l]

theorem diffservNow_listenCarried {M : Type} (cfg : EndpointConfig) (a : Agreed) (l : List (Ev M)) :
    diffservNow cfg (entries (listenCarried a l)) = diffservNow cfg (entries l) := by
  unfold diffservNow
  rw [show settingsNow cfg (entries (listenCarried a l)) = settingsNow cfg (entries l) from
    listenCarried_read _ a l]

theorem ttlNow_listenCarried {M : Type} (cfg : EndpointConfig) (a : Agreed) (l : List (Ev M)) :
    ttlNow cfg (entries (listenCarried a l)) = ttlNow cfg (entries l) := by
  unfold ttlNow
  rw [show settingsNow cfg (entries (listenCarried a l)) = settingsNow cfg (entries l) from
    listenCarried_read _ a l]

/-! ## The LISTEN row -/

/-- The row `arrive.Conn.listen_again` makes (`listen_again_spec`). -/
def listenRow {Bf Rn : Type} (row : conn.Conn Bf Rn) (rs : conn.ReopenState) : conn.Conn Bf Rn :=
  { row with
    send_buffer := { row.send_buffer with start := 0#usize, len := 0#usize },
    recv_buffer := { row.recv_buffer with start := 0#usize, len := 0#usize },
    early := { row.early with len := 0#usize, dropped := 0#u64 },
    reopen := rs,
    recovery_exit := none,
    flight := TcpEffect.flightCleared row.flight,
    incarnation := { row.incarnation with
      state := conn.State.Listen,
      ended := none,
      ack_owed := false,
      keep_alive_owed := conn.KeepAlive.No,
      cold_mask := row.cold_mask &&& ~~~ conn.COLD_DEFERRED,
      timers := conn.Timers.NONE,
      send := { row.send with fin := conn.Fin.None },
      retrans := { row.retrans with first_handoff := .None },
      recv := { row.recv with fin := false },
      keep_alive_at := seq.FAR,
      user_timeout_at := seq.FAR,
      tw_at_far := false,
      challenge := { row.challenge with count := 0#u32 } } }

/-- What the next log carries, entry by entry, when it goes back to LISTEN. -/
private theorem lc_entry {e : Entry Msg} {bnd : Option AddressesRoutes.Address}
    (h : match e with
      | .user _ (.openPassive la) => la = bnd
      | .user _ .status => True
      | .user _ (.receive []) => True
      | .user _ c => c.isSetting = true
      | .refused _ (.openActive ..) _ => False
      | .refused _ _ _ => True
      | _ => False) :
    e.abortCall = false := by
  cases e with
  | user t c => cases c <;> first | rfl | simp [UserCall.isSetting] at h
  | _ => first | rfl | simp at h

/-- The LISTEN row matches a next log `d` that starts in LISTEN with the record's
agreed values, carries the LISTEN log as it was before the SYN with the listener
settings made since, and has no own events yet. -/
theorem listenRow_match_of {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc d : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (hd_start : d.start = .listen) (hd_agreed : d.agreed = inc.agreed)
    (hd_carried : d.carried = listenCarried inc.agreed inc.log) (hd_own : d.own = [])
    (rs : conn.ReopenState)
    (hnames : nm ∈ names (toHostLog l'))
    (hawait : awaitsAt nm (toHostLog l') =
      some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩)
    {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (timestamps : (cfgOf secret).timestampsForNew = tcpEndpointConfig.timestampsForNew)
    (hv0 : ValidTraceUntimed cfgOf secret net 0 inc.agreed [])
    (hloc : ∀ a, boundToAddr row.bound = some a → net.localAddress = a) :
    RowMatchesInc deviceMtu lwB lwE l' nm (listenRow row rs) d := by
  have hf := hm.syn_recv_listen_carried hst hop
  dsimp only at hf
  obtain ⟨hnreop, hlistens, hlistening, hproj, -, hall, hboth⟩ := hf
  have hnp := (hboth Secret cfgOf secret net inc.agreed timestamps hv0 hloc).2
  have hlog : d.log = listenCarried inc.agreed inc.log := by
    show d.carried ++ d.own = listenCarried inc.agreed inc.log
    rw [hd_carried, hd_own, List.append_nil]
  have hproto : d.proto = [] := by
    show proj (entries d.log) = []
    rw [hlog]; exact hproj
  have hst' : (listenRow row rs).state = .Listen := rfl
  have hnft : ¬ HasFourTuple (listenRow row rs).state := by rw [hst']; exact id
  have hss := hm.settings_sync
  refine TcpLayerTopFrame.rowMatchesInc_of_noTuple hnft fun f hg hoff => ?_
  rw [hst'] at hoff
  cases f <;> try (first | exact absurd hg (by decide) | exact absurd hoff (by decide))
  all_goals dsimp only [TcpLayerTopFrame.Fld.holds]
  case in_names => exact hnames
  case not_ended => rw [hproto]; rfl
  case not_awaiting_rst => rw [hproto]; rfl
  case not_pending_abort => rw [hproto]; rfl
  case no_owed_rst =>
    rw [hproto]; intro o ho; simp [owedReplies, withPrefix, withPrefixAux] at ho
  case no_pending_obl => rw [hlog, hd_agreed, hd_start]; exact (by exact_flag hnp)
  case sent_le_now => intro t _; rw [hproto]; rfl
  case phase_eq => rw [hproto, hd_agreed]; rfl
  case listening_eq => rw [hlog]; exact hlistening
  case listen_sync =>
    exact fun _ => ⟨by rw [hlog]; exact hlistens, by rw [hlog]; exact hlistening, hproto,
      hawait, by rw [hlog]; exact hall, fun y hy => by rw [hd_own] at hy; simp at hy⟩
  case our_syns_ws => exact .none (by rw [hproto]; rfl)
  case path_room => intro e he; rw [hproto] at he; cases he
  case stream_closed =>
    exact StreamClosed.of_noCongEntries (by
      rw [hlog]
      intro e he
      have hok := hall e he
      cases e <;> first
        | exact (show False from hok).elim
        | exact ⟨(by intro _ _ h; cases h), (by intro _ _ h; cases h)⟩) (by
      rw [hlog]
      intro e he t heq
      subst heq
      exact (show False from hall _ he).elim)
  case settings_reads =>
    have defaultsRead :
        Settings.read {} (entries (listenCarried inc.agreed inc.log)) =
          Settings.read {} (entries inc.log) :=
      listenCarried_read {} inc.agreed inc.log
    have configuredRead :
        settingsNow tcpEndpointConfig (entries (listenCarried inc.agreed inc.log)) =
          settingsNow tcpEndpointConfig (entries inc.log) :=
      listenCarried_read _ inc.agreed inc.log
    rw [hlog]
    exact RowSettingsRead.of_log_reads hm.settings_reads rfl defaultsRead configuredRead
  case probe_at_sync =>
    have hfar := TcpLayerTopFrame.probeAt_presync_far hm.probe_at_sync (Or.inr hst)
    exact TcpLayerTopFrame.probeAt_far hfar (fun hf _ => by cases hf)
  case no_abort_call =>
    rw [hlog, List.any_eq_false]
    intro e he
    simp only [Bool.not_eq_true]
    exact lc_entry (hall e he)
  case settings_sync =>
    rw [hlog, nagleOn_listenCarried, cubicOn_listenCarried, r2Now_listenCarried,
      userTimeoutNow_listenCarried, keepAliveNow_listenCarried, reportsOn_listenCarried,
      diffservNow_listenCarried, ttlNow_listenCarried]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := hss
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
    show openedPassively (entries (listenCarried inc.agreed inc.log)) =
      (match row.opened with | .Passive => true | .Active => false)
    rw [hop]
    exact hlistens
  case passive_binding_sync =>
    -- The row keeps its listener port and bound address (`listen_again` writes
    -- neither); the record still awaits what its passive OPEN awaited.
    have hpas : listens inc.log = true := by
      obtain ⟨-, -, -, -, -, -, -, -, -, opened⟩ := hss
      show openedPassively (entries inc.log) = true
      rw [opened, hop]
    obtain ⟨p, hp, hawait_l⟩ := hm.passive_binding_sync.1 hpas
    obtain ⟨-, -, -, -, hawait_srl, -⟩ := hm.syn_recv_listen_carried hst hop
    rw [hawait_l] at hawait_srl
    have hport : UInt16.ofNat p.val = UInt16.ofNat row.ends.local_port.val := by
      have h := congrArg (Option.map (·.port)) hawait_srl
      simpa using h
    refine ⟨fun _ => ⟨p, hp, ?_⟩, fun hf => ?_⟩
    · rw [hawait, hport]; rfl
    · rw [hlog, hlistens] at hf; cases hf
  case release_orphaned =>
    -- The carried LISTEN log holds no RELEASE: its user calls are the passive OPEN, STATUS,
    -- empty RECEIVEs and settings.
    refine ⟨fun h => ?_, rfl⟩
    rw [hlog, TcpLayerLogReleased.releasedIn_false_of_noRelease
      (fun e he t h => by have hok := hall e he; subst h; simp [UserCall.isSetting] at hok)] at h
    cases h

/-- The LISTEN row matches the next log: its LISTEN log as it was before the
SYN, with the listener settings made since. -/
theorem listenRow_match {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (x : Rx) (m : RecvMore) (rs : conn.ReopenState)
    (hnames : nm ∈ names (toHostLog l'))
    (hawait : awaitsAt nm (toHostLog l') =
      some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩)
    {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (timestamps : (cfgOf secret).timestampsForNew = tcpEndpointConfig.timestampsForNew)
    (hv0 : ValidTraceUntimed cfgOf secret net 0 inc.agreed [])
    (hloc : ∀ a, boundToAddr row.bound = some a → net.localAddress = a) :
    RowMatchesInc deviceMtu lwB lwE l' nm (listenRow row rs) (listenNext inc x m) :=
  listenRow_match_of (d := listenNext inc x m) hm hst hop rfl rfl (listenNext_carried hm hst x m) rfl rs hnames hawait
    cfgOf secret net timestamps hv0 hloc

end TcpLayerTopHandshakeSynRecvEndNextListen
