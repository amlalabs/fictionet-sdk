import StackProofs.Effect.CountedUserTimeout
import StackProofs.Top.Glue.PollBuilderOrderInit
import StackProofs.Top.Glue.PollPublicTcpLifecycleOpenOps
import TcpLayer.Top.DeviceMtu.AfterWrite
import StackProofs.Top.Glue.PollEntryPrefixPullRuns

/-! # Device-MTU commutation for cold pre-sync TCP operations -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Calls Machines.Storage
open TcpDeviceMtu

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Replace only `host.device_mtu` on a `TcpSockets` table. -/
def withTcpSocksMtu (ts : TcpSocks) (mtu : U32) : TcpSocks :=
  { ts with host := { ts.host with device_mtu := mtu } }

/-- Replace only `tcp.host.device_mtu` on a `SocketSet`. -/
def withTcpMtu (ss : Socks) (mtu : U32) : Socks :=
  { ss with tcp := withTcpSocksMtu ss.tcp mtu }

theorem withTcpSocksMtu_self {ts : TcpSocks} {mtu : U32} (h : ts.host.device_mtu = mtu) :
    withTcpSocksMtu ts mtu = ts := by
  cases ts with
  | mk set host entries count rb sb now due input touched called reported pending epoch rg =>
    unfold withTcpSocksMtu
    simp only at h ⊢
    rw [tcp_with_device_mtu_self h]

theorem withTcpMtu_self {ss : Socks} {mtu : U32} (h : ss.tcp.host.device_mtu = mtu) :
    withTcpMtu ss mtu = ss := by
  cases ss
  unfold withTcpMtu
  simp only at h ⊢
  rw [withTcpSocksMtu_self h]

theorem step_clock_ignores_device_mtu
    {mem : memory.Memory TM B G C O} {s t : Tcp TM B G C O} {now eff : U64} {m : U32}
    (h : Tcp.step_clock mem s now = ok (eff, t)) :
    t.device_mtu = s.device_mtu ∧
    Tcp.step_clock mem { s with device_mtu := m } now =
      ok (eff, { t with device_mtu := m }) := by
  rw [TcpLayerStepClock.step_clock_eq] at h ⊢
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
  unfold TcpLayerStepClock.stepped
  split <;> exact ⟨rfl, rfl⟩

/-- `Tcp.host_call (.Set ...)` never reads or alters `device_mtu`. -/
theorem tcp_host_call_set_ignores_device_mtu
    {mem : memory.Memory TM B G C O} {s t : Tcp TM B G C O} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer} {m : U32}
    (h : Tcp.host_call mem s now (.Set nm setting) = ok (ans, t)) :
    t.device_mtu = s.device_mtu ∧
    Tcp.host_call mem { s with device_mtu := m } now (.Set nm setting) =
      ok (ans, { t with device_mtu := m }) := by
  rw [TcpEffect.Tcp.host_call_eq] at h ⊢
  obtain ⟨⟨now1, s1⟩, hclk, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨hMtu1, hclk'⟩ := step_clock_ignores_device_mtu (m := m) hclk
  rw [hclk', Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only at h ⊢
  unfold Tcp.host_set at h ⊢
  obtain ⟨⟨o, back⟩, hrm, h⟩ := Library.bind_ok_inv h
  rw [hrm, Std.bind_ok]
  simp only [Std.uncurry_apply_pair] at h ⊢
  cases o with
  | none =>
    dsimp only at h ⊢
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
    exact ⟨hMtu1, rfl⟩
  | some row =>
    dsimp only at h ⊢
    obtain ⟨b, hb, h⟩ := Library.bind_ok_inv h
    rw [hb, Std.bind_ok]
    obtain ⟨b1, hb1, h⟩ := Library.bind_ok_inv h
    rw [hb1, Std.bind_ok]
    split at h
    · split
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
        exact ⟨hMtu1, rfl⟩
      · contradiction
    · split
      · contradiction
      · obtain ⟨i, hi, h⟩ := Library.bind_ok_inv h
        rw [hi, Std.bind_ok]
        obtain ⟨row1, hrow1, h⟩ := Library.bind_ok_inv h
        rw [hrow1, Std.bind_ok]
        obtain ⟨b2, hb2, h⟩ := Library.bind_ok_inv h
        rw [hb2, Std.bind_ok]
        split at h
        · split
          · obtain ⟨i1, hi1, h⟩ := Library.bind_ok_inv h
            rw [hi1, Std.bind_ok]
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
            exact ⟨hMtu1, rfl⟩
          · contradiction
        · split
          · contradiction
          · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
            exact ⟨hMtu1, rfl⟩

/-- `stream.Tcp.abort_at` never reads or alters `device_mtu`. -/
theorem tcp_abort_at_ignores_device_mtu
    {mem : memory.Memory TM B G C O} {s t : Tcp TM B G C O} {now : U64}
    {at_ : Usize} {res : Option Bool} {m : U32}
    (h : stream.Tcp.abort_at mem s now at_ = ok (res, t)) :
    t.device_mtu = s.device_mtu ∧
    stream.Tcp.abort_at mem { s with device_mtu := m } now at_ =
      ok (res, { t with device_mtu := m }) := by
  unfold stream.Tcp.abort_at at h ⊢
  obtain ⟨⟨now1, s1⟩, hclk, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨hMtu1, hclk'⟩ := step_clock_ignores_device_mtu (m := m) hclk
  rw [hclk', Std.bind_ok, Std.uncurry_apply_pair]
  obtain ⟨⟨o, back⟩, hrm, h⟩ := Library.bind_ok_inv h
  rw [hrm, Std.bind_ok]
  simp only [Std.uncurry_apply_pair] at h ⊢
  cases o with
  | none =>
    dsimp only at h ⊢
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
    exact ⟨hMtu1, rfl⟩
  | some row =>
    dsimp only at h ⊢
    obtain ⟨⟨st, b⟩, hst, h⟩ := Library.bind_ok_inv h
    rw [hst, Std.bind_ok]
    simp only [Std.uncurry_apply_pair] at h ⊢
    split at h
    · split
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
        exact ⟨hMtu1, rfl⟩
      · contradiction
    · split
      · contradiction
      · obtain ⟨i, hi, h⟩ := Library.bind_ok_inv h
        rw [hi, Std.bind_ok]
        obtain ⟨b1, hb1, h⟩ := Library.bind_ok_inv h
        rw [hb1, Std.bind_ok]
        obtain ⟨row1, hrow1, h⟩ := Library.bind_ok_inv h
        rw [hrow1, Std.bind_ok]
        obtain ⟨⟨ares, row2⟩, hab, h⟩ := Library.bind_ok_inv h
        rw [hab, Std.bind_ok]
        simp only [Std.uncurry_apply_pair] at h ⊢
        obtain ⟨b2, hb2, h⟩ := Library.bind_ok_inv h
        rw [hb2, Std.bind_ok]
        obtain ⟨b3, hb3, h⟩ := Library.bind_ok_inv h
        rw [hb3, Std.bind_ok]
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
        exact ⟨hMtu1, rfl⟩

/-- `Tcp.pull_report` never reads or alters `device_mtu`. -/
private theorem tcp_pull_report_ignores_device_mtu
    {mem : memory.Memory TM B G C O} {s t : Tcp TM B G C O}
    {p : layer.Pulled (fictionet_interface_streams.Notice
      fictionet_interface_streams.tcp.TcpRowReport fictionet_interface_streams.tcp.TcpError)}
    {m : U32}
    (h : Tcp.pull_report mem s = ok (p, t)) :
    t.device_mtu = s.device_mtu ∧
    Tcp.pull_report mem { s with device_mtu := m } =
      ok (p, { t with device_mtu := m }) := by
  rw [TcpEffect.Tcp.pull_report_eq] at h ⊢
  obtain ⟨n, hn, h⟩ := Library.bind_ok_inv h
  rw [hn, Std.bind_ok]
  obtain ⟨⟨p', rows', b⟩, hloop, h⟩ := Library.bind_ok_inv h
  rw [hloop, Std.bind_ok]
  simp only [Std.uncurry_apply_pair] at h ⊢
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
  exact ⟨rfl, rfl⟩

/-- `Tcp.pull` (via `tcpLayerTakes`) never reads or alters `device_mtu`. -/
private theorem tcp_takes_pull_ignores_device_mtu
    {mem : memory.Memory TM B G C O} {s t : Tcp TM B G C O} {now : U64}
    {p : layer.Pulled (fictionet_interface_streams.Notice
      fictionet_interface_streams.tcp.TcpRowReport fictionet_interface_streams.tcp.TcpError)}
    {m : U32}
    (h : (tcpLayerTakes mem).pull s now = ok (p, t)) :
    t.device_mtu = s.device_mtu ∧
    (tcpLayerTakes mem).pull { s with device_mtu := m } now =
      ok (p, { t with device_mtu := m }) := by
  dsimp only [tcpLayerTakes] at h ⊢
  rw [TcpLayerTopClosePull.takes_pull_spec] at h ⊢
  split at h
  · split
    · split at h
      · split
        · exact tcp_pull_report_ignores_device_mtu (m := m) h
        · contradiction
      · split
        · contradiction
        · exact tcp_pull_report_ignores_device_mtu (m := m) h
    · contradiction
  · split
    · contradiction
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
      exact ⟨rfl, rfl⟩

private theorem tcp_keep_report_ignores_device_mtu
    {ts ts' : TcpSocks} {nm : fictionet_interface_streams.tcp.TcpName}
    {rep : fictionet_interface_streams.tcp.TcpReport} {m : U32}
    (h : sockets.tcp.TcpSockets.keep_report tcp ts nm rep = ok ts') :
    ts'.host.device_mtu = ts.host.device_mtu ∧
    sockets.tcp.TcpSockets.keep_report tcp (withTcpSocksMtu ts m) nm rep =
      ok (withTcpSocksMtu ts' m) := by
  unfold sockets.tcp.TcpSockets.keep_report at h ⊢
  dsimp only [withTcpSocksMtu]
  obtain ⟨⟨sl, aback⟩, hmut, h⟩ := Library.bind_ok_inv h
  rw [hmut, Std.bind_ok]; simp only [Std.uncurry_apply_pair] at h ⊢
  obtain ⟨⟨o, gback⟩, hget, h⟩ := Library.bind_ok_inv h
  rw [hget, Std.bind_ok]; simp only [Std.uncurry_apply_pair] at h ⊢
  cases o with
  | none =>
    dsimp only at h ⊢
    cases Library.ok_inj h
    exact ⟨rfl, rfl⟩
  | some entry =>
    dsimp only at h ⊢
    obtain ⟨b, hb, h⟩ := Library.bind_ok_inv h
    rw [hb, Std.bind_ok]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases Library.ok_inj h
      exact ⟨rfl, rfl⟩
    | true =>
      simp only [↓reduceIte] at h ⊢
      cases rep with
      | Icmp _ kind code =>
        dsimp only at h ⊢
        obtain ⟨im, him, h⟩ := Library.bind_ok_inv h
        rw [him, Std.bind_ok]
        cases Library.ok_inj h
        exact ⟨rfl, rfl⟩
      | Abandoned octets =>
        dsimp only at h ⊢
        obtain ⟨i, hi, h⟩ := Library.bind_ok_inv h
        rw [hi, Std.bind_ok]
        cases Library.ok_inj h
        exact ⟨rfl, rfl⟩
      | ClosedNormally | Aborted | Refused | UserTimeout | Closing
      | ExcessiveRetransmission | Urgent _ =>
        dsimp only at h ⊢
        cases Library.ok_inj h
        exact ⟨rfl, rfl⟩

private theorem tcp_pull_one_ignores_device_mtu
    {ts ts' : TcpSocks} {now : U64} {b : Bool} {m : U32}
    (h : sockets.tcp.TcpSockets.pull_one tcp ts now = ok (b, ts')) :
    ts'.host.device_mtu = ts.host.device_mtu ∧
    sockets.tcp.TcpSockets.pull_one tcp (withTcpSocksMtu ts m) now =
      ok (b, withTcpSocksMtu ts' m) := by
  unfold sockets.tcp.TcpSockets.pull_one at h ⊢
  obtain ⟨⟨p, t1⟩, hpull, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have hpull' : (tcpLayerTakes TcpMem).pull ts.host now = ok (p, t1) := hpull
  obtain ⟨hMtu1, hpullM⟩ := tcp_takes_pull_ignores_device_mtu (m := m) hpull'
  dsimp only [withTcpSocksMtu]
  rw [show fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
      TcpMem { ts.host with device_mtu := m } now = ok (p, { t1 with device_mtu := m }) from hpullM,
    Std.bind_ok, Std.uncurry_apply_pair]
  cases p with
  | Nothing =>
    dsimp only at h ⊢
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
    exact ⟨hMtu1, rfl⟩
  | Taken =>
    dsimp only at h ⊢
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
    exact ⟨hMtu1, rfl⟩
  | Up notice =>
    cases notice with
    | Readable _ | Refused _ =>
      dsimp only at h ⊢
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
      exact ⟨hMtu1, rfl⟩
    | Report trr =>
      dsimp only at h ⊢
      obtain ⟨ts1, hkeep, h⟩ := Library.bind_ok_inv h
      obtain ⟨hMtu2, hkeepM⟩ := tcp_keep_report_ignores_device_mtu (m := m) hkeep
      rw [show withTcpSocksMtu { ts with host := t1 } m =
          { ts with host := { t1 with device_mtu := m } } from rfl] at hkeepM
      rw [hkeepM, Std.bind_ok]
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
      exact ⟨hMtu2.trans hMtu1, rfl⟩

/-- `TcpSockets.pull_reports` never reads or alters `device_mtu`. -/
theorem tcp_pull_reports_ignores_device_mtu
    {ts ts' : TcpSocks} {now : U64} {pulled : Bool} {m : U32}
    (h : sockets.tcp.TcpSockets.pull_reports tcp ts now = ok (pulled, ts')) :
    ts'.host.device_mtu = ts.host.device_mtu ∧
    sockets.tcp.TcpSockets.pull_reports tcp (withTcpSocksMtu ts m) now =
      ok (pulled, withTcpSocksMtu ts' m) := by
  have hkeep : ∀ st st',
      sockets.tcp.TcpSockets.keep_reports_loop tcp st now = ok st' →
      st'.host.device_mtu = st.host.device_mtu ∧
      sockets.tcp.TcpSockets.keep_reports_loop tcp (withTcpSocksMtu st m) now =
        ok (withTcpSocksMtu st' m) := by
    apply sockets.tcp.TcpSockets.keep_reports_loop.fixpoint_induct tcp now
      (motive := fun loop => ∀ st st', loop st = ok st' →
        st'.host.device_mtu = st.host.device_mtu ∧
        sockets.tcp.TcpSockets.keep_reports_loop tcp (withTcpSocksMtu st m) now =
          ok (withTcpSocksMtu st' m))
    · exact Loop.answers_admissible1 _
    · intro loop ih st st' hrun
      obtain ⟨⟨b, st1⟩, hone, hrun⟩ := Library.bind_ok_inv hrun
      simp only [Std.uncurry_apply_pair] at hrun
      obtain ⟨hMtu1, honeM⟩ := tcp_pull_one_ignores_device_mtu (m := m) hone
      rw [sockets.tcp.TcpSockets.keep_reports_loop, honeM, Std.bind_ok, Std.uncurry_apply_pair]
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun ⊢
        cases Library.ok_inj hrun
        exact ⟨hMtu1, rfl⟩
      | true =>
        simp only [↓reduceIte] at hrun ⊢
        obtain ⟨hMtu2, hrec⟩ := ih st1 st' hrun
        exact ⟨hMtu2.trans hMtu1, hrec⟩
  unfold sockets.tcp.TcpSockets.pull_reports at h ⊢
  obtain ⟨⟨b, s1⟩, hone, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨hMtu1, honeM⟩ := tcp_pull_one_ignores_device_mtu (m := m) hone
  rw [honeM, Std.bind_ok, Std.uncurry_apply_pair]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
    exact ⟨hMtu1, rfl⟩
  | true =>
    simp only [↓reduceIte] at h ⊢
    unfold sockets.tcp.TcpSockets.keep_reports at h ⊢
    obtain ⟨s2, hloop, h⟩ := Library.bind_ok_inv h
    obtain ⟨hMtu2, hloopM⟩ := hkeep s1 s2 hloop
    rw [hloopM, Std.bind_ok]
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
    exact ⟨hMtu2.trans hMtu1, rfl⟩

private theorem tcp_open_passive_commutes_device_mtu
    {ts ts' : TcpSocks} {at_ : Usize} {port : U16}
    {bound : fictionet_interface_streams.tcp.TcpBound}
    {res : core.result.Result fictionet_interface_streams.tcp.TcpName
      fictionet_interface_streams.tcp.TcpError} {m : U32}
    (h : sockets.tcp_calls.TcpSockets.open_passive tcp ts at_ port bound = ok (res, ts')) :
    ts'.host.device_mtu = ts.host.device_mtu ∧
    sockets.tcp_calls.TcpSockets.open_passive tcp (withTcpSocksMtu ts m) at_ port bound =
      ok (res, withTcpSocksMtu ts' m) := by
  have hCallComm : ∀ {s t : Tcp TM B G C O} {now : U64} {ans},
      Tcp.host_call TcpMem s now (.OpenPassive at_ port bound) = ok (ans, t) →
      t.device_mtu = s.device_mtu ∧
      Tcp.host_call TcpMem { s with device_mtu := m } now (.OpenPassive at_ port bound) =
        ok (ans, { t with device_mtu := m }) := by
    intro s t now ans hc
    have hEq := tcp_open_passive_ignores_device_mtu (mem := TcpMem) (s := s)
      (s' := { s with device_mtu := m }) (newMtu := m) (now := now) (rowIdx := at_)
      (localPort := port) (bound := bound) (tcp_set_device_mtu_eq.mpr rfl)
    simp only [hc, Std.bind_ok, Std.uncurry_apply_pair] at hEq
    have hKeep : t.device_mtu = s.device_mtu := by
      have hSame := tcp_open_passive_ignores_device_mtu (mem := TcpMem) (s := s)
        (s' := s) (newMtu := s.device_mtu) (now := now) (rowIdx := at_)
        (localPort := port) (bound := bound)
        (tcp_set_device_mtu_eq.mpr (tcp_with_device_mtu_self rfl).symm)
      simp only [hc, Std.bind_ok, Std.uncurry_apply_pair] at hSame
      have hEqT := (Library.ok_pair_inj hSame).2
      have hMtuEq := congrArg (fun x : Tcp TM B G C O => x.device_mtu) hEqT
      exact hMtuEq
    exact ⟨hKeep, hEq⟩
  unfold sockets.tcp_calls.TcpSockets.open_passive at h ⊢
  obtain ⟨⟨tha, t1⟩, hc1, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨hMtu1, hc1M⟩ := hCallComm hc1
  dsimp only [withTcpSocksMtu]
  rw [hc1M, Std.bind_ok, Std.uncurry_apply_pair]
  cases tha with
  | Refused e =>
    dsimp only at h ⊢
    unfold sockets.tcp_calls.TcpSockets.open_refused at h ⊢
    obtain ⟨b, hb, h⟩ := Library.bind_ok_inv h
    rw [hb, Std.bind_ok]
    split at h
    · split
      · obtain ⟨⟨pulled, ts2⟩, hp, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        obtain ⟨hMtu2, hpM⟩ := tcp_pull_reports_ignores_device_mtu (m := m) hp
        rw [show withTcpSocksMtu { ts with host := t1 } m =
            { ts with host := { t1 with device_mtu := m } } from rfl] at hpM
        rw [hpM, Std.bind_ok, Std.uncurry_apply_pair]
        split at h
        · split
          · obtain ⟨⟨tha2, t3⟩, hc2, h⟩ := Library.bind_ok_inv h
            simp only [Std.uncurry_apply_pair] at h
            obtain ⟨hMtu3, hc2M⟩ := hCallComm hc2
            dsimp only [withTcpSocksMtu]
            rw [hc2M, Std.bind_ok, Std.uncurry_apply_pair]
            cases tha2 <;>
              (dsimp only at h ⊢; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h;
                exact ⟨hMtu3.trans (hMtu2.trans hMtu1), rfl⟩)
          · contradiction
        · split
          · contradiction
          · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
            exact ⟨hMtu2.trans hMtu1, rfl⟩
      · contradiction
    · split
      · contradiction
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
        exact ⟨hMtu1, rfl⟩
  | Named _ | Taken | Received _ | Status _ =>
    dsimp only at h ⊢
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
    exact ⟨hMtu1, rfl⟩

theorem tcp_abort_before_open_commutes_device_mtu
    {ts ts' : TcpSocks} {at_ : Usize} {m : U32}
    (h : sockets.tcp_calls.TcpSockets.abort_before_open tcp ts at_ = ok ts') :
    ts'.host.device_mtu = ts.host.device_mtu ∧
    sockets.tcp_calls.TcpSockets.abort_before_open tcp (withTcpSocksMtu ts m) at_ =
      ok (withTcpSocksMtu ts' m) := by
  unfold sockets.tcp_calls.TcpSockets.abort_before_open at h ⊢
  obtain ⟨⟨o, t1⟩, hab, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨hMtu1, habM⟩ := tcp_abort_at_ignores_device_mtu (m := m) hab
  dsimp only [withTcpSocksMtu]
  rw [habM, Std.bind_ok, Std.uncurry_apply_pair]
  cases o with
  | none =>
    rw [Std.bind_ok, Std.uncurry_apply_pair] at h ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases Library.ok_inj h
    exact ⟨hMtu1, rfl⟩
  | some flag =>
    cases flag with
    | false =>
      rw [Std.bind_ok, Std.uncurry_apply_pair] at h ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases Library.ok_inj h
      exact ⟨hMtu1, rfl⟩
    | true =>
      rw [Std.bind_ok, Std.uncurry_apply_pair] at h ⊢
      simp only [↓reduceIte] at h ⊢
      unfold sockets.tcp.TcpSockets.mark_input at h ⊢
      cases Library.ok_inj h
      exact ⟨hMtu1, rfl⟩

theorem tcp_finish_open_commutes_device_mtu
    {ts ts' : TcpSocks} {at_ : Usize} {nm : fictionet_interface_streams.tcp.TcpName}
    {ep : sockets.ListenEndpoint} {m : U32}
    (h : sockets.tcp.TcpSockets.finish_open tcp ts at_ nm ep = ok ts') :
    ts'.host.device_mtu = ts.host.device_mtu ∧
    sockets.tcp.TcpSockets.finish_open tcp (withTcpSocksMtu ts m) at_ nm ep =
      ok (withTcpSocksMtu ts' m) := by
  have hGive : ∀ {tA tB : TcpSocks} {nm0 : fictionet_interface_streams.tcp.TcpName}
      {st : fictionet_interface_streams.tcp.TcpSetting},
      sockets.tcp.TcpSockets.give tcp tA nm0 st = ok tB →
      tB.host.device_mtu = tA.host.device_mtu ∧
      sockets.tcp.TcpSockets.give tcp (withTcpSocksMtu tA m) nm0 st =
        ok (withTcpSocksMtu tB m) := by
    intro tA tB nm0 st hg
    unfold sockets.tcp.TcpSockets.give sockets.tcp.TcpSockets.mark_input at hg ⊢
    simp only [Std.bind_ok] at hg ⊢
    obtain ⟨⟨ans, h1⟩, hc, hg⟩ := Library.bind_ok_inv hg
    simp only [Std.uncurry_apply_pair] at hg
    obtain ⟨hMtu1, hcM⟩ := tcp_host_call_set_ignores_device_mtu (m := m) hc
    dsimp only [withTcpSocksMtu]
    rw [hcM, Std.bind_ok, Std.uncurry_apply_pair]
    cases Library.ok_inj hg
    exact ⟨hMtu1, rfl⟩
  have hOpt : ∀ {tA tB : TcpSocks} {nm0 : fictionet_interface_streams.tcp.TcpName}
      {cond : Bool} {st : fictionet_interface_streams.tcp.TcpSetting},
      (if cond then sockets.tcp.TcpSockets.give tcp tA nm0 st else ok tA) = ok tB →
      tB.host.device_mtu = tA.host.device_mtu ∧
      (if cond then sockets.tcp.TcpSockets.give tcp (withTcpSocksMtu tA m) nm0 st
        else ok (withTcpSocksMtu tA m)) = ok (withTcpSocksMtu tB m) := by
    intro tA tB nm0 cond st ho
    cases cond with
    | false => cases Library.ok_inj ho; exact ⟨rfl, rfl⟩
    | true => exact hGive ho
  unfold sockets.tcp.TcpSockets.finish_open at h ⊢
  obtain ⟨settings, hset, h⟩ := Library.bind_ok_inv h
  have hsetM : sockets.tcp.TcpSockets.settings_at tcp (withTcpSocksMtu ts m) at_ = ok settings := hset
  rw [hsetM, Std.bind_ok]
  obtain ⟨⟨s, aback⟩, hmut, h⟩ := Library.bind_ok_inv h
  rw [show (withTcpSocksMtu ts m).entries = ts.entries from rfl, hmut, Std.bind_ok]
  simp only [Std.uncurry_apply_pair] at h ⊢
  obtain ⟨⟨o, gback⟩, hget, h⟩ := Library.bind_ok_inv h
  rw [hget, Std.bind_ok]
  simp only [Std.uncurry_apply_pair] at h ⊢
  obtain ⟨⟨tEnt, nm1⟩, hpair, h⟩ := Library.bind_ok_inv h
  rw [hpair, Std.bind_ok]
  simp only [Std.uncurry_apply_pair] at h ⊢
  obtain ⟨ts1, hmk, h⟩ := Library.bind_ok_inv h
  unfold sockets.tcp.TcpSockets.mark_input at hmk ⊢
  cases Library.ok_inj hmk
  rw [Std.bind_ok]
  dsimp only [withTcpSocksMtu]
  have hEqBase :
      ({ ts with
          host := { ts.host with device_mtu := m }, entries := tEnt, due_at := 0#u64,
          input := true, touched := true, called := true } : TcpSocks) =
      withTcpSocksMtu
        { ts with entries := tEnt, due_at := 0#u64, input := true, touched := true, called := true } m := rfl
  rw [hEqBase]
  unfold sockets.tcp.TcpSockets.give_changed at h ⊢
  obtain ⟨bEq, hbEq, h⟩ := Library.bind_ok_inv h
  rw [hbEq, Std.bind_ok]
  split at h
  · split
    · cases Library.ok_inj h; exact ⟨rfl, rfl⟩
    · contradiction
  · split
    · contradiction
    · unfold sockets.tcp.TcpSockets.give_each at h ⊢
      obtain ⟨_, counted⟩ := StackEffect.counted_user_timeout_returns settings.user_timeout_us
      simp only [counted, Std.bind_ok] at h ⊢
      obtain ⟨t1, g1, h⟩ := Library.bind_ok_inv h; obtain ⟨m1, g1M⟩ := hOpt g1; rw [g1M, Std.bind_ok]
      obtain ⟨t2, g2, h⟩ := Library.bind_ok_inv h; obtain ⟨m2, g2M⟩ := hOpt g2; rw [g2M, Std.bind_ok]
      obtain ⟨t3, g3, h⟩ := Library.bind_ok_inv h; obtain ⟨m3, g3M⟩ := hOpt g3; rw [g3M, Std.bind_ok]
      obtain ⟨b4', hb4', h⟩ := Library.bind_ok_inv h; rw [hb4', Std.bind_ok]
      obtain ⟨t4, g4, h⟩ := Library.bind_ok_inv h
      have ⟨m4, g4M⟩ : t4.host.device_mtu = t3.host.device_mtu ∧
          (if b4' then ok (withTcpSocksMtu t3 m) else do
            let s ← sockets.tcp.hop_limit_setting settings.hop_limit
            sockets.tcp.TcpSockets.give tcp (withTcpSocksMtu t3 m) nm1 s) =
            ok (withTcpSocksMtu t4 m) := by
        cases b4' with
        | true => cases Library.ok_inj g4; exact ⟨rfl, rfl⟩
        | false =>
          obtain ⟨s0, hs0, g4⟩ := Library.bind_ok_inv g4
          obtain ⟨m4, g4M⟩ := hGive g4
          exact ⟨m4, by simp only [Bool.false_eq_true, ↓reduceIte, hs0, Std.bind_ok, g4M]⟩
      rw [g4M, Std.bind_ok]
      obtain ⟨t5, g5, h⟩ := Library.bind_ok_inv h; obtain ⟨m5, g5M⟩ := hOpt g5; rw [g5M, Std.bind_ok]
      obtain ⟨b6', hb6', h⟩ := Library.bind_ok_inv h; rw [hb6', Std.bind_ok]
      obtain ⟨t6, g6, h⟩ := Library.bind_ok_inv h
      have ⟨m6, g6M⟩ : t6.host.device_mtu = t5.host.device_mtu ∧
          (if b6' then ok (withTcpSocksMtu t5 m) else do
            let b2 ← sockets.tcp.is_cubic settings.algorithm
            sockets.tcp.TcpSockets.give tcp (withTcpSocksMtu t5 m) nm1 (.Cubic b2)) =
            ok (withTcpSocksMtu t6 m) := by
        cases b6' with
        | true => cases Library.ok_inj g6; exact ⟨rfl, rfl⟩
        | false =>
          obtain ⟨b2, hb2, g6⟩ := Library.bind_ok_inv g6
          obtain ⟨m6, g6M⟩ := hGive g6
          exact ⟨m6, by simp only [Bool.false_eq_true, ↓reduceIte, hb2, Std.bind_ok, g6M]⟩
      rw [g6M, Std.bind_ok]
      obtain ⟨t7, g7, h⟩ := Library.bind_ok_inv h; obtain ⟨m7, g7M⟩ := hOpt g7; rw [g7M, Std.bind_ok]
      split at h
      · split
        · obtain ⟨t8, g8, g9⟩ := Library.bind_ok_inv h
          obtain ⟨m8, g8M⟩ := hGive g8
          obtain ⟨m9, g9M⟩ := hGive g9
          rw [g8M, Std.bind_ok, g9M]
          exact ⟨m9.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1))))))), rfl⟩
        · contradiction
      · split
        · contradiction
        · cases Library.ok_inj h
          exact ⟨m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1))))), rfl⟩

/-- `TcpSockets.listen` never reads or alters `device_mtu`, so running it on
the actual cold `ts` commutes identically with `withTcpSocksMtu ts m` for
every normal and refused return. -/
theorem tcp_listen_ignores_device_mtu
    {ts ts' : TcpSocks} {h : sockets.TcpHandle} {ep : sockets.ListenEndpoint}
    {res : core.result.Result Unit sockets.tcp.ListenError} {m : U32}
    (run : sockets.tcp_calls.TcpSockets.listen tcp ts h ep = ok (res, ts')) :
    ts'.host.device_mtu = ts.host.device_mtu ∧
    sockets.tcp_calls.TcpSockets.listen tcp (withTcpSocksMtu ts m) h ep =
      ok (res, withTcpSocksMtu ts' m) := by
  unfold sockets.tcp_calls.TcpSockets.listen at run ⊢
  obtain ⟨r, hr, run⟩ := Library.bind_ok_inv run
  have hrM : sockets.tcp.TcpSockets.row_of tcp (withTcpSocksMtu ts m) h = ok r := hr
  rw [hrM, Std.bind_ok]
  cases r with
  | Err _ =>
    dsimp only at run ⊢
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨rfl, rfl⟩
  | Ok at_ =>
    dsimp only at run ⊢
    split at run
    · split
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨rfl, rfl⟩
      · contradiction
    · split
      · contradiction
      · obtain ⟨bd, hbd, run⟩ := Library.bind_ok_inv run
        rw [hbd, Std.bind_ok]
        obtain ⟨⟨r1, ts1⟩, hop, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        obtain ⟨hMtu1, hopM⟩ := tcp_open_passive_commutes_device_mtu (m := m) hop
        rw [hopM, Std.bind_ok, Std.uncurry_apply_pair]
        cases r1 with
        | Ok nm =>
          dsimp only at run ⊢
          obtain ⟨ts2, hfin, run⟩ := Library.bind_ok_inv run
          obtain ⟨hMtu2, hfinM⟩ := tcp_finish_open_commutes_device_mtu (m := m) hfin
          rw [hfinM, Std.bind_ok]
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨hMtu2.trans hMtu1, rfl⟩
        | Err _ =>
          dsimp only at run ⊢
          obtain ⟨⟨r2, ts2⟩, htw, run⟩ := Library.bind_ok_inv run
          simp only [Std.uncurry_apply_pair] at run
          have ⟨hMtu2, htwM⟩ : ts2.host.device_mtu = ts1.host.device_mtu ∧
              sockets.tcp_calls.TcpSockets.listen_after_time_wait tcp
                (withTcpSocksMtu ts1 m) at_ ep.port bd = ok (r2, withTcpSocksMtu ts2 m) := by
            unfold sockets.tcp_calls.TcpSockets.listen_after_time_wait at htw ⊢
            obtain ⟨rs, hrs, htw⟩ := Library.bind_ok_inv htw
            have hrsM : stream.Tcp.row_state TcpMem (withTcpSocksMtu ts1 m).host at_ = ok rs := hrs
            rw [hrsM, Std.bind_ok]
            obtain ⟨bTw, hbTw, htw⟩ := Library.bind_ok_inv htw
            rw [hbTw, Std.bind_ok]
            split at htw
            · split
              · obtain ⟨ts1b, hab, htw⟩ := Library.bind_ok_inv htw
                obtain ⟨hMtu1b, habM⟩ := tcp_abort_before_open_commutes_device_mtu (m := m) hab
                rw [habM, Std.bind_ok]
                obtain ⟨⟨r3, ts1c⟩, hop2, htw⟩ := Library.bind_ok_inv htw
                simp only [Std.uncurry_apply_pair] at htw
                obtain ⟨hMtu1c, hop2M⟩ := tcp_open_passive_commutes_device_mtu (m := m) hop2
                rw [hop2M, Std.bind_ok, Std.uncurry_apply_pair]
                cases r3 <;>
                  (dsimp only at htw ⊢; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj htw;
                    exact ⟨hMtu1c.trans hMtu1b, rfl⟩)
              · contradiction
            · split
              · contradiction
              · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj htw
                exact ⟨rfl, rfl⟩
          rw [htwM, Std.bind_ok, Std.uncurry_apply_pair]
          obtain ⟨cf, hcf, run⟩ := Library.bind_ok_inv run
          rw [hcf, Std.bind_ok]
          cases cf with
          | Break _ =>
            dsimp only at run ⊢
            obtain ⟨e, he, run⟩ := Library.bind_ok_inv run
            rw [he, Std.bind_ok]
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
            exact ⟨hMtu2.trans hMtu1, rfl⟩
          | Continue nm =>
            dsimp only at run ⊢
            obtain ⟨ts3, hfin, run⟩ := Library.bind_ok_inv run
            obtain ⟨hMtu3, hfinM⟩ := tcp_finish_open_commutes_device_mtu (m := m) hfin
            rw [hfinM, Std.bind_ok]
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
            exact ⟨hMtu3.trans (hMtu2.trans hMtu1), rfl⟩

#print axioms withTcpSocksMtu_self
#print axioms withTcpMtu_self
#print axioms tcp_host_call_set_ignores_device_mtu
#print axioms tcp_abort_at_ignores_device_mtu
#print axioms tcp_pull_reports_ignores_device_mtu
#print axioms tcp_abort_before_open_commutes_device_mtu
#print axioms tcp_finish_open_commutes_device_mtu
#print axioms tcp_listen_ignores_device_mtu

end StackGlue.Poll
