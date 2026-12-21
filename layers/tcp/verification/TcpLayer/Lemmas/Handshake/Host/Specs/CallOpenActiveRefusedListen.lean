import TcpSegment
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.StepNoopEvent
import TcpLayer.Lemmas.Scoreboard
import DatagramsInterface.Effect.ErroredQuoted
import DatagramsInterface.Lemmas.Read
import TcpLayer.Effect.Tcp.BoundOf
import TcpLayer.Effect.Tcp.TcpErrorOf
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.TakesArrive
import TcpLayer.Effect.Tcp.ConnectConflicts
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeHostSpecs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

/-! # Phase 1 (`Handshake`) host-call refusal `CallObl`, unmatched ICMP `ArriveObl`, and non-conn `HostEv` stepper

Reusable invariant-independent `*_spec` and `TcpTopRel` stepping lemmas (named projections only):
* `tcp_error_of_spec`, `bound_of_spec`,
* `report_unmatched_spec` and `arrive_icmp_unmatched_with` (unmatched ICMP, rows and witness kept),
* `call_open_active_refused_*` (complete `CallObl` for all 6 refusal branches of `OpenActive`),
* `call_open_passive_refused_*` (complete `CallObl` for all non-`PortInUse` refusal branches of `OpenPassive`),
* `step_host_non_conn_event`: general `TcpTopRel` stepper for any non-`.conn`, non-reply `HostEv`
  (`.discarded`, `.ignored`, `.refused`).
-/

/-! ## `tcp_error_of` and `bound_of` -/

theorem tcp_error_of_spec (e : user.CallError) :
    ∃ te, tcp_error_of e = ok te ∧
      (e ≠ .PortInUse → ∃ err, tcpErrorMatches te err) ∧
      (e = .PortInUse → te = .PortInUse) := by
  simp only [TcpEffect.tcp_error_of_eq]
  cases e with
  | ConnectionDoesNotExist =>
    exact ⟨.ConnectionDoesNotExist, rfl, fun _ => ⟨.connectionDoesNotExist, trivial⟩, fun h => by cases h⟩
  | ConnectionClosing =>
    exact ⟨.ConnectionClosing, rfl, fun _ => ⟨.connectionClosing, trivial⟩, fun h => by cases h⟩
  | ConnectionAlreadyExists =>
    exact ⟨.ConnectionAlreadyExists, rfl, fun _ => ⟨.connectionAlreadyExists, trivial⟩, fun h => by cases h⟩
  | RemoteSocketUnspecified =>
    exact ⟨.RemoteSocketUnspecified, rfl, fun _ => ⟨.remoteSocketUnspecified, trivial⟩, fun h => by cases h⟩
  | InvalidRemote =>
    exact ⟨.InvalidRemote, rfl, fun _ => ⟨.invalidRemote, trivial⟩, fun h => by cases h⟩
  | InsufficientResources =>
    exact ⟨.InsufficientResources, rfl, fun _ => ⟨.insufficientResources, trivial⟩, fun h => by cases h⟩
  | ConnectionReset =>
    exact ⟨.ConnectionReset, rfl, fun _ => ⟨.connectionReset, trivial⟩, fun h => by cases h⟩
  | ConnectionRefused =>
    exact ⟨.ConnectionRefused, rfl, fun _ => ⟨.connectionRefused, trivial⟩, fun h => by cases h⟩
  | ConnectionTimedOut =>
    exact ⟨.ConnectionTimedOut, rfl, fun _ => ⟨.connectionTimedOut, trivial⟩, fun h => by cases h⟩
  | PortInUse =>
    exact ⟨.PortInUse, rfl, fun h => False.elim (h rfl), fun _ => rfl⟩

theorem bound_of_spec (b : fictionet_interface_streams.tcp.TcpBound) :
    ∃ cb, bound_of b = ok cb ∧
      match b, cb with
      | .Any, .Any => True
      | .V4 a, .V4 a' => a = a'
      | .V6 a, .V6 a' => a = a'
      | _, _ => False := by
  simp only [TcpEffect.bound_of_eq]
  cases b with
  | Any => exact ⟨.Any, rfl, trivial⟩
  | V4 _ => exact ⟨_, rfl, rfl⟩
  | V6 _ => exact ⟨_, rfl, rfl⟩

/-! ## `Tcp.report` unmatched case and `arrive_icmp_unmatched_with` -/

theorem errored_quoted_spec (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ q, fictionet_interface_datagrams.ErroredSharedASliceU8.quoted e = ok q ∧
      q.val = if e.upper.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length then
        e.packet.val.slice e.upper.val e.«end».val else [] := by
  refine ⟨DatagramsEffect.withinSlice e.packet (UScalar.cast .Usize e.upper)
      (UScalar.cast .Usize e.«end»), DatagramsEffect.errored_quoted_eq e, ?_⟩
  rw [DatagramsInterface.withinSlice_val, U32.cast_Usize_val_eq, U32.cast_Usize_val_eq]

variable {M Bf Rn Rw Ow : Type}

/-- `ArriveObl` for any `Up.Upward (.Error _ e)` where `Tcp.report` leaves
`{ s with clock := eff }` unchanged (short quote, invalid quoted IP header, or no matching connection). -/
theorem arrive_icmp_unmatched_with {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (icmp : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (l ++ [.unmatchedIcmp ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (tcpErroredOf e)]) (tcpCookieTags cookieKey))
    (hrep : ∀ eff : U64, Tcp.report mem { s with clock := eff } e = ok { s with clock := eff, too_big := none })
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
      (TcpLayerTopArriveOver.RowsKeptAt mem laws config key cookieKey deviceMtu s cs) s l h now (.Upward (.Error p e)) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff, too_big := none }
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  let ev : CallsEv Msg := .unmatchedIcmp t (tcpErroredOf e)
  have harr : (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (.Done, s1) := by
    simp only [tcpTakes,
      TcpEffect.Tcp.takes_arrive_eq, TcpEffect.Tcp.arrive_slow_eq,
      hclk, bind_ok, uncurry_apply_pair]
    rw [hrep eff, bind_ok]
  obtain ⟨hRel', hAt, hOT, hr', hrows', hnb', hdue'⟩ := step_noop_event_with (xs := [.below (.Upward (.Error p e))]) now eff ev hRel heff rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ h => by simp [ev] at h) icmp
    (by simp [ev, CallsEv.below, tookBelow, tcpReading])
    (by simp [ev, CallsEv.above, tookAbove])
    (by simp [ev, CallsEv.up, ups])
    (by simp [ev, CallsEv.down, downs]) hreads hrows hnb hdue
  exact ⟨.Done, s1, harr, trivial, Or.inl ⟨[ev], ⟨hRel'.with_too_big none, rfl, hr', hrows'.with_too_big none, hnb'.with_too_big none, hdue'.with_too_big none⟩, hAt, hOT, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

/-! ## `CallObl` discharges for all refusal branches of `OpenActive` -/

theorem call_open_active_refused_invalid_remote {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data : Slice U8)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hnet : network_of la ra = ok none) :
    CallObl mem laws config key cookieKey deviceMtu s l h now (.OpenActive row la lp ra rp, data) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data) =
      ok ((.Refused .InvalidRemote, []), s1) :=
    tcpHostApi_call_eq (by
      simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      simp only [TcpEffect.Tcp.host_open_active_eq, hnet, bind_ok, uncurry_apply_pair])
  exact call_refused_of_rowsEquiv now eff (.OpenActive row la lp ra rp) data .InvalidRemote
    .invalidRemote hRel heff hcall (tcpRowsEquiv_refl mem s1) trivial

theorem call_open_active_refused_no_slot {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data : Slice U8)
    (net : fictionet_proto_tcp.segment.Network)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hnet : network_of la ra = ok (some net))
    (hnone : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows row = ok none) :
    CallObl mem laws config key cookieKey deviceMtu s l h now (.OpenActive row la lp ra rp, data) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hrows : s1.rows = s.rows := rfl
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data) =
      ok ((.Refused .InsufficientResources, []), s1) :=
    tcpHostApi_call_eq (by
      simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      simp only [Tcp.host_open_active, hrows, hnet, hnone, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, ↓reduceIte])
  exact call_refused_of_rowsEquiv now eff (.OpenActive row la lp ra rp) data .InsufficientResources
    .insufficientResources hRel heff hcall (tcpRowsEquiv_refl mem s1) trivial

theorem call_open_active_refused_conflicts {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (c : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hnet : network_of la ra = ok (some net))
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows row = ok (some c))
    (hconf : Tcp.connect_conflicts mem s row { network := net, local_port := lp, remote_port := rp } = ok true) :
    CallObl mem laws config key cookieKey deviceMtu s l h now (.OpenActive row la lp ra rp, data) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hrows : s1.rows = s.rows := rfl
  have hconf1 : Tcp.connect_conflicts mem s1 row { network := net, local_port := lp, remote_port := rp } = ok true := by
    simpa [TcpEffect.Tcp.connect_conflicts_eq, s1] using hconf
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data) =
      ok ((.Refused .ConnectionAlreadyExists, []), s1) :=
    tcpHostApi_call_eq (by
      simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      simp only [Tcp.host_open_active, hrows, hnet, hrow, hconf1, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
  exact call_refused_of_rowsEquiv now eff (.OpenActive row la lp ra rp) data .ConnectionAlreadyExists
    .connectionAlreadyExists hRel heff hcall (tcpRowsEquiv_refl mem s1) trivial

theorem call_open_active_refused_listen {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (c : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hnet : network_of la ra = ok (some net))
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows row = ok (some c))
    (hconf : Tcp.connect_conflicts mem s row { network := net, local_port := lp, remote_port := rp } = ok false)
    (hlis : c.state = .Listen) :
    CallObl mem laws config key cookieKey deviceMtu s l h now (.OpenActive row la lp ra rp, data) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hrows : s1.rows = s.rows := rfl
  have hconf1 : Tcp.connect_conflicts mem s1 row { network := net, local_port := lp, remote_port := rp } = ok false := by
    simpa [TcpEffect.Tcp.connect_conflicts_eq, s1] using hconf
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data) =
      ok ((.Refused .InsufficientResources, []), s1) :=
    tcpHostApi_call_eq (by
      simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      simp only [Tcp.host_open_active, hrows, hnet, hrow, hconf1, hlis, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
  exact call_refused_of_rowsEquiv now eff (.OpenActive row la lp ra rp) data .InsufficientResources
    .insufficientResources hRel heff hcall (tcpRowsEquiv_refl mem s1) trivial

/-! ## `CallObl` discharges for all non-`PortInUse` refusal branches of `OpenPassive` -/

theorem call_open_passive_refused_no_slot {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (data : Slice U8)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hnone : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows row = ok none) :
    CallObl mem laws config key cookieKey deviceMtu s l h now (.OpenPassive row lp bound, data) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hrows : s1.rows = s.rows := rfl
  obtain ⟨cb, hcb, -⟩ := bound_of_spec bound
  have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data) =
      ok ((.Refused .InsufficientResources, []), s1) :=
    tcpHostApi_call_eq (by
      simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      simp only [Tcp.host_open_passive, hrows, hcb, hnone, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, ↓reduceIte])
  exact call_refused_of_rowsEquiv now eff (.OpenPassive row lp bound) data .InsufficientResources
    .insufficientResources hRel heff hcall (tcpRowsEquiv_refl mem s1) trivial

/-! ## General stepper for non-`.conn`, non-reply `HostEv` (`.discarded`, `.ignored`, `.refused`) -/

theorem names_append (l₁ l₂ : List (HostEv Msg)) :
    HostForm.names (l₁ ++ l₂) = HostForm.names l₁ ++ HostForm.names l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp [HostForm.names, ih]

theorem subLog_append (nm : Nat) (l₁ l₂ : List (HostEv Msg)) :
    HostForm.subLog nm (l₁ ++ l₂) = HostForm.subLog nm l₁ ++ HostForm.subLog nm l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | conn n x =>
      simp only [List.cons_append, HostForm.subLog]
      split <;> simp [ih]
    | closed _ _ _ | listen _ _ _ _ | ignored _ _ | discarded _ _ _ _ _ | refused _ _ _ _ | cookie _ _ _ | cookieHeld _ _ | dropped _ _ _ =>
      simp [HostForm.subLog, ih]

theorem names_snoc_non_conn (hl : List (HostEv Msg)) (he : HostEv Msg)
    (hnc : ∀ nm x, he ≠ .conn nm x) :
    HostForm.names (hl ++ [he]) = HostForm.names hl := by
  rw [names_append]
  have h1 : HostForm.names [he] = [] := by
    cases he with
    | conn nm x => exact False.elim (hnc nm x rfl)
    | closed _ _ _ | listen _ _ _ _ | ignored _ _ | discarded _ _ _ _ _ | refused _ _ _ _ | cookie _ _ _ | cookieHeld _ _ | dropped _ _ _ => rfl
  rw [h1, List.append_nil]

theorem subLog_snoc_non_conn (nm : Nat) (hl : List (HostEv Msg)) (he : HostEv Msg)
    (hnc : ∀ n x, he ≠ .conn n x) :
    HostForm.subLog nm (hl ++ [he]) = HostForm.subLog nm hl := by
  rw [subLog_append]
  have h1 : HostForm.subLog nm [he] = [] := by
    cases he with
    | conn n x => exact False.elim (hnc n x rfl)
    | closed _ _ _ | listen _ _ _ _ | ignored _ _ | discarded _ _ _ _ _ | refused _ _ _ _ | cookie _ _ _ | cookieHeld _ _ | dropped _ _ _ => rfl
  rw [h1, List.append_nil]

theorem awaitsAt_snoc_non_conn (nm : Nat) (hl : List (HostEv Msg)) (he : HostEv Msg)
    (hnc : ∀ n x, he ≠ .conn n x) :
    HostForm.awaitsAt nm (hl ++ [he]) = HostForm.awaitsAt nm hl := by
  unfold HostForm.awaitsAt
  rw [subLog_snoc_non_conn nm hl he hnc]

theorem names_insert_non_conn (pre post : List (HostEv Msg)) (he : HostEv Msg)
    (hnc : ∀ nm x, he ≠ .conn nm x) :
    HostForm.names (pre ++ [he] ++ post) = HostForm.names (pre ++ post) := by
  rw [names_append, names_snoc_non_conn pre he hnc, ← names_append]

theorem subLog_insert_non_conn (nm : Nat) (pre post : List (HostEv Msg)) (he : HostEv Msg)
    (hnc : ∀ n x, he ≠ .conn n x) :
    HostForm.subLog nm (pre ++ [he] ++ post) = HostForm.subLog nm (pre ++ post) := by
  rw [subLog_append, subLog_snoc_non_conn nm pre he hnc, ← subLog_append]

theorem awaitsAt_insert_non_conn (nm : Nat) (pre post : List (HostEv Msg)) (he : HostEv Msg)
    (hnc : ∀ n x, he ≠ .conn n x) :
    HostForm.awaitsAt nm (pre ++ [he] ++ post) = HostForm.awaitsAt nm (pre ++ post) := by
  unfold HostForm.awaitsAt
  rw [subLog_insert_non_conn nm pre post he hnc]

theorem recordAt_insert_non_conn (cs : Nat → List (Inc Msg)) (pre post : List (HostEv Msg))
    (he : HostEv Msg) (hnc : ∀ n x, he ≠ .conn n x) (nm : Nat) :
    HostForm.recordAt cs (pre ++ [he] ++ post) nm = HostForm.recordAt cs (pre ++ post) nm := by
  unfold HostForm.recordAt
  rw [subLog_insert_non_conn nm pre post he hnc, awaitsAt_insert_non_conn nm pre post he hnc]

theorem held_insert_non_conn (cs : Nat → List (Inc Msg)) (pre post : List (HostEv Msg))
    (he : HostEv Msg) (hnc : ∀ n x, he ≠ .conn n x) :
    HostForm.held cs (pre ++ [he] ++ post) = HostForm.held cs (pre ++ post) := by
  unfold HostForm.held
  rw [names_insert_non_conn pre post he hnc]
  congr 1 <;>
    exact List.flatMap_congr (fun nm _ => by rw [recordAt_insert_non_conn cs pre post he hnc nm])

theorem kept_insert_non_conn (cs : Nat → List (Inc Msg)) (pre post : List (HostEv Msg))
    (he : HostEv Msg) (hnc : ∀ n x, he ≠ .conn n x) :
    HostForm.kept cs (pre ++ [he] ++ post) = HostForm.kept cs (pre ++ post) := by
  unfold HostForm.kept
  rw [names_insert_non_conn pre post he hnc]
  exact List.flatMap_congr (fun nm _ => by
    simp only [HostForm.keptAt, subLog_insert_non_conn nm pre post he hnc,
      awaitsAt_insert_non_conn nm pre post he hnc])

theorem holds_insert_non_conn (cs : Nat → List (Inc Msg)) (pre post : List (HostEv Msg))
    (he : HostEv Msg) (hnc : ∀ n x, he ≠ .conn n x) (nm : Nat) (w : Lookup.Went Address) :
    HostForm.Holds cs (pre ++ [he] ++ post) nm w ↔ HostForm.Holds cs (pre ++ post) nm w := by
  cases w <;> simp only [HostForm.Holds, recordAt_insert_non_conn cs pre post he hnc nm]

theorem tsForNewAt_insert_non_conn (cs : Nat → List (Inc Msg)) (pre post : List (HostEv Msg))
    (he : HostEv Msg) (hnc : ∀ n x, he ≠ .conn n x) (nm : Nat) :
    tsForNewAt cs (pre ++ [he] ++ post) nm = tsForNewAt cs (pre ++ post) nm := by
  simp only [tsForNewAt_eq, subLog_insert_non_conn nm pre post he hnc]

theorem firstMatchingListener_insert_non_conn (cs : Nat → List (Inc Msg)) (pre post : List (HostEv Msg))
    (he : HostEv Msg) (hnc : ∀ n x, he ≠ .conn n x) (pair : Lookup.Pair Address) :
    firstMatchingListener cs (pre ++ [he] ++ post) pair = firstMatchingListener cs (pre ++ post) pair := by
  apply firstMatchingListener_congr_prefix (names_insert_non_conn pre post he hnc)
  intro nm _
  rw [recordAt_insert_non_conn cs pre post he hnc nm]

private theorem hostIdxOfSub_insert_non_conn (nm : Nat) (pre post : List (HostEv Msg))
    (he : HostEv Msg) (hnc : ∀ n x, he ≠ .conn n x) (k : Nat) :
    hostIdxOfSub nm (pre ++ [he] ++ post) k =
      (hostIdxOfSub nm (pre ++ post) k).map (fun i => if i < pre.length then i else i + 1) := by
  induction pre generalizing k with
  | nil =>
    match he with
    | .conn n x => exact absurd rfl (hnc n x)
    | .closed .. | .listen .. | .ignored .. | .discarded .. | .refused .. | .cookie .. | .cookieHeld .. | .dropped .. =>
      simp only [List.nil_append, List.singleton_append, List.length_nil, Nat.not_lt_zero,
        ↓reduceIte, hostIdxOfSub]
  | cons a rest ih =>
    have next (j : Nat) :
        (hostIdxOfSub nm (rest ++ [he] ++ post) j).map (· + 1) =
          ((hostIdxOfSub nm (rest ++ post) j).map (· + 1)).map
            (fun i => if i < rest.length + 1 then i else i + 1) := by
      rw [ih]
      cases hostIdxOfSub nm (rest ++ post) j with
      | none => rfl
      | some i =>
        by_cases lt : i < rest.length
        · simp [lt, Nat.succ_lt_succ lt]
        · have shifted : ¬ i + 1 < rest.length + 1 := by omega
          simp [lt, shifted]
    match a with
    | .conn n _ =>
      cases k <;> by_cases same : n = nm <;>
        simp only [List.cons_append, List.length_cons, hostIdxOfSub, same, ↓reduceIte,
          Option.map_some, Nat.zero_lt_succ] <;> apply next
    | .closed .. | .listen .. | .ignored .. | .discarded .. | .refused .. | .cookie .. | .cookieHeld .. | .dropped .. =>
      simpa only [List.cons_append, List.length_cons, hostIdxOfSub] using next k

theorem take_before_host_insert (pre post : List (HostEv Msg)) (he : HostEv Msg)
    {i : Nat} (before : i ≤ pre.length) :
    (pre ++ [he] ++ post).take i = (pre ++ post).take i := by
  rw [List.append_assoc, List.take_append_of_le_length before, List.take_append_of_le_length before]

theorem take_after_host_insert (pre post : List (HostEv Msg)) (he : HostEv Msg)
    {i : Nat} (after : pre.length ≤ i) :
    (pre ++ [he] ++ post).take (i + 1) = pre ++ [he] ++ post.take (i - pre.length) ∧
      (pre ++ post).take i = pre ++ post.take (i - pre.length) := by
  have inserted : (pre ++ [he]).length ≤ i + 1 := by simp; omega
  constructor
  · rw [List.take_append, List.take_of_length_le inserted]
    simp
  · rw [List.take_append, List.take_of_length_le after]

/-- A host-only event keeps the offer read at each original connection arrival. -/
theorem hostStaleOffer_insert_non_conn (cs : Nat → List (Inc Msg)) (pre post : List (HostEv Msg))
    (he : HostEv Msg) (hnc : ∀ n x, he ≠ .conn n x) (nm : Nat) :
    hostStaleOffer (pre ++ [he] ++ post) cs nm = hostStaleOffer (pre ++ post) cs nm := by
  funext c entryIdx
  unfold hostStaleOffer
  congr 1
  funext prior
  unfold hostOfferAtOffset
  dsimp only
  split
  · rfl
  · cases evIdxOfEntry c.own (entryIdx - (entries c.carried).length) with
    | none => rfl
    | some ownIndex =>
      dsimp only
      rw [hostIdxOfSub_insert_non_conn nm pre post he hnc]
      cases hostIdxOfSub nm (pre ++ post) (prior + ownIndex) with
      | none => rfl
      | some i =>
        by_cases before : i < pre.length
        · simp only [Option.map_some, before, ↓reduceIte]
          rw [take_before_host_insert pre post he before.le]
        · simp only [Option.map_some, before, ↓reduceIte]
          obtain ⟨inserted, original⟩ := take_after_host_insert pre post he (Nat.le_of_not_lt before)
          rw [inserted, original, firstMatchingListener_insert_non_conn cs pre _ he hnc]
          congr 1
          funext n
          exact tsForNewAt_insert_non_conn cs pre _ he hnc n

theorem evOk_insert_non_conn (cs : Nat → List (Inc Msg)) (pre post : List (HostEv Msg))
    (he e : HostEv Msg) (hnc : ∀ n x, he ≠ .conn n x) {dropSynFin : Bool}
    {cookies : Option TcpProtoSpec.Cookie.Keyed} {mmsS : TcpProtoSpec.IpVersion → Nat} :
    HostForm.EvOk mmsS cs (pre ++ [he] ++ post) e dropSynFin cookies ↔
      HostForm.EvOk mmsS cs (pre ++ post) e dropSynFin cookies := by
  cases e with
  | conn nm x =>
    simp only [HostForm.EvOk]
    cases x.ev with
    | entry ent =>
      cases ent with
      | received r m =>
        cases x.pair with
        | none => rfl
        | some p =>
          simp only [held_insert_non_conn cs pre post he hnc, holds_insert_non_conn cs pre post he hnc, tsForNewAt_insert_non_conn cs pre post he hnc]
      | icmp t err =>
        simp only [holds_insert_non_conn cs pre post he hnc]
      | wire event =>
        cases event with
        | closed t cause =>
          cases cause <;> cases x.pair <;>
            simp only [HostForm.HardIcmpCloseOk, subLog_insert_non_conn _ pre post he hnc]
        | _ => cases x.pair <;> rfl
      | _ => cases x.pair <;> rfl
    | dropped _ _ _ =>
      cases x.pair with
      | none => rfl
      | some p => exact holds_insert_non_conn cs pre post he hnc nm (.tcb p)
    | reset _ _ _ =>
      cases x.pair with
      | none => rfl
      | some p => exact holds_insert_non_conn cs pre post he hnc nm (.tcb p)
    | rebuilt _ => cases x.pair <;> rfl
  | closed t a r =>
    simp only [HostForm.EvOk, held_insert_non_conn cs pre post he hnc]
  | listen t nm a r =>
    simp only [HostForm.EvOk, held_insert_non_conn cs pre post he hnc, holds_insert_non_conn cs pre post he hnc, tsForNewAt_insert_non_conn cs pre post he hnc]
  | ignored t a =>
    simp only [HostForm.EvOk, held_insert_non_conn cs pre post he hnc]
  | discarded _ _ _ _ _ => rfl
  | refused _ _ _ _ => rfl
  | cookie _ _ _ | cookieHeld _ _ =>
    simp only [HostForm.EvOk, held_insert_non_conn cs pre post he hnc,
      kept_insert_non_conn cs pre post he hnc]
  | dropped _ _ why =>
    cases why with
    | mappedSyn =>
      simp only [HostForm.EvOk, held_insert_non_conn cs pre post he hnc,
        kept_insert_non_conn cs pre post he hnc]

theorem mem_toHostLog_of_own_time {recvCap : Usize} {key : Std.Array U8 32#usize}
    {tail : List (CallsEv Msg)}
    (hown : ∀ e ∈ tail, (tcpHostForm recvCap deviceMtu key (tcpCookieTags cookieKey)).Own e)
    {b : HostEv Msg} (hb : b ∈ toHostLog tail) {tb : Nat} (htb : b.time = some tb) :
    ∃ ce ∈ tail, ce.time = some tb := by
  induction tail with
  | nil => simp [toHostLog] at hb
  | cons e rest ih =>
    have he_own : (tcpHostForm recvCap deviceMtu key (tcpCookieTags cookieKey)).Own e := hown e List.mem_cons_self
    have hrest_own : ∀ x ∈ rest, (tcpHostForm recvCap deviceMtu key (tcpCookieTags cookieKey)).Own x :=
      fun x hx => hown x (List.mem_cons_of_mem _ hx)
    cases e with
    | host he' =>
      simp only [toHostLog, List.mem_cons] at hb
      rcases hb with rfl | hmem
      · exact ⟨.host b, List.mem_cons_self, htb⟩
      · obtain ⟨ce, hce, htce⟩ := ih hrest_own hmem
        exact ⟨ce, List.mem_cons_of_mem _ hce, htce⟩
    | queueReport nm tr r =>
      simp only [toHostLog, List.mem_cons] at hb
      rcases hb with rfl | hmem
      · exact ⟨.queueReport nm tr r, List.mem_cons_self, by exact htb⟩
      · obtain ⟨ce, hce, htce⟩ := ih hrest_own hmem
        exact ⟨ce, List.mem_cons_of_mem _ hce, htce⟩
    | negativeAdvice nm p tr =>
      simp only [toHostLog, List.mem_cons] at hb
      rcases hb with rfl | hmem
      · exact ⟨.negativeAdvice nm p tr, List.mem_cons_self, by exact htb⟩
      · obtain ⟨ce, hce, htce⟩ := ih hrest_own hmem
        exact ⟨ce, List.mem_cons_of_mem _ hce, htce⟩
    | keepAliveAbortOwe t0 nm0 p tx0 more =>
      simp only [toHostLog, List.mem_cons] at hb
      rcases hb with rfl | rfl | rfl | hmem
      · refine ⟨.keepAliveAbortOwe t0 nm0 p tx0 more, List.mem_cons_self, ?_⟩
        change (some t0 : Option Nat) = some tb at htb; exact htb
      · refine ⟨.keepAliveAbortOwe t0 nm0 p tx0 more, List.mem_cons_self, ?_⟩
        change (some t0 : Option Nat) = some tb at htb; exact htb
      · refine ⟨.keepAliveAbortOwe t0 nm0 p tx0 more, List.mem_cons_self, ?_⟩
        change (some t0 : Option Nat) = some tb at htb; exact htb
      · obtain ⟨ce, hce, htce⟩ := ih hrest_own hmem
        exact ⟨ce, List.mem_cons_of_mem _ hce, htce⟩
    | flushAbort _ _ | sendReply _ _ _ _ | sendConnReply _ _ _ _ _ | deferred _ _ | pullReport _ _ _ | clockTick _
    | droppedReply _ | resolution _ =>
      simp only [toHostLog] at hb
      obtain ⟨ce, hce, htce⟩ := ih hrest_own hb
      exact ⟨ce, List.mem_cons_of_mem _ hce, htce⟩
    | closedOwe _ _ _ _ => exact False.elim (by cases he_own.1)
    | cookieOwe _ _ _ _ => exact False.elim (by cases he_own.1)
    | listenOwe _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | connRstOwe _ _ _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | unsentReply _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | unsentConnReply _ _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | unsentSeg _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | pathLimited _ _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | unmatchedIcmp _ _ => exact False.elim (by cases he_own.1)
    | unmatchedPath _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | abortOwe _ _ _ _ _ | release _ _ _ => exact False.elim (by cases he_own.2)
    | hostRefused _ _ _ => exact False.elim (by cases he_own.2)
    | localSetting _ _ => exact False.elim (by cases he_own.2)
    | upperRefusal _ => exact False.elim (by cases he_own.2)

end TcpLayerTopHandshakeHostSpecs

namespace TcpLayerTopHandshakeArriveDispatch

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopHandshakeHostLog

variable {M Bf Rn Rw Ow : Type}

/-- The live incarnation of a row that holds a 4-tuple (`RowsInv.slot_wf`, last clause). -/
theorem slot_tcb_inc {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) (hft : HasFourTuple row.state) :
    ∃ inc, (cs (slotRecordId i row)).getLast? = some inc ∧
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc ∧
      row.generation.val > 0 := by
  obtain ⟨inc, hlast, hrm, hpos⟩ := ((hrows.slot_wf i row hslot).connected hft).matched
  exact ⟨inc, hlast, hrm, hpos⟩

/-- An unended log whose last OPEN is not passive, but which has an OPEN, was opened actively. -/
private theorem activeOpen_of_open_not_listens (l : List (Ev Msg))
    (hany : (entries l).any Entry.openCall = true) (hnl : listens l = false) :
    activeOpen l = true := by
  unfold activeOpen
  unfold listens at hnl
  generalize entries l = tr at hany hnl ⊢
  unfold lastCall at hnl ⊢
  induction tr using List.reverseRecOn with
  | nil => simp at hany
  | append_singleton tr e ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons] at hnl ⊢
    cases e with
    | user t c =>
      cases c with
      | openActive la rb rt => rfl
      | openPassive la => simp at hnl
      | _ =>
        simp only [List.any_append, List.any_cons, List.any_nil, Entry.openCall, Bool.or_false] at hany
        exact ih hany hnl
    | _ =>
      simp only [List.any_append, List.any_cons, List.any_nil, Entry.openCall, Bool.or_false] at hany
      exact ih hany hnl

/-! ## Exact bridge between `HostForm.held` / `recordAt` and `SlotSome` -/

theorem current_of_active_row {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hlast : (cs (slotRecordId i row)).getLast? = some inc)
    (hrm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc) :
    current (cs (slotRecordId i row)) (subLog (slotRecordId i row) (toHostLog l)).length =
      some (inc, inc.log) := by
  let nm := slotRecordId i row
  have hrec := hreads.1 nm hrm.in_names
  have htot : (subLog nm (toHostLog l)).length = totalOwn (cs nm) := by
    simpa [totalOwn] using congrArg List.length hrec.2.2.2.2.2.1
  have hne : cs nm ≠ [] := fun h0 => by rw [h0] at hlast; cases hlast
  have hsplit : cs nm = (cs nm).dropLast ++ [inc] := by
    have h1 := (List.dropLast_append_getLast hne).symm
    have h2 : (cs nm).getLast hne = inc := by
      have := List.getLast?_eq_some_getLast hne
      rw [hlast] at this
      exact (Option.some.inj this).symm
    rwa [h2] at h1
  rw [htot, hsplit, current_end]
  rfl

theorem recordAt_listen {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn Bf Rn}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s i row) (hlis : row.state = .Listen) :
    recordAt cs (toHostLog l) (slotRecordId i row) =
      ⟨[], [⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩]⟩ := by
  obtain ⟨-, inc, hlast, hrm, -⟩ := (hrows.slot_wf i row hslot).listener hlis
  have hcur := current_of_active_row hreads hlast hrm
  obtain ⟨hl_t, -, -, haw, -⟩ := hrm.listen_sync hlis
  have hph : phase inc.agreed inc.proto = .start := by
    rw [hrm.phase_eq, rowPhase, hlis]
  unfold recordAt stateOf
  rw [hcur, haw]
  change (if ended inc.proto then _ else if phase inc.agreed inc.proto == .start then _ else _) = _
  rw [hrm.not_ended, hph, hl_t]
  rfl

theorem recordAt_tcb {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn Bf Rn}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s i row) (hft : HasFourTuple row.state) :
    recordAt cs (toHostLog l) (slotRecordId i row) = ⟨[endsToPair row.ends], []⟩ := by
  obtain ⟨inc, hlast, hrm, -⟩ := slot_tcb_inc hrows hslot hft
  have hcur := current_of_active_row hreads hlast hrm
  have hpair : inc.pair = endsToPair row.ends := (hrm.pair_eq hft).symm
  unfold recordAt stateOf
  rw [hcur]
  change (if ended inc.proto then _ else if phase inc.agreed inc.proto == .start then _ else _) = _
  rw [hrm.not_ended]
  by_cases hph : phase inc.agreed inc.proto = .start
  · have hst : row.state = .SynSent := by
      have h1 : rowPhase row = .start := hrm.phase_eq.symm.trans hph
      unfold rowPhase at h1
      cases hst : row.state with
      | SynSent => rfl
      | Closed => simp [HasFourTuple, hst] at hft
      | Listen => simp [HasFourTuple, hst] at hft
      | _ => rw [hst] at h1; simp at h1
    have hnl : listens inc.log = false := (hrm.live_sync hft).2 hst
    have hlive := (hrm.live_sync hft).1
    have hph' : phase inc.agreed (proj (entries inc.log)) = .start := hph
    have hany : (entries inc.log).any Entry.openCall = true := by
      unfold connectionLive at hlive
      simp only [hph', bne_self_eq_false, Bool.and_false, Bool.or_false, Bool.and_eq_true] at hlive
      exact hlive.1
    have hao := activeOpen_of_open_not_listens inc.log hany hnl
    simp [hph, hnl, hao, hpair]
  · simp [hph, hpair]

theorem recordAt_of_mem_names {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    {nm : Nat} (hnm : nm ∈ names (toHostLog l)) :
    (recordAt cs (toHostLog l) nm = ⟨[], []⟩) ∨
    (∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ row.state = .Listen ∧
      recordAt cs (toHostLog l) nm =
        ⟨[], [⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩]⟩) ∨
    (∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ HasFourTuple row.state ∧
      recordAt cs (toHostLog l) nm = ⟨[endsToPair row.ends], []⟩) := by
  have hrec := hreads.1 nm hnm
  obtain ⟨c0, rest, hcs_eq, -, -⟩ := hrec.1
  have hne : cs nm ≠ [] := by rw [hcs_eq]; simp
  obtain ⟨inc, hlast⟩ : ∃ inc, (cs nm).getLast? = some inc :=
    ⟨(cs nm).getLast hne, List.getLast?_eq_some_getLast hne⟩
  have hinc_mem : inc ∈ cs nm := List.mem_of_getLast? hlast
  have htot : (subLog nm (toHostLog l)).length = totalOwn (cs nm) := by
    simpa [totalOwn] using congrArg List.length hrec.2.2.2.2.2.1
  have hcur : current (cs nm) (subLog nm (toHostLog l)).length = some (inc, inc.log) := by
    have hsplit : cs nm = (cs nm).dropLast ++ [inc] := by
      have h1 := (List.dropLast_append_getLast hne).symm
      have h2 : (cs nm).getLast hne = inc := by
        have := List.getLast?_eq_some_getLast hne
        rw [hlast] at this
        exact (Option.some.inj this).symm
      rwa [h2] at h1
    rw [htot, hsplit, current_end]
    rfl
  by_cases hact : ActiveRowOwns deviceMtu mem laws s l nm inc
  · obtain ⟨i, row, hslot, hne_cl, hid, hrm⟩ := hact
    cases hst : row.state with
    | Closed => exact absurd hst hne_cl
    | Listen =>
      right; left
      refine ⟨i, row, hslot, hid, hst, ?_⟩
      rw [← hid]; exact recordAt_listen hreads hrows hslot hst
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      right; right
      have hft : HasFourTuple row.state := by simp [HasFourTuple, hst]
      refine ⟨i, row, hslot, hid, hft, ?_⟩
      rw [← hid]; exact recordAt_tcb hreads hrows hslot hft
  · left
    have hend := (hrows.closed_inc_ended nm hnm inc hinc_mem hact).1
    unfold recordAt stateOf
    rw [hcur]
    change (if ended inc.proto then _ else _) = _
    rw [hend]
    rfl

theorem mem_held_tcbs_iff {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (p : Lookup.Pair AddressesRoutes.Address) :
    p ∈ (held cs (toHostLog l)).tcbs ↔
      ∃ i row, SlotSome mem s i row ∧ HasFourTuple row.state ∧
        endsToPair row.ends = p := by
  simp only [held, List.mem_flatMap]
  constructor
  · rintro ⟨nm, hnm, hp⟩
    rcases recordAt_of_mem_names hreads hrows hnm with h0 | ⟨_, _, _, _, _, h0⟩ | ⟨i, row, hslot, _, hft, h0⟩
    · rw [h0] at hp; cases hp
    · rw [h0] at hp; cases hp
    · rw [h0] at hp
      simp only [List.mem_singleton] at hp
      exact ⟨i, row, hslot, hft, hp.symm⟩
  · rintro ⟨i, row, hslot, hft, hpeq⟩
    obtain ⟨inc, -, hrm, -⟩ := slot_tcb_inc hrows hslot hft
    refine ⟨slotRecordId i row, hrm.in_names, ?_⟩
    rw [recordAt_tcb hreads hrows hslot hft, hpeq]
    exact List.mem_singleton_self _

theorem mem_held_listening_iff {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (w : Lookup.Awaits AddressesRoutes.Address) :
    w ∈ (held cs (toHostLog l)).listening ↔
      ∃ i row, SlotSome mem s i row ∧ row.state = .Listen ∧
        ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ = w := by
  simp only [held, List.mem_flatMap]
  constructor
  · rintro ⟨nm, hnm, hw⟩
    rcases recordAt_of_mem_names hreads hrows hnm with h0 | ⟨i, row, hslot, _, hlis, h0⟩ | ⟨_, _, _, _, _, h0⟩
    · rw [h0] at hw; cases hw
    · rw [h0] at hw
      simp only [List.mem_singleton] at hw
      exact ⟨i, row, hslot, hlis, hw.symm⟩
    · rw [h0] at hw; cases hw
  · rintro ⟨i, row, hslot, hlis, hweq⟩
    obtain ⟨-, inc, -, hrm, -⟩ := (hrows.slot_wf i row hslot).listener hlis
    refine ⟨slotRecordId i row, hrm.in_names, ?_⟩
    rw [recordAt_listen hreads hrows hslot hlis, hweq]
    exact List.mem_singleton_self _

end TcpLayerTopHandshakeArriveDispatch
