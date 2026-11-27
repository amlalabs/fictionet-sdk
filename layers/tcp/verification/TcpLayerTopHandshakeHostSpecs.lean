import TcpLayerTopHandshakeConnSpecs
import TcpLayerTopHandshakeHostLog
import TcpSegment
import TcpLayerTopArriveOver

/-! # Phase 1 (`Handshake`) host-call refusal `CallObl`, unmatched ICMP `ArriveObl`, and non-conn `HostEv` stepper

Reusable invariant-independent `*_spec` and `TcpTopRel` stepping lemmas (named projections only):
* `tcp_error_of_spec`, `bound_of_spec`,
* `report_unmatched_spec` and `arrive_icmp_unmatched` (complete `ArriveObl` for unmatched ICMP),
* `call_open_active_refused_*` (complete `CallObl` for all 6 refusal branches of `OpenActive`),
* `call_open_passive_refused_*` (complete `CallObl` for all non-`PortInUse` refusal branches of `OpenPassive`),
* `step_host_non_conn_event`: general `TcpTopRel` stepper for any non-`.conn`, non-reply `HostEv`
  (`.discarded`, `.ignored`, `.refused`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeHostSpecs

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

/-! ## `tcp_error_of` and `bound_of` -/

theorem tcp_error_of_spec (e : user.CallError) :
    ∃ te, tcp_error_of e = ok te ∧
      (e ≠ .PortInUse → ∃ err, tcpErrorMatches te err) ∧
      (e = .PortInUse → te = .PortInUse) := by
  unfold tcp_error_of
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
  | PortInUse =>
    exact ⟨.PortInUse, rfl, fun h => False.elim (h rfl), fun _ => rfl⟩

theorem bound_of_spec (b : fictionet_interface_streams.tcp.TcpBound) :
    ∃ cb, bound_of b = ok cb ∧
      match b, cb with
      | .Any, .Any => True
      | .V4 a, .V4 a' => a = a'
      | .V6 a, .V6 a' => a = a'
      | _, _ => False := by
  unfold bound_of
  cases b with
  | Any => exact ⟨.Any, rfl, trivial⟩
  | V4 _ => exact ⟨_, rfl, rfl⟩
  | V6 _ => exact ⟨_, rfl, rfl⟩

/-! ## `Tcp.report` unmatched case and `arrive_icmp_unmatched` -/

theorem errored_quoted_spec (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ q, fictionet_interface_datagrams.ErroredSharedASliceU8.quoted e = ok q ∧
      q.val = if e.upper.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length then
        e.packet.val.slice e.upper.val e.«end».val else [] := by
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.quoted
  simp only [lift, bind_ok]
  have hcast : ∀ x : U32, (UScalar.cast .Usize x).val = x.val := fun x => by
    rw [UScalar.cast_val_eq]
    have hx := x.hBounds
    rcases System.Platform.numBits_eq with h | h <;> (simp [UScalarTy.numBits, h] at hx ⊢; try omega)
  obtain ⟨q, hq, hqv⟩ := within_spec e.packet (UScalar.cast .Usize e.upper) (UScalar.cast .Usize e.«end»)
  rw [hcast, hcast] at hqv
  exact ⟨q, hq, hqv⟩

theorem errored_original_header_spec (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ orig, fictionet_interface_datagrams.ErroredSharedASliceU8.original_header e = ok orig := by
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.original_header
  simp only [lift, bind_ok]
  obtain ⟨orig, horig, -⟩ := within_spec e.packet
    (core.num.Usize.saturating_add (UScalar.cast .Usize e.start) 8#usize)
    (UScalar.cast .Usize e.upper)
  exact ⟨orig, horig⟩

/-- `ArriveObl` for any `Up.Upward (.Error _ e)` where `Tcp.report` leaves
`{ s with clock := eff }` unchanged (short quote, invalid quoted IP header, or no matching connection). -/
theorem arrive_icmp_unmatched_with {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (hRel : TcpTopRel mem laws config key s l h)
    (icmp : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (l ++ [.unmatchedIcmp ((tcpHostForm config.receive_bytes key).clock l now) (tcpErroredOf e)]))
    (hrep : ∀ eff : U64, Tcp.report mem { s with clock := eff } e = ok { s with clock := eff })
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key
      (TcpLayerTopArriveOver.RowsKeptAt mem laws config key s cs) s l h now (.Upward (.Error p e)) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  let t := (tcpHostForm config.receive_bytes key).clock l now
  let ev : CallsEv Msg := .unmatchedIcmp t (tcpErroredOf e)
  have harr : (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (.Done, s1) := by
    simp only [tcpTakes,
      Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive,
      hclk, bind_ok, uncurry_apply_pair]
    rw [hrep eff, bind_ok]
  obtain ⟨hRel', hAt, hOT, hwit⟩ := step_noop_event_with (xs := [.below (.Upward (.Error p e))]) now eff ev hRel heff rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ h => by simp [ev] at h) icmp
    (by simp [ev, CallsEv.below, tookBelow, tcpReading])
    (by simp [ev, CallsEv.above, tookAbove])
    (by simp [ev, CallsEv.up, ups])
    (by simp [ev, CallsEv.down, downs]) hreads hrows hnb hdue
  exact ⟨.Done, s1, harr, trivial, Or.inl ⟨[ev], ⟨hRel', rfl, hwit⟩, hAt, hOT, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

/-- `arrive_icmp_unmatched_with` at the relation's own witness. -/
theorem arrive_icmp_unmatched {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (hRel : TcpTopRel mem laws config key s l h)
    (icmp : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (l ++ [.unmatchedIcmp ((tcpHostForm config.receive_bytes key).clock l now) (tcpErroredOf e)]))
    (hrep : ∀ eff : U64, Tcp.report mem { s with clock := eff } e = ok { s with clock := eff }) :
    ArriveObl mem laws config key s l h now (.Upward (.Error p e)) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  exact TcpLayerTopArriveOver.ArriveOblOver.toArriveObl_of_rowsKept
    (arrive_icmp_unmatched_with now p e hRel icmp hrep hreads hrows hnb hdue)

/-! ## `CallObl` discharges for all refusal branches of `OpenActive` -/

theorem call_open_active_refused_invalid_remote {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data out : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet : network_of la ra = ok none) :
    CallObl mem laws config key s l h now (.OpenActive row la lp ra rp, data, out) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
      ok ((.Refused .InvalidRemote, out), s1) :=
    tcpHostApi_call_eq (by
      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      simp only [Tcp.host_open_active, hnet, bind_ok, uncurry_apply_pair])
  exact call_refused_of_rowsEquiv now eff (.OpenActive row la lp ra rp) data out .InvalidRemote
    .invalidRemote hRel heff hcall (tcpRowsEquiv_refl mem s1) trivial

theorem call_open_active_refused_no_slot {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data out : Slice U8)
    (net : fictionet_proto_tcp.segment.Network)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet : network_of la ra = ok (some net))
    (hnone : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows row = ok none) :
    CallObl mem laws config key s l h now (.OpenActive row la lp ra rp, data, out) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hrows : s1.rows = s.rows := rfl
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
      ok ((.Refused .InsufficientResources, out), s1) :=
    tcpHostApi_call_eq (by
      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      simp only [Tcp.host_open_active, hrows, hnet, hnone, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, ↓reduceIte])
  exact call_refused_of_rowsEquiv now eff (.OpenActive row la lp ra rp) data out .InsufficientResources
    .insufficientResources hRel heff hcall (tcpRowsEquiv_refl mem s1) trivial

theorem call_open_active_refused_conflicts {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data out : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (c : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet : network_of la ra = ok (some net))
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows row = ok (some c))
    (hconf : Tcp.connect_conflicts mem s row { network := net, local_port := lp, remote_port := rp } = ok true) :
    CallObl mem laws config key s l h now (.OpenActive row la lp ra rp, data, out) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hrows : s1.rows = s.rows := rfl
  have hconf1 : Tcp.connect_conflicts mem s1 row { network := net, local_port := lp, remote_port := rp } = ok true := by
    simpa [Tcp.connect_conflicts, s1] using hconf
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
      ok ((.Refused .ConnectionAlreadyExists, out), s1) :=
    tcpHostApi_call_eq (by
      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      simp only [Tcp.host_open_active, hrows, hnet, hrow, hconf1, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
  exact call_refused_of_rowsEquiv now eff (.OpenActive row la lp ra rp) data out .ConnectionAlreadyExists
    .connectionAlreadyExists hRel heff hcall (tcpRowsEquiv_refl mem s1) trivial

theorem call_open_active_refused_listen {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data out : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (c : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet : network_of la ra = ok (some net))
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows row = ok (some c))
    (hconf : Tcp.connect_conflicts mem s row { network := net, local_port := lp, remote_port := rp } = ok false)
    (hlis : c.state = .Listen) :
    CallObl mem laws config key s l h now (.OpenActive row la lp ra rp, data, out) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hrows : s1.rows = s.rows := rfl
  have hconf1 : Tcp.connect_conflicts mem s1 row { network := net, local_port := lp, remote_port := rp } = ok false := by
    simpa [Tcp.connect_conflicts, s1] using hconf
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
      ok ((.Refused .InsufficientResources, out), s1) :=
    tcpHostApi_call_eq (by
      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      simp only [Tcp.host_open_active, hrows, hnet, hrow, hconf1, hlis, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
  exact call_refused_of_rowsEquiv now eff (.OpenActive row la lp ra rp) data out .InsufficientResources
    .insufficientResources hRel heff hcall (tcpRowsEquiv_refl mem s1) trivial

theorem call_open_active_refused_conn {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data out : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (c : conn.Conn Bf Rn) (e : user.CallError)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet : network_of la ra = ok (some net))
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows row = ok (some c))
    (hconf : Tcp.connect_conflicts mem s row { network := net, local_port := lp, remote_port := rp } = ok false)
    (hnlis : c.state ≠ .Listen)
    (href : user.Conn.open_active_refusal c { network := net, local_port := lp, remote_port := rp } = ok (some e))
    (hne : e ≠ .PortInUse) :
    CallObl mem laws config key s l h now (.OpenActive row la lp ra rp, data, out) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hrows : s1.rows = s.rows := rfl
  have hconf1 : Tcp.connect_conflicts mem s1 row { network := net, local_port := lp, remote_port := rp } = ok false := by
    simpa [Tcp.connect_conflicts, s1] using hconf
  obtain ⟨te, hte, hmatch_fn, -⟩ := tcp_error_of_spec e
  obtain ⟨err, herr⟩ := hmatch_fn hne
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
      ok ((.Refused te, out), s1) :=
    tcpHostApi_call_eq (by
      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      cases hst : c.state with
      | Listen => exact absurd hst hnlis
      | Closed | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
        simp only [Tcp.host_open_active, hrows, hnet, hrow, hconf1, hst,
          bind_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
        rw [← hst]
        simp only [href, hte, bind_ok, uncurry_apply_pair])
  exact call_refused_of_rowsEquiv now eff (.OpenActive row la lp ra rp) data out te err
    hRel heff hcall (tcpRowsEquiv_refl mem s1) herr

theorem call_open_active_refused_not_reusable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data out : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (c : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet : network_of la ra = ok (some net))
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows row = ok (some c))
    (hconf : Tcp.connect_conflicts mem s row { network := net, local_port := lp, remote_port := rp } = ok false)
    (hnlis : c.state ≠ .Listen)
    (href : user.Conn.open_active_refusal c { network := net, local_port := lp, remote_port := rp } = ok none)
    (hreus : Tcp.row_reusable mem s row = ok false) :
    CallObl mem laws config key s l h now (.OpenActive row la lp ra rp, data, out) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hrows : s1.rows = s.rows := rfl
  have hconf1 : Tcp.connect_conflicts mem s1 row { network := net, local_port := lp, remote_port := rp } = ok false := by
    simpa [Tcp.connect_conflicts, s1] using hconf
  have hreus1 : Tcp.row_reusable mem s1 row = ok false := by simpa [Tcp.row_reusable, s1] using hreus
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
      ok ((.Refused .InsufficientResources, out), s1) :=
    tcpHostApi_call_eq (by
      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      cases hst : c.state with
      | Listen => exact absurd hst hnlis
      | Closed | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
        simp only [Tcp.host_open_active, hrows, hnet, hrow, hconf1, hst,
          bind_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
        rw [← hst]
        simp only [href, hreus1, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte])
  exact call_refused_of_rowsEquiv now eff (.OpenActive row la lp ra rp) data out .InsufficientResources
    .insufficientResources hRel heff hcall (tcpRowsEquiv_refl mem s1) trivial

theorem call_open_active_refused_owed_matches {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data out : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (c : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet : network_of la ra = ok (some net))
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows row = ok (some c))
    (hconf : Tcp.connect_conflicts mem s row { network := net, local_port := lp, remote_port := rp } = ok false)
    (hnlis : c.state ≠ .Listen)
    (href : user.Conn.open_active_refusal c { network := net, local_port := lp, remote_port := rp } = ok none)
    (hreus : Tcp.row_reusable mem s row = ok true)
    (howed : Tcp.owed_matches_ends mem s { network := net, local_port := lp, remote_port := rp } = ok true) :
    CallObl mem laws config key s l h now (.OpenActive row la lp ra rp, data, out) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hrows : s1.rows = s.rows := rfl
  have hconf1 : Tcp.connect_conflicts mem s1 row { network := net, local_port := lp, remote_port := rp } = ok false := by
    simpa [Tcp.connect_conflicts, s1] using hconf
  have hreus1 : Tcp.row_reusable mem s1 row = ok true := by simpa [Tcp.row_reusable, s1] using hreus
  have howed1 : Tcp.owed_matches_ends mem s1 { network := net, local_port := lp, remote_port := rp } = ok true := by
    simpa [Tcp.owed_matches_ends, s1] using howed
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
      ok ((.Refused .InsufficientResources, out), s1) :=
    tcpHostApi_call_eq (by
      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      cases hst : c.state with
      | Listen => exact absurd hst hnlis
      | Closed | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
        simp only [Tcp.host_open_active, hrows, hnet, hrow, hconf1, hst,
          bind_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
        rw [← hst]
        simp only [href, hreus1, howed1, bind_ok, uncurry_apply_pair, ↓reduceIte])
  exact call_refused_of_rowsEquiv now eff (.OpenActive row la lp ra rp) data out .InsufficientResources
    .insufficientResources hRel heff hcall (tcpRowsEquiv_refl mem s1) trivial

/-! ## `CallObl` discharges for all non-`PortInUse` refusal branches of `OpenPassive` -/

theorem call_open_passive_refused_no_slot {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (data out : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnone : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows row = ok none) :
    CallObl mem laws config key s l h now (.OpenPassive row lp bound, data, out) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hrows : s1.rows = s.rows := rfl
  obtain ⟨cb, hcb, -⟩ := bound_of_spec bound
  have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data, out) =
      ok ((.Refused .InsufficientResources, out), s1) :=
    tcpHostApi_call_eq (by
      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      simp only [Tcp.host_open_passive, hrows, hcb, hnone, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, ↓reduceIte])
  exact call_refused_of_rowsEquiv now eff (.OpenPassive row lp bound) data out .InsufficientResources
    .insufficientResources hRel heff hcall (tcpRowsEquiv_refl mem s1) trivial

theorem call_open_passive_refused_conn {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (cb : conn.Bound)
    (data out : Slice U8) (c : conn.Conn Bf Rn) (e : user.CallError)
    (hRel : TcpTopRel mem laws config key s l h)
    (hcb : bound_of bound = ok cb)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows row = ok (some c))
    (hconf : Tcp.listen_conflicts mem s row lp cb = ok false)
    (href : user.Conn.open_passive_refusal c = ok (some e))
    (hne : e ≠ .PortInUse) :
    CallObl mem laws config key s l h now (.OpenPassive row lp bound, data, out) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hrows : s1.rows = s.rows := rfl
  have hconf1 : Tcp.listen_conflicts mem s1 row lp cb = ok false := by simpa [Tcp.listen_conflicts, s1] using hconf
  obtain ⟨te, hte, hmatch_fn, -⟩ := tcp_error_of_spec e
  obtain ⟨err, herr⟩ := hmatch_fn hne
  have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data, out) =
      ok ((.Refused te, out), s1) :=
    tcpHostApi_call_eq (by
      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      simp only [Tcp.host_open_passive, hrows, hcb, hrow, hconf1, href, hte, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
  exact call_refused_of_rowsEquiv now eff (.OpenPassive row lp bound) data out te err
    hRel heff hcall (tcpRowsEquiv_refl mem s1) herr

theorem call_open_passive_refused_not_reusable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (cb : conn.Bound)
    (data out : Slice U8) (c : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hcb : bound_of bound = ok cb)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows row = ok (some c))
    (hconf : Tcp.listen_conflicts mem s row lp cb = ok false)
    (href : user.Conn.open_passive_refusal c = ok none)
    (hreus : Tcp.row_reusable mem s row = ok false) :
    CallObl mem laws config key s l h now (.OpenPassive row lp bound, data, out) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hrows : s1.rows = s.rows := rfl
  have hconf1 : Tcp.listen_conflicts mem s1 row lp cb = ok false := by simpa [Tcp.listen_conflicts, s1] using hconf
  have hreus1 : Tcp.row_reusable mem s1 row = ok false := by simpa [Tcp.row_reusable, s1] using hreus
  have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data, out) =
      ok ((.Refused .InsufficientResources, out), s1) :=
    tcpHostApi_call_eq (by
      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      simp only [Tcp.host_open_passive, hrows, hcb, hrow, hconf1, href, hreus1, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
  exact call_refused_of_rowsEquiv now eff (.OpenPassive row lp bound) data out .InsufficientResources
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
    | closed _ _ _ | listen _ _ _ _ | ignored _ _ | discarded _ _ _ _ _ | refused _ _ _ _ =>
      simp [HostForm.subLog, ih]

theorem names_snoc_non_conn (hl : List (HostEv Msg)) (he : HostEv Msg)
    (hnc : ∀ nm x, he ≠ .conn nm x) :
    HostForm.names (hl ++ [he]) = HostForm.names hl := by
  rw [names_append]
  have h1 : HostForm.names [he] = [] := by
    cases he with
    | conn nm x => exact False.elim (hnc nm x rfl)
    | closed _ _ _ | listen _ _ _ _ | ignored _ _ | discarded _ _ _ _ _ | refused _ _ _ _ => rfl
  rw [h1, List.append_nil]

theorem subLog_snoc_non_conn (nm : Nat) (hl : List (HostEv Msg)) (he : HostEv Msg)
    (hnc : ∀ n x, he ≠ .conn n x) :
    HostForm.subLog nm (hl ++ [he]) = HostForm.subLog nm hl := by
  rw [subLog_append]
  have h1 : HostForm.subLog nm [he] = [] := by
    cases he with
    | conn n x => exact False.elim (hnc n x rfl)
    | closed _ _ _ | listen _ _ _ _ | ignored _ _ | discarded _ _ _ _ _ | refused _ _ _ _ => rfl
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

private theorem hostPrefixAt_cons_non_conn (n : Nat) (e : HostEv Msg) (he : ∀ m x, e ≠ .conn m x)
    (L : List (HostEv Msg)) (k : Nat) :
    HostForm.hostPrefixAt n (e :: L) k = e :: HostForm.hostPrefixAt n L k := by
  cases e with
  | conn m x => exact absurd rfl (he m x)
  | _ => rfl

/-- The host prefix before a record's `k`-th event, with a host event that is
no `.conn` inserted into the log: the same prefix, or the same prefix with
that event inserted in the same place. -/
theorem hostPrefixAt_insert_non_conn (n : Nat) (A B : List (HostEv Msg)) (he : HostEv Msg)
    (hnc : ∀ nm x, he ≠ .conn nm x) (k : Nat) :
    ∃ P Q, HostForm.hostPrefixAt n (A ++ B) k = P ++ Q ∧
      (HostForm.hostPrefixAt n (A ++ [he] ++ B) k = P ++ Q ∨
        HostForm.hostPrefixAt n (A ++ [he] ++ B) k = P ++ [he] ++ Q) := by
  induction A generalizing k with
  | nil =>
    refine ⟨[], HostForm.hostPrefixAt n B k, by simp, Or.inr ?_⟩
    simp only [List.nil_append, List.singleton_append]
    exact hostPrefixAt_cons_non_conn n he hnc B k
  | cons e A ih =>
    simp only [List.cons_append]
    by_cases hc : ∃ m x, e = .conn m x
    · obtain ⟨m, x, rfl⟩ := hc
      by_cases hm : m = n
      · subst hm
        by_cases hk : k ≤ 1
        · exact ⟨[], [], by simp [HostForm.hostPrefixAt, hk],
            Or.inl (by simp [HostForm.hostPrefixAt, hk])⟩
        · obtain ⟨P, Q, h1, h2⟩ := ih (k - 1)
          refine ⟨.conn m x :: P, Q, by simp [HostForm.hostPrefixAt, hk, h1], ?_⟩
          rcases h2 with h2 | h2
          · exact Or.inl (by simp only [List.append_assoc, List.singleton_append] at h2; simp [HostForm.hostPrefixAt, hk, h2])
          · exact Or.inr (by simp only [List.append_assoc, List.singleton_append] at h2; simp [HostForm.hostPrefixAt, hk, h2])
      · obtain ⟨P, Q, h1, h2⟩ := ih k
        refine ⟨.conn m x :: P, Q, by simp [HostForm.hostPrefixAt, hm, h1], ?_⟩
        rcases h2 with h2 | h2
        · exact Or.inl (by simp only [List.append_assoc, List.singleton_append] at h2; simp [HostForm.hostPrefixAt, hm, h2])
        · exact Or.inr (by simp only [List.append_assoc, List.singleton_append] at h2; simp [HostForm.hostPrefixAt, hm, h2])
    · have hne : ∀ m x, e ≠ .conn m x := fun m x h => hc ⟨m, x, h⟩
      obtain ⟨P, Q, h1, h2⟩ := ih k
      refine ⟨e :: P, Q, by rw [hostPrefixAt_cons_non_conn n e hne, h1]; rfl, ?_⟩
      rw [hostPrefixAt_cons_non_conn n e hne]
      rcases h2 with h2 | h2
      · exact Or.inl (by rw [h2]; rfl)
      · exact Or.inr (by rw [h2]; rfl)

/-- `ToListenOk`'s blocked condition does not see a host event that is no `.conn`. -/
theorem blocked_insert_iff (A B : List (HostEv Msg)) (he : HostEv Msg)
    (hnc : ∀ nm x, he ≠ .conn nm x) (cs : Nat → List (Inc Msg)) (n k : Nat) :
    ((∃ aw, HostForm.awaitsAt n (HostForm.hostPrefixAt n (A ++ [he] ++ B) k) = some aw ∧
        HostForm.otherListenerAt cs (HostForm.hostPrefixAt n (A ++ [he] ++ B) k) n aw) ↔
      (∃ aw, HostForm.awaitsAt n (HostForm.hostPrefixAt n (A ++ B) k) = some aw ∧
        HostForm.otherListenerAt cs (HostForm.hostPrefixAt n (A ++ B) k) n aw)) := by
  obtain ⟨P, Q, h1, h2⟩ := hostPrefixAt_insert_non_conn n A B he hnc k
  rw [h1]
  rcases h2 with h2 | h2
  · rw [h2]
  · rw [h2]
    unfold HostForm.otherListenerAt
    simp only [awaitsAt_insert_non_conn n P Q he hnc, names_insert_non_conn P Q he hnc,
      recordAt_insert_non_conn cs P Q he hnc]

theorem held_insert_non_conn (cs : Nat → List (Inc Msg)) (pre post : List (HostEv Msg))
    (he : HostEv Msg) (hnc : ∀ n x, he ≠ .conn n x) :
    HostForm.held cs (pre ++ [he] ++ post) = HostForm.held cs (pre ++ post) := by
  unfold HostForm.held
  rw [names_insert_non_conn pre post he hnc]
  congr 1 <;>
    exact List.flatMap_congr (fun nm _ => by rw [recordAt_insert_non_conn cs pre post he hnc nm])

theorem holds_insert_non_conn (cs : Nat → List (Inc Msg)) (pre post : List (HostEv Msg))
    (he : HostEv Msg) (hnc : ∀ n x, he ≠ .conn n x) (nm : Nat) (w : Lookup.Went Address) :
    HostForm.Holds cs (pre ++ [he] ++ post) nm w ↔ HostForm.Holds cs (pre ++ post) nm w := by
  cases w <;> simp only [HostForm.Holds, recordAt_insert_non_conn cs pre post he hnc nm]

theorem evOk_insert_non_conn (cs : Nat → List (Inc Msg)) (pre post : List (HostEv Msg))
    (he e : HostEv Msg) (hnc : ∀ n x, he ≠ .conn n x) :
    HostForm.EvOk cs (pre ++ [he] ++ post) e ↔ HostForm.EvOk cs (pre ++ post) e := by
  have htimestamp (nm : Nat) :
      tsForNewAt cs (pre ++ [he] ++ post) nm = tsForNewAt cs (pre ++ post) nm := by
    unfold tsForNewAt
    rw [subLog_insert_non_conn nm pre post he hnc]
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
          simp only [held_insert_non_conn cs pre post he hnc, holds_insert_non_conn cs pre post he hnc, htimestamp]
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
  | closed t a r =>
    simp only [HostForm.EvOk, held_insert_non_conn cs pre post he hnc]
  | listen t nm a r =>
    simp only [HostForm.EvOk, held_insert_non_conn cs pre post he hnc, holds_insert_non_conn cs pre post he hnc, htimestamp]
  | ignored t a =>
    simp only [HostForm.EvOk, held_insert_non_conn cs pre post he hnc]
  | discarded _ _ _ _ _ => rfl
  | refused _ _ _ _ => rfl

theorem mem_toHostLog_of_own_time {recvCap : Usize} {key : Std.Array U8 32#usize}
    {tail : List (CallsEv Msg)}
    (hown : ∀ e ∈ tail, (tcpHostForm recvCap key).Own e)
    {b : HostEv Msg} (hb : b ∈ toHostLog tail) {tb : Nat} (htb : b.time = some tb) :
    ∃ ce ∈ tail, ce.time = some tb := by
  induction tail with
  | nil => simp [toHostLog] at hb
  | cons e rest ih =>
    have he_own : (tcpHostForm recvCap key).Own e := hown e List.mem_cons_self
    have hrest_own : ∀ x ∈ rest, (tcpHostForm recvCap key).Own x :=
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
    | flushAbort _ _ | sendReply _ _ _ _ | sendConnReply _ _ _ _ _ | deferred _ _ | pullReport _ _ _ | clockTick _ =>
      simp only [toHostLog] at hb
      obtain ⟨ce, hce, htce⟩ := ih hrest_own hb
      exact ⟨ce, List.mem_cons_of_mem _ hce, htce⟩
    | closedOwe _ _ _ _ => exact False.elim (by cases he_own.1)
    | listenOwe _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | connRstOwe _ _ _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | unsentReply _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | unsentConnReply _ _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | unsentSeg _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | unmatchedIcmp _ _ => exact False.elim (by cases he_own.1)
    | unmatchedPath _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | abortOwe _ _ _ _ _ => exact False.elim (by cases he_own.2)
    | hostRefused _ _ _ => exact False.elim (by cases he_own.2)
    | localSetting _ _ => exact False.elim (by cases he_own.2)
    | upperRefusal _ => exact False.elim (by cases he_own.2)

/-- Step `TcpTopRel`, `At`, and `OnTime` across any single `.host he` event
where `he` is NOT `.conn` and carries no deferred reply (`.discarded`,
`.ignored`, `.refused`, or reply-free `.closed`/`.listen`), while advancing
`s.clock` to `eff` (`eff.val = max s.clock.val now.val`). -/
theorem step_host_non_conn_event_with {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (he : HostEv Msg)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (hnc : ∀ nm x, he ≠ .conn nm x)
    (hnorep : noDeferredReply he = true)
    (htime : he.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (hevok : ∀ post cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l ++ post) cs →
      EvOk cs (toHostLog l) he)
    (hport_in_use : ∀ t aw la, he = .refused t aw la .portInUse →
      ∀ post cs,
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l ++ post) cs →
        let pre := toHostLog l
        ∃ nm ∈ HostForm.names pre, ∃ c evs,
          current (cs nm) (HostForm.subLog nm pre).length = some (c, evs) ∧
          ended (proj (entries evs)) = false ∧
          phase c.agreed (proj (entries evs)) ≠ .synSent ∧
          phase c.agreed (proj (entries evs)) ≠ .synReceived ∧
          ((phase c.agreed (proj (entries evs)) = .start ∧ listens evs = true ∧
              ∃ aw', HostForm.awaitsAt nm pre = some aw' ∧ aw'.port = aw.port) ∨
           (phase c.agreed (proj (entries evs)) ≠ .start ∧ c.pair.localSocket.port = aw.port)))
    (hbelow : (CallsEv.host he).below = tookBelow tcpReading h xs)
    (habove : (CallsEv.host he).above = tookAbove tcpReading h xs)
    (hup : List.Forall₂ tcpReading.up (ups xs) (CallsEv.host he).up)
    (hdown : List.Forall₂ tcpReading.down (downs xs) (CallsEv.host he).down)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TcpTopRel mem laws config key { s with clock := eff } (l ++ [.host he]) (h ++ xs) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) [.host he] ∧
    OnTime (tcpHostForm config.receive_bytes key) l [.host he]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.host he])) cs ∧
    RowsInv mem laws config key { s with clock := eff } cs (l ++ [.host he]) ∧
    NotBeforeInv mem laws { s with clock := eff } cs (l ++ [.host he]) ∧
    DueInv mem laws { s with clock := eff } cs (l ++ [.host he]) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  have hle_lat : r.latest l ≤ t := Nat.le_max_right _ _
  have hlat_le : r.latest l ≤ r.latest (l ++ [.host he]) :=
    latest_append_snoc l (.host he)
  have hthl : toHostLog (l ++ [.host he]) = toHostLog l ++ [he] := by
    rw [toHostLog_append]; rfl
  have hnames : HostForm.names (toHostLog (l ++ [.host he])) = HostForm.names (toHostLog l) := by
    rw [hthl]; exact names_snoc_non_conn _ he hnc
  have hnd' : NonDecreasing (l ++ [.host he]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing (by simpa [CallsEv.time] using htime) hle_lat
  have hostReads_insert : ∀ (post : List (HostEv Msg)) (cs' : Nat → List (Inc Msg)),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l ++ post) cs' →
      (∀ b ∈ post, ∀ tb, b.time = some tb → t ≤ tb) →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog l ++ [he] ++ post) cs' := by
    intro post cs' hreads_p hpost_ge
    obtain ⟨hrec, hev_all, hopen_ok, huniq_tcb, hact_open, hlisU, htoL, hpw⟩ := hreads_p
    have hpre_len := (toHostLog l).length
    refine ⟨fun nm hnm => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [names_insert_non_conn _ post he hnc] at hnm
      rw [subLog_insert_non_conn nm _ post he hnc]
      exact hrec nm hnm
    · intro i e hi
      by_cases hlt : i < (toHostLog l).length
      · have hlt1 : i < (toHostLog l ++ [he]).length := by simp; omega
        rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (Nat.le_of_lt hlt)]
        have hi' : (toHostLog l ++ post)[i]? = some e := by rwa [List.getElem?_append_left hlt]
        have := hev_all i e hi'
        rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)] at this
      · by_cases heq : i = (toHostLog l).length
        · subst heq
          have hlt1 : (toHostLog l).length < (toHostLog l ++ [he]).length := by simp
          rw [List.getElem?_append_left hlt1, List.getElem?_append_right (Nat.le_refl _)] at hi
          simp at hi; subst hi
          rw [List.take_append_of_le_length (by simp), List.take_left]
          exact hevok post cs' ⟨hrec, hev_all, hopen_ok, huniq_tcb, hact_open, hlisU, htoL, hpw⟩
        · have hgt : (toHostLog l).length + 1 ≤ i := by omega
          have hlen1 : (toHostLog l ++ [he]).length = (toHostLog l).length + 1 := by simp
          rw [List.getElem?_append_right (by omega)] at hi
          rw [hlen1] at hi
          have hi' : (toHostLog l ++ post)[i - 1]? = some e := by
            rw [List.getElem?_append_right (by omega)]
            have : i - 1 - (toHostLog l).length = i - ((toHostLog l).length + 1) := by omega
            rwa [this]
          have htake1 : (toHostLog l ++ [he] ++ post).take i =
              toHostLog l ++ [he] ++ post.take (i - ((toHostLog l).length + 1)) := by
            rw [List.take_append, List.take_of_length_le (by omega), hlen1]
          have htake2 : (toHostLog l ++ post).take (i - 1) =
              toHostLog l ++ post.take (i - ((toHostLog l).length + 1)) := by
            rw [List.take_append, List.take_of_length_le (by omega)]
            have : i - 1 - (toHostLog l).length = i - ((toHostLog l).length + 1) := by omega
            rw [this]
          rw [htake1, evOk_insert_non_conn cs' _ _ he e hnc, ← htake2]
          exact hev_all (i - 1) e hi'
    · constructor
      · intro i nm x hi hop j hj x'
        by_cases hlt : i < (toHostLog l).length
        · have hlt1 : i < (toHostLog l ++ [he]).length := by simp; omega
          rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt] at hi
          have hi' : (toHostLog l ++ post)[i]? = some (.conn nm x) := by
            rwa [List.getElem?_append_left hlt]
          have hj_lt : j < (toHostLog l).length := Nat.lt_trans hj hlt
          have hj1 : j < (toHostLog l ++ [he]).length := by simp; omega
          rw [List.getElem?_append_left hj1, List.getElem?_append_left hj_lt]
          have := hopen_ok.1 i nm x hi' hop j hj x'
          rwa [List.getElem?_append_left hj_lt] at this
        · by_cases heq : i = (toHostLog l).length
          · subst heq
            have hlt1 : (toHostLog l).length < (toHostLog l ++ [he]).length := by simp
            rw [List.getElem?_append_left hlt1, List.getElem?_append_right (Nat.le_refl _)] at hi
            simp at hi
            exact False.elim (hnc nm x hi)
          · have hlen1 : (toHostLog l ++ [he]).length = (toHostLog l).length + 1 := by simp
            rw [List.getElem?_append_right (by omega), hlen1] at hi
            have hi' : (toHostLog l ++ post)[i - 1]? = some (.conn nm x) := by
              rw [List.getElem?_append_right (by omega)]
              have : i - 1 - (toHostLog l).length = i - ((toHostLog l).length + 1) := by omega
              rwa [this]
            by_cases hj_lt : j < (toHostLog l).length
            · have hj1 : j < (toHostLog l ++ [he]).length := by simp; omega
              rw [List.getElem?_append_left hj1, List.getElem?_append_left hj_lt]
              have := hopen_ok.1 (i - 1) nm x hi' hop j (by omega) x'
              rwa [List.getElem?_append_left hj_lt] at this
            · by_cases hj_eq : j = (toHostLog l).length
              · subst hj_eq
                have hj1 : (toHostLog l).length < (toHostLog l ++ [he]).length := by simp
                rw [List.getElem?_append_left hj1, List.getElem?_append_right (Nat.le_refl _)]
                intro hcon; simp at hcon; exact hnc nm x' hcon
              · rw [List.getElem?_append_right (by omega), hlen1]
                have := hopen_ok.1 (i - 1) nm x hi' hop (j - 1) (by omega) x'
                rw [List.getElem?_append_right (by omega)] at this
                have hsub : j - 1 - (toHostLog l).length = j - ((toHostLog l).length + 1) := by omega
                rwa [hsub] at this
      · intro i t0 aw la hi
        by_cases hlt : i < (toHostLog l).length
        · have hlt1 : i < (toHostLog l ++ [he]).length := by simp; omega
          rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt] at hi
          have hi' : (toHostLog l ++ post)[i]? = some (.refused t0 aw la .portInUse) := by
            rwa [List.getElem?_append_left hlt]
          rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (Nat.le_of_lt hlt)]
          have := hopen_ok.2 i t0 aw la hi'
          rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)] at this
        · by_cases heq : i = (toHostLog l).length
          · subst heq
            have hlt1 : (toHostLog l).length < (toHostLog l ++ [he]).length := by simp
            rw [List.getElem?_append_left hlt1, List.getElem?_append_right (Nat.le_refl _)] at hi
            simp at hi
            rw [List.take_append_of_le_length (by simp), List.take_left]
            exact hport_in_use t0 aw la hi post cs' ⟨hrec, hev_all, hopen_ok, huniq_tcb, hact_open, hlisU, htoL, hpw⟩
          · have hlen1 : (toHostLog l ++ [he]).length = (toHostLog l).length + 1 := by simp
            rw [List.getElem?_append_right (by omega), hlen1] at hi
            have hi' : (toHostLog l ++ post)[i - 1]? = some (.refused t0 aw la .portInUse) := by
              rw [List.getElem?_append_right (by omega)]
              have : i - 1 - (toHostLog l).length = i - ((toHostLog l).length + 1) := by omega
              rwa [this]
            have htake1 : (toHostLog l ++ [he] ++ post).take i =
                toHostLog l ++ [he] ++ post.take (i - ((toHostLog l).length + 1)) := by
              rw [List.take_append, List.take_of_length_le (by omega), hlen1]
            have htake2 : (toHostLog l ++ post).take (i - 1) =
                toHostLog l ++ post.take (i - ((toHostLog l).length + 1)) := by
              rw [List.take_append, List.take_of_length_le (by omega)]
              have : i - 1 - (toHostLog l).length = i - ((toHostLog l).length + 1) := by omega
              rw [this]
            have hres := hopen_ok.2 (i - 1) t0 aw la hi'
            rw [htake2] at hres
            rw [htake1]
            obtain ⟨nm, hnm, c, evs, hcur, hend, hns, hnr, hdisj⟩ := hres
            refine ⟨nm, ?_, c, evs, ?_, hend, hns, hnr, ?_⟩
            · rwa [names_insert_non_conn _ _ he hnc]
            · rwa [subLog_insert_non_conn nm _ _ he hnc]
            · rcases hdisj with ⟨hph, hlis, aw', haw', hport⟩ | hne
              · left; exact ⟨hph, hlis, aw', by rwa [awaitsAt_insert_non_conn nm _ _ he hnc], hport⟩
              · right; exact hne
    · intro i nm₁ nm₂ p hne
      by_cases hle : i ≤ (toHostLog l).length
      · rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length hle]
        have := huniq_tcb i nm₁ nm₂ p hne
        rwa [List.take_append_of_le_length hle] at this
      · have hlen1 : (toHostLog l ++ [he]).length = (toHostLog l).length + 1 := by simp
        have htake1 : (toHostLog l ++ [he] ++ post).take i =
            toHostLog l ++ [he] ++ post.take (i - ((toHostLog l).length + 1)) := by
          rw [List.take_append, List.take_of_length_le (by omega), hlen1]
        have htake2 : (toHostLog l ++ post).take (i - 1) =
            toHostLog l ++ post.take (i - ((toHostLog l).length + 1)) := by
          rw [List.take_append, List.take_of_length_le (by omega)]
          have : i - 1 - (toHostLog l).length = i - ((toHostLog l).length + 1) := by omega
          rw [this]
        rw [htake1, recordAt_insert_non_conn cs' _ _ he hnc nm₁,
          recordAt_insert_non_conn cs' _ _ he hnc nm₂, ← htake2]
        exact huniq_tcb (i - 1) nm₁ nm₂ p hne
    · intro i nm x t0 la b0 r0 p hi hx hp nm' hne
      by_cases hlt : i < (toHostLog l).length
      · have hlt1 : i < (toHostLog l ++ [he]).length := by simp; omega
        rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt] at hi
        have hi' : (toHostLog l ++ post)[i]? = some (.conn nm x) := by
          rwa [List.getElem?_append_left hlt]
        rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (Nat.le_of_lt hlt)] at hp ⊢
        have := hact_open i nm x t0 la b0 r0 p hi' hx
          (by rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)]) nm' hne
        rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)] at this
      · by_cases heq : i = (toHostLog l).length
        · subst heq
          have hlt1 : (toHostLog l).length < (toHostLog l ++ [he]).length := by simp
          rw [List.getElem?_append_left hlt1, List.getElem?_append_right (Nat.le_refl _)] at hi
          simp at hi
          exact False.elim (hnc nm x hi)
        · have hlen1 : (toHostLog l ++ [he]).length = (toHostLog l).length + 1 := by simp
          rw [List.getElem?_append_right (by omega), hlen1] at hi
          have hi' : (toHostLog l ++ post)[i - 1]? = some (.conn nm x) := by
            rw [List.getElem?_append_right (by omega)]
            have : i - 1 - (toHostLog l).length = i - ((toHostLog l).length + 1) := by omega
            rwa [this]
          have htake1 : (toHostLog l ++ [he] ++ post).take i =
              toHostLog l ++ [he] ++ post.take (i - ((toHostLog l).length + 1)) := by
            rw [List.take_append, List.take_of_length_le (by omega), hlen1]
          have htake2 : (toHostLog l ++ post).take (i - 1) =
              toHostLog l ++ post.take (i - ((toHostLog l).length + 1)) := by
            rw [List.take_append, List.take_of_length_le (by omega)]
            have : i - 1 - (toHostLog l).length = i - ((toHostLog l).length + 1) := by omega
            rw [this]
          rw [htake1, subLog_insert_non_conn nm _ _ he hnc, ← htake2] at hp
          rw [htake1, recordAt_insert_non_conn cs' _ _ he hnc nm', ← htake2]
          exact hact_open (i - 1) nm x t0 la b0 r0 p hi' hx hp nm' hne
    · intro i nm₁ nm₂ aw1 aw2 hne
      by_cases hle : i ≤ (toHostLog l).length
      · rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length hle]
        have := hlisU i nm₁ nm₂ aw1 aw2 hne
        rwa [List.take_append_of_le_length hle] at this
      · have hlen1 : (toHostLog l ++ [he]).length = (toHostLog l).length + 1 := by simp
        have htake1 : (toHostLog l ++ [he] ++ post).take i =
            toHostLog l ++ [he] ++ post.take (i - ((toHostLog l).length + 1)) := by
          rw [List.take_append, List.take_of_length_le (by omega), hlen1]
        have htake2 : (toHostLog l ++ post).take (i - 1) =
            toHostLog l ++ post.take (i - ((toHostLog l).length + 1)) := by
          rw [List.take_append, List.take_of_length_le (by omega)]
          have : i - 1 - (toHostLog l).length = i - ((toHostLog l).length + 1) := by omega
          rw [this]
        rw [htake1, recordAt_insert_non_conn cs' _ _ he hnc nm₁,
          recordAt_insert_non_conn cs' _ _ he hnc nm₂, ← htake2]
        exact hlisU (i - 1) nm₁ nm₂ aw1 aw2 hne
    · intro n hn idx c hget hend hns
      rw [names_insert_non_conn _ post he hnc] at hn
      have h0 := htoL n hn idx c hget hend hns
      dsimp only at h0 ⊢
      have hbe := blocked_insert_iff (toHostLog l) post he hnc cs' n
        (((cs' n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0)
      cases h2 : (cs' n)[idx + 1]? with
      | none => rw [h2] at h0; exact hbe.mpr h0
      | some d =>
        rw [h2] at h0
        exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
    · rw [List.pairwise_append] at hpw
      rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨hpw.1, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩,
        hpw.2.1, fun a ha b hb ta tb hta htb => ?_⟩
      · rw [List.mem_singleton] at hb; subst hb
        rw [htime] at htb; cases htb
        exact hhost_le a ha ta hta
      · rcases List.mem_append.mp ha with ha' | ha'
        · exact hpw.2.2 a ha' b hb ta tb hta htb
        · rw [List.mem_singleton] at ha'; subst ha'
          rw [htime] at hta; cases hta
          exact hpost_ge b hb tb htb
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.host he])) cs := by
    rw [hthl]
    have h1 := hostReads_insert [] cs (by simpa using hreads) (fun _ h => by cases h)
    simpa using h1
  have howed_eq : owedState (l ++ [.host he]) = owedState l := by
    unfold owedState
    rw [owedFrom_append]
    cases hq : owedFrom OwedState.empty l with
    | none => rfl
    | some st => simp [owedFrom, HostCalls.owedStep, hnorep]
  have hrep_eq : pendingReports (l ++ [.host he]) = pendingReports l := by
    unfold pendingReports
    rw [pendingReportsFrom_append]
    cases hpr : pendingReportsFrom [] l with
    | none => rfl
    | some prs => simp [pendingReportsFrom, HostCalls.reportsStep]
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have hlat_eq : r.latest (l ++ [.host he]) = t := by
    have hlat_app : ∀ (a b : List (CallsEv Msg)), r.latest (a ++ b) = max (r.latest a) (r.latest b) := by
      intro a b
      induction a with
      | nil => simp [Rfc.latest]
      | cons x rest ih => simp only [List.cons_append, Rfc.latest, ih, Nat.max_assoc]
    rw [hlat_app]
    have hsing : r.latest [.host he] = t := by
      have ht_ev : r.time (.host he) = some t := htime
      simp only [Rfc.latest, ht_ev, Option.getD_some, Nat.max_zero]
    rw [hsing, Nat.max_eq_right hle_lat]
  have hclk_eq : eff.val = r.latest (l ++ [.host he]) := by
    rw [hlat_eq, heff, hRel.clock_inv.clock_eq]
    show max (r.latest l) now.val = max now.val (r.latest l)
    exact Nat.max_comm _ _
  have hostReads_drop : ∀ (post : List (HostEv Msg)) (cs' : Nat → List (Inc Msg)),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog l ++ [he] ++ post) cs' →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog l ++ post) cs' := by
    intro post cs' hreads_p
    obtain ⟨hrec, hev_all, hopen_ok, huniq_tcb, hact_open, hlisU, htoL, hpw⟩ := hreads_p
    have hlen1 : (toHostLog l ++ [he]).length = (toHostLog l).length + 1 := by simp
    refine ⟨fun nm hnm => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← names_insert_non_conn _ post he hnc] at hnm
      rw [← subLog_insert_non_conn nm _ post he hnc]
      exact hrec nm hnm
    · intro i e hi
      by_cases hlt : i < (toHostLog l).length
      · have hlt1 : i < (toHostLog l ++ [he]).length := by simp; omega
        rw [List.getElem?_append_left hlt] at hi
        have hi' : (toHostLog l ++ [he] ++ post)[i]? = some e := by
          rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt]; exact hi
        have h0 := hev_all i e hi'
        rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (Nat.le_of_lt hlt)] at h0
        rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      · have hi' : (toHostLog l ++ [he] ++ post)[i + 1]? = some e := by
          rw [List.getElem?_append_right (by omega), hlen1]
          rw [List.getElem?_append_right (by omega)] at hi
          have : i + 1 - ((toHostLog l).length + 1) = i - (toHostLog l).length := by omega
          rwa [this]
        have htake1 : (toHostLog l ++ [he] ++ post).take (i + 1) =
            toHostLog l ++ [he] ++ post.take (i - (toHostLog l).length) := by
          rw [List.take_append, List.take_of_length_le (by omega), hlen1]
          have : i + 1 - ((toHostLog l).length + 1) = i - (toHostLog l).length := by omega
          rw [this]
        have htake2 : (toHostLog l ++ post).take i =
            toHostLog l ++ post.take (i - (toHostLog l).length) := by
          rw [List.take_append, List.take_of_length_le (by omega)]
        have h0 := hev_all (i + 1) e hi'
        rw [htake1, evOk_insert_non_conn cs' _ _ he e hnc, ← htake2] at h0
        exact h0
    · constructor
      · intro i nm x hi hop j hj x'
        by_cases hlt : i < (toHostLog l).length
        · have hlt1 : i < (toHostLog l ++ [he]).length := by simp; omega
          rw [List.getElem?_append_left hlt] at hi
          have hi' : (toHostLog l ++ [he] ++ post)[i]? = some (.conn nm x) := by
            rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt]; exact hi
          have hj_lt : j < (toHostLog l).length := Nat.lt_trans hj hlt
          have hj1 : j < (toHostLog l ++ [he]).length := by simp; omega
          have h0 := hopen_ok.1 i nm x hi' hop j hj x'
          rw [List.getElem?_append_left hj1, List.getElem?_append_left hj_lt] at h0
          rwa [List.getElem?_append_left hj_lt]
        · have hi' : (toHostLog l ++ [he] ++ post)[i + 1]? = some (.conn nm x) := by
            rw [List.getElem?_append_right (by omega), hlen1]
            rw [List.getElem?_append_right (by omega)] at hi
            have : i + 1 - ((toHostLog l).length + 1) = i - (toHostLog l).length := by omega
            rwa [this]
          by_cases hj_lt : j < (toHostLog l).length
          · have hj1 : j < (toHostLog l ++ [he]).length := by simp; omega
            have h0 := hopen_ok.1 (i + 1) nm x hi' hop j (by omega) x'
            rw [List.getElem?_append_left hj1, List.getElem?_append_left hj_lt] at h0
            rwa [List.getElem?_append_left hj_lt]
          · have h0 := hopen_ok.1 (i + 1) nm x hi' hop (j + 1) (by omega) x'
            rw [List.getElem?_append_right (by omega), hlen1] at h0
            have : j + 1 - ((toHostLog l).length + 1) = j - (toHostLog l).length := by omega
            rw [this] at h0
            rwa [List.getElem?_append_right (by omega)]
      · intro i t0 aw la hi
        by_cases hlt : i < (toHostLog l).length
        · have hlt1 : i < (toHostLog l ++ [he]).length := by simp; omega
          rw [List.getElem?_append_left hlt] at hi
          have hi' : (toHostLog l ++ [he] ++ post)[i]? = some (.refused t0 aw la .portInUse) := by
            rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt]; exact hi
          have h0 := hopen_ok.2 i t0 aw la hi'
          rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (Nat.le_of_lt hlt)] at h0
          rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        · have hi' : (toHostLog l ++ [he] ++ post)[i + 1]? = some (.refused t0 aw la .portInUse) := by
            rw [List.getElem?_append_right (by omega), hlen1]
            rw [List.getElem?_append_right (by omega)] at hi
            have : i + 1 - ((toHostLog l).length + 1) = i - (toHostLog l).length := by omega
            rwa [this]
          have htake1 : (toHostLog l ++ [he] ++ post).take (i + 1) =
              toHostLog l ++ [he] ++ post.take (i - (toHostLog l).length) := by
            rw [List.take_append, List.take_of_length_le (by omega), hlen1]
            have : i + 1 - ((toHostLog l).length + 1) = i - (toHostLog l).length := by omega
            rw [this]
          have htake2 : (toHostLog l ++ post).take i =
              toHostLog l ++ post.take (i - (toHostLog l).length) := by
            rw [List.take_append, List.take_of_length_le (by omega)]
          have hres := hopen_ok.2 (i + 1) t0 aw la hi'
          rw [htake1] at hres
          rw [htake2]
          obtain ⟨nm, hnm, c, evs, hcur, hend, hns, hnr, hdisj⟩ := hres
          refine ⟨nm, ?_, c, evs, ?_, hend, hns, hnr, ?_⟩
          · rwa [names_insert_non_conn _ _ he hnc] at hnm
          · rwa [subLog_insert_non_conn nm _ _ he hnc] at hcur
          · rcases hdisj with ⟨hph, hlis, aw', haw', hport⟩ | hne
            · left; exact ⟨hph, hlis, aw', by rwa [awaitsAt_insert_non_conn nm _ _ he hnc] at haw', hport⟩
            · right; exact hne
    · intro i nm₁ nm₂ p hne
      by_cases hle : i ≤ (toHostLog l).length
      · have h0 := huniq_tcb i nm₁ nm₂ p hne
        rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length hle] at h0
        rwa [List.take_append_of_le_length hle]
      · have htake1 : (toHostLog l ++ [he] ++ post).take (i + 1) =
            toHostLog l ++ [he] ++ post.take (i - (toHostLog l).length) := by
          rw [List.take_append, List.take_of_length_le (by omega), hlen1]
          have : i + 1 - ((toHostLog l).length + 1) = i - (toHostLog l).length := by omega
          rw [this]
        have htake2 : (toHostLog l ++ post).take i =
            toHostLog l ++ post.take (i - (toHostLog l).length) := by
          rw [List.take_append, List.take_of_length_le (by omega)]
        have h0 := huniq_tcb (i + 1) nm₁ nm₂ p hne
        rw [htake1, recordAt_insert_non_conn cs' _ _ he hnc nm₁,
          recordAt_insert_non_conn cs' _ _ he hnc nm₂, ← htake2] at h0
        exact h0
    · intro i nm x t0 la b0 r0 p hi hx hp nm' hne
      by_cases hlt : i < (toHostLog l).length
      · have hlt1 : i < (toHostLog l ++ [he]).length := by simp; omega
        rw [List.getElem?_append_left hlt] at hi
        have hi' : (toHostLog l ++ [he] ++ post)[i]? = some (.conn nm x) := by
          rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt]; exact hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hp ⊢
        have h0 := hact_open i nm x t0 la b0 r0 p hi' hx
          (by rwa [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (Nat.le_of_lt hlt)]) nm' hne
        rwa [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (Nat.le_of_lt hlt)] at h0
      · have hi' : (toHostLog l ++ [he] ++ post)[i + 1]? = some (.conn nm x) := by
          rw [List.getElem?_append_right (by omega), hlen1]
          rw [List.getElem?_append_right (by omega)] at hi
          have : i + 1 - ((toHostLog l).length + 1) = i - (toHostLog l).length := by omega
          rwa [this]
        have htake1 : (toHostLog l ++ [he] ++ post).take (i + 1) =
            toHostLog l ++ [he] ++ post.take (i - (toHostLog l).length) := by
          rw [List.take_append, List.take_of_length_le (by omega), hlen1]
          have : i + 1 - ((toHostLog l).length + 1) = i - (toHostLog l).length := by omega
          rw [this]
        have htake2 : (toHostLog l ++ post).take i =
            toHostLog l ++ post.take (i - (toHostLog l).length) := by
          rw [List.take_append, List.take_of_length_le (by omega)]
        have hp' : x.pair = some p ∨ ∃ c, incAt (cs' nm) (HostForm.subLog nm ((toHostLog l ++ [he] ++ post).take (i + 1))).length = some c ∧ c.pair = p := by
          rwa [htake1, subLog_insert_non_conn nm _ _ he hnc, ← htake2]
        have h0 := hact_open (i + 1) nm x t0 la b0 r0 p hi' hx hp' nm' hne
        rwa [htake1, recordAt_insert_non_conn cs' _ _ he hnc nm', ← htake2] at h0
    · intro i nm₁ nm₂ aw1 aw2 hne
      by_cases hle : i ≤ (toHostLog l).length
      · have h0 := hlisU i nm₁ nm₂ aw1 aw2 hne
        rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length hle] at h0
        rwa [List.take_append_of_le_length hle]
      · have htake1 : (toHostLog l ++ [he] ++ post).take (i + 1) =
            toHostLog l ++ [he] ++ post.take (i - (toHostLog l).length) := by
          rw [List.take_append, List.take_of_length_le (by omega), hlen1]
          have : i + 1 - ((toHostLog l).length + 1) = i - (toHostLog l).length := by omega
          rw [this]
        have htake2 : (toHostLog l ++ post).take i =
            toHostLog l ++ post.take (i - (toHostLog l).length) := by
          rw [List.take_append, List.take_of_length_le (by omega)]
        have h0 := hlisU (i + 1) nm₁ nm₂ aw1 aw2 hne
        rw [htake1, recordAt_insert_non_conn cs' _ _ he hnc nm₁,
          recordAt_insert_non_conn cs' _ _ he hnc nm₂, ← htake2] at h0
        exact h0
    · intro n hn idx c hget hend hns
      rw [← names_insert_non_conn _ post he hnc] at hn
      have h0 := htoL n hn idx c hget hend hns
      dsimp only at h0 ⊢
      have hbe := blocked_insert_iff (toHostLog l) post he hnc cs' n
        (((cs' n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0)
      cases h2 : (cs' n)[idx + 1]? with
      | none => rw [h2] at h0; exact hbe.mp h0
      | some d =>
        rw [h2] at h0
        exact ⟨h0.1.trans hbe, h0.2.trans (not_congr hbe)⟩
    · rw [List.pairwise_append, List.pairwise_append] at hpw
      rw [List.pairwise_append]
      exact ⟨hpw.1.1, hpw.2.1, fun a ha b hb ta tb hta htb => hpw.2.2 a (List.mem_append_left _ ha) b hb ta tb hta htb⟩
  have icmpAppend : ∀ {pre : List (CallsEv Msg)},
      UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig pre →
      UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (pre ++ [.host he]) :=
    fun prior => unmatchedIcmpOk_append prior (by simp)
  have icmpInsert (post : List (CallsEv Msg))
      (postTime : ∀ b ∈ toHostLog post, ∀ tb, b.time = some tb → t ≤ tb) :
      UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          ((l ++ [.host he]) ++ post) ↔
        UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (l ++ post) := by
    have takeTime (i : Nat) : ∀ b ∈ toHostLog (post.take i), ∀ tb, b.time = some tb → t ≤ tb := by
      intro b member tb time
      apply postTime b _ tb time
      rw [← List.take_append_drop i post, toHostLog_append]
      exact List.mem_append_left _ member
    rw [unmatchedIcmpOk_append_iff, unmatchedIcmpOk_append_iff (pre := l) (post := post)]
    constructor
    · rintro ⟨before, later⟩
      refine ⟨(unmatchedIcmpOk_append_iff.mp before).1, ?_⟩
      intro i ti e atIndex protocol pair quote cs' reads
      rw [toHostLog_append] at reads ⊢
      have matched := hostReads_insert (toHostLog (post.take i)) cs' reads (takeTime i)
      have unmatched := later i ti e atIndex protocol pair quote cs' (by
        rw [toHostLog_append, hthl]
        exact matched)
      rwa [toHostLog_append, hthl, held_insert_non_conn cs' _ _ he hnc] at unmatched
    · rintro ⟨before, later⟩
      refine ⟨icmpAppend before, ?_⟩
      intro i ti e atIndex protocol pair quote cs' reads
      rw [toHostLog_append, hthl] at reads ⊢
      rw [held_insert_non_conn cs' _ _ he hnc]
      simpa only [toHostLog_append] using (later i ti e atIndex protocol pair quote cs' (by
        rw [toHostLog_append]
        exact hostReads_drop (toHostLog (post.take i)) cs' reads))
  have throttleInsert (post : List (CallsEv Msg))
      (postTime : ∀ b ∈ toHostLog post, ∀ tb, b.time = some tb → t ≤ tb) :
      HostChallengeThrottleOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          ((l ++ [.host he]) ++ post) ↔
        HostChallengeThrottleOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (l ++ post) := by
    have connectionMember (nm : Nat) (tag : Tagged Msg) :
        HostEv.conn nm tag ∈ toHostLog ((l ++ [.host he]) ++ post) ↔
          HostEv.conn nm tag ∈ toHostLog (l ++ post) := by
      simp only [toHostLog_append, hthl, List.mem_append, List.mem_singleton]
      constructor
      · rintro ((before | same) | after)
        · exact Or.inl before
        · exact False.elim (hnc nm tag same.symm)
        · exact Or.inr after
      · rintro (before | after)
        · exact Or.inl (Or.inl before)
        · exact Or.inr after
    constructor
    · intro throttle cs' reads i nm tag rx more index entry withheld
      obtain ⟨j, index'⟩ := List.mem_iff_getElem?.mp
        ((connectionMember nm tag).mpr (List.mem_of_getElem? index))
      rw [toHostLog_append] at reads
      obtain ⟨_, _, limit, _⟩ := throttle cs' (by
        rw [toHostLog_append, hthl]
        exact hostReads_insert (toHostLog post) cs' reads postTime)
        j nm tag rx more index' entry withheld
      cases limit
    · intro throttle cs' reads i nm tag rx more index entry withheld
      obtain ⟨j, index'⟩ := List.mem_iff_getElem?.mp
        ((connectionMember nm tag).mp (List.mem_of_getElem? index))
      rw [toHostLog_append, hthl] at reads
      obtain ⟨_, _, limit, _⟩ := throttle cs' (by
        rw [toHostLog_append]
        exact hostReads_drop (toHostLog post) cs' reads)
        j nm tag rx more index' entry withheld
      cases limit
  have hrec_back : r.Recoverable (l ++ [.host he]) (r.latest (l ++ [.host he])) → r.Recoverable l (r.latest l) := by
    rintro ⟨tail, hown, hfrom, ⟨cs_t, hreads_t, hack_t, hfin_t⟩, hf2, hf3, hf4⟩
    rw [toHostLog_append, hthl] at hreads_t hack_t hfin_t
    have postTime : ∀ b ∈ toHostLog tail, ∀ tb, b.time = some tb → t ≤ tb := by
      intro b member tb time
      obtain ⟨ce, ownEvent, eventTime⟩ := mem_toHostLog_of_own_time hown member time
      simpa only [hlat_eq] using hfrom ce ownEvent tb eventTime
    have hreads_drop := hostReads_drop (toHostLog tail) cs_t hreads_t
    have hdef_back : ∀ nm rx, AckDeferredBelow ((l ++ [.host he]) ++ tail) nm rx → AckDeferredBelow (l ++ tail) nm rx := by
      rintro nm rx ⟨td, hmem, h1, h2⟩
      rw [List.mem_append, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with (hl | heq) | ht
      · exact ⟨td, List.mem_append_left _ hl, h1, h2⟩
      · cases heq
      · exact ⟨td, List.mem_append_right _ ht, h1, h2⟩
    refine ⟨tail, hown, fun e he' ta hta => Nat.le_trans (by rw [hlat_eq]; exact hle_lat) (hfrom e he' ta hta),
      ⟨cs_t, by rw [toHostLog_append]; exact hreads_drop, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro nm hnm c hc i j rx hij hi hna hj
      rw [toHostLog_append] at hnm
      rw [← names_insert_non_conn _ _ he hnc] at hnm
      rcases hack_t nm hnm c hc i j rx hij hi hna hj with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (hdef_back nm rx h2)
    · intro nm hnm
      rw [toHostLog_append] at hnm
      rw [← names_insert_non_conn _ _ he hnc] at hnm
      refine incLive_mono (fun c hc => ?_) _ (hfin_t nm hnm)
      obtain ⟨net, hnet, het, hack, how, hpa, hfa, htw, hnp, hcl, hab, hre, hao⟩ := hc
      refine ⟨net, hnet, het, fun i j rx hij hi hna hj => ?_, how, hpa, fun i rx hi hna => ?_, htw, hnp, hcl, hab, hre, hao⟩
      · rcases hack i j rx hij hi hna hj with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (hdef_back nm rx h2)
      · rcases hfa i rx hi hna with ⟨k, tx, hik, hk, hcond, hacks⟩ | ⟨k, e, hik, hk, hcond, hend⟩
        · exact Or.inl ⟨k, tx, hik, hk, hcond.imp id (hdef_back nm rx), hacks⟩
        · exact Or.inr ⟨k, e, hik, hk, hcond.imp id (hdef_back nm rx), hend⟩
    · unfold owedState at hf2 ⊢
      rw [List.append_assoc, owedFrom_append] at hf2
      rw [owedFrom_append]
      cases hoq : owedFrom OwedState.empty l with
      | none => rw [hoq] at hf2; cases hf2
      | some st =>
        rw [hoq] at hf2
        simp only [Option.bind_some, List.singleton_append, owedFrom, HostCalls.owedStep, hnorep] at hf2
        exact hf2
    · unfold pendingReports at hf3 ⊢
      rw [List.append_assoc, pendingReportsFrom_append] at hf3
      rw [pendingReportsFrom_append]
      cases hpr : pendingReportsFrom [] l with
      | none => rw [hpr] at hf3; cases hf3
      | some prs =>
        rw [hpr] at hf3
        simp only [Option.bind_some, List.singleton_append, pendingReportsFrom, HostCalls.reportsStep] at hf3
        exact hf3
    · obtain ⟨times, unmatched, throttle⟩ := hf4
      refine ⟨?_, (icmpInsert tail postTime).mp unmatched, (throttleInsert tail postTime).mp throttle⟩
      unfold NonDecreasing at times ⊢
      rw [List.pairwise_append] at times
      rw [List.pairwise_append]
      exact ⟨hRel.clock_inv.non_decreasing, times.2.1,
        fun a ha b hb ta tb hta htb => times.2.2 a (List.mem_append_left _ ha) b hb ta tb hta htb⟩
  have hAllow' : r.Allowed (l ++ [.host he]) := by
    obtain ⟨_, hq_some, hpr_some, _, unmatched, throttle⟩ := hRel.kept.allowed
    refine ⟨⟨cs, hreads'⟩, ?_, ?_, hnd', icmpAppend unmatched, ?_⟩
    · rw [howed_eq]; exact hq_some
    · rw [hrep_eq]; exact hpr_some
    · have safe := (throttleInsert [] (by simp [toHostLog])).mpr
          (by simpa only [List.append_nil] using throttle)
      simpa only [List.append_nil] using safe
  have hKept' : Kept r tcpReading (l ++ [.host he]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨hAllow', ?_, ?_, ?_, ?_⟩
    · show (l ++ [CallsEv.host he]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]
      simpa using hbelow
    · show (l ++ [CallsEv.host he]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]
      simpa using habove
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [CallsEv.host he]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact forall₂_append hRel.kept.up (by simpa using hup)
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [CallsEv.host he]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by simpa using hdown)
  let s' : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hrow_match_mp : ∀ nm row inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) nm row inc := fun nm row inc hrm =>
    { hrm with
      in_names := by rw [hnames]; exact hrm.in_names
      listen_sync := fun hs => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrm.listen_sync hs
        refine ⟨h1, h2, h3, ?_, h5, ?_⟩
        · rw [hthl, awaitsAt_snoc_non_conn nm (toHostLog l) he hnc]
          exact h4
        · rw [hthl, subLog_snoc_non_conn nm (toHostLog l) he hnc]
          exact h6
      syn_recv_listen_carried := fun h1 h2 h3 => by
        rw [hthl, awaitsAt_snoc_non_conn nm (toHostLog l) he hnc]
        exact hrm.syn_recv_listen_carried h1 h2 h3 }
  have hrow_match_mpr : ∀ nm row inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.host he]) nm row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc := fun nm row inc hrm =>
    { hrm with
      in_names := by rw [← hnames]; exact hrm.in_names
      listen_sync := fun hs => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrm.listen_sync hs
        refine ⟨h1, h2, h3, ?_, h5, ?_⟩
        · rw [hthl, awaitsAt_snoc_non_conn nm (toHostLog l) he hnc] at h4
          exact h4
        · rw [hthl, subLog_snoc_non_conn nm (toHostLog l) he hnc] at h6
          exact h6
      syn_recv_listen_carried := fun h1 h2 h3 => by
        have h := hrm.syn_recv_listen_carried h1 h2 h3
        rw [hthl, awaitsAt_snoc_non_conn nm (toHostLog l) he hnc] at h
        exact h }
  have hact_mp : ∀ i row inc, ActiveRowInc mem laws s' cs (l ++ [.host he]) i row inc →
      ActiveRowInc mem laws s cs l i row inc := by
    rintro i row inc ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, hrow_match_mpr _ _ _ h4⟩
  have hown_mpr : ∀ nm inc, ActiveRowOwns mem laws s l nm inc →
      ActiveRowOwns mem laws s' (l ++ [.host he]) nm inc := by
    rintro nm inc ⟨i, row, h1, h2, h3, h4⟩
    exact ⟨i, row, h1, h2, h3, hrow_match_mp _ _ _ h4⟩
  have hwit : RowsInv mem laws config key s' cs (l ++ [.host he]) ∧
      NotBeforeInv mem laws s' cs (l ++ [.host he]) ∧ DueInv mem laws s' cs (l ++ [.host he]) := by
    refine ⟨?_, ?_, ?_⟩
    · exact
        { count_ok := hrows.count_ok
          gen_mono := fun i row g hslot hmem => hrows.gen_mono i row g hslot (by rwa [hnames] at hmem)
          cold_mask_sound := hrows.cold_mask_sound
          live_no_reset := hrows.live_no_reset
          live_no_close_report := hrows.live_no_close_report
          est_fin_none := hrows.est_fin_none
          rx_shift_eq := hrows.rx_shift_eq
          retrans_limits_wf := hrows.retrans_limits_wf
          syn_una_iss_sync := hrows.syn_una_iss_sync
          ts_offset_sync := hrows.ts_offset_sync
          receive_shift_sync := hrows.receive_shift_sync
          pre_sync_clean := hrows.pre_sync_clean
          send_max_le_buf := hrows.send_max_le_buf
          reopen_no_syn_data := fun nm hnm => hrows.reopen_no_syn_data nm (by rwa [← hnames])
          listen_start_clean := fun nm hnm => hrows.listen_start_clean nm (by rwa [← hnames])
          all_syns_ws := fun nm hnm => hrows.all_syns_ws nm (by rwa [← hnames])
          slot_wf := fun i row hslot => by
            have hwf := hrows.slot_wf i row hslot
            refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
            · intro hlis
              obtain ⟨hwk, inc, hlast, hrm, hpos⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
              exact ⟨hwk, inc, hlast, hrow_match_mp _ _ _ hrm, hpos⟩
            · intro hft
              obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
                f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
                inc, hlast, hrm, hpos⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
              exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
                f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
                inc, hlast, hrow_match_mp _ _ _ hrm, hpos⟩
          closed_inc_ended := fun nm hnm inc hinc hna => by
            obtain ⟨hend, ⟨net, hnet, het, how, hpa, htw, hnp, hcl, hab, hre, hao⟩, hack⟩ :=
              hrows.closed_inc_ended nm (by rwa [← hnames]) inc hinc (fun h => hna (hown_mpr nm inc h))
            exact ⟨hend, ⟨net, hnet, het, how, hpa, htw, hnp, hcl, hab, hre, hao⟩,
              fun hrec =>
                let ⟨h1, h2⟩ := hack (hrec_back hrec)
                ⟨ackDeadlinesOkCalls_mono (fun e he' => List.mem_append_left _ he') h1,
                 finishedAckOkCalls_mono (fun e he' => List.mem_append_left _ he') h2⟩⟩
          unique_tcb := hrows.unique_tcb
          unique_listen := hrows.unique_listen
          reopen_saved_sync := fun i row inc ha => hrows.reopen_saved_sync i row inc (hact_mp i row inc ha) }
    · exact
        { rto_floor := fun i row inc ha => hnb.rto_floor i row inc (hact_mp i row inc ha)
          persist_floor := fun i row inc ha => hnb.persist_floor i row inc (hact_mp i row inc ha)
          persist_at_una := fun i row inc ha =>
            (hnb.persist_at_una i row inc (hact_mp i row inc ha)).clock_mono hclk_le
          time_wait_exact := fun i row inc ha => hnb.time_wait_exact i row inc (hact_mp i row inc ha)
          time_wait_only := hnb.time_wait_only
          user_timeout_valid := hnb.user_timeout_valid
          idle_positive_and_eligible := hnb.idle_positive_and_eligible
          idle_deadlines_exact := hnb.idle_deadlines_exact
          rtt_min_floor := hnb.rtt_min_floor
          timers_wake_eq := hnb.timers_wake_eq }
    · exact
        { owed_conn_replies := fun i row inc ha => hdue.owed_conn_replies i row inc (hact_mp i row inc ha)
          active_open_syn_due := fun i row inc ha hss hnx =>
            (hdue.active_open_syn_due i row inc (hact_mp i row inc ha) hss hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by dsimp only [s']; omega)⟩)
          ack_deadline_armed := fun i row inc idx rx ha hidx hna hno => by
            obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed i row inc idx rx (hact_mp i row inc ha) hidx hna hno
            refine ⟨h1, h2, h3, ?_⟩
            rcases hdisj with ha1 | ⟨ha2a, ha2b, hdef⟩ | ha3
            · exact Or.inl ha1
            · exact Or.inr (Or.inl ⟨ha2a, ha2b, hdef.elim
                (fun d => Or.inl (ackDeferredBelow_mono (fun e he' => List.mem_append_left _ he') d))
                (fun hle => Or.inr (Nat.le_trans hle hclk_le))⟩)
            · exact Or.inr (Or.inr ha3)
          unacked_rto_armed := fun i row inc t0 ha heo => by
            obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed i row inc t0 (hact_mp i row inc ha) heo
            refine ⟨hlt, ?_⟩
            rcases hdisj with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (by dsimp only [s']; omega))
          zwp_armed := fun i row inc b ha hpw hlen => by
            obtain ⟨h1, h2⟩ := hdue.zwp_armed i row inc b (hact_mp i row inc ha) hpw hlen
            refine ⟨fun heq => ?_, fun hlt => ?_⟩
            · rcases h1 heq with a1 | a2 | hrt_zwp | a3
              · exact Or.inl a1
              · exact Or.inr (Or.inl a2)
              · exact Or.inr (Or.inr (Or.inl hrt_zwp))
              · exact Or.inr (Or.inr (Or.inr (by dsimp only [s']; omega)))
            · rcases h2 hlt with a1 | a2 | a3
              · exact Or.inl a1
              · exact Or.inr (Or.inl a2)
              · exact Or.inr (Or.inr (by dsimp only [s']; omega))
          fin_queued_ready := fun i row inc ha => hdue.fin_queued_ready i row inc (hact_mp i row inc ha)
          fin_queued_progress := fun i row inc ha hfq =>
            (hdue.fin_queued_progress i row inc (hact_mp i row inc ha) hfq).imp id
              (fun h1 => h1.imp id (fun h2 => h2.imp id (fun hle => by dsimp only [s']; omega)))
          unsent_progress := fun i row inc ha hft hns hlen heq =>
            (hdue.unsent_progress i row inc (hact_mp i row inc ha) hft hns hlen heq).imp id
              (fun h1 => h1.imp id (fun hle => by dsimp only [s']; omega))
          pending_reset_tracked := hdue.pending_reset_tracked
          pending_report_pullable := fun i row inc ha => hdue.pending_report_pullable i row inc (hact_mp i row inc ha) }
  have hRel' : TcpTopRel mem laws config key s' (l ++ [.host he]) (h ++ xs) := by
    refine
      { kept := hKept'
        no_wire_close := by
          rw [hthl]
          exact hRel.no_wire_close.append (NoWireClose.nonConn hnc)
        open_first := by
          rw [hthl]
          exact hRel.open_first.append (NoActiveOpen.nonConn hnc)
        clock_inv :=
          { key_eq := hRel.clock_inv.key_eq
            non_decreasing := hnd'
            clock_eq := hclk_eq
            host_time_le := fun e he' ta hta => by
              rw [hthl, List.mem_append, List.mem_singleton] at he'
              rcases he' with hmem | rfl
              · exact Nat.le_trans (hRel.clock_inv.host_time_le e hmem ta hta) hclk_le
              · rw [htime] at hta; cases hta
                have ht_le_eff : t ≤ eff.val := by rw [hclk_eq, hlat_eq]
                exact ht_le_eff
            owed_cap_pos := hRel.clock_inv.owed_cap_pos
            owed_cap_ok := hRel.clock_inv.owed_cap_ok
            owed_len_le := hRel.clock_inv.owed_len_le
            owed_start_lt := hRel.clock_inv.owed_start_lt
            turn_bound := hRel.clock_inv.turn_bound
            deferred_clock := fun hne => Nat.le_trans (hRel.clock_inv.deferred_clock hne) hclk_le
            row_now_le := fun i row hslot => Nat.le_trans (hRel.clock_inv.row_now_le i row hslot) hclk_le }
        host_queue :=
          { owed_match := by rw [howed_eq]; exact hRel.host_queue.owed_match
            deferred_rows_sync := hRel.host_queue.deferred_rows_sync
            deferred_row_logged := fun i row hslot hne hcm =>
              List.mem_append_left _ (hRel.host_queue.deferred_row_logged i row hslot hne hcm)
            deferred_owed_imp := hRel.host_queue.deferred_owed_imp
            deferred_mask_bits := hRel.host_queue.deferred_mask_bits
            deferred_at_far := hRel.host_queue.deferred_at_far
            reports_owed_sound := hRel.host_queue.reports_owed_sound
            advice_owed_sound := hRel.host_queue.advice_owed_sound
            pending_reports_match := by rw [hrep_eq]; exact hRel.host_queue.pending_reports_match }
        witness := ⟨cs, hreads', hwit.1, hwit.2.1, hwit.2.2⟩ }
  have hAt : r.At t [.host he] := by
    intro e he' t' ht'
    rw [List.mem_singleton] at he'; subst he'
    change (CallsEv.host he).time = some t' at ht'
    simp only [CallsEv.time] at ht'
    rw [htime] at ht'
    exact (Option.some.inj ht').symm
  have hOT : OnTime r l [.host he] t t := by
    intro ⟨tail, hown, hfrom, hf1, hf2, hf3, hf4⟩
    have postTime : ∀ b ∈ toHostLog tail, ∀ tb, b.time = some tb → t ≤ tb := by
      intro b hb tb htb
      obtain ⟨ce, hce, htce⟩ := mem_toHostLog_of_own_time hown hb htb
      exact hfrom ce hce tb htce
    refine ⟨tail, hown, hfrom, ?_, ?_, ?_, ?_⟩
    · obtain ⟨cs_t, hreads_t, hack_t, hfin_t⟩ := hf1
      rw [toHostLog_append] at hreads_t hack_t hfin_t
      have hreads_ins := hostReads_insert (toHostLog tail) cs_t hreads_t postTime
      have hsub : ∀ e, e ∈ l ++ tail → e ∈ (l ++ [.host he]) ++ tail := fun e he' => by
        rcases List.mem_append.mp he' with h1 | h2
        · exact List.mem_append_left _ (List.mem_append_left _ h1)
        · exact List.mem_append_right _ h2
      rw [toHostLog_append, hthl]
      refine ⟨cs_t, hreads_ins, ?_, ?_⟩
      · intro nm hnm c hc
        rw [names_insert_non_conn _ _ he hnc] at hnm
        exact ackDeadlinesOkCalls_mono hsub (hack_t nm hnm c hc)
      · intro nm hnm
        rw [names_insert_non_conn _ _ he hnc] at hnm
        exact incLive_mono (fun c => incFinishedCalls_mono hsub) _ (hfin_t nm hnm)
    · unfold owedState at hf2 ⊢
      rw [List.append_assoc, owedFrom_append]
      rw [owedFrom_append] at hf2
      cases hoq : owedFrom OwedState.empty l with
      | none => rw [hoq] at hf2; cases hf2
      | some st =>
        rw [hoq] at hf2
        simp only [Option.bind_some] at hf2 ⊢
        rw [List.singleton_append, owedFrom, HostCalls.owedStep, hnorep]
        exact hf2
    · unfold pendingReports at hf3 ⊢
      rw [List.append_assoc, pendingReportsFrom_append]
      rw [pendingReportsFrom_append] at hf3
      cases hpr : pendingReportsFrom [] l with
      | none => rw [hpr] at hf3; cases hf3
      | some prs =>
        rw [hpr] at hf3
        simp only [Option.bind_some] at hf3 ⊢
        simp only [List.singleton_append, pendingReportsFrom, HostCalls.reportsStep, Option.bind_some]
        exact hf3
    · obtain ⟨times, unmatched, throttle⟩ := hf4
      refine ⟨?_, (icmpInsert tail postTime).mpr unmatched, (throttleInsert tail postTime).mpr throttle⟩
      unfold NonDecreasing at times ⊢
      rw [List.pairwise_append] at times
      rw [List.pairwise_append]
      refine ⟨hnd', times.2.1, fun a ha b hb ta tb hta htb => ?_⟩
      rcases List.mem_append.mp ha with ha' | ha'
      · exact times.2.2 a ha' b hb ta tb hta htb
      · rw [List.mem_singleton] at ha'; subst ha'
        simp only [CallsEv.time] at hta
        rw [htime] at hta; cases hta
        exact hfrom b hb tb htb
  exact ⟨hRel', hAt, hOT, hreads', hwit⟩


/-- `step_host_non_conn_event_with` at the relation's own witness. -/
theorem step_host_non_conn_event {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (he : HostEv Msg)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (hnc : ∀ nm x, he ≠ .conn nm x)
    (hnorep : noDeferredReply he = true)
    (htime : he.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (hevok : ∀ post cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l ++ post) cs →
      EvOk cs (toHostLog l) he)
    (hport_in_use : ∀ t aw la, he = .refused t aw la .portInUse →
      ∀ post cs,
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l ++ post) cs →
        let pre := toHostLog l
        ∃ nm ∈ HostForm.names pre, ∃ c evs,
          current (cs nm) (HostForm.subLog nm pre).length = some (c, evs) ∧
          ended (proj (entries evs)) = false ∧
          phase c.agreed (proj (entries evs)) ≠ .synSent ∧
          phase c.agreed (proj (entries evs)) ≠ .synReceived ∧
          ((phase c.agreed (proj (entries evs)) = .start ∧ listens evs = true ∧
              ∃ aw', HostForm.awaitsAt nm pre = some aw' ∧ aw'.port = aw.port) ∨
           (phase c.agreed (proj (entries evs)) ≠ .start ∧ c.pair.localSocket.port = aw.port)))
    (hbelow : (CallsEv.host he).below = tookBelow tcpReading h xs)
    (habove : (CallsEv.host he).above = tookAbove tcpReading h xs)
    (hup : List.Forall₂ tcpReading.up (ups xs) (CallsEv.host he).up)
    (hdown : List.Forall₂ tcpReading.down (downs xs) (CallsEv.host he).down) :
    TcpTopRel mem laws config key { s with clock := eff } (l ++ [.host he]) (h ++ xs) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) [.host he] ∧
    OnTime (tcpHostForm config.receive_bytes key) l [.host he]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  obtain ⟨rel, at_, on, -⟩ := step_host_non_conn_event_with now eff he hRel heff hhost_le hnc hnorep
    htime hevok hport_in_use hbelow habove hup hdown hreads hrows hnb hdue
  exact ⟨rel, at_, on⟩

end TcpLayerTopHandshakeHostSpecs

namespace TcpLayerTopHandshakeArriveDispatch

open TcpLayerTopHandshakeHostLog

/-- The live incarnation of a row that holds a 4-tuple (`RowsInv.slot_wf`, last clause). -/
theorem slot_tcb_inc {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) (hft : HasFourTuple row.state) :
    ∃ inc, (cs (slotRecordId i row)).getLast? = some inc ∧
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc ∧
      row.generation.val > 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    inc, hlast, hrm, hpos⟩ := (hrows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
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

theorem current_of_active_row {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hlast : (cs (slotRecordId i row)).getLast? = some inc)
    (hrm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc) :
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

theorem recordAt_listen {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn Bf Rn}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s i row) (hlis : row.state = .Listen) :
    recordAt cs (toHostLog l) (slotRecordId i row) =
      ⟨[], [⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩]⟩ := by
  obtain ⟨-, inc, hlast, hrm, -⟩ := (hrows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
  have hcur := current_of_active_row hreads hlast hrm
  obtain ⟨hl_t, -, -, haw, -⟩ := hrm.listen_sync hlis
  have hph : phase inc.agreed inc.proto = .start := by
    rw [hrm.phase_eq, rowPhase, hlis]
  unfold recordAt stateOf
  rw [hcur, haw]
  change (if ended inc.proto then _ else if phase inc.agreed inc.proto == .start then _ else _) = _
  rw [hrm.not_ended, hph, hl_t]
  rfl

theorem recordAt_tcb {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn Bf Rn}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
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

private theorem recordAt_of_mem_names {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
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
  by_cases hact : ActiveRowOwns mem laws s l nm inc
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

theorem mem_held_tcbs_iff {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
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

theorem mem_held_listening_iff {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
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
    obtain ⟨-, inc, -, hrm, -⟩ := (hrows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
    refine ⟨slotRecordId i row, hrm.in_names, ?_⟩
    rw [recordAt_listen hreads hrows hslot hlis, hweq]
    exact List.mem_singleton_self _

end TcpLayerTopHandshakeArriveDispatch
