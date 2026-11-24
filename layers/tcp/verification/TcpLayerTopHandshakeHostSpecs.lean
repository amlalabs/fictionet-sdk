import TcpLayerTopHandshakeConnSpecs
import TcpSegment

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

/-- `ArriveObl` for any `Up.Upward (.Error _ e)` where `Tcp.report` leaves `s`
unchanged (short quote, invalid quoted IP header, or no matching connection). -/
theorem arrive_icmp_unmatched {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (hRel : TcpTopRel mem laws config key s l h)
    (hrep : Tcp.report mem s e = ok s) :
    ArriveObl mem laws config key s l h now (.Upward (.Error p e)) := by
  let t := (tcpHostForm config.receive_bytes key).clock l now
  let ev : CallsEv Msg := .unmatchedIcmp t (tcpErroredOf e)
  have harr : (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (.Done, s) := by
    simp only [tcpTakes,
      Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive,
      hrep, bind_ok]
  obtain ⟨hRel', hAt, hOT⟩ := step_noop_event (xs := [.below (.Upward (.Error p e))]) now ev hRel rfl rfl (fun _ => rfl)
    (by simp [ev, CallsEv.below, tookBelow, tcpReading])
    (by simp [ev, CallsEv.above, tookAbove])
    (by simp [ev, CallsEv.up, ups])
    (by simp [ev, CallsEv.down, downs])
  exact ⟨.Done, s, harr, trivial, Or.inl ⟨[ev], hRel', hAt, hOT, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

/-! ## `CallObl` discharges for all refusal branches of `OpenActive` -/

theorem call_open_active_refused_invalid_remote {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data out : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet : network_of la ra = ok none) :
    CallObl mem laws config key s l h now (.OpenActive row la lp ra rp, data, out) := by
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
      ok ((.Refused .InvalidRemote, out), s) :=
    tcpHostApi_call_eq (by simp only [Tcp.host_call, Tcp.host_open_active, hnet, bind_ok, uncurry_apply_pair])
  exact call_refused_of_rowsEquiv now (.OpenActive row la lp ra rp) data out .InvalidRemote
    .invalidRemote hRel hcall (tcpRowsEquiv_refl mem s) trivial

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
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
      ok ((.Refused .InsufficientResources, out), s) :=
    tcpHostApi_call_eq (by
      simp only [Tcp.host_call, Tcp.host_open_active, hnet, hnone, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, ↓reduceIte])
  exact call_refused_of_rowsEquiv now (.OpenActive row la lp ra rp) data out .InsufficientResources
    .insufficientResources hRel hcall (tcpRowsEquiv_refl mem s) trivial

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
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
      ok ((.Refused .ConnectionAlreadyExists, out), s) :=
    tcpHostApi_call_eq (by
      simp only [Tcp.host_call, Tcp.host_open_active, hnet, hrow, hconf, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
  exact call_refused_of_rowsEquiv now (.OpenActive row la lp ra rp) data out .ConnectionAlreadyExists
    .connectionAlreadyExists hRel hcall (tcpRowsEquiv_refl mem s) trivial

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
    (href : user.Conn.open_active_refusal c { network := net, local_port := lp, remote_port := rp } = ok (some e))
    (hne : e ≠ .PortInUse) :
    CallObl mem laws config key s l h now (.OpenActive row la lp ra rp, data, out) := by
  obtain ⟨te, hte, hmatch_fn, -⟩ := tcp_error_of_spec e
  obtain ⟨err, herr⟩ := hmatch_fn hne
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
      ok ((.Refused te, out), s) :=
    tcpHostApi_call_eq (by
      simp only [Tcp.host_call, Tcp.host_open_active, hnet, hrow, hconf, href, hte, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
  exact call_refused_of_rowsEquiv now (.OpenActive row la lp ra rp) data out te err
    hRel hcall (tcpRowsEquiv_refl mem s) herr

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
    (href : user.Conn.open_active_refusal c { network := net, local_port := lp, remote_port := rp } = ok none)
    (hreus : Tcp.row_reusable mem s row = ok false) :
    CallObl mem laws config key s l h now (.OpenActive row la lp ra rp, data, out) := by
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
      ok ((.Refused .InsufficientResources, out), s) :=
    tcpHostApi_call_eq (by
      simp only [Tcp.host_call, Tcp.host_open_active, hnet, hrow, hconf, href, hreus, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
  exact call_refused_of_rowsEquiv now (.OpenActive row la lp ra rp) data out .InsufficientResources
    .insufficientResources hRel hcall (tcpRowsEquiv_refl mem s) trivial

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
    (href : user.Conn.open_active_refusal c { network := net, local_port := lp, remote_port := rp } = ok none)
    (hreus : Tcp.row_reusable mem s row = ok true)
    (howed : Tcp.owed_matches_ends mem s { network := net, local_port := lp, remote_port := rp } = ok true) :
    CallObl mem laws config key s l h now (.OpenActive row la lp ra rp, data, out) := by
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
      ok ((.Refused .InsufficientResources, out), s) :=
    tcpHostApi_call_eq (by
      simp only [Tcp.host_call, Tcp.host_open_active, hnet, hrow, hconf, href, hreus, howed, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
  exact call_refused_of_rowsEquiv now (.OpenActive row la lp ra rp) data out .InsufficientResources
    .insufficientResources hRel hcall (tcpRowsEquiv_refl mem s) trivial

/-! ## `CallObl` discharges for all non-`PortInUse` refusal branches of `OpenPassive` -/

theorem call_open_passive_refused_no_slot {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (data out : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnone : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows row = ok none) :
    CallObl mem laws config key s l h now (.OpenPassive row lp bound, data, out) := by
  obtain ⟨cb, hcb, -⟩ := bound_of_spec bound
  have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data, out) =
      ok ((.Refused .InsufficientResources, out), s) :=
    tcpHostApi_call_eq (by
      simp only [Tcp.host_call, Tcp.host_open_passive, hcb, hnone, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, ↓reduceIte])
  exact call_refused_of_rowsEquiv now (.OpenPassive row lp bound) data out .InsufficientResources
    .insufficientResources hRel hcall (tcpRowsEquiv_refl mem s) trivial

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
  obtain ⟨te, hte, hmatch_fn, -⟩ := tcp_error_of_spec e
  obtain ⟨err, herr⟩ := hmatch_fn hne
  have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data, out) =
      ok ((.Refused te, out), s) :=
    tcpHostApi_call_eq (by
      simp only [Tcp.host_call, Tcp.host_open_passive, hcb, hrow, hconf, href, hte, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
  exact call_refused_of_rowsEquiv now (.OpenPassive row lp bound) data out te err
    hRel hcall (tcpRowsEquiv_refl mem s) herr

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
  have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data, out) =
      ok ((.Refused .InsufficientResources, out), s) :=
    tcpHostApi_call_eq (by
      simp only [Tcp.host_call, Tcp.host_open_passive, hcb, hrow, hconf, href, hreus, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
  exact call_refused_of_rowsEquiv now (.OpenPassive row lp bound) data out .InsufficientResources
    .insufficientResources hRel hcall (tcpRowsEquiv_refl mem s) trivial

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
          simp only [held_insert_non_conn cs pre post he hnc, holds_insert_non_conn cs pre post he hnc]
      | icmp t err =>
        simp only [holds_insert_non_conn cs pre post he hnc]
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
    simp only [HostForm.EvOk, held_insert_non_conn cs pre post he hnc, holds_insert_non_conn cs pre post he hnc]
  | ignored t a =>
    simp only [HostForm.EvOk, held_insert_non_conn cs pre post he hnc]
  | discarded _ _ _ _ _ => rfl
  | refused _ _ _ _ => rfl

theorem mem_toHostLog_of_own {recvCap : Usize} {key : Std.Array U8 32#usize}
    {tail : List (CallsEv Msg)}
    (hown : ∀ e ∈ tail, (tcpHostForm recvCap key).Own e)
    {b : HostEv Msg} (hb : b ∈ toHostLog tail) :
    CallsEv.host b ∈ tail := by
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
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hrest_own hmem)
    | sendReply _ _ _ _ =>
      simp only [toHostLog] at hb
      exact List.mem_cons_of_mem _ (ih hrest_own hb)
    | sendConnReply _ _ _ _ _ =>
      simp only [toHostLog] at hb
      exact List.mem_cons_of_mem _ (ih hrest_own hb)
    | closedOwe _ _ _ _ => exact False.elim (by cases he_own.1)
    | listenOwe _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | connRstOwe _ _ _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | unsentReply _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | unsentConnReply _ _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | unmatchedIcmp _ _ => exact False.elim (by cases he_own.1)
    | unmatchedPath _ _ _ _ _ => exact False.elim (by cases he_own.1)
    | abortOwe _ _ _ _ _ => exact False.elim (by cases he_own.2)
    | hostRefused _ _ _ => exact False.elim (by cases he_own.2)
    | localSetting _ _ => exact False.elim (by cases he_own.2)

/-- Step `TcpTopRel`, `At`, and `OnTime` across any single `.host he` event
where `he` is NOT `.conn` and carries no deferred reply (`.discarded`,
`.ignored`, `.refused`, or reply-free `.closed`/`.listen`). Preserves `cs`
and every `RowMatchesInc` / `ActiveRowInc` / `RowsInv` / `NotBeforeInv` / `DueInv`
fact verbatim! -/
theorem step_host_non_conn_event {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now : U64) (he : HostEv Msg)
    (hRel : TcpTopRel mem laws config key s l h)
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
    TcpTopRel mem laws config key s (l ++ [.host he]) (h ++ xs) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) [.host he] ∧
    OnTime (tcpHostForm config.receive_bytes key) l [.host he]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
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
    obtain ⟨hrec, hev_all, hopen_ok, huniq_tcb, hact_open, hpw⟩ := hreads_p
    have hpre_len := (toHostLog l).length
    refine ⟨fun nm hnm => ?_, ?_, ?_, ?_, ?_, ?_⟩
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
          exact hevok post cs' ⟨hrec, hev_all, hopen_ok, huniq_tcb, hact_open, hpw⟩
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
            exact hport_in_use t0 aw la hi post cs' ⟨hrec, hev_all, hopen_ok, huniq_tcb, hact_open, hpw⟩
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
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.host he])) cs := by
    rw [hthl]
    have h1 := hostReads_insert [] cs (by simpa using hreads) (fun _ h => by cases h)
    simpa using h1
  have howed_eq : owedQueue (l ++ [.host he]) = owedQueue l := by
    unfold owedQueue
    rw [owedFrom_append]
    cases hq : owedFrom [] l with
    | none => rfl
    | some q => simp [owedFrom, HostCalls.owedStep, hnorep]
  have hAllow' : r.Allowed (l ++ [.host he]) := by
    obtain ⟨_, hq_some, _⟩ := hRel.kept.allowed
    refine ⟨⟨cs, hreads'⟩, ?_, hnd'⟩
    rw [howed_eq]; exact hq_some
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
  have hRel' : TcpTopRel mem laws config key s (l ++ [.host he]) (h ++ xs) := by
    refine
      { kept := hKept'
        clock_inv :=
          { key_eq := hRel.clock_inv.key_eq
            non_decreasing := hnd'
            owed_cap_pos := hRel.clock_inv.owed_cap_pos
            owed_cap_ok := hRel.clock_inv.owed_cap_ok
            owed_len_le := hRel.clock_inv.owed_len_le
            owed_start_lt := hRel.clock_inv.owed_start_lt
            turn_bound := hRel.clock_inv.turn_bound
            deferred_clock := fun hne => Nat.le_trans (hRel.clock_inv.deferred_clock hne) hlat_le
            row_now_le := fun i row hslot => Nat.le_trans (hRel.clock_inv.row_now_le i row hslot) hlat_le }
        host_queue :=
          { owed_match := by rw [howed_eq]; exact hRel.host_queue.owed_match
            deferred_rows_sync := hRel.host_queue.deferred_rows_sync
            deferred_owed_imp := hRel.host_queue.deferred_owed_imp
            deferred_mask_bits := hRel.host_queue.deferred_mask_bits
            deferred_at_far := hRel.host_queue.deferred_at_far
            reports_owed_sound := hRel.host_queue.reports_owed_sound }
        witness := ⟨cs, hreads', ?_, hnb, hdue⟩ }
    exact
      { count_ge := hrows.count_ge
        slot_wf := hrows.slot_wf
        closed_inc_ended := fun nm hnm => hrows.closed_inc_ended nm (by rwa [← hnames])
        unique_tcb := hrows.unique_tcb
        unique_listen := hrows.unique_listen }
  have hAt : r.At t [.host he] := by
    intro e he' t' ht'
    rw [List.mem_singleton] at he'; subst he'
    change (CallsEv.host he).time = some t' at ht'
    simp only [CallsEv.time] at ht'
    rw [htime] at ht'
    exact (Option.some.inj ht').symm
  have hOT : OnTime r l [.host he] t t := by
    intro ⟨tail, hown, hfrom, hf1, hf2, hf3⟩
    refine ⟨tail, hown, hfrom, ?_, ?_, ?_⟩
    · obtain ⟨cs_t, hreads_t, hack_t, hfin_t⟩ := hf1
      rw [toHostLog_append] at hreads_t hack_t hfin_t
      have hpost_ge : ∀ b ∈ toHostLog tail, ∀ tb, b.time = some tb → t ≤ tb := by
        intro b hb tb htb
        have hmem : CallsEv.host b ∈ tail := mem_toHostLog_of_own hown hb
        exact hfrom (.host b) hmem tb (by simpa [r, tcpHostForm, HostCalls.form, CallsEv.time] using htb)
      have hreads_ins := hostReads_insert (toHostLog tail) cs_t hreads_t hpost_ge
      rw [toHostLog_append, hthl]
      refine ⟨cs_t, hreads_ins, ?_, ?_⟩
      · intro nm hnm
        rw [names_insert_non_conn _ _ he hnc] at hnm
        exact hack_t nm hnm
      · intro nm hnm
        rw [names_insert_non_conn _ _ he hnc] at hnm
        exact hfin_t nm hnm
    · unfold owedQueue at hf2 ⊢
      rw [List.append_assoc, owedFrom_append]
      rw [owedFrom_append] at hf2
      cases hoq : owedFrom [] l with
      | none => rw [hoq] at hf2; cases hf2
      | some q =>
        rw [hoq] at hf2
        simp only [Option.bind_some] at hf2 ⊢
        rw [List.singleton_append, owedFrom, HostCalls.owedStep, hnorep]
        exact hf2
    · unfold NonDecreasing at hf3 ⊢
      rw [List.pairwise_append] at hf3
      rw [List.pairwise_append]
      refine ⟨hnd', hf3.2.1, fun a ha b hb ta tb hta htb => ?_⟩
      rcases List.mem_append.mp ha with ha' | ha'
      · exact hf3.2.2 a ha' b hb ta tb hta htb
      · rw [List.mem_singleton] at ha'; subst ha'
        simp only [CallsEv.time] at hta
        rw [htime] at hta; cases hta
        exact hfrom b hb tb htb
  exact ⟨hRel', hAt, hOT⟩

end TcpLayerTopHandshakeHostSpecs
