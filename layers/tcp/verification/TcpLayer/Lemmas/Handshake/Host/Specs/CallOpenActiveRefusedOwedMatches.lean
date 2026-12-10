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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.RowReusable
import TcpLayer.Effect.Tcp.ConnectConflicts
import TcpLayer.Effect.Tcp.OwedMatchesEnds
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeHostSpecs

variable {cookieKey : Option TcpCookieKey}

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

variable {M Bf Rn Rw Ow : Type}

theorem call_open_active_refused_conn {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (c : conn.Conn Bf Rn) (e : user.CallError)
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hnet : network_of la ra = ok (some net))
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows row = ok (some c))
    (hconf : Tcp.connect_conflicts mem s row { network := net, local_port := lp, remote_port := rp } = ok false)
    (hnlis : c.state ≠ .Listen)
    (href : user.Conn.open_active_refusal c { network := net, local_port := lp, remote_port := rp } = ok (some e))
    (hne : e ≠ .PortInUse)
    [noCookie : NoCookieKey cookieKey] :
    CallObl mem laws config key cookieKey s l h now (.OpenActive row la lp ra rp, data) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hrows : s1.rows = s.rows := rfl
  have hconf1 : Tcp.connect_conflicts mem s1 row { network := net, local_port := lp, remote_port := rp } = ok false := by
    simpa [TcpEffect.Tcp.connect_conflicts_eq, s1] using hconf
  obtain ⟨te, hte, hmatch_fn, -⟩ := tcp_error_of_spec e
  obtain ⟨err, herr⟩ := hmatch_fn hne
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data) =
      ok ((.Refused te, []), s1) :=
    tcpHostApi_call_eq (by
      simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      cases hst : c.state with
      | Listen => exact absurd hst hnlis
      | Closed | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
        simp only [Tcp.host_open_active, hrows, hnet, hrow, hconf1, hst,
          bind_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
        rw [← hst]
        simp only [href, hte, bind_ok, uncurry_apply_pair])
  exact call_refused_of_rowsEquiv now eff (.OpenActive row la lp ra rp) data te err
    hRel heff hcall (tcpRowsEquiv_refl mem s1) herr

theorem call_open_active_refused_not_reusable {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (c : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hnet : network_of la ra = ok (some net))
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows row = ok (some c))
    (hconf : Tcp.connect_conflicts mem s row { network := net, local_port := lp, remote_port := rp } = ok false)
    (hnlis : c.state ≠ .Listen)
    (href : user.Conn.open_active_refusal c { network := net, local_port := lp, remote_port := rp } = ok none)
    (hreus : Tcp.row_reusable mem s row = ok false)
    [noCookie : NoCookieKey cookieKey] :
    CallObl mem laws config key cookieKey s l h now (.OpenActive row la lp ra rp, data) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hrows : s1.rows = s.rows := rfl
  have hconf1 : Tcp.connect_conflicts mem s1 row { network := net, local_port := lp, remote_port := rp } = ok false := by
    simpa [TcpEffect.Tcp.connect_conflicts_eq, s1] using hconf
  have hreus1 : Tcp.row_reusable mem s1 row = ok false := by simpa [TcpEffect.Tcp.row_reusable_eq, s1] using hreus
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data) =
      ok ((.Refused .InsufficientResources, []), s1) :=
    tcpHostApi_call_eq (by
      simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      cases hst : c.state with
      | Listen => exact absurd hst hnlis
      | Closed | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
        simp only [Tcp.host_open_active, hrows, hnet, hrow, hconf1, hst,
          bind_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
        rw [← hst]
        simp only [href, hreus1, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte])
  exact call_refused_of_rowsEquiv now eff (.OpenActive row la lp ra rp) data .InsufficientResources
    .insufficientResources hRel heff hcall (tcpRowsEquiv_refl mem s1) trivial

theorem call_open_active_refused_owed_matches {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (c : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hnet : network_of la ra = ok (some net))
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows row = ok (some c))
    (hconf : Tcp.connect_conflicts mem s row { network := net, local_port := lp, remote_port := rp } = ok false)
    (hnlis : c.state ≠ .Listen)
    (href : user.Conn.open_active_refusal c { network := net, local_port := lp, remote_port := rp } = ok none)
    (hreus : Tcp.row_reusable mem s row = ok true)
    (howed : Tcp.owed_matches_ends mem s { network := net, local_port := lp, remote_port := rp } = ok true)
    [noCookie : NoCookieKey cookieKey] :
    CallObl mem laws config key cookieKey s l h now (.OpenActive row la lp ra rp, data) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hrows : s1.rows = s.rows := rfl
  have hconf1 : Tcp.connect_conflicts mem s1 row { network := net, local_port := lp, remote_port := rp } = ok false := by
    simpa [TcpEffect.Tcp.connect_conflicts_eq, s1] using hconf
  have hreus1 : Tcp.row_reusable mem s1 row = ok true := by simpa [TcpEffect.Tcp.row_reusable_eq, s1] using hreus
  have howed1 : Tcp.owed_matches_ends mem s1 { network := net, local_port := lp, remote_port := rp } = ok true := by
    simpa [TcpEffect.Tcp.owed_matches_ends_eq, s1] using howed
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data) =
      ok ((.Refused .InsufficientResources, []), s1) :=
    tcpHostApi_call_eq (by
      simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      cases hst : c.state with
      | Listen => exact absurd hst hnlis
      | Closed | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
        simp only [Tcp.host_open_active, hrows, hnet, hrow, hconf1, hst,
          bind_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
        rw [← hst]
        simp only [href, hreus1, howed1, bind_ok, uncurry_apply_pair, ↓reduceIte])
  exact call_refused_of_rowsEquiv now eff (.OpenActive row la lp ra rp) data .InsufficientResources
    .insufficientResources hRel heff hcall (tcpRowsEquiv_refl mem s1) trivial

theorem call_open_passive_refused_conn {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (cb : conn.Bound)
    (data : Slice U8) (c : conn.Conn Bf Rn) (e : user.CallError)
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hcb : bound_of bound = ok cb)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows row = ok (some c))
    (href : user.Conn.open_passive_refusal c = ok (some e))
    (hne : e ≠ .PortInUse)
    [noCookie : NoCookieKey cookieKey] :
    CallObl mem laws config key cookieKey s l h now (.OpenPassive row lp bound, data) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hrows : s1.rows = s.rows := rfl
  obtain ⟨te, hte, hmatch_fn, -⟩ := tcp_error_of_spec e
  obtain ⟨err, herr⟩ := hmatch_fn hne
  have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data) =
      ok ((.Refused te, []), s1) :=
    tcpHostApi_call_eq (by
      simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      simp only [Tcp.host_open_passive, hrows, hcb, hrow, href, hte, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
  exact call_refused_of_rowsEquiv now eff (.OpenPassive row lp bound) data te err
    hRel heff hcall (tcpRowsEquiv_refl mem s1) herr

theorem call_open_passive_refused_not_reusable {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (cb : conn.Bound)
    (data : Slice U8) (c : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hcb : bound_of bound = ok cb)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows row = ok (some c))
    (href : user.Conn.open_passive_refusal c = ok none)
    (hreus : Tcp.row_reusable mem s row = ok false)
    [noCookie : NoCookieKey cookieKey] :
    CallObl mem laws config key cookieKey s l h now (.OpenPassive row lp bound, data) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hrows : s1.rows = s.rows := rfl
  have hreus1 : Tcp.row_reusable mem s1 row = ok false := by simpa [TcpEffect.Tcp.row_reusable_eq, s1] using hreus
  have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data) =
      ok ((.Refused .InsufficientResources, []), s1) :=
    tcpHostApi_call_eq (by
      simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      simp only [Tcp.host_open_passive, hrows, hcb, hrow, href, hreus1, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
  exact call_refused_of_rowsEquiv now eff (.OpenPassive row lp bound) data .InsufficientResources
    .insufficientResources hRel heff hcall (tcpRowsEquiv_refl mem s1) trivial

end TcpLayerTopHandshakeHostSpecs
