import Endpoints
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Open.Fresh.Active.StepFreshOpenActiveWithEstimator
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Handshake.Open.TsOffset
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.StatusSet.Times
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.RowReusable
import TcpLayer.Effect.Tcp.ConnectConflicts
import TcpLayer.Effect.Tcp.OwedMatchesEnds

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeConnOps
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeTrace
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeOnTime
open TcpLayerTopHandshakeStatusSet
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeOpen
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

variable {M Bf Rn Rw Ow : Type}

theorem step_fresh_open_active {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s_in : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (at_ : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16)
    (net : fictionet_proto_tcp.segment.Network) (data : Slice U8) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (heq_in : TcpRowsEquiv mem s_in { s with clock := eff })
    (hnet : network_of la ra = ok (some net))
    (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed)
    (hrst : row.reset = conn.Reset.None)
    (hgen : s.generation ≠ core.num.U64.MAX)
    (hrep0 : row.reports.pending = false)
    (hconf : Tcp.connect_conflicts mem s at_ { network := net, local_port := lp, remote_port := rp } = ok false)
    (href : user.Conn.open_active_refusal row { network := net, local_port := lp, remote_port := rp } = ok none)
    (ts_off : U32)
    (hts_sync : ts_off.val = (tcpTsOffset key (netOf net) (UInt16.ofNat lp.val) (UInt16.ofNat rp.val)) % 4294967296) :
    let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    ∃ (g : U64) (row' : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw) (ev : CallsEv Msg),
      s_in.generation + 1#u64 = ok g ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s_in.rows at_ = ok (some row, back) ∧
      user.Conn.open_active
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row ends eff g = ok (.Ok (), row') ∧
      ev.time = some t ∧
      TcpTopRel mem laws config key
        { s_in with rows := back (some { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }),
                    generation := g }
        (l ++ [ev])
        (h ++ [.above (.call (.OpenActive at_ la lp ra rp, data)),
               .up (.answer (.Named { row := at_, generation := g }, []))]) ∧
      OnTime r l [ev] t t := by
  obtain ⟨g, result, back, event, facts, _⟩ := step_fresh_open_active_with_estimator
    now eff at_ la lp ra rp net data row hRel heff heq_in hnet hslot hcl hrst
    hgen hrep0 hconf href ts_off hts_sync
  exact ⟨g, result, back, event, facts⟩

/-- A fresh active OPEN with no reset to flush uses the actual prior
history's recovery certificate. The existing source walk supplies the
initial SYN row and its forward timing, including the timestamp offset. -/
theorem call_open_active_fresh
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16)
    (data : Slice U8) (net : fictionet_proto_tcp.segment.Network) (c : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet : network_of la ra = ok (some net)) (hslot : SlotSome mem s row c)
    (hcl : c.state = .Closed) (hrst : c.reset = conn.Reset.None)
    (hgen : s.generation ≠ core.num.U64.MAX) (hrep0 : c.reports.pending = false)
    (hconf : Tcp.connect_conflicts mem s row
      { network := net, local_port := lp, remote_port := rp } = ok false)
    (href : user.Conn.open_active_refusal c
      { network := net, local_port := lp, remote_port := rp } = ok none)
    (howed : Tcp.owed_matches_ends mem s
      { network := net, local_port := lp, remote_port := rp } = ok false) :
    CallObl mem laws config key s l h now (.OpenActive row la lp ra rp, data) := by
  let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  have ho : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows row = ok (some c) := by
    obtain ⟨_, _, _, read⟩ := hslot
    exact read
  obtain ⟨reuse, hreus, reuse_iff⟩ := row_reusable_spec laws s row
  have canReuse : reuse = true := reuse_iff.mpr
    ⟨c, ho, hgen, hrep0, fun impossible => False.elim (impossible hrst)⟩
  rw [canReuse] at hreus
  obtain ⟨eff, hclk, heff, _, _⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hconf1 : Tcp.connect_conflicts mem s1 row ends = ok false := by
    simpa [TcpEffect.Tcp.connect_conflicts_eq, s1] using hconf
  have hreus1 : Tcp.row_reusable mem s1 row = ok true := by
    simpa [TcpEffect.Tcp.row_reusable_eq, s1] using hreus
  have howed1 : Tcp.owed_matches_ends mem s1 ends = ok false := by
    simpa [TcpEffect.Tcp.owed_matches_ends_eq, s1] using howed
  have hc_cl_eq : ({ c with incarnation.state := conn.State.Closed } : conn.Conn Bf Rn) = c := by
    rw [← show c.incarnation.state = .Closed from hcl]
  obtain ⟨s_fl, hfl, heq_fl, -⟩ := flush_row_reset_none_spec laws.rows s1 row (Or.inr ⟨c, ho, hrst⟩)
  obtain ⟨ts_off, hts_off, hts_val⟩ := ts_offset_spec s_fl.key ends
  have hts_sync :
      ts_off.val = (tcpTsOffset key (netOf net) (UInt16.ofNat lp.val) (UInt16.ofNat rp.val)) % 4294967296 := by
    have hkey_fl : s_fl.key = key := heq_fl.2.2.2.1.trans hRel.clock_inv.key_eq
    rw [hkey_fl] at hts_val; dsimp only [ends] at hts_val; cases net <;> exact hts_val
  obtain ⟨g, row', back, ev, hg, hmut, hoa, hev_t, hRel'', hforward⟩ := step_fresh_open_active now eff row la lp ra rp
    net data c hRel heff heq_fl hnet hslot hcl hrst hgen hrep0 hconf href ts_off hts_sync
  let row'' : conn.Conn Bf Rn := { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
  let s'' : Tcp M Bf Rn Rw Ow := { s_fl with rows := back (some row''), generation := g }
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data) =
      ok ((.Named { row := row, generation := g }, []), s'') :=
    tcpHostApi_call_eq (by
      simp only [TcpEffect.Tcp.host_call_eq]; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      have hends : ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends := rfl
      have hrow1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows row = ok (some c) := ho
      rw [hs1]
      simp only [TcpEffect.Tcp.host_open_active_eq]
      rw [hnet, bind_ok]; dsimp only
      rw [hends, hrow1, bind_ok]; dsimp only
      simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
      rw [hconf1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show c.incarnation.state = .Closed from hcl]
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      rw [hc_cl_eq, href, bind_ok]; dsimp only
      rw [hreus1, bind_ok]; simp only [↓reduceIte]
      rw [howed1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hfl, bind_ok, hts_off, bind_ok, hg, bind_ok, hmut, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hoa, bind_ok]
      simp only [bind_ok, uncurry_apply_pair]
      rfl)
  have hAt : r.At t [ev] := fun e he' t' ht' => by
    rw [List.mem_singleton] at he'; subst he'
    change e.time = some t' at ht'; rw [hev_t] at ht'; exact (Option.some.inj ht').symm
  have hlat' : r.latest (l ++ [ev]) = t := latest_append_eq_clock l ev now hev_t
  have hOT : OnTime r l [ev] t t := hforward
  exact ⟨(.Named { row := row, generation := g }, []), s'', [ev], hcall, hRel'', hAt, hOT⟩

#print axioms call_open_active_fresh

end TcpLayerTopHandshakeOpen
