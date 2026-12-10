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
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Open.Fresh.Passive.StepFreshOpenPassive
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.RowReusable
import TcpLayer.Effect.User.OpenPassiveRefusal
import TcpLayer.Effect.Tcp.HostOpenPassive
import TcpLayer.Lemmas.Cookie.Tag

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
open TcpLayerTopHandshakeStatusSet
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeOpen

variable {cookieKey : Option TcpCookieKey}
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

variable {M Bf Rn Rw Ow : Type}

/-- A fresh passive OPEN with no reset to flush uses only the actual old
prefix's recovery certificate. Its timing follows the same source step. -/
theorem call_open_passive_fresh
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (at_ : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (cb : conn.Bound)
    (data : Slice U8) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hcb : bound_of bound = ok cb) (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed) (hrst : row.reset = conn.Reset.None)
    (hgen : s.generation ≠ core.num.U64.MAX) (hrep : row.reports.pending = false)
    [noCookie : NoCookieKey cookieKey] :
    CallObl mem laws config key cookieKey s l h now (.OpenPassive at_ lp bound, data) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  let r := tcpHostForm config.receive_bytes key (tcpCookieTags none)
  let t := r.clock l now
  have read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, found⟩ := hslot
    exact found
  obtain ⟨reuse, reusable, reuse_iff⟩ := row_reusable_spec laws s at_
  have canReuse : reuse = true := reuse_iff.mpr
    ⟨row, read, hgen, hrep, fun impossible => False.elim (impossible hrst)⟩
  rw [canReuse] at reusable
  obtain ⟨refusal, refused, closed, _⟩ := open_passive_refusal_spec row
  have noRefusal : refusal = none := by
    simp only [TcpEffect.open_passive_refusal_eq, TcpEffect.openPassiveRefusal] at refused
    rw [show row.incarnation.state = .Closed from hcl] at refused
    exact (ok_inj refused).symm
  rw [noRefusal] at refused
  obtain ⟨eff, clock, effective, _, _⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have reusable1 : Tcp.row_reusable mem s1 at_ = ok true := by
    simpa [TcpEffect.Tcp.row_reusable_eq, s1] using reusable
  obtain ⟨flushed, flush, equivalent, -⟩ := flush_row_reset_none_spec laws.rows s1 at_
    (Or.inr ⟨row, read, hrst⟩)
  obtain ⟨g, row', back, ev, next, mutable, opened, atClock, related, forward⟩ :=
    step_fresh_open_passive now eff at_ lp bound cb data row hRel
      effective equivalent hcb hslot hcl hrst hgen hrep
  let final : Tcp M Bf Rn Rw Ow := { flushed with rows := back (some row'), generation := g }
  have call : (tcpHostApi mem).call s now (.OpenPassive at_ lp bound, data) =
      ok ((.Named { row := at_, generation := g }, []), final) :=
    tcpHostApi_call_eq (by
      simp only [TcpEffect.Tcp.host_call_eq]
      rw [clock, bind_ok]
      simp only [uncurry_apply_pair]
      have sameClock : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [sameClock]
      simp only [TcpEffect.Tcp.host_open_passive_eq]
      simp only [hcb, s1, read, refused, reusable1, flush, next, mutable, opened,
        bind_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone,
        Bool.false_eq_true, ↓reduceIte]
      rfl)
  refine ⟨(.Named { row := at_, generation := g }, []), final,
    [ev], call, related, ?_, forward⟩
  intro e member t' time
  obtain rfl := List.mem_singleton.mp member
  exact (Option.some.inj (atClock.symm.trans time)).symm

#print axioms call_open_passive_fresh

end TcpLayerTopHandshakeOpen
