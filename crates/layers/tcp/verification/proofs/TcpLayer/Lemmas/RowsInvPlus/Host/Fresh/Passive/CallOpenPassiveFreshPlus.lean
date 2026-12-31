import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import TcpLayer.Lemmas.RowsInvPlus.Host.Fresh.Passive.StepFreshOpenPassivePlus
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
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
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section OpenCalls

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- Fresh passive OPEN (`reset = None`) over `TcpTopInvPlus`. -/
theorem call_open_passive_fresh_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (at_ : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (cb : conn.Bound)
    (data : Slice U8) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hcb : bound_of bound = ok cb) (memory : Tcp.has_memory mem s at_ = ok true) (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed) (hrst : row.reset = conn.Reset.None)
    (hgen : s.generation ≠ core.num.U64.MAX) (hrep : row.reports.pending = false) :
    CallSteps mem laws config key cookieKey deviceMtu s l h now (.OpenPassive at_ lp bound, data)
      (openPassiveSteps mem s at_ lp bound data) := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  have read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) := slotSome_row hslot
  obtain ⟨reuse, reusable, reuse_iff⟩ := TcpLayerTopHandshakeSpecs.row_reusable_spec laws s at_
  have canReuse : reuse = true := reuse_iff.mpr ⟨row, read, hgen, hrep, fun imp => absurd hrst imp⟩
  rw [canReuse] at reusable
  obtain ⟨refusal, refused, -, -⟩ := TcpLayerTopHandshakeOpen.open_passive_refusal_spec row
  have noRefusal : refusal = none := by
    simp only [TcpEffect.open_passive_refusal_eq, TcpEffect.openPassiveRefusal] at refused
    rw [show row.incarnation.state = .Closed from hcl] at refused
    exact (ok_inj refused).symm
  rw [noRefusal] at refused
  obtain ⟨eff, clock, effective, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have memory1 : Tcp.has_memory mem s1 at_ = ok true := memory
  have reusable1 : Tcp.row_reusable mem s1 at_ = ok true := by simpa [TcpEffect.Tcp.row_reusable_eq, s1] using reusable
  obtain ⟨flushed, flush, equivalent, -⟩ := TcpLayerTopHandshakeConnSpecs.flush_row_reset_none_spec laws.rows s1 at_
    (Or.inr ⟨row, read, hrst⟩)
  obtain ⟨g, row', back, ev, next, mutable, opens, event, related, forward⟩ :=
    step_fresh_open_passive_plus now eff at_ lp bound cb data row H
      effective equivalent hcb hslot hcl hrst hgen hrep
  let final : Tcp M Bf Rn Rw Ow := { flushed with rows := back (some row'), generation := g }
  have call : (tcpHostApi mem).call s now (.OpenPassive at_ lp bound, data) =
      ok ((.Named { row := at_, generation := g }, []), final) :=
    TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
      simp only [TcpEffect.Tcp.host_call_eq]; rw [clock, bind_ok]; simp only [uncurry_apply_pair]
      have sameClock : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [sameClock]; simp only [TcpEffect.Tcp.host_open_passive_eq]
      simp only [hcb, s1, memory1, read, refused, reusable1, flush, next, mutable, opens,
        bind_ok, uncurry_apply_pair, ↓reduceIte]
      rfl)
  refine .intro call (by simp only [openPassiveSteps, resetSteps, rowAt_of_read read, hrst, event]; rfl) related ?_ forward
  intro e member t' time
  obtain rfl := List.mem_singleton.mp member
  rw [event] at time
  exact (Option.some.inj time).symm

end OpenCalls

#print axioms call_open_passive_fresh_plus

end TcpLayerTopRowsInvPlusHost
