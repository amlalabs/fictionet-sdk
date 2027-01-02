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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.StatusSet.Times
import TcpLayer.Lemmas.Handshake.Trace.CopyIntoFreePreservesLive
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import TcpLayer.Lemmas.RowsInvPlus.Host.FlushResets
import TcpLayer.Lemmas.RowsInvPlus.Host.Fresh.Active
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Start.RowPlaces
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.User.OpenActiveRefusal
import TcpLayer.Lemmas.Tier1.EndsInUse
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.Open.V6Admits

/-! # TcpLayerTopRowsInvPlusHost: call_open_active over TcpTopInvPlus -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus TcpLayerTier1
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

/-- An active OPEN is refused and changes nothing but the clock, or it moves the resets that leave before its SYN to
the queue and opens the row. -/
theorem call_open_active_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data : Slice U8)
    (hadm : TcpProtoSpec.HostCalls.tcpAdmits deviceMtu (.OpenActive row la lp ra rp, data))
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    CallSteps mem laws config key cookieKey deviceMtu s l h now (.OpenActive row la lp ra rp, data)
      (openActiveSteps mem s row la lp ra rp data) := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  obtain ⟨eff, clock, late, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have call {x after} (run : Tcp.host_open_active mem s1 eff row (la, lp) (ra, rp) deviceMtu = ok (x, after)) :
      (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data) = ok ((x, []), after) :=
    TcpLayerTopHandshakeRowSpecs.tcpHostApi_call_eq (by
      rw [← H.clock_inv.device_mtu_eq] at run; rw [TcpEffect.Tcp.host_call_eq, clock, bind_ok]; exact run)
  have refuse {te err} (run : Tcp.host_open_active mem s1 eff row (la, lp) (ra, rp) deviceMtu = ok (.Refused te, s1))
      (matches_ : tcpErrorMatches te err) :
      CallSteps mem laws config key cookieKey deviceMtu s l h now (.OpenActive row la lp ra rp, data)
        (openActiveSteps mem s row la lp ra rp data) :=
    callSteps_of_refused now eff _ data te err H late (call run)
      (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem s1) matches_
  have run := TcpEffect.Tcp.host_open_active_eq mem s1 eff row la lp ra rp deviceMtu
  obtain ⟨_ | net, network⟩ := TcpLayerTopHandshakeOpen.network_of_spec la ra
  · rw [network, bind_ok] at run; exact refuse run (err := .invalidRemote) trivial
  let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
  obtain ⟨_ | _, memory⟩ := TcpEffect.Tcp.has_memory_returns laws s1 row
  · rw [network, bind_ok] at run; dsimp only at run
    rw [memory, bind_ok] at run; exact refuse run (err := .insufficientResources) trivial
  obtain ⟨_, _, read, -⟩ := laws.rows.1 s1.rows row
  obtain ⟨c, rfl⟩ := TcpEffect.Tcp.row_of_has_memory memory read
  obtain ⟨_, _, rows, -⟩ := H.witness
  obtain ⟨count, counted, -⟩ := rows.1.count_ok
  obtain ⟨used, taken, -⟩ := ends_in_use_spec (s := s1) laws counted H.clock_inv.owed_cap_ok H.clock_inv.owed_start_lt
    H.clock_inv.owed_len_le row ends
  simp only [network, memory, read, bind_ok, ↓reduceIte,
    show Tcp.ends_in_use mem s1 row { network := net, local_port := lp, remote_port := rp } = ok used from taken] at run
  cases used with
  | true => exact refuse run (err := .connectionAlreadyExists) trivial
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  by_cases listens : c.incarnation.state = .Listen
  · simp only [listens, bind_ok, uncurry_apply_pair, ↓reduceIte] at run
    exact refuse run (err := .insufficientResources) trivial
  obtain ⟨refusal, refused, other⟩ := TcpLayerTopHandshakeOpen.open_active_refusal_spec c ends
  cases refusal with
  | some e =>
    obtain ⟨te, is, err, -⟩ := TcpLayerTopHandshakeHostSpecs.tcp_error_of_spec e
    obtain ⟨err, matches_⟩ := err (other e rfl)
    refine refuse (run.trans ?_) matches_
    cases state : c.incarnation.state with
    | Listen => exact absurd state listens
    | _ =>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      rw [← state, show ({ c with incarnation.state := c.incarnation.state } : conn.Conn Bf Rn) = c from rfl, refused,
        bind_ok]
      simp only [is, bind_ok]
  | none =>
  have closed : c.incarnation.state = .Closed :=
    (TcpLayerTopHandshakeTrace.open_active_refusal_none_facts c ends refused).1.resolve_right listens
  rw [closed] at run
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
  rw [show ({ c with incarnation.state := conn.State.Closed } : conn.Conn Bf Rn) = c by rw [← closed], refused,
    bind_ok] at run
  obtain ⟨reusable, reuse, can⟩ := TcpLayerTopHandshakeSpecs.row_reusable_spec laws s1 row
  simp only [reuse, bind_ok] at run
  cases reusable with
  | false => exact refuse run (err := .insufficientResources) trivial
  | true =>
  simp only [↓reduceIte] at run
  by_cases small : TcpEffect.deviceMss net deviceMtu = 0#u64
  · rw [ite_eq_left small] at run; exact refuse run (err := .insufficientResources) trivial
  rw [ite_eq_right small] at run
  by_cases port : lp = 0#u16
  · rw [ite_eq_left port] at run; exact refuse run (err := .connectionIllegal) trivial
  obtain ⟨resets, counts, many⟩ := resets_first_spec laws s counted row ends (r.clock l now)
  have size := Slice.len_val ((owedLaw laws).view s1.owed)
  obtain ⟨room, left, roomVal⟩ := Library.sub_ok (Slice.len ((owedLaw laws).view s1.owed)) s1.owed_len
    (size ▸ H.clock_inv.owed_len_le)
  simp only [port, ↓reduceIte, (owedLaw laws).as_ref, left, bind_ok,
    show Tcp.resets_first mem s1 row { network := net, local_port := lp, remote_port := rp } = ok resets from counts] at run
  by_cases full : resets > room
  · rw [ite_eq_left full] at run; exact refuse run (err := .insufficientResources) trivial
  have lenLe : s1.owed_len.val ≤ ((owedLaw laws).view s1.owed).length := H.clock_inv.owed_len_le
  obtain ⟨s', moved, late', flushed, gone, H', fine, clock'⟩ := step_flush_resets_first_plus H late row ends true (by
    have : ¬ room.val < resets.val := full
    dsimp only [s1, r] at *
    omega)
  obtain ⟨_, same, generation, quiet, -⟩ := can.mp rfl
  obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans same))
  obtain ⟨c', read', state', reports', closed', refused'⟩ : ∃ c',
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows row = ok (some c') ∧
        c'.incarnation = c.incarnation ∧ c'.reports = c.reports ∧ c'.state = .Closed ∧
        user.Conn.open_active_refusal c' ends = ok none := by
    rcases flushed.row row with kept | ⟨d, before, last⟩
    · exact ⟨c, kept.trans read, rfl, rfl, closed, refused⟩
    · obtain rfl := Option.some.inj (Library.ok_inj (before.symm.trans read))
      exact ⟨_, last, rfl, rfl, closed, by rw [TcpEffect.open_active_refusal_eq] at refused ⊢; exact refused⟩
  have inside : row.val < count.val := by
    by_contra outside
    have := laws.rows.2.2.1 s.rows count row counted (Nat.le_of_not_lt outside)
    cases Library.ok_inj (read.symm.trans this)
  obtain ⟨g, row', back, ev, next, slot, opened, event, H'', fine'⟩ :=
    step_fresh_open_active_plus (s_in := { s' with clock := eff }) now eff row la lp ra rp net data c' H' late'
      (TcpLayerTopHandshakeRowSpecs.tcpRowsEquiv_refl mem _) network
      (TcpLayerTopHandshakeOpen.v6Device_of_admits hadm network)
      ⟨count, flushed.count.trans counted, inside, read'⟩ closed' (gone.own laws c' read')
      (fun _ _ slot => gone.pair laws slot)
      (by rw [flushed.generation]; exact generation) (by rw [reports']; exact quiet)
      (flushed.no_conflict laws counted (no_conflict_of_free (s := s1) taken)) refused'
      (Nat.pos_of_ne_zero fun zero => small (UScalar.eq_of_val_eq zero))
  rw [clock'] at event fine'
  simp only [full, ↓reduceIte, show Tcp.flush_resets_first mem s1 row { network := net, local_port := lp, remote_port := rp }
    true = _ from moved, next, slot, bind_ok, uncurry_apply_pair, TcpEffect.open_active_on_device_eq, opened] at run
  refine .intro (call run) (es := resetsFirstSteps mem s row ends (r.clock l now) ++ [ev]) ?_ ?_ ?_ ?_
  · simp only [openActiveSteps, network, Result.match.ok, event]; rfl
  · simpa [List.append_assoc] using H''
  · intro e there time is
    rcases List.mem_append.mp there with reset | last
    · obtain ⟨_, rfl⟩ := flushAbort_of_mem_resetsFirst reset
      exact (Option.some.inj is).symm
    · rw [List.mem_singleton.mp last, event] at is
      exact (Option.some.inj is).symm
  · exact fun known => by simpa [List.append_assoc] using fine' (fine known)

end OpenCalls

#print axioms call_open_active_plus

end TcpLayerTopRowsInvPlusHost
