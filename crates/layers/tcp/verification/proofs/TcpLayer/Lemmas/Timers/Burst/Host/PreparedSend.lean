import TcpLayer.Lemmas.NoHangs.Unsent.SentSilent
import TcpLayer.Lemmas.Timers.Burst.Host.QuietClocks
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Row.Flags

/-! # What the host's relation gives of the row whose segment goes

`PreparedSend` holds beside `PreparedRowReady` what `sent_row_progress` reads of the row and its plan. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerNoHangs (StartsPastUna)
open TcpLayerStepClock (effNow clock_le_effNow)

set_option autoImplicit false

namespace TcpLayerTopTimersBurstHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- The clocks and the retransmission timeout of the row, and where its plan starts, for a send at `now`. -/
structure PreparedSend {B E : Type} (now : U64) (row : conn.Conn B E) (plan : output.Plan) : Prop where
  clocks : TcpLayerTopTimersBurstSent.QuietClocks row
  clock : row.now.val ≤ now.val
  cap : ∀ cap, (RttProofs.config row.incarnation.rtt_config).maximum = some cap → row.incarnation.rtt.rto.val ≤ cap
  starts : StartsPastUna row plan

theorem PreparedSend.of_prepared {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (rel : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l h)
    {i : Usize} {row : conn.Conn Bf Rn} (selected : s'.prepared = .Row i) (slot : SlotSome mem s' i row)
    (live : HasFourTuple row.state) : PreparedSend (effNow s' now) row s'.built.plan := by
  have wf := burstRowWf_of_rel rel.toRel slot
  obtain ⟨_, _, rows, _, _⟩ := rel.witness
  have order := (rows.1.slot_wf i row slot).connected live
  exact
    { clocks := .of_slot rel slot live
      clock := wf.now_le.trans (clock_le_effNow s' now)
      cap := wf.rto_cap live
      starts := (TcpLayerTopTimersRowEmitResidual.prepare_row_plan_facts laws now hd i row prepared selected slot).2.2.1
        (runsLaw laws) order.iss_le_una order.una_le_next order.next_le_max }

/-- A segment below SND.UNA goes only once the SYN is acknowledged: before that the row sends its SYN. -/
theorem PreparedRowReady.acked {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {built : output.Built} {len : Usize} (ready : PreparedRowReady iR iM eR eM row built len)
    (below : built.plan.seq.val < row.incarnation.send.una.val) :
    row.incarnation.send.iss.val < row.incarnation.send.una.val := by
  have issUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := ready.iss_una
  have issNext : row.incarnation.send.iss.val ≤ row.incarnation.send.next.val := ready.iss_next
  have nextMax : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := ready.next_max
  by_contra unacked
  obtain ⟨seq, text, flags, _, flat⟩ := ready.plan_facts.seq_ge_iss_or_asks.resolve_left (by omega)
  have flat := congrArg UScalar.val flat
  have bits := congrArg UScalar.val flags
  rw [UScalar.val_and, UScalar.val_or, arrive.SYN_val, arrive.FIN_val] at bits
  have clear (bit : Nat) : (built.plan.flags.val.testBit bit && (2 ||| 1 : Nat).testBit bit) = false := by
    rw [← Nat.testBit_and, bits]; exact Nat.zero_testBit bit
  have live := (ready.plan_facts.asks (by omega) below text (UScalar.eq_of_val_eq (by
    rw [UScalar.val_and, arrive.FIN_val, Nat.and_one_is_mod]
    simpa using clear 0))).2
  have syn := ready.unsent_syn (UScalar.eq_of_val_eq (by omega)) (UScalar.eq_of_val_eq (by omega)) live
  have both := clear 1
  rw [syn] at both
  exact absurd both (by decide)

end TcpLayerTopTimersBurstHost
