import TcpLayer.Lemmas.Data.General.Proc.Host
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Row.Reads.Frame
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Quoted
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.MatchedQuiet
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.ReportOn
import TcpLayer.Step.Handshake.ArriveIcmp.PathMtu
import TcpLayer.Lemmas.Close.Pull.Step
import TcpLayer.Lemmas.Data.Reclaim
import TcpLayer.Lemmas.Close.Arrive.Reopen.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Blocked
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Step
import TcpLayer.Lemmas.Handshake.SynRecv.BoundLocal
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Log
import TcpLayer.Lemmas.Handshake.Icmp.NoMatch
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.NoReduce
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Slot
import TcpLayer.Lemmas.Row.Path.Native
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Data.HostBurst
import TcpLayer.Lemmas.Data.General.Go.Reads.Append
import TcpLayer.Lemmas.Handshake.Host.Log
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry.Step
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.RouteFree
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Shared
/-! # TcpLayerTopHandshakeArriveIcmpEnd: the clocked ICMP report and the quoted Path MTU header -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeSynSentSpecs
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopHandshakeArriveIcmp
open TcpLayerTopRecoverable
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpEnd
open TcpLayerScoreboard (ok_inj)

/-! ## Top-level ICMP Arrival Obligation (`arrive_icmp_records`, `arrive_icmp_plus`) -/

/-- Compose the native call's clock step with the selected ICMP report step. -/
theorem arrive_icmp_clocked_report {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M B E W O} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (rel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (timers : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (clock : Tcp.step_clock mem s now = ok (eff, { s with clock := eff }))
    (effective : eff.val = max s.clock.val (callTime now))
    (report : Tcp.report mem { s with clock := eff } e = ok s')
    (reportStep :
      let r := tcpHostForm config.receive_bytes key
      let t := r.clock l now
      let clockedLog := l ++ [CallsEv.clockTick t]
      TcpTopRel mem laws config key { s with clock := eff } clockedLog h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog clockedLog) cs →
      RowsInv mem laws config key { s with clock := eff } cs clockedLog →
      NotBeforeInv mem laws { s with clock := eff } cs clockedLog →
      DueInv mem laws { s with clock := eff } cs clockedLog →
        ∃ es, TcpTopRel mem laws config key s' (clockedLog ++ es)
            (h ++ [.below (.Upward (.Error p e))]) ∧
          r.At t es ∧ OnTime r clockedLog es t t ∧
          TcpLayerTopRowsInvPlus.RecordsStep mem laws config key { s with clock := eff } cs s'
            (clockedLog ++ es)) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key s cs l h now
      (.Upward (.Error p e)) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  have advance : TcpLayerStepClock.stepped s now = { s with clock := eff } := by
    have e : TcpLayerStepClock.effNow s now = eff :=
      UScalar.eq_of_val_eq (by rw [TcpLayerStepClock.effNow_val, effective]; exact Nat.max_comm _ _)
    rw [← e]; exact TcpLayerStepClock.stepped_eq s now
  obtain ⟨clockRel, atTick, onTick, clockReads, clockRows, clockTimers, clockDue⟩ :=
    TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with now []
      (by simp [tookBelow]) (by simp [tookAbove]) rfl rfl rel reads rows timers due
  simp only [List.append_nil, advance] at clockRel clockRows clockTimers clockDue
  obtain ⟨es, final, atReport, onReport, records⟩ :=
    reportStep clockRel clockReads clockRows clockTimers clockDue
  have ran : (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (.Done, s') := by
    simp only [tcpTakes,
      Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive,
      clock, bind_ok, uncurry_apply_pair]
    rw [report, bind_ok]
  have logs : l ++ ([.clockTick t] ++ es) = (l ++ [.clockTick t]) ++ es := by simp
  refine ⟨.Done, s', ran, trivial, Or.inl ⟨[.clockTick t] ++ es, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · rw [logs]
    exact final
  · obtain ⟨cs', reads', rows', timers', due', step⟩ := records
    rw [logs]
    exact ⟨cs', reads', rows', timers', due', fun hold =>
      step (TcpLayerTopRowsInvPlus.recordsInv_of_rows_eq hold rfl)⟩
  · intro event present stamped he
    rcases List.mem_append.mp present with tick | localReport
    · exact atTick event tick stamped he
    · exact atReport event localReport stamped he
  · intro recoverable
    rw [← List.append_assoc]
    exact onReport (onTick recoverable)
  · intro held
    cases held
  · intro x up
    cases up

#print axioms arrive_icmp_clocked_report

/-- Read the length and header size passed to native IPv4 path MTU processing. -/
theorem quoted_path_mtu_header (orig : Slice U8) (v6 : Bool) (long : 4 ≤ orig.val.length) :
    ∃ total ihl : U16,
      (if v6 then ok (0#u16, 0#u16)
       else
         if Slice.len orig >= 4#usize then do
           let i3 ← Slice.index_usize orig 2#usize
           let i4 ← lift (core.convert.num.FromU16U8.from i3)
           let i5 ← i4 <<< 8#i32
           let i6 ← Slice.index_usize orig 3#usize
           let i7 ← lift (core.convert.num.FromU16U8.from i6)
           let i8 ← lift (i5 ||| i7)
           let i9 ← Slice.index_usize orig 0#usize
           let i10 ← lift (i9 &&& 15#u8)
           let i11 ← lift (core.convert.num.FromU16U8.from i10)
           let i12 ← i11 * 4#u16
           ok (i8, i12)
         else ok (0#u16, 0#u16)) = ok (total, ihl) ∧
      (v6 = false →
        total.val = be16At (tcpOcts orig.val) 2 ∧
        ihl.val = 4 * (byteAt (tcpOcts orig.val) 0 % 16)) := by
  cases v6 with
  | true => exact ⟨0#u16, 0#u16, rfl, by intro impossible; cases impossible⟩
  | false =>
    have enough : Slice.len orig ≥ 4#usize := by
      change (4#usize).val ≤ (Slice.len orig).val
      rw [Slice.len_val, Slice.length]
      exact long
    simp only [Bool.false_eq_true, ↓reduceIte, enough, true_implies]
    obtain ⟨hi, hiRun, hiVal⟩ :=
      ok_of_spec (Slice.index_usize_spec orig 2#usize (by simp [Slice.length]; omega))
    obtain ⟨lo, loRun, loVal⟩ :=
      ok_of_spec (Slice.index_usize_spec orig 3#usize (by simp [Slice.length]; omega))
    obtain ⟨first, firstRun, firstVal⟩ :=
      ok_of_spec (Slice.index_usize_spec orig 0#usize (by simp [Slice.length]; omega))
    obtain ⟨total, totalRun, totalVal⟩ := quoted_be16_val hi lo
    simp only [lift, bind_ok] at totalRun
    obtain ⟨shift, shiftRun, totalShape⟩ := TcpLayerScoreboard.bind_ok_inv totalRun
    have mask : (first &&& 15#u8).val = first.val % 16 := by
      rw [UScalar.val_and]
      change (first.val &&& (2 ^ 4 - 1)) = first.val % 16
      rw [Nat.and_two_pow_sub_one_eq_mod]
    have mask16 : (core.convert.num.FromU16U8.from (first &&& 15#u8)).val = first.val % 16 := by
      unfold core.convert.num.FromU16U8.from
      change ((BitVec.setWidth 16 (first &&& 15#u8).bv).toNat) = _
      rw [BitVec.toNat_setWidth]
      change ((first &&& 15#u8).val % 2 ^ 16) = _
      rw [mask, Nat.mod_eq_of_lt (by have := Nat.mod_lt first.val (by decide : 0 < 16); omega)]
    obtain ⟨ihl, ihlRun, ihlVal⟩ := ok_of_spec
      (UScalar.mul_spec (x := core.convert.num.FromU16U8.from (first &&& 15#u8))
        (y := 4#u16) (by rw [mask16]; have := Nat.mod_lt first.val (by decide : 0 < 16); scalar_tac))
    refine ⟨total, ihl, ?_, ?_, ?_⟩
    · rw [hiRun, bind_ok, lift, bind_ok, shiftRun, bind_ok, loRun, bind_ok,
        lift, bind_ok, lift, bind_ok]
      have shape := ok_inj totalShape
      rw [shape, firstRun, bind_ok, lift, bind_ok, lift, bind_ok, ihlRun, bind_ok]
    · change hi = orig.val[2] at hiVal
      change lo = orig.val[3] at loVal
      rw [be16At, show (2 : Nat) + 1 = 3 from rfl,
        byteAt_tcpOcts (by omega : 2 < orig.val.length), byteAt_tcpOcts (by omega : 3 < orig.val.length)]
      change total.val = orig.val[2].val * 256 + orig.val[3].val
      simpa only [hiVal, loVal] using totalVal
    · change first = orig.val[0] at firstVal
      rw [byteAt_tcpOcts (by omega : 0 < orig.val.length), ← firstVal, ihlVal, mask16]
      change first.val % 16 * 4 = 4 * (first.val % 16)
      exact Nat.mul_comm _ _

end TcpLayerTopHandshakeArriveIcmpEnd
