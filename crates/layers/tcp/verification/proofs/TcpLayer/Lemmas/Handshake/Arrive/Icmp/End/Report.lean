import TcpLayer.Top.Join.WaitersHeld
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Data.Arrive.Prep.TcpTopRelClockStepCore
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.ArriveReady
import TcpLayer.Lemmas.Cookie.Tag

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
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopRecoverable
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpEnd

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj)

/-! ## Top-level ICMP Arrival Obligation (`arrive_icmp_records`, `arrive_icmp_plus`) -/

/-- A report keeps the record witness and accounts for a cleared wait marker. -/
def IcmpArrivalRecords {M B E W O : Type}
    (mem : memory.Memory M B E W O) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (s : Tcp M B E W O) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (h : List LayerEv) (now : U64) (b : Bl) : Prop :=
  TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
    (fun next log crossings => TcpTopRel mem laws config key cookieKey deviceMtu next log crossings ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs next log ∧
      TcpLayerTopJoin.ClearsWaits mem s next (log.drop l.length)) s l h now b

/-- A report that always preserves markers can use the same native run as its records proof. -/
theorem IcmpArrivalRecords.of_native {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s next : Tcp M B E W O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (run : Tcp.arrive_ready mem s now b = ok (.Done, next))
    (clears : ∀ es, TcpLayerTopJoin.ClearsWaits mem s next es)
    (step : TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now b) :
    IcmpArrivalRecords mem laws config key cookieKey deviceMtu s cs l h now b := by
  obtain ⟨answer, after, actual, hands, taken | offered⟩ := step
  all_goals
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (actual.symm.trans run))
  · obtain ⟨es, ⟨rel, records⟩, atTime, onTime, _, _⟩ := taken
    exact ⟨_, _, run, hands, .inl ⟨es, ⟨rel, records, clears _⟩, atTime, onTime,
      (fun eq => nomatch eq), (fun _ eq => nomatch eq)⟩⟩
  · obtain ⟨done, owes, control, es, ⟨rel, records⟩, atTime, onTime⟩ := offered
    exact ⟨_, _, run, hands, .inr ⟨done, owes, control, es, ⟨rel, records, clears _⟩, atTime, onTime⟩⟩

/-- Compose the native call's clock step with the selected ICMP report step. -/
theorem arrive_icmp_clocked_report {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M B E W O} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (timers : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (clock : Tcp.step_clock mem s now = ok (eff, { s with clock := eff }))
    (effective : eff.val = max s.clock.val (callTime now))
    (report : Tcp.report mem { s with clock := eff } e = ok s')
    (reportStep :
      let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      let t := r.clock l now
      let clockedLog := l ++ [CallsEv.clockTick t]
      TcpTopRel mem laws config key cookieKey deviceMtu { s with clock := eff } clockedLog h →
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog clockedLog) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu { s with clock := eff } cs clockedLog →
      NotBeforeInv deviceMtu mem laws { s with clock := eff } cs clockedLog →
      DueInv deviceMtu mem laws { s with clock := eff } cs clockedLog →
        ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu s' (clockedLog ++ es)
            (h ++ [.below (.Upward (.Error p e))]) ∧
          r.At t es ∧ OnTime r clockedLog es t t ∧
          TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu { s with clock := eff } cs s'
            (clockedLog ++ es) ∧ TcpLayerTopJoin.ClearsWaits mem s s' es) :
    IcmpArrivalRecords mem laws config key cookieKey deviceMtu s cs l h now
      (.Upward (.Error p e)) := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  have advance : TcpLayerStepClock.stepped s now = { s with clock := eff } := by
    have e : TcpLayerStepClock.effNow s now = eff :=
      UScalar.eq_of_val_eq (by rw [TcpLayerStepClock.effNow_val, effective]; exact Nat.max_comm _ _)
    rw [← e]; exact TcpLayerStepClock.stepped_eq s now
  obtain ⟨clockRel, atTick, onTick, clockReads, clockRows, clockTimers, clockDue⟩ :=
    TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with now []
      (by simp [tookBelow]) (by simp [tookAbove]) rfl rfl rel reads rows timers due
  simp only [List.append_nil, advance] at clockRel clockRows clockTimers clockDue
  obtain ⟨es, final, atReport, onReport, records, cleared⟩ :=
    reportStep clockRel clockReads clockRows clockTimers clockDue
  have ran : Tcp.arrive_ready mem s now (.Upward (.Error p e)) = ok (.Done, s') := by
    simp only [tcpTakes,
      TcpEffect.Tcp.arrive_ready_eq, TcpEffect.Tcp.arrive_slow_eq,
      clock, bind_ok, uncurry_apply_pair]
    rw [report, bind_ok]
  have logs : l ++ ([.clockTick t] ++ es) = (l ++ [.clockTick t]) ++ es := by simp
  refine ⟨.Done, s', ran, trivial, Or.inl ⟨[.clockTick t] ++ es, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · rw [logs]
    exact final
  · obtain ⟨cs', reads', rows', timers', due', step⟩ := records
    rw [logs]
    exact ⟨cs', reads', rows', timers', due', fun hold =>
      step (TcpLayerTopRowsInvPlus.recordsInv_of_rows_eq hold rfl)⟩
  · simpa only [List.drop_left] using (show TcpLayerTopJoin.ClearsWaits mem s s' ([.clockTick t] ++ es) from
      fun i old row first last id live changed => (cleared i old row first last id live changed).of_right)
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
