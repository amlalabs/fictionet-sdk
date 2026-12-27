import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.AgreedSame.Base
import TcpLayer.Lemmas.AgreedSame.Rtt.Rules
import TcpLayer.Lemmas.AgreedSame.User.Timers
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Rtt.Rules
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Timers
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Scoreboard

/-!
# The R1 row facts under other agreed options before any processed segment

Before the first processed segment the agreed options change no reading the R1 facts make
(the sender's state, the stream sends, the stalls, the thresholds, the probes answered), so
the facts of a row hold against the same log with any agreed options (`R1Row.agreed_noProc`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

variable {Bf Rn : Type}

open TcpLayerTopHandshakeSynSentAgreedRttRules in
/-- The R1 facts of a row against its log with other agreed options, before any processed
segment. -/
theorem R1Row.agreed_noProc {row : conn.Conn Bf Rn} {inc : Inc Msg} (a : Agreed)
    (h : R1Row row inc) (np : NoProc inc.proto) : R1Row row { inc with agreed := a } := by
  have np' : NoProc (proj (entries inc.log)) := np
  have count : ∀ y, retransmissionTimeouts a (entries inc.log) y =
      retransmissionTimeouts inc.agreed (entries inc.log) y :=
    TcpLayerTopHandshakeSynSentAgreedUserTimers.retransmissionTimeouts_noProc a inc.agreed np'
  have stall : ∀ y k j, sameR1Stall a (entries inc.log) y k j ↔
      sameR1Stall inc.agreed (entries inc.log) y k j :=
    fun y k j => sameR1Stall_noProc a inc.agreed np' y k j
  have hit : ∀ n y t, reached a ((entries inc.log).take n) y t
        (thresholds tcpEndpointConfig a ((entries inc.log).take n) y).1 =
      reached inc.agreed ((entries inc.log).take n) y t
        (thresholds tcpEndpointConfig inc.agreed ((entries inc.log).take n) y).1 := by
    intro n y t
    rw [take_thresholds a inc.agreed np' tcpEndpointConfig n y, take_reached a inc.agreed np' n y t]
  refine ⟨fun f run pos => ?_, fun f nx cnt pa nsa => ?_, fun f => ?_, fun f run adv on => ?_,
    h.clock⟩
  · change 0 < retransmissionTimeouts a (entries inc.log) (r1Pos row) at pos
    rw [count] at pos
    exact h.guard f run pos
  · change 3 ≤ retransmissionTimeouts a (entries inc.log) (r1Pos row) at cnt
    change probesAnswered a inc.proto = false at pa
    rw [count] at cnt
    rw [TcpLayerTopHandshakeSynSentAgreedUserTimers.probesAnswered_noProc a inc.agreed np] at pa
    have old := h.advice f nx cnt pa nsa
    change AdviceSince a (entries inc.log) (r1Pos row)
    intro i s n hi hs hocc hmid
    rw [take_streamSend a inc.agreed np' i s.seg] at hs
    exact old i s n hi hs hocc (fun k hk hk' w o hw hws => hmid k hk hk' w o hw
      (by rw [take_streamSend a inc.agreed np' k w.seg]; exact hws))
  · have old := h.report f
    change ReportInStall a (entries inc.log) (r1Pos row)
    intro k₀ t₀ st tm hr on
    rw [stall] at st
    rw [hit] at hr
    obtain ⟨k, t, st', hr', rep⟩ := old k₀ t₀ st tm hr on
    exact ⟨k, t, (stall _ _ _).mpr st', (hit k _ t).trans hr', rep⟩
  · obtain ⟨k, t, st', hr', rep⟩ := h.advised f run adv on
    exact ⟨k, t, (stall _ _ _).mpr st', (hit k _ t).trans hr', rep⟩

open TcpLayerTopAgreedSameRttRules in
/-- The R1 facts of a row against its log with agreed options that read the log the same
way (`Same`). -/
theorem R1Row.agreed_same {row : conn.Conn Bf Rn} {inc : Inc Msg} {a : Agreed}
    (h : R1Row row inc) (hS : TcpLayerTopAgreedSameBase.Same inc.agreed a inc.proto) :
    R1Row row { inc with agreed := a } := by
  have hS' : TcpLayerTopAgreedSameBase.Same inc.agreed a (proj (entries inc.log)) := hS
  have count : ∀ y, retransmissionTimeouts a (entries inc.log) y =
      retransmissionTimeouts inc.agreed (entries inc.log) y := fun y =>
    (TcpLayerTopAgreedSameUserTimers.retransmissionTimeouts_same _ _ hS' y).symm
  have stall : ∀ y k j, sameR1Stall a (entries inc.log) y k j ↔
      sameR1Stall inc.agreed (entries inc.log) y k j :=
    fun y k j => (sameR1Stall_same inc.agreed a hS' y k j).symm
  have hit : ∀ n y t, reached a ((entries inc.log).take n) y t
        (thresholds tcpEndpointConfig a ((entries inc.log).take n) y).1 =
      reached inc.agreed ((entries inc.log).take n) y t
        (thresholds tcpEndpointConfig inc.agreed ((entries inc.log).take n) y).1 := by
    intro n y t
    rw [take_thresholds inc.agreed a hS' tcpEndpointConfig n y, take_reached inc.agreed a hS' n y t]
  refine ⟨fun f run pos => ?_, fun f nx cnt pa nsa => ?_, fun f => ?_, fun f run adv on => ?_,
    h.clock⟩
  · change 0 < retransmissionTimeouts a (entries inc.log) (r1Pos row) at pos
    rw [count] at pos
    exact h.guard f run pos
  · change 3 ≤ retransmissionTimeouts a (entries inc.log) (r1Pos row) at cnt
    change probesAnswered a inc.proto = false at pa
    rw [count] at cnt
    rw [← TcpLayerTopAgreedSameUserTimers.probesAnswered_same inc.agreed a hS] at pa
    have old := h.advice f nx cnt pa nsa
    change AdviceSince a (entries inc.log) (r1Pos row)
    intro i s n hi hs hocc hmid
    rw [← take_streamSend inc.agreed a hS' i s.seg] at hs
    exact old i s n hi hs hocc (fun k hk hk' w o hw hws => hmid k hk hk' w o hw
      (by rw [← take_streamSend inc.agreed a hS' k w.seg]; exact hws))
  · have old := h.report f
    change ReportInStall a (entries inc.log) (r1Pos row)
    intro k₀ t₀ st tm hr on
    rw [stall] at st
    rw [hit] at hr
    obtain ⟨k, t, st', hr', rep⟩ := old k₀ t₀ st tm hr on
    exact ⟨k, t, (stall _ _ _).mpr st', (hit k _ t).trans hr', rep⟩
  · obtain ⟨k, t, st', hr', rep⟩ := h.advised f run adv on
    exact ⟨k, t, (stall _ _ _).mpr st', (hit k _ t).trans hr', rep⟩

end TcpLayerTopRowRecovery
