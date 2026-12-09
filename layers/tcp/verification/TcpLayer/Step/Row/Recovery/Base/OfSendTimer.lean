import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- A row without a four-tuple. -/
theorem ResentSync.of_not_four {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : ResentSync row inc := fun f => absurd f h

theorem dupIdle_of_not_four {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : DupIdle row inc := fun four => absurd four h

theorem GoBackCover.of_not_four {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : GoBackCover row inc := fun f => absurd f h

theorem GoBackPending.of_not_four {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : GoBackPending row inc := fun f => absurd f h

/-- Our segments are those of the protocol log's sends. -/
theorem ourSyns_of_txs {p q : List Event} (h : txs q = txs p) : ourSyns q = ourSyns p := by
  unfold ourSyns; rw [h]

/-! ## `flight_cover` producers -/

/-- A row without a four-tuple has nothing to cover. -/
theorem flightCover_of_not_four {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : FlightCover row inc := fun four => absurd four h

/-- Closes a goal about one fold step on a quiet entry `e`: the quiet
constructors fall to the default arm (`rfl` after `cases`), the others
contradict `Quiet`. -/
macro "quiet_step" ev:ident ht:ident hd:ident hl:ident : tactic =>
  `(tactic| first
    | rfl
    | (simp [Entry.event?] at $ev:ident; done)
    | exact absurd rfl ($ht _)
    | exact absurd rfl ($hd _ _ _)
    | exact absurd rfl ($hl _ _))

theorem IwLogKept_trans {i1 i2 i3 : Inc Msg} (h12 : TcpLayerTopRowIwCount.IwLogKept i1 i2)
    (h23 : TcpLayerTopRowIwCount.IwLogKept i2 i3) : TcpLayerTopRowIwCount.IwLogKept i1 i3 := by
  intro e d r
  obtain ⟨e2, d2, r2, c2, s2⟩ := h23 e d r
  obtain ⟨e1, d1, r1, c1, s1⟩ := h12 e2 d2 r2
  exact ⟨e1, d1, r1, Nat.le_trans c2 c1, fun s => s1 (s2 s)⟩

theorem LtLogKept_trans {i1 i2 i3 : Inc Msg} (h12 : TcpLayerTopRowIwCount.LtLogKept i1 i2)
    (h23 : TcpLayerTopRowIwCount.LtLogKept i2 i3) : TcpLayerTopRowIwCount.LtLogKept i1 i3 := by
  intro e
  obtain ⟨e2, l2⟩ := h23 e
  obtain ⟨e1, l1⟩ := h12 e2
  exact ⟨e1, fun l => l2 (l1 l)⟩

/-- A row without a four-tuple. -/
theorem karnUnsampled_of_not_four {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : KarnUnsampled row inc := fun four => absurd four h

/-- The send sequence kept across an expiry followed by quiet entries. -/
theorem GoBackPending.of_send_timer {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {t : Nat} {es : List (Entry Msg)} (h : GoBackPending row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (send : row'.send = row.send) (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.timerExpired t] ++ es)
    (quiet : ∀ e ∈ es, Quiet e) : GoBackPending row' inc' := by
  have hsyn : ourSyns inc'.proto = ourSyns inc.proto := by
    change ourSyns (proj (entries inc'.log)) = ourSyns (proj (entries inc.log))
    rw [log, append_quiet_of_snoc (fun tr => ourSyns (proj tr))
      (fun tr e q => ourSyns_snoc_quiet tr e q) _ _ quiet, proj_snoc_none _ _ rfl]
  refine h.of_same four send agreed ([.timerExpired t] ++ es) (by rw [log, List.append_assoc])
    (fun e he s n hs => ?_) hsyn
    (.of_silent agreed _ (by rw [log, List.append_assoc]) (fun e he => by
      rcases List.mem_append.mp he with he | he
      · simp at he; subst he; exact .inl rfl
      · exact (quiet e he).1))
  rcases List.mem_append.mp he with he | he
  · simp at he; subst he; cases hs
  · exact (quiet e he).not_sent s n hs

end TcpLayerTopRowRecovery
