import RfcFormTcpHost
import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable

variable {cookieKey : Option TcpCookieKey}
variable {Message : Type}

section OnTimeHelpers

variable {cookieKey : Option TcpCookieKey}
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

variable {M Bf Rn Rw Ow : Type}

/-- **`DueInv`-powered `Recoverable` theorem (for `wake_step` and `prepare = none`):**
If `TcpTopRel` holds with `Recoverable l (latest l)`, and at target time `t ≥ s.clock.val`
every active row with an armed ACK deadline satisfies `¬ (row.ack_owed ∧ row.owes)` and
`(row.timers.ack ≠ FAR → t ≤ row.timers.ack.val)`, then `Recoverable l t` holds! -/
theorem recoverable_of_rel_due_at {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {t : Nat}
    (hClk : ClockInv mem laws config.receive_bytes key cookieKey s l)
    (hQ : HostQueueInv mem laws s l)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (hDue : DueInv mem laws s cs l)
    (ht : s.clock.val ≤ t)
    (hrec_lat : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Recoverable l
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).latest l))
    (hrows_ok : ∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
      ¬ (row.ack_owed = true ∧ row.owes = true) ∧
      (row.timers.ack ≠ seq.FAR → t ≤ row.timers.ack.val))
    [noCookie : NoCookieKey cookieKey] :
    (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Recoverable l t := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have hrec_clk : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).Recoverable l s.clock.val := by
    rw [hClk.clock_eq]; exact hrec_lat
  obtain ⟨hack_all, hfin_closed, hlive_clk⟩ :=
    ackDeadlines_and_live_of_rel_recoverable hClk hR hRows (Nat.le_refl _) hrec_clk
  refine recoverable_of_rel_at hClk hQ hR hRows ht hack_all hfin_closed ?_
    (unmatchedIcmpOk_of_recoverable hrec_lat)
  intro i row inc hact idx r hi hna
  by_cases hex : ∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
      acksRx inc.agreed (inc.proto.take idx) r tx = true
  · -- Already acked in `inc.proto`! Extract its timing from `hlive_clk` (or `hack_all`!).
    -- Actually, wait: `hlive_clk` gives either a timely ACK, or `s.clock.val < r.t + ackDelayMs`, or `AckDeferredBelow`!
    -- Wait: if `hex` gives an ACK `k` with `r.t + ackDelayMs ≤ tx.t`, then `hack_all` at `(idx, k)` ALREADY gives
    -- either an EARLIER timely ACK `k' < k`, OR `AckDeferredBelow l nm r`!
    obtain ⟨k, tx, hik, hk, hacks⟩ := hex
    by_cases hlt : tx.t < r.t + ackDelayMs
    · exact Or.inl ⟨k, tx, hik, hk, Or.inl hlt, hacks⟩
    · rcases hack_all _ hact.2.2.2.in_names inc (List.mem_of_getLast? hact.2.2.1)
          idx k r hik hi hna ⟨.sent tx, hk, by simp [Event.time]; omega⟩ with
        ⟨k', tx', hik', _, hk', hkt', hacks'⟩ | hdef
      · exact Or.inl ⟨k', tx', hik', hk', Or.inl hkt', hacks'⟩
      · exact Or.inr (Or.inr hdef)
  · -- Unacked in `inc.proto`: `DueInv.ack_deadline_armed` applies directly!
    have hunacked : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
        acksRx inc.agreed (inc.proto.take idx) r tx = false := by
      intro k tx hik hk
      cases ha : acksRx inc.agreed (inc.proto.take idx) r tx with
      | false => rfl
      | true => exact False.elim (hex ⟨k, tx, hik, hk, ha⟩)
    obtain ⟨_, _, _, hcases⟩ := hDue.ack_deadline_armed i row inc idx r hact hi hna hunacked
    obtain ⟨hno_owes, hack_ge⟩ := hrows_ok i row inc hact
    rcases hcases with h1 | ⟨_, _, hdef⟩ | ⟨hne_far, hlt_ack⟩
    · exact False.elim (hno_owes h1)
    · rcases hdef with hdb | hclk_ge
      · exact Or.inr (Or.inr hdb)
      · rcases hlive_clk i row inc hact idx r hi hna with
          ⟨k, tx, hik, hk, _, hacks⟩ | hlt_clk | hdb
        · exact False.elim (hex ⟨k, tx, hik, hk, hacks⟩)
        · omega
        · exact Or.inr (Or.inr hdb)
    · have := hack_ge hne_far
      exact Or.inr (Or.inl (by omega))

#print axioms recoverable_of_rel_due_at

end OnTimeHelpers
end TcpLayerTopRecoverable
