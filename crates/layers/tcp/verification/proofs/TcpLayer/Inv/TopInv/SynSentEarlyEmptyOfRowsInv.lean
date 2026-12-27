import RfcFormTcpReading
import RfcFormTcpHeldReadings
import TcpProtoSpec.WireRoundTrip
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
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopInv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section ProbeClock

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M : Type}

/-- A received segment that moves the oldest outstanding position clears the
deferred origin: the probe clock is the probe count's. -/
theorem rtoProbeSince_snoc_received_moved (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore) (y : UInt32)
    (hmoved : ((earliestOutstanding a (proj tr)).isSome &&
      earliestOutstanding a (proj (tr ++ [.received x m])) != earliestOutstanding a (proj tr)) = true) :
    rtoProbeSince a (tr ++ [.received x m]) y = (probeTransmissions a (tr ++ [.received x m]) y).2 := by
  have hnone : deferredRtoOrigin a (tr ++ [.received x m]) = none := by
    unfold deferredRtoOrigin
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [ite_eq_left hmoved]
  unfold rtoProbeSince
  rw [hnone]
  rfl

end ProbeClock

/-- An offer that opens the window is not the kept window: it announces more than `kept`. -/
theorem wndOf_opens_room {room kept next sh step : Nat}
    (h : kept < wndScaled (wndOf room kept next sh step) sh) :
    kept < wndOf room kept next sh step :=
  lt_of_lt_of_le h (wndScaled_le _ _)

/-- `UnackedRxLe` for the same state, RCV.NXT, right edge, Agreed and events. -/
theorem unackedRxLe_congr {st st' : conn.State} {nx nx' ed ed' : Nat} {a a' : Agreed}
    {p p' : List TcpProtoSpec.Event} (h : UnackedRxLe st nx ed a p) (hst : st' = st)
    (hnx : nx' = nx) (hed : ed' = ed) (hag : a' = a) (hp : p' = p) :
    UnackedRxLe st' nx' ed' a' p' := by
  subst hst hnx hed hag hp
  exact h

/-- `crossing_offers` for a row with the same state and agreed options against a
log with the same SYN observers. -/
theorem crossingOffers_of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {a a' : TcpProtoSpec.Agreed} {p p' : List TcpProtoSpec.Event}
    (old : HasFourTuple row.state → TcpProtoSpec.established a p = false →
      TcpProtoSpec.crossingSyns p = true → TcpProtoSpec.crossingOptionsSettled p = false →
      (TcpProtoSpec.ourSyns p).any (fun s => !s.wsValues.isEmpty) = true ∧
      (row.agreed.stamps = .On →
        (TcpProtoSpec.peerSyns p).any (fun s => !s.tsValues.isEmpty) = true ∧
        (TcpProtoSpec.ourSyns p).any (fun s => !s.tsValues.isEmpty) = true))
    (state : row'.state = row.state) (agreed : row'.agreed.stamps = row.agreed.stamps)
    (est : TcpProtoSpec.established a' p' = TcpProtoSpec.established a p)
    (crossing : TcpProtoSpec.crossingSyns p' = TcpProtoSpec.crossingSyns p)
    (settled : TcpProtoSpec.crossingOptionsSettled p' = TcpProtoSpec.crossingOptionsSettled p)
    (ours : TcpProtoSpec.ourSyns p' = TcpProtoSpec.ourSyns p)
    (peers : TcpProtoSpec.peerSyns p' = TcpProtoSpec.peerSyns p) :
    HasFourTuple row'.state → TcpProtoSpec.established a' p' = false →
      TcpProtoSpec.crossingSyns p' = true → TcpProtoSpec.crossingOptionsSettled p' = false →
      (TcpProtoSpec.ourSyns p').any (fun s => !s.wsValues.isEmpty) = true ∧
      (row'.agreed.stamps = .On →
        (TcpProtoSpec.peerSyns p').any (fun s => !s.tsValues.isEmpty) = true ∧
        (TcpProtoSpec.ourSyns p').any (fun s => !s.tsValues.isEmpty) = true) := by
  intro four e c st
  rw [state] at four
  rw [est] at e
  rw [crossing] at c
  rw [settled] at st
  rw [ours, peers, agreed]
  exact old four e c st

/-- `agreed_sack_sync` for a row with the same state and SACK agreement against
a log with the same peer SYN and the same SYNs of ours. -/
theorem agreedSackSync_of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {p p' : List TcpProtoSpec.Event}
    (old : HasFourTuple row.state → row.state ≠ .SynSent → row.state ≠ .TimeWait →
      (row.agreed.sack = conn.Sack.On ↔
        (TcpProtoSpec.peerSyn p).any (fun r => r.seg.hasSackPermitted) = true) ∧
      (row.agreed.sack = conn.Sack.On → TcpProtoSpec.ourSyns p ≠ [] →
        (TcpProtoSpec.ourSyns p).any (·.hasSackPermitted) = true))
    (state : row'.state = row.state) (sack : row'.agreed.sack = row.agreed.sack)
    (peer : TcpProtoSpec.peerSyn p' = TcpProtoSpec.peerSyn p)
    (ours : TcpProtoSpec.ourSyns p' = TcpProtoSpec.ourSyns p) :
    HasFourTuple row'.state → row'.state ≠ .SynSent → row'.state ≠ .TimeWait →
      (row'.agreed.sack = conn.Sack.On ↔
        (TcpProtoSpec.peerSyn p').any (fun r => r.seg.hasSackPermitted) = true) ∧
      (row'.agreed.sack = conn.Sack.On → TcpProtoSpec.ourSyns p' ≠ [] →
        (TcpProtoSpec.ourSyns p').any (·.hasSackPermitted) = true) := by
  intro four ns ntw
  rw [state] at four ns ntw
  rw [sack, peer, ours]
  exact old four ns ntw

/-- In the SYN-RECEIVED of a simultaneous open whose options are not settled, an
offer that is on was carried by one of our SYNs: the case `crossing_syn_ack` turns
Timestamps on in (RFC 7323 section 3.2). -/
theorem RowMatchesInc.ourSyns_ts_of_offer {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hsr : row.state = .SynReceived) (hcr : row.send_cold.crossing ≠ .Settled)
    (initial : (TcpProtoSpec.ourSyns inc.proto).any (·.isInitialSyn) = true)
    (hoff : TcpLayerUser.connSynTimestampOffer row = true) :
    (TcpProtoSpec.ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true :=
  (hm.syn_recv_crossing_offer hsr hcr initial).trans hoff

/-- The old (SND.MAX) form of the reduction window clauses of
`RowMatchesInc.ecn_sync` from the data-end form: the data end is at most
SND.MAX (`TcpLayerTier1.eceDataEnd_le_max`). -/
theorem reductionWindow_of_dataEnd {M : Type} {una de max ru : Nat} {a : Agreed}
    {tr : List (Entry M)} {p : List Event} (hde : de ≤ max)
    (h7 : (una < ru ∨ de ≤ ru) → reducedThisWindow a tr = true)
    (h9 : (una < ru ∨ de ≤ ru) →
      ∃ off, lastReductionOffset a tr = some off ∧
        (una < ru → sentNew a tr ≤ off ∨ ackedStreamOffset a p + (ru - una) ≤ off) ∧
        (de ≤ ru → sentNew a tr ≤ off)) :
    ((una < ru ∨ max ≤ ru) → reducedThisWindow a tr = true) ∧
    ((una < ru ∨ max ≤ ru) →
      ∃ off, lastReductionOffset a tr = some off ∧
        (una < ru → sentNew a tr ≤ off ∨ ackedStreamOffset a p + (ru - una) ≤ off) ∧
        (max ≤ ru → sentNew a tr ≤ off)) := by
  have hg : (una < ru ∨ max ≤ ru) → (una < ru ∨ de ≤ ru) :=
    fun g => g.imp id (fun hm => Nat.le_trans hde hm)
  refine ⟨fun g => h7 (hg g), fun g => ?_⟩
  obtain ⟨off, hoff, h1, h2⟩ := h9 (hg g)
  exact ⟨off, hoff, h1, fun hm => h2 (Nat.le_trans hde hm)⟩

/-- Clauses 7 and 9 of `RowMatchesInc.ecn_sync` in their SND.MAX form, for
readers of the old guard (`reductionWindow_of_dataEnd`). -/
theorem RowMatchesInc.ecn_window_old {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state) :
    ((row.send.una.val < row.ecn.reduced_until.val ∨
        row.send.max.val ≤ row.ecn.reduced_until.val) →
      reducedThisWindow inc.agreed (entries inc.log) = true) ∧
    ((row.send.una.val < row.ecn.reduced_until.val ∨
        row.send.max.val ≤ row.ecn.reduced_until.val) →
      ∃ off, lastReductionOffset inc.agreed (entries inc.log) = some off ∧
        (row.send.una.val < row.ecn.reduced_until.val →
          sentNew inc.agreed (entries inc.log) ≤ off ∨
          ackedStreamOffset inc.agreed inc.proto +
            (row.ecn.reduced_until.val - row.send.una.val) ≤ off) ∧
        (row.send.max.val ≤ row.ecn.reduced_until.val →
          sentNew inc.agreed (entries inc.log) ≤ off)) := by
  obtain ⟨_, _, _, _, _, _, h7, _, h9, _⟩ := hm.ecn_sync hft
  exact reductionWindow_of_dataEnd (TcpLayerTier1.eceDataEnd_le_max row.send) h7 h9

/-- The `handle_ece` guard on SND.MAX gives the guard on the data end. -/
theorem ecnGuard_of_max {una ru : Nat} {send : conn.Sending}
    (g : una < ru ∨ send.max.val ≤ ru) : una < ru ∨ (TcpLayerTier1.eceDataEnd send).val ≤ ru :=
  g.imp id (fun hm => Nat.le_trans (TcpLayerTier1.eceDataEnd_le_max send) hm)

theorem sentNew_snoc_user_kept {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (c : UserCall) : sentNew a (tr ++ [.user t c]) = sentNew a tr := by
  unfold sentNew; rw [TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]; simp

/-- The last two clauses of `RowMatchesInc.ecn_sync` across a send (RFC 3168
section 6.1.2): SND.UNA, `reduced_until`, the last reduction and the data
acknowledged are kept, SND.MAX and the data end (`TcpLayerTier1.eceDataEnd`)
do not shrink, the new data sent is at most the octets the data end passes
the old SND.MAX by (none once a FIN is out), and new data goes out only while
the data acknowledged plus the octets in flight is at most the data sent
before. -/
theorem reductionWindow_send {M : Type} {una de max ru de' max' iss : Nat} {G G' : Prop}
    {a : Agreed} {tr tr' : List (Entry M)} {p p' : List Event}
    (h : ((una < ru ∨ de ≤ ru) →
      ∃ off, lastReductionOffset a tr = some off ∧
        (una < ru → sentNew a tr ≤ off ∨ ackedStreamOffset a p + (ru - una) ≤ off) ∧
        (de ≤ ru → sentNew a tr ≤ off)) ∧ ru ≤ max ∧ MarkerCovers G a tr de iss ru)
    (hmax : max ≤ max') (hde : de ≤ de')
    (hl : lastReductionOffset a tr' = lastReductionOffset a tr)
    (hk : ackedStreamOffset a p' = ackedStreamOffset a p)
    (hN : sentNew a tr' ≤ sentNew a tr + (de' - max))
    (hrel : una < ru → sentNew a tr < sentNew a tr' →
      ackedStreamOffset a p + (ru - una) ≤ sentNew a tr)
    (hG : G' → G) (hmono : sentNew a tr ≤ sentNew a tr')
    (hdN : Max.max de' (iss + 1) ≤ Max.max de (iss + 1) + (sentNew a tr' - sentNew a tr)) :
    ((una < ru ∨ de' ≤ ru) →
      ∃ off, lastReductionOffset a tr' = some off ∧
        (una < ru → sentNew a tr' ≤ off ∨ ackedStreamOffset a p' + (ru - una) ≤ off) ∧
        (de' ≤ ru → sentNew a tr' ≤ off)) ∧ ru ≤ max' ∧ MarkerCovers G' a tr' de' iss ru := by
  obtain ⟨h, hru, h11⟩ := h
  refine ⟨fun hg => ?_, Nat.le_trans hru hmax, fun g off hoff => ?_⟩
  rotate_left
  · rw [hl] at hoff
    have := h11 (hG g) off hoff
    generalize Max.max de (iss + 1) = X at this hdN
    generalize Max.max de' (iss + 1) = X' at hdN ⊢
    omega
  obtain ⟨off, hoff, h1, h2⟩ := h (hg.imp id (fun hm => Nat.le_trans hde hm))
  refine ⟨off, by rw [hl]; exact hoff, fun hu => ?_, fun hm => ?_⟩
  · rw [hk]
    by_cases hnew : sentNew a tr < sentNew a tr'
    · have hr := hrel hu hnew
      rcases h1 hu with hs | ha
      · exact Or.inr (hr.trans hs)
      · exact Or.inr ha
    · rcases h1 hu with hs | ha
      · exact Or.inl (Nat.le_trans (Nat.le_of_not_lt hnew) hs)
      · exact Or.inr ha
  · have hs := h2 (Nat.le_trans hde hm)
    have h0 : de' - max = 0 := Nat.sub_eq_zero_of_le (Nat.le_trans hm hru)
    rw [h0, Nat.add_zero] at hN
    exact Nat.le_trans hN hs

end TcpLayerTopInv

namespace TcpLayerTopInv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- Under the hold, the retransmission timer that ends it is armed or the
clock is near its limit. -/
theorem QueuedTimerArmed.held_retransmit {Bf Rn : Type} {row : conn.Conn Bf Rn} {clock : U64}
    (armed : QueuedTimerArmed row) (holdClock : EcnHoldClock row clock)
    (four : HasFourTuple row.state) (live : row.state ≠ .TimeWait) :
    row.timers.persist ≠ seq.FAR ∨ row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val / 2 ≤ clock.val :=
  Or.imp_right (fun held => by
    by_cases far : row.timers.retransmit = seq.FAR
    · exact Or.inr ((holdClock four live held).1 far)
    · exact Or.inl far) armed

/-! ## Group 4 (`CleanAt`) & `HostWakeEq` -/

variable {M Bf Rn Rw Ow : Type}

/-- Group 4 (`clean`): Holds after `prepare s now = ok (none, s')` and
`pull s' now = ok (.Nothing, _)`: the owed-reset ring is empty, no row has a
pending report, and every non-Closed non-deferred row has `owes = false`,
`reset = .None`, and `max s.clock now < timers.wake`. -/
def CleanAt (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (now : U64) : Prop :=
  s.owed_len = 0#usize ∧
  (∀ i row, SlotSome mem s i row → row.reports.pending = false) ∧
  (∀ i row, SlotSome mem s i row → row.state ≠ .Closed →
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
    row.owes = false ∧ row.reset = conn.Reset.None ∧
    max s.clock.val (callTime now) < row.timers.wake.val)

/-- Exact wake characterization of `Tcp.earliest` (matching `Layer.wake` in
`crates/layers/tcp/src/lib.rs`, including Form 2 `DEFERRED_OWED` / `COLD_DEFERRED`
clamping strictly past `deferred_at` and near-`U64.max` saturation guard). -/
def HostWakeEq (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (w : U64) : Prop :=
  (tcpTakes mem).LayerInst.wake s = ok w ∧
  (w = seq.FAR →
    s.owed_len = 0#usize ∧
    (s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∧
    ∀ i row, SlotSome mem s i row →
      row.timers.wake = seq.FAR ∧
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
  (s.deferred_mask ≠ 0#u8 →
    (∀ i row, SlotSome mem s i row →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
      row.owes = false ∧ s.deferred_at.val < row.timers.wake.val) →
    s.deferred_at.val < seq.FAR.val - 1 →
    s.deferred_at.val < w.val)

/-- Extract `finAt` directly from `RowsInv` for any non-Closed, non-Listen slot `i`. -/
theorem finAt_of_rowsInv {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) (hft : HasFourTuple row.state) :
    ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      row.send.una.val ≤ at'.val →
      row.send.una.val + row.send_buffer.len.val ≤ at'.val := by
  intro at' hfin hle
  have heq := ((hrows.connected hslot hft).fin_sent at' hfin).1 hle
  unfold textStart at heq
  omega

/-- A row in SYN-SENT holds no out-of-order text (`pre_sync_clean`). -/
theorem synSent_early_empty_of_rowsInv {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent) :
    row.early.len = 0#usize :=
  ((hrows.pre_sync_clean i row hslot).2.2 hst).2.2.2.2

end TcpLayerTopInv
