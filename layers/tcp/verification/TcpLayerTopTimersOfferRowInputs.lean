import TcpLayerTopTimersOfferRow
import TcpLayerTopTimersTickRtoOk
import TcpLayerTopRowsInvPlus

/-! # Phase 4 (`TcpLayerTopTimersOfferRowInputs`): `DueOfferReceipt` and `OfferRowInputs` bridges

Bridges `TcpTopRel` / `RowsInv` / `NotBeforeInv` / `DueInv` (and `TickRecordInputs` +
`TickDeferredReceipt`) into `TcpLayerTopTimersOfferRow`:

1. **`dueOffer_of_tick_inputs`**: unconditionally closes
   `TcpLayerTopTimersOfferRow.DueOfferReceipt` via
   `TcpLayerTopTimersTickRtoOk.offer_due_records`.
2. **Provable `OfferRowInputs` obligations**:
   * `offerRow_rto_of_not_owes`: closes `OfferRowInputs.rto` when `row.owes = false`
     and `HasFourTuple row.state` via `DueInv.unacked_rto_armed` +
     `TcpLayerTopTimersTickRow.earliestOutstanding_of_row`.
   * `offerRow_seatClean_acked_zero` and `offerRow_seatClean_urgent_active_of_pos`:
     proves `ackedStreamOffset inc.agreed inc.proto = 0` whenever `HasFourTuple`
     and `row.send.max = row.send.iss`, deriving `row.send_cold.urgent_active = true`
     from `0 < off`.
   * `offerRow_deniedClean_synSent_of_not_owes`: closes `row.send.next ≠ row.send.iss`
     for non-owed `SynSent` rows via `DueInv.active_open_syn_due`.
   * `offerRow_deniedClean_zwp_of_not_owes`: closes the finite-RTO ZWP bound
     when `row.owes = false` and `peerAckWindow = some (b, 0)` via `DueInv.zwp_armed`.
3. **Minimal `OfferRowResidual`**: isolates ONLY the invariant gaps not carried by
   `DueInv` / `RowsInv`, and composes into `offerRowInputs_of_residual`,
   `offer_row_records_of_inputs`, and `prepare_records_of_offers_of_inputs`
   (using `TcpLayerTopTimersProgressWrap.prepare_records_of_offers_at_prior`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersChosen (effNow effNow_val)
open TcpLayerTopTimersTickSlot (SlotInv ActiveAt slotInv_of_invs)
open TcpLayerTopTimersOfferRow (DueOfferReceipt OfferRowInputs DeniedNoAckClean
  IdleRestartReceipt offer_row_records_at_prior)
open TcpLayerTopTimersTickRtoOk (TickRecordInputs TickDeferredReceipt offer_due_records)
open TcpLayerTopTimersProgressWrap (prepare_records_of_offers_at_prior)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersOfferRowInputs

section Bridges

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Unconditionally discharge `DueOfferReceipt` from `TickRecordInputs` and
`TickDeferredReceipt` via `TcpLayerTopTimersTickRtoOk.offer_due_records`. -/
theorem dueOffer_of_tick_inputs
    (tickInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TickRecordInputs laws config key cs i row (effNow s now))
    (tickDeferred : TickDeferredReceipt laws config key) :
    DueOfferReceipt mem laws config key := by
  intro s cs l h i row back now rel reads rows notBefore due slot mutable hDue hDef
  obtain ⟨ticked, planned, planBack, hCall, hSlot, hMut, hFrame, hRecords, hAtClk, hOnClk⟩ :=
    offer_due_records now rel reads rows notBefore due slot mutable hDue hDef
      (tickInputs now rel reads slot) tickDeferred
  obtain ⟨esTick, hRel, hAtTick, _, cs', hReads', hRows', hNb', hDue', _, hOnTick⟩ := hRecords
  have hClock : ticked.clock = effNow s now := by
    simpa only using hFrame.clock
  exact ⟨ticked, planned, planBack, esTick, cs', hCall, hSlot, hMut, hClock,
    hRel, hReads', hRows', hNb', hDue', hAtTick, hOnTick, hAtClk, hOnClk⟩

private theorem s_clock_le_effNow {s : Tcp M Bf Rn Rw Ow} (now : U64) :
    s.clock.val ≤ (effNow s now).val := by
  rw [effNow_val]
  exact Nat.le_max_right _ _

/-- Discharge `OfferRowInputs.rto` from `DueInv.unacked_rto_armed` whenever
`row.owes = false` and `HasFourTuple row.state`. -/
theorem offerRow_rto_of_not_owes
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l)
    (due : DueInv mem laws s cs l)
    (slot : SlotSome mem s i row)
    (four : HasFourTuple row.state)
    (notOwes : row.owes = false) :
    row.ecn.timer_hold = false → row.send.una.val < row.send.max.val →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
      row.timers.retransmit ≠ seq.FAR ∨
      seq.FAR.val ≤ (effNow s now).val + max 1000 row.rtt.rto.val := by
  intro _ unaLtMax
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore due slot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := inv.slot_wf
  obtain ⟨_, hIssUna, _, _, _, hDiff, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, inc, latest, matched, _⟩ := bounds four
  have notClosed : row.state ≠ .Closed := TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four
  have active : ActiveRowInc mem laws s cs l i row inc := ⟨slot, notClosed, latest, matched⟩
  have heo : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat row.send.una.val) := by
    rw [TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched four hIssUna
      (Nat.le_of_lt unaLtMax) hDiff, ite_eq_left unaLtMax]
  obtain ⟨_, rtoBound⟩ := due.unacked_rto_armed i row inc _ active heo
  rcases rtoBound with readyOrDef | finite | sat
  · rcases readyOrDef with owes | deferred
    · rw [notOwes] at owes; cases owes
    · exact Or.inl deferred
  · exact Or.inr (Or.inl finite)
  · have clkLe := s_clock_le_effNow now (s := s)
    exact Or.inr (Or.inr (Nat.le_trans sat (Nat.add_le_add_right clkLe _)))

private theorem ourSyns_append (p q : List Event) :
    ourSyns (p ++ q) = ourSyns p ++ ourSyns q := by
  simp only [ourSyns, txs, List.filterMap_append, List.map_append, List.filter_append]

private theorem ourSyns_withPrefixAux_nil (acc l : List Event)
    (hacc : ourSyns acc = []) (hl : ourSyns l = []) :
    ∀ pe ∈ withPrefixAux acc l, ourSyns pe.1 = [] := by
  induction l generalizing acc with
  | nil =>
    intro pe hpe
    simp [withPrefixAux] at hpe
  | cons x xs ih =>
    intro pe hpe
    simp only [withPrefixAux, List.mem_cons] at hpe
    have hsplit : ourSyns ([x] ++ xs) = [] := hl
    rw [ourSyns_append, List.append_eq_nil_iff] at hsplit
    rcases hpe with rfl | hrest
    · exact hacc
    · exact ih (acc ++ [x]) (by rw [ourSyns_append, hacc, hsplit.1]; rfl) hsplit.2 pe hrest

/-- With no sent SYN in the protocol history (`ourSyns p = []`), no octets have
been acknowledged (`ackedStreamOffset a p = 0`). -/
theorem ackedStreamOffset_eq_zero_of_ourSyns_nil (a : Agreed) (p : List Event)
    (hnil : ourSyns p = []) : ackedStreamOffset a p = 0 := by
  have hfold : ∀ (xs : List (List Event × Event)) (acc : Nat),
      acc = 0 → (∀ pe ∈ xs, (sndState a pe.1).iss = none) →
      xs.foldl (fun acc pe =>
        let before := sndState a pe.1
        let after := sndStep a before pe
        if before.iss.isSome && lt32 before.una after.una then
          let delta := (after.una - before.una).toNat
          let synBytes := if !before.synAcked && after.synAcked then 1 else 0
          acc + (delta - synBytes)
        else acc) acc = 0 := by
    intro xs
    induction xs with
    | nil => intro acc hacc _; exact hacc
    | cons pe rest ih =>
      intro acc hacc hall
      simp only [List.foldl_cons]
      have hiss : (sndState a pe.1).iss = none := hall pe List.mem_cons_self
      rw [hiss]
      simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih acc hacc (fun q hq => hall q (List.mem_cons_of_mem pe hq))
  unfold ackedStreamOffset
  apply hfold (withPrefix p) 0 rfl
  intro pe hpe
  exact TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil a pe.1
    (ourSyns_withPrefixAux_nil [] p rfl hnil pe hpe)

/-- Before the initial SYN / SYN-ACK has been sent (`row.send.max = row.send.iss`),
the acknowledged stream offset is unconditionally `0`. -/
theorem offerRow_seatClean_acked_zero {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {l : List (CallsEv Msg)}
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (four : HasFourTuple row.state)
    (hMaxIss : row.send.max = row.send.iss) :
    ackedStreamOffset inc.agreed inc.proto = 0 :=
  ackedStreamOffset_eq_zero_of_ourSyns_nil inc.agreed inc.proto
    (matched.unsent_syn_no_syns four (congrArg UScalar.val hMaxIss))

/-- Whenever `ourSyns inc.proto = []` (true for every active matching incarnation
before our initial SYN is sent, by `offerRow_seatClean_acked_zero`) and a
positive urgent end offset is present, `row.send_cold.urgent_active = true`. -/
theorem offerRow_seatClean_urgent_active_of_pos {inc : Inc Msg} {row : conn.Conn Bf Rn} {off : Nat}
    (hNoSyns : ourSyns inc.proto = [])
    (hPos : 0 < off)
    (hActive : row.send_cold.urgent_active = true ↔ ackedStreamOffset inc.agreed inc.proto < off) :
    row.send_cold.urgent_active = true := by
  apply hActive.mpr
  rw [ackedStreamOffset_eq_zero_of_ourSyns_nil inc.agreed inc.proto hNoSyns]
  exact hPos

/-- Discharge `row.send.next ≠ row.send.iss` for non-owed `SynSent` rows when
not `COLD_DEFERRED`, via `DueInv.active_open_syn_due`. -/
theorem offerRow_deniedClean_synSent_of_not_owes
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l)
    (due : DueInv mem laws s cs l)
    (slot : SlotSome mem s i row)
    (synSent : row.state = .SynSent)
    (notOwes : row.owes = false)
    (noDef : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) :
    row.send.next ≠ row.send.iss := by
  intro nextEq
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore due slot
  have four : HasFourTuple row.state := by rw [synSent]; trivial
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := inv.slot_wf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, latest, matched, _⟩ := bounds four
  have active : ActiveRowInc mem laws s cs l i row inc :=
    ⟨slot, by rw [synSent]; exact conn.State.noConfusion, latest, matched⟩
  rcases due.active_open_syn_due i row inc active synSent nextEq with owes | def_
  · rw [notOwes] at owes; cases owes
  · exact def_ noDef

/-- Discharge `DeniedNoAckClean`'s persist bound when `row.owes = false`,
`COLD_DEFERRED = 0`, `row.timers.persist = seq.FAR`, and `peerAckWindow = some (b, 0)`
via `DueInv.zwp_armed`. -/
theorem offerRow_deniedClean_zwp_of_not_owes
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l)
    (due : DueInv mem laws s cs l)
    (slot : SlotSome mem s i row)
    (four : HasFourTuple row.state)
    (notOwes : row.owes = false)
    (noDef : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (unaNext : row.send.una = row.send.next)
    (buffered : 0 < row.send_buffer.len.val)
    (zwpPeer : ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
      ∃ b, peerAckWindow inc.agreed inc.proto = some (b, 0))
    (persistFar : row.timers.persist = seq.FAR) :
    seq.FAR.val ≤ (effNow s now).val + max 1000 row.rtt.rto.val := by
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore due slot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := inv.slot_wf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, latest, matched, _⟩ := bounds four
  have notClosed : row.state ≠ .Closed := TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four
  have active : ActiveRowInc mem laws s cs l i row inc := ⟨slot, notClosed, latest, matched⟩
  obtain ⟨b, hb⟩ := zwpPeer inc latest
  obtain ⟨persistArm, _⟩ := due.zwp_armed i row inc b active hb buffered
  rcases persistArm unaNext with readyOrDef | finite | sat
  · rcases readyOrDef with owes | def_
    · rw [notOwes] at owes; cases owes
    · exact (def_ noDef).elim
  · exact (finite persistFar).elim
  · have clkLe := s_clock_le_effNow now (s := s)
    exact Nat.le_trans sat (Nat.add_le_add_right clkLe _)

/-- Minimal row-invariant residual isolating ONLY the clauses of `OfferRowInputs`
not already entailed by `RowsInv` + `NotBeforeInv` + `DueInv` (and `TcpTopRel`):
1. `rto_gap`: the flight-timer bound when `row.owes = true` (where `DueInv.unacked_rto_armed`
   weakens to `RowReadyOrDeferred`), or when `¬ HasFourTuple row.state`.
2. `seat_reduced`: `row.ecn.reduced_until.val < seq.CYCLE.val` when seating a due initial ISN.
3. `seat_urgent`: positivity of any active urgent end offset `off` (deriving
   `urgent_active = true` via `offerRow_seatClean_urgent_active_of_pos` whenever
   `ourSyns inc.proto = []`), `seq.LIMIT.val + off ≤ U64.max`, and the vacuous
   off-trace case where `ourSyns inc.proto ≠ []`.
4. `denied_syn_next`: `row.send.next ≠ row.send.iss` on `denied` when `row.owes = true`
   or `row.state ≠ .SynSent`.
5. `denied_zwp_persist`: the `seq.FAR ≤ clk + max 1000 rto` ZWP saturation bound on `denied`. -/
structure OfferRowResidual {Bf Rn : Type} (row : conn.Conn Bf Rn) (clk : U64) : Prop where
  rto_gap : (row.owes = true ∨ ¬ HasFourTuple row.state) →
    row.ecn.timer_hold = false → row.send.una.val < row.send.max.val →
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
    row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val
  seat_reduced : row.isn = .Due → (row.state = .SynSent ∨ row.state = .SynReceived) →
    row.send.max = row.send.iss → row.ecn.reduced_until.val < seq.CYCLE.val
  seat_urgent : row.isn = .Due → (row.state = .SynSent ∨ row.state = .SynReceived) →
    row.send.max = row.send.iss →
    ∀ (inc : Inc Msg) (off : Nat), urgentEndOffset (entries inc.log) = some off →
      row.send_cold.urgent.val = row.send.iss.val + 1 + off →
      0 < off ∧ seq.LIMIT.val + off ≤ U64.max ∧
      (ourSyns inc.proto ≠ [] → ackedStreamOffset inc.agreed inc.proto < off)
  denied_syn_next : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
    row.send.una.val < row.send.max.val →
    ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.probe_answered = .Yes) →
    conn.R1_RETRANSMISSIONS.val < row.retrans.retransmissions.val →
    (row.owes = true ∨ row.state ≠ .SynSent) →
    row.send.next ≠ row.send.iss
  denied_zwp_persist : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
    row.send.una.val < row.send.max.val →
    ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.probe_answered = .Yes) →
    conn.R1_RETRANSMISSIONS.val < row.retrans.retransmissions.val →
    row.send.una = row.send.next → 0 < row.send_buffer.len.val →
    ((row.timers.persist.val ≤ clk.val ∧ row.timers.persist.val < seq.FAR.val) ∨
      row.timers.persist = seq.FAR) →
    seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val

/-- Assemble `OfferRowInputs row (effNow s now)` from `TcpTopRel`, `SlotSome`,
and the minimal `OfferRowResidual`, discharging every provable obligation from
`RowsInv`, `NotBeforeInv`, and `DueInv`. -/
theorem offerRowInputs_of_residual
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (slot : SlotSome mem s i row)
    (residual : OfferRowResidual row (effNow s now)) :
    OfferRowInputs row (effNow s now) := by
  obtain ⟨_, _, rows, notBefore, due⟩ := rel.witness
  refine
    { rto := fun hold unaLtMax => by
        by_cases hcond : row.owes = true ∨ ¬ HasFourTuple row.state
        · exact residual.rto_gap hcond hold unaLtMax
        · have hnot : ¬ row.owes = true ∧ HasFourTuple row.state := by
            exact ⟨fun ho => hcond (Or.inl ho),
              by_contra fun hnf => hcond (Or.inr hnf)⟩
          exact offerRow_rto_of_not_owes mem now rel rows notBefore due slot
            hnot.2 (Bool.eq_false_iff.mpr hnot.1) hold unaLtMax
      seatClean := fun hIsn hSt hMax => by
        refine ⟨residual.seat_reduced hIsn hSt hMax, ?_⟩
        intro inc off hUrg hVal hActive
        obtain ⟨hPos, hLim, hExtra⟩ := residual.seat_urgent hIsn hSt hMax inc off hUrg hVal
        have hUrgTrue : row.send_cold.urgent_active = true := by
          by_cases hnil : ourSyns inc.proto = []
          · exact offerRow_seatClean_urgent_active_of_pos hnil hPos hActive
          · exact hActive.mpr (hExtra hnil)
        exact ⟨hUrgTrue, hLim⟩
      deniedClean := fun noDef unaLtMax notEx overR1 => by
        refine ⟨?_, residual.denied_zwp_persist noDef unaLtMax notEx overR1⟩
        by_cases hcond : row.owes = true ∨ row.state ≠ .SynSent
        · exact residual.denied_syn_next noDef unaLtMax notEx overR1 hcond
        · have hnot : ¬ row.owes = true ∧ row.state = .SynSent := by
            exact ⟨fun ho => hcond (Or.inl ho),
              by_contra fun hns => hcond (Or.inr hns)⟩
          exact offerRow_deniedClean_synSent_of_not_owes mem rel rows notBefore due slot
            hnot.2 (Bool.eq_false_iff.mpr hnot.1) noDef }

/-- Single-slot `Tcp.offer` discharge driven by `TickRecordInputs`,
`TickDeferredReceipt`, `IdleRestartReceipt`, and `OfferRowResidual` via
`TcpLayerTopTimersOfferRow.offer_row_records_at_prior` and `dueOffer_of_tick_inputs`. -/
theorem offer_row_records_of_inputs
    {s current : Tcp M Bf Rn Rw Ow} {l prior : List (CallsEv Msg)} {h : List LayerEv}
    (now asked : U64) {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (hAsked : asked = now ∨ asked = effNow s now)
    (currRel : TcpTopRel mem laws config key current (l ++ prior) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) prior)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row current.rows i = ok (some row))
    (tickInputs : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      {cs0 : Nat → List (Inc Msg)} (now0 : U64) {j : Usize} {r0 : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s0 l0 h0 →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l0) cs0 →
      SlotSome mem s0 j r0 →
      TickRecordInputs laws config key cs0 j r0 (effNow s0 now0))
    (tickDeferred : TickDeferredReceipt laws config key)
    (idleRestart : IdleRestartReceipt mem laws config key)
    (offerResidual : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64) {j : Usize} {r0 : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s0 l0 h0 →
      SlotSome mem s0 j r0 →
      OfferRowResidual r0 (effNow s0 now0)) :
    let r := tcpHostForm config.receive_bytes key
    ∃ length next events, Tcp.offer mem current i asked = ok (length, next) ∧
      TcpTopRel mem laws config key next ((l ++ prior) ++ events) h ∧
      r.At (r.clock l now) events ∧
      OnTime r (l ++ prior) events (r.clock l now) (r.clock l now) :=
  offer_row_records_at_prior mem now asked rel hAsked currRel priorAt read
    (dueOffer_of_tick_inputs mem tickInputs tickDeferred)
    idleRestart
    (by
      intro _ _ _ now0 _ _ rel0 slot0
      exact offerRowInputs_of_residual mem now0 rel0 slot0 (offerResidual now0 rel0 slot0))

/-- Empty-or-occupied host scan preparation (`Tcp.prepare`) powered by
`prepare_records_of_offers_at_prior` and `offer_row_records_of_inputs`. -/
theorem prepare_records_of_offers_of_inputs
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (tickInputs : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      {cs0 : Nat → List (Inc Msg)} (now0 : U64) {j : Usize} {r0 : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s0 l0 h0 →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l0) cs0 →
      SlotSome mem s0 j r0 →
      TickRecordInputs laws config key cs0 j r0 (effNow s0 now0))
    (tickDeferred : TickDeferredReceipt laws config key)
    (idleRestart : IdleRestartReceipt mem laws config key)
    (offerResidual : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64) {j : Usize} {r0 : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s0 l0 h0 →
      SlotSome mem s0 j r0 →
      OfferRowResidual r0 (effNow s0 now0)) :
    let r := tcpHostForm config.receive_bytes key
    ∃ header after events, (tcpTakes mem).LayerInst.prepare s now = ok (header, after) ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      r.At (r.clock l now) events ∧ OnTime r l events (r.clock l now) (r.clock l now) := by
  obtain ⟨_, _, rows, _, _⟩ := rel.witness
  obtain ⟨count, counted, _⟩ := rows.count_ok
  refine prepare_records_of_offers_at_prior mem now rel count counted ?_
  intro _ asked current prior i hAsked currRel priorAt inside
  obtain ⟨present, back, actual, write⟩ := laws.rows.1 current.rows i
  cases present with
  | none =>
    have offerNone : Tcp.offer mem current i asked = ok (none, current) := by
      unfold Tcp.offer
      rw [write, bind_ok, uncurry_apply_pair, laws.rows.2.2.2 current.rows i back write]
    refine ⟨none, current, [], offerNone, by simpa only [List.append_nil] using currRel, ?_, ?_⟩
    · intro _ hmem; cases hmem
    · intro hrec; simpa only [List.append_nil] using hrec
  | some row =>
    exact offer_row_records_of_inputs mem now asked rel hAsked currRel priorAt actual
      tickInputs tickDeferred idleRestart offerResidual

end Bridges

#print axioms dueOffer_of_tick_inputs
#print axioms offerRow_rto_of_not_owes
#print axioms ackedStreamOffset_eq_zero_of_ourSyns_nil
#print axioms offerRow_seatClean_acked_zero
#print axioms offerRow_seatClean_urgent_active_of_pos
#print axioms offerRow_deniedClean_synSent_of_not_owes
#print axioms offerRow_deniedClean_zwp_of_not_owes
#print axioms offerRowInputs_of_residual
#print axioms offer_row_records_of_inputs
#print axioms prepare_records_of_offers_of_inputs

end TcpLayerTopTimersOfferRowInputs
