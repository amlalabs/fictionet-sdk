import TcpLayer.Lemmas.AckStage.Retx
import TcpLayer.Lemmas.AckStage.First
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData
import TcpLayer.Lemmas.Row.Recovery.Ack
import TcpLayer.Lemmas.Row.Recovery.Ack.Gate
import TcpLayer.Lemmas.AckStage.FastGate
import TcpLayer.Lemmas.Round.Arrive
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row
import TcpLayer.Lemmas.OpenGo.Facts
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Close.Arrive.Closing.Host
import TcpLayer.Lemmas.Data.General.Go.TakesText
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Observers
import TcpLayer.Lemmas.OpenGo.Reads
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong
import TcpLayer.Lemmas.Handshake.SynRecv.Go.React
import TcpLayer.Lemmas.CongFloor
/-! # `OpenGoRowRecords`: the row records of a processed open row (`TcpLayerTopOpenGoRowRecords`)

The row records (`RowRecords`) of an open row after a processed ACK segment, against the
log after it, from the row's records before it (`openGoRowRecords`).

The step: `arrive_ack_with c sg = ok (.Go, c2)` (the ACK stage), then the receive
tail to `c'` (`arrive_open_general_with`). The log: `entries inc'.log =
entries inc.log ++ .received x m :: es` (`ProcOut.burst`), the tail adds nothing.

* `RowRecovery c2 inc'`: the four NewReno / Limited Transmit / RTO origin /
  RecoveryPoint clauses from the ACK arms (`ack_syncs`: `adv_syncs`, `dup_syncs`,
  `enter_syncs`, `adv_enter_syncs`; native arm facts `ack_cases`), the other ten
  fields one lemma each (`ack_handoff` .. `ack_resent`).
* `RowRecovery c' inc'`: the receive tail (`tail`): `close_tail_facts` on
  CLOSE-WAIT / CLOSING / LAST-ACK rows, `open_tail_facts` on ESTABLISHED /
  FIN-WAIT rows from `openTailOut` (with or without a held FIN).
* `RowReads c' inc'`: `go_rowReads`.
* `RowPathCong c' inc'`: `RowPathCong.of_append` (`go_path_keep`, `burst_no_path`).
* `RowSackCong c' inc'`: the ACK stage (`ack_sack`), then `RowSackCong.of_same_hist`
  (`tail`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps TcpLayerTopRowsInvPlusArrive
open TcpLayerTopRowsInvPlusProc TcpLayerTopRowsInvPlusClose
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralOpenBranch TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet)
open TcpLayerTopCloseArriveDuePlus
open TcpLayerTopRowsInvPlusArriveOpenData TcpLayerTopRowRecoveryAck TcpLayerTopOpenGoFacts
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

namespace TcpLayerTopOpenGoRowRecords

/-- The arrival and its reactions are no sends. -/
theorem burst_entries_no_sent {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hes : ∀ e ∈ es, ReactEntry e) :
    ∀ e ∈ (Entry.received x m :: es), ∀ z mm, e ≠ .sent z mm := by
  intro e he z mm
  rcases List.mem_cons.mp he with rfl | he
  · intro h; cases h
  · rcases hes e he with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩ <;>
      intro h <;> cases h

/-- Reaction entries do not move `established`. -/
theorem established_append_reaction (a : Agreed) :
    ∀ (tr es : List (Entry Msg)), (∀ e ∈ es, Reaction e) →
      established a (proj (tr ++ es)) = established a (proj tr)
  | tr, [], _ => by rw [List.append_nil]
  | tr, e :: es, q => by
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp,
      established_append_reaction a (tr ++ [e]) es (fun y hy => q y (List.mem_cons_of_mem e hy)),
      established_snoc_reaction a tr e (q e (by simp))]

/-- Reaction entries keep the timer-resent marks: a quiet entry keeps the whole
observer, a loss detection only the timeout bit's partner. -/
theorem timerResentPosition_mark_append_reaction (a : Agreed) (y : UInt32)
    (tr es : List (Entry Msg)) (q : ∀ e ∈ es, Reaction e) :
    (timerResentPosition a (tr ++ es) y).2 = (timerResentPosition a tr y).2 :=
  append_reaction_of_snoc (fun tr => (timerResentPosition a tr y).2) (fun tr e r => by
    rcases r with h | ⟨t, z, rfl⟩
    · exact congrArg Prod.snd (timerResentPosition_snoc_quiet a tr e h y)
    · exact TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_mark_unchanged a tr _ y trivial)
    tr es q

/-- Reaction entries with no loss detection are quiet: they keep the timeout bit. -/
theorem timerResentPosition_bit_append_noLoss (a : Agreed) (y : UInt32)
    (tr es : List (Entry Msg)) (q : ∀ e ∈ es, Reaction e)
    (nl : ∀ e ∈ es, ∀ t z, e ≠ .lossDetected t z) :
    (timerResentPosition a (tr ++ es) y).1 = (timerResentPosition a tr y).1 := by
  have qe : ∀ e ∈ es, TcpLayerTopRowRecovery.Quiet e := by
    intro e he
    rcases q e he with h | ⟨t, z, rfl⟩
    · exact h
    · exact absurd rfl (nl _ he t z)
  rw [timerResentPosition_append_quiet a tr es qe]

/-- A loss detection among reaction entries clears the timeout bit, and the
entries after it keep it clear. -/
theorem timerResentPosition_bit_append_loss (a : Agreed) (y : UInt32)
    (tr es : List (Entry Msg)) (q : ∀ e ∈ es, Reaction e)
    (hmem : ∃ t z, Entry.lossDetected t z ∈ es) :
    (timerResentPosition a (tr ++ es) y).1 = false := by
  obtain ⟨t, z, hm⟩ := hmem
  obtain ⟨es1, es2, rfl⟩ := List.append_of_mem hm
  rw [show tr ++ (es1 ++ Entry.lossDetected t z :: es2) =
    (tr ++ es1 ++ [Entry.lossDetected t z]) ++ es2 by simp]
  refine timerResentPosition_bit_append_reaction a y _ es2 (fun e he => q e (by simp [he])) ?_
  unfold timerResentPosition
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Reaction entries keep the sending state. -/
theorem sndState_append_reaction (a : Agreed) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Reaction e) : sndState a (proj (tr ++ es)) = sndState a (proj tr) :=
  append_reaction_of_snoc (fun tr => sndState a (proj tr))
    (fun tr e r => sndState_snoc_reaction a tr e r) tr es q

/-- Reaction entries keep the retransmission timeout count at the position the
RTO tracks. -/
theorem retransmissionTimeouts_append_reaction (a : Agreed) (y : UInt32) :
    ∀ (tr es : List (Entry Msg)), (∀ e ∈ es, Reaction e) →
      earliestRtoPosition a tr = some y →
      retransmissionTimeouts a (tr ++ es) y = retransmissionTimeouts a tr y
  | tr, [], _, _ => by rw [List.append_nil]
  | tr, e :: es, q, h => by
    have qe : Reaction e := q e (by simp)
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp,
      retransmissionTimeouts_append_reaction a y (tr ++ [e]) es
        (fun z hz => q z (List.mem_cons_of_mem e hz))
        (by rw [earliestRtoPosition_snoc_reaction a tr e qe]; exact h),
      retransmissionTimeouts_snoc_reaction a tr e qe y h]

/-- Reaction entries keep the deferred origin. -/
theorem deferredRtoOrigin_append_reaction (a : Agreed) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Reaction e) : deferredRtoOrigin a (tr ++ es) = deferredRtoOrigin a tr :=
  append_reaction_of_snoc (fun tr => deferredRtoOrigin a tr)
    (fun tr e r => deferredRtoOrigin_snoc_reaction a tr e r) tr es q

/-- `syn_prefix_sync` across reaction entries: they keep the deferred origin and the
sending state (`deferredRtoOrigin_snoc_reaction`, `sndState_snoc_reaction`). -/
theorem syn_prefix_sync_append_reaction (a : Agreed) (tr es : List (Entry Msg))
    (react : ∀ e ∈ es, Reaction e)
    (h : ∀ pre, pre <+: tr → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked) :
    ∀ pre, pre <+: tr ++ es → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked := by
  induction es generalizing tr with
  | nil => simpa only [List.append_nil] using h
  | cons e es ih =>
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp]
    refine ih (tr ++ [e]) (fun y hy => react y (List.mem_cons_of_mem e hy)) ?_
    intro pre hpre o ho
    rcases prefix_snoc_cases hpre with hp | rfl
    · exact h pre hp o ho
    · have re := react e List.mem_cons_self
      rw [deferredRtoOrigin_snoc_reaction a tr e re] at ho
      rw [sndState_snoc_reaction a tr e re]
      exact h tr (List.prefix_refl _) o ho

/-- The probe clock of the deferred origin is the time of a log entry: only a deferral
(`lowerDeferred t ..`) sets it, to its own time `t`; every other step keeps it, clears it or
clears the origin (`deferredRtoOrigin`). -/
theorem deferredRtoOrigin_probe_time (a : Agreed) (tr : List (Entry Msg)) :
    ∀ o, deferredRtoOrigin a tr = some o → ∀ p, o.probe = some p → ∃ e ∈ tr, e.time = p := by
  induction tr using List.reverseRecOn with
  | nil =>
    intro o h
    have empty : deferredRtoOrigin a ([] : List (Entry Msg)) = none := rfl
    rw [empty] at h
    cases h
  | append_singleton tr e ih =>
    intro o h p hp
    have keep : ∀ {o' : DeferredSend}, deferredRtoOrigin a tr = some o' → o'.probe = some p →
        ∃ e' ∈ tr ++ [e], e'.time = p := fun h' hp' =>
      (ih _ h' p hp').imp fun _ ⟨m, t⟩ => ⟨List.mem_append_left _ m, t⟩
    unfold deferredRtoOrigin at h
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    try dsimp only at h
    split at h
    · split at h
      · obtain rfl := Option.some.inj h
        refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        dsimp only at hp
        split at hp
        · cases hp
          rfl
        · cases hp
      · exact keep h hp
    · cases h
    · split at h
      · cases h
      · split at h
        · split at h
          · cases h
          · obtain ⟨o0, -, rfl⟩ := Option.map_eq_some_iff.mp h
            exact absurd hp (by simp)
        · exact keep h hp
    · exact keep h hp


/-! ### Upper bounds of the ACK stage's congestion steps (`RowReads.cwnd_le_largest`) -/

open TcpLayerArrive (ok_inj bind_ok_inv) in
/-- `congestion.open_ack` grows cwnd only through `min64 .. LARGEST_WINDOW`. -/
theorem open_ack_le_largest {c c' : congestion.Congestion} {bytes una next : U64}
    (h : congestion.open_ack c bytes una next = ok c') (hcw : c.cwnd.val ≤ 1073725440) :
    c'.cwnd.val ≤ 1073725440 := by
  obtain ⟨lw, hlw, hlwv⟩ := TcpLayerTopDataCong.largest_window_spec
  have grow : ∀ {i1 i2 v : U64} {d : congestion.Congestion},
      congestion.LARGEST_WINDOW = ok i2 → seq.min64 i1 i2 = ok v → d.cwnd = v →
      d.cwnd.val ≤ 1073725440 := by
    intro i1 i2 v d h2 hv hd
    rw [hlw] at h2
    obtain rfl := ok_inj h2
    rw [hd, TcpLayerCongestion.min64_val hv, hlwv]
    exact Nat.min_le_right _ _
  unfold congestion.open_ack at h
  split at h
  · rw [← ok_inj h]; exact hcw
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
    exact grow hi2 hi3 (by rw [← ok_inj h])
  split at h
  · rw [← ok_inj h]; exact hcw
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
    exact grow hi2 hi3 (by rw [← ok_inj h])

open TcpLayerArrive (ok_inj bind_ok_inv) in
/-- CUBIC's `W_est` update ends with `min64 .. LARGEST_WINDOW` whenever cwnd is not zero. -/
theorem cubic_update_est_le_largest {cb cb' : congestion.Cubic} {cwnd mss acked : U64}
    (h : congestion.cubic_update_est cb cwnd mss acked = ok cb') (hpos : cwnd ≠ 0#u64) :
    cb'.w_est.val ≤ 1073725440 := by
  obtain ⟨lw, hlw, hlwv⟩ := TcpLayerTopDataCong.largest_window_spec
  unfold congestion.cubic_update_est at h
  simp only [hpos, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨i8, hi8, h⟩ := bind_ok_inv h
  obtain ⟨i9, hi9, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  have h8 : i8.val = 1073725440 := by
    rw [hlw] at hi8
    rw [← ok_inj hi8]; exact hlwv
  rw [← ok_inj h]
  show i9.val ≤ _
  rw [TcpLayerCongestion.min64_val hi9, h8]
  exact Nat.min_le_right _ _

open TcpLayerArrive (ok_inj bind_ok_inv) in
/-- CUBIC's new ACK outside fast recovery keeps cwnd within the largest window: slow start
and the CUBIC increase end with `min64 .. LARGEST_WINDOW`, the Reno-friendly branch takes
`max(cwnd, W_est)` with `W_est` capped (`cubic_update_est_le_largest`; cwnd > ssthresh there,
so not zero), and the other branches keep cwnd. -/
theorem cubic_new_ack_bounds {c c' : congestion.Congestion} {cb cb' : congestion.Cubic}
    {acked ack rtt now : U64} {app : Bool}
    (h : congestion.cubic_new_ack c cb acked ack rtt now app = ok (c', cb'))
    (hnf : c.recovery ≠ .Fast) (hcw : c.cwnd.val ≤ 1073725440) :
    c.cwnd.val ≤ c'.cwnd.val ∧ c'.cwnd.val ≤ 1073725440 := by
  obtain ⟨lw, hlw, hlwv⟩ := TcpLayerTopDataCong.largest_window_spec
  have grow : ∀ {increase i1 i2 v : U64} {d : congestion.Congestion},
      lift (core.num.U64.saturating_add c.cwnd increase) = ok i1 →
      congestion.LARGEST_WINDOW = ok i2 → seq.min64 i1 i2 = ok v → d.cwnd = v →
      c.cwnd.val ≤ d.cwnd.val ∧ d.cwnd.val ≤ 1073725440 := by
    intro increase i1 i2 v d added h2 hv hd
    rw [hlw] at h2
    obtain rfl := ok_inj h2
    rw [hd, TcpLayerCongestion.min64_val hv, hlwv, ← ok_inj added,
      core.num.U64.saturating_add_val_eq]
    exact ⟨le_min (le_min (by scalar_tac) (Nat.le_add_right _ _)) hcw, Nat.min_le_right _ _⟩
  unfold congestion.cubic_new_ack at h
  cases hr : c.recovery with
  | Fast => exact absurd hr hnf
  | None | Timeout =>
    simp only [hr, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rw [← (Prod.mk.inj (ok_inj h)).1]; exact ⟨le_rfl, hcw⟩
    split at h
    · rw [← (Prod.mk.inj (ok_inj h)).1]; exact ⟨le_rfl, hcw⟩
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, added, h⟩ := bind_ok_inv h
      obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
      obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
      exact grow added hi2 hi3 (by rw [← (Prod.mk.inj (ok_inj h)).1])
    · rename_i hss
      have hpos : c.cwnd ≠ 0#u64 := by
        intro z
        apply hss
        rw [z]
        exact Nat.zero_le _
      obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
      try simp only [uncurry_apply_pair] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨cbo, hcbo, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      have hest := cubic_update_est_le_largest hcbo hpos
      split at h
      · obtain ⟨i7, hi7, h⟩ := bind_ok_inv h
        rw [← (Prod.mk.inj (ok_inj h)).1]
        show _ ≤ i7.val ∧ i7.val ≤ _
        rw [TcpLayerCongestion.max64_val hi7]
        omega
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, added, h⟩ := bind_ok_inv h
          obtain ⟨i14, hi14, h⟩ := bind_ok_inv h
          obtain ⟨i15, hi15, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          exact grow added hi14 hi15 (by rw [← (Prod.mk.inj (ok_inj h)).1])
        · rw [← (Prod.mk.inj (ok_inj h)).1]; exact ⟨le_rfl, hcw⟩

/-- ssthresh after a loss with at most SND.MAX − SND.UNA ≤ 1073741826 octets in flight and
SMSS ≤ 65535 (`lossThresholdFor`: half or seven tenths of the flight, at least 2 SMSS). -/
theorem lossThresholdFor_le (b : Bool) (f m : Nat) (hf : f ≤ 1073741826) (hm : m ≤ 65535) :
    lossThresholdFor b f m ≤ 751619279 := by
  unfold lossThresholdFor lossThreshold
  split <;> omega

/-- A duplicate the ACK check takes into fast recovery, read on the row before the ECN-Echo
step (`cg`): that step keeps `recover`, the recovery state and the duplicate count. -/
theorem dupEntry_of_guard {Bf Rn : Type} {c : conn.Conn Bf Rn} {sg : arrive.Seg} {ack : U64}
    {cg : congestion.Congestion}
    (frame : TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion cg)
    (ha : ack = c.send.una) (acked : c.send.iss.val < c.send.una.val)
    (ht : sg.text = 0#usize) (hf : ((sg.flags &&& arrive.FIN) != 0#u8) = false)
    (hl : c.send.una.val < c.send.max.val) (hh : c.has_rx_ack_window = true)
    (hw : c.last_rx_ack_window = sg.window)
    (hg : TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una) :
    TcpLayerTopCloseArriveAckSyncSpec.DuplicateAckEntry c sg ack := by
  obtain ⟨-, frec, frecov, fdup, -, -, -⟩ := frame
  obtain ⟨g1, g2, g3⟩ := hg
  refine ⟨?_, hh, hw, ?_⟩
  · have hl' : c.send.una < c.send.max := hl
    have acked' : c.send.iss < c.send.una := acked
    simp [TcpLayerTopCloseArriveAckSyncSpec.duplicateAckTest, ha, ht, hf, hl', acked']
  · have r2 := congrArg UScalar.val frec
    have d2 := congrArg UScalar.val fdup
    exact ⟨fun e => g1 (frecov.trans e), d2.symm.trans g2, by
      show c.congestion.recover.val < c.send.una.val - 1
      omega⟩

section Go

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc inc' : Inc Msg} {rs0 : ReceiveState}
  {bts : Bytes} {arv : Arrival} {m : RecvMore}
  {sg : arrive.Seg} {bytes : Slice U8}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
  {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
  {rest : List (CallsEv Msg)} {urg : Option Nat}

variable
  (hrel : TcpTopRel mem laws config key s l h)
  (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
  (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
  (hDue : DueInv mem laws s cs l)
  (hslot : SlotSome mem s at_ c) (hst : IsCloseOrOpenState c.state)
  (hcs : cs (slotRecordId at_ c) = init ++ [inc])
  (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
  (hrec : RowRecords (runsLaw laws) c inc)
  (henv : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
  (hack : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
  (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c'))
  (hout : ProcOut mem laws config key s' cs l
    ((tcpHostForm config.receive_bytes key).clock l now) at_ c c' init inc
    (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg)
  (x : Rx) (hx : x = openRx c c.now.val bts arv .process ceHon q samp)
  (es : List (Entry Msg)) (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
  (hes : ∀ e ∈ es, ReactEntry e)

include hrel hR hRows hNB hDue hslot hst hcs hm hrec henv hack hrun hout x hx es hlog hes

omit hrel hNB hDue hrec hrun hout es hlog hes in
/-- The ACK stage agrees with the received ACK in the log and keeps the
initial send sequence and the send ceiling. -/
theorem ack_snd_after
    (segment : SegRel sg arv.segment) (ackFlag : arv.segment.header.flags.ack = true) :
    (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).una =
      UInt32.ofNat c2.send.una.val ∧
    (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).iss.isSome = true ∧
    (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).nxt =
      UInt32.ofNat c.send.max.val ∧
    c2.send.iss = c.send.iss ∧ c2.send.max = c.send.max := by
  obtain ⟨_, _, _, _, _, synSent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨una, iss, nxt, nativeIss, nativeMax, _⟩ :=
    TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (x := x) (bufLaw laws) (runsLaw laws)
      henv hm synSent (by rw [hx]; exact segment) (by rw [hx]; rfl)
      (by rw [hx]; exact ackFlag) hack
  exact ⟨una, iss, nxt, nativeIss, nativeMax⟩

omit hrel hNB hDue hrec hrun hout es hlog hes in
/-- The Karn marker after the ACK stage is the old one while it is active, and SND.UNA
does not go down (`arrive_ack_with_advancing_karn_spec`,
`arrive_ack_with_nonadvancing_karn_spec`). -/
theorem ack_karn
    (segment : SegRel sg arv.segment) (ackFlag : arv.segment.header.flags.ack = true) :
    (c2.karn.active = true → c2.karn = c.karn) ∧ c.send.una.val ≤ c2.send.una.val := by
  obtain ⟨_, _, _, _, _, synSent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨_, _, _, _, _, _, ack, lifted, una, lo, hi, -⟩ :=
    TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (x := x) (bufLaw laws) (runsLaw laws)
      henv hm synSent (by rw [hx]; exact segment) (by rw [hx]; rfl)
      (by rw [hx]; exact ackFlag) hack
  have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := henv.flight_le
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have issLimit : c.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.iss_le_una unaLimit
  have mono : c.send.una.val ≤ c2.send.una.val := by
    rw [una]
    split <;> omega
  have kept : c2.karn.seq = c.karn.seq ∧ c2.karn.sent_at = c.karn.sent_at ∧
      (c2.karn.active = true → c.karn.active = true) := by
    by_cases adv : c.send.una.val < ack.val
    · obtain ⟨step, final, run, s, t, a⟩ :=
        TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_advancing_karn_spec _ _ _ _
          (bufLaw laws) (runsLaw laws) c sg sack sack_len ack lifted ⟨lo, hi⟩ henv.state
          henv.cold henv.send_buf henv.sacked henv.iss_lo issLimit henv.iss_le_una
          henv.una_le_max (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift
          henv.cong henv.rtt_valid henv.rtt_bounded width adv
      rw [hack] at run
      obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
      exact ⟨s, t, fun h => (a h).1⟩
    · obtain ⟨step, final, run, kept⟩ :=
        TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_nonadvancing_karn_spec _ _ _ _
          (bufLaw laws) (runsLaw laws) c sg sack sack_len ack lifted ⟨lo, hi⟩ henv.state
          henv.cold henv.send_buf henv.sacked henv.iss_lo issLimit henv.iss_le_una
          henv.una_le_max (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift
          henv.cong henv.rtt_valid henv.rtt_bounded width adv
      rw [hack] at run
      obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
      exact kept
  obtain ⟨s, t, a⟩ := kept
  refine ⟨fun h => ?_, mono⟩
  show (⟨c2.karn.seq, c2.karn.sent_at, c2.karn.active⟩ : conn.KarnRtt) =
    ⟨c.karn.seq, c.karn.sent_at, c.karn.active⟩
  rw [s, t, h, a h]

/-! ### The ACK stage: the native arms -/

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
/-- The ACK stage, read once: the lifted SEG.ACK inside the acceptable range, the SACK stage
row `r` (`AckSackStage`), the stall facts (`AckStall`), and SND.UNA, SND.MAX and the congestion
state after it (`arrive_ack_with_sack_stage_spec`; an ACK outside the range is a Drop). -/
theorem ack_stage : ∃ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack ∧
    c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val ∧
    ∃ r, TcpLayerTopCloseArriveAckSyncSpec.AckSackStage mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (runsLaw laws) c r sg ack sack sack_len ∧
      TcpLayerTopCloseArriveAckSyncSpec.AckStall c c2 ack ∧
      c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
      c2.send.max = c.send.max ∧ c2.congestion = r.congestion ∧ c2.ecn = r.ecn := by
  have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := henv.flight_le
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have issLimit : c.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.iss_le_una unaLimit
  obtain ⟨ack, step, result, selected, lifted, out, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_retransmit_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len henv.state henv.cold henv.send_buf
      henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
      (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
      henv.rtt_valid henv.rtt_bounded width
  rw [hack] at selected
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  have lo : c.send.una.val - c.send.max_window.val ≤ ack.val :=
    Nat.le_of_not_lt fun h => absurd (out (Or.inl h)).1 (by intro e; cases e)
  have hi : ack.val ≤ c.send.max.val :=
    Nat.le_of_not_lt fun h => absurd (out (Or.inr h)).1 (by intro e; cases e)
  obtain ⟨step', c', r, run, -, stage, stall, -, una, smax, cong, ecn2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sack_stage_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len ack lifted ⟨lo, hi⟩ henv.state henv.cold
      henv.send_buf henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
      (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
      henv.rtt_valid henv.rtt_bounded width
  rw [hack] at run
  obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
  exact ⟨ack, lifted, lo, hi, r, stage, stall, una, smax, cong, ecn2⟩


omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
/-- The ACK stage keeps our FIN: every `Go` outcome of `arrive_ack_with` leaves `send.fin`
(`arrive_ack_with_sync_total_detail_spec`; only LAST-ACK's FIN-acked arm, a `Drop`, clears it). -/
theorem ack_fin : c2.send.fin = c.send.fin := by
  have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := henv.flight_le
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have issLimit : c.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.iss_le_una unaLimit
  obtain ⟨ack, step', c2', hstep', -, hout', hin2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len henv.state henv.cold henv.send_buf
      henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
      (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
      henv.rtt_valid henv.rtt_bounded width
  rw [hack] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout' (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a_fa⟩ := hin2 hrange
  obtain ⟨hF, hT⟩ := a_fa
  cases hfa : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false)
  · exact (hF hfa).2.2.2.2.2.1
  · obtain ⟨hW1, hCl, hLA, hO⟩ := hT hfa
    by_cases s1 : c.state = .FinWait1
    · exact (hW1 s1).2.2.2.2.2.2.1
    by_cases s2 : c.state = .Closing
    · exact (hCl s2).2.2.2.2.2.2.1
    by_cases s3 : c.state = .LastAck
    · exact absurd (hLA s3).1 (by intro h; cases h)
    exact (hO s1 s2 s3).2.2.2.2.2.1

omit hrel hR hRows hNB hDue hslot hst hcs hm henv hack hrun hout x hx es hlog hes in
/-- A CLOSING row whose SYN is unacknowledged is not in fast recovery
(`Fw1SynCong`, FIN-WAIT-1 or CLOSING: `SynUnackedCong.not_fast`). -/
theorem closing_iss_not_fast : c.state = .Closing → c.send.una = c.send.iss →
    c.congestion.recovery ≠ .Fast :=
  fun hcl hu => (hrec.2.1.fw1_syn_cong (Or.inr hcl) hu).1.not_fast

omit hrel hR hNB hDue hcs hack hrun hout x hx es hlog hes in
/-- A row in fast recovery is established: from ISS < SND.UNA (`snd_sync`, the peer's SYN);
at SND.UNA = ISS the row is FIN-WAIT-1 or CLOSING (`syn_una_iss_sync`), neither in fast
recovery (`Fw1SynCong`, `closing_iss_not_fast`). -/
theorem fast_established (fast : c.congestion.recovery = .Fast) :
    established inc.agreed inc.proto = true := by
  by_cases acked : c.send.iss.val < c.send.una.val
  · have hs := (hm.snd_sync hst.four (Nat.lt_of_lt_of_le acked henv.una_le_max)).2.2.2.1
    unfold established
    rw [henv.peer_syn, hs, decide_eq_true acked]
    rfl
  · exfalso
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by
      have := henv.iss_le_una
      omega)
    rcases (hRows.syn_una_iss_sync at_ c hslot hst.four).2 same with e | e | e | e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · exact (hrec.2.1.fw1_syn_cong (Or.inl e) same).1.not_fast fast
    · exact closing_iss_not_fast hrec e same fast

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- **An ACK of new data, by the old recovery state** (`adv_ack_fast_cases`,
`adv_ack_congestion_cases_cc` / `_ece`): `advance_una_inner` never enters any recovery
(`open_ack`, `CubicShape` and the ECN-Echo path write `.None`), a full ACK in fast
recovery leaves it (`FullAck`) and a partial one stays (`PartialAck`), and the SACK
entry after it writes `.Fast` with `recover` = SND.MAX - 1, past the old `recover`
(`SackEntryCong`: the old `recover` < the new SND.UNA < SND.MAX). So no timeout
recovery survives an ACK of new data, and fast recovery with `recover` kept is a
partial ACK inside an episode the row was already in. -/
theorem ack_adv_recovery (adv : c.send.una.val < c2.send.una.val) :
    c2.congestion.recovery ≠ .Timeout ∧
    (c2.congestion.recovery = .Fast → c2.congestion.recover = c.congestion.recover →
      c.congestion.recovery = .Fast ∧ c2.send.una.val ≤ c.congestion.recover.val) := by
  obtain ⟨ack, lifted, -, hle, -, -, -, una, -, -⟩ :=
    ack_stage henv hack
  have advA : c.send.una.val < ack.val := by
    by_contra h
    rw [una, ite_eq_right h] at adv
    exact Nat.lt_irrefl _ adv
  have una2 : c2.send.una = ack := by rw [una, ite_eq_left advA]
  have unaLimit : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have nsr : c.state ≠ .SynReceived := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  have ntw : c.state ≠ .TimeWait := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  -- a SACK entry after the advance sets `recover` = SND.MAX - 1, past the old `recover`
  have noEntry : ∀ (b : conn.Conn Bf Rn) (n : congestion.Congestion), b.send.una = ack →
      b.send.max = c.send.max → b.congestion.recover = c.congestion.recover →
      TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
        (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst) b b.sacked n →
      n.recover ≠ c.congestion.recover := by
    intro b n bu bm br e hn
    obtain ⟨_, rle, ult, _, _, _, nrec, _⟩ := e
    rw [br, bu] at rle
    rw [bu, bm] at ult
    rw [bm, hn] at nrec
    omega
  by_cases cf : c.congestion.recovery = .Fast
  · have acked : c.send.iss.val < c.send.una.val := by
      refine Nat.lt_of_le_of_ne henv.iss_le_una fun e => ?_
      have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq e.symm
      rcases (hRows.syn_una_iss_sync at_ c hslot hst.four).2 same with e | e | e | e
      · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
      · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
      · exact (hrec.2.1.fw1_syn_cong (Or.inl e) same).1.not_fast cf
      · exact closing_iss_not_fast hrec e same cf
    have saved := TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs hm hst.four
      (fast_established hRows hslot hst hm hrec henv cf) cf
    have hsum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
      have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
      have := henv.max_lim
      omega
    obtain ⟨_, before, after, part, full, -, bu, bm, -, -, tail, branch, -⟩ :=
      TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_fast_cases (runsLaw laws) henv.sacked
        unaLimit henv.cong nsr ntw acked hack lifted advA hle cf henv.cold hsum
    refine ⟨?_, fun fast recover => ⟨cf, ?_⟩⟩
    · rw [tail.1]
      rcases branch with same | ⟨-, entered⟩
      · rw [same]
        by_cases over : c.congestion.recover.val < ack.val
        · rw [(full over).1]; intro h; cases h
        · rw [(part (Nat.le_of_not_lt over)).1]; intro h; cases h
      · rw [entered.2.2.2.2.1]; intro h; cases h
    · rw [una2]
      refine Nat.le_of_not_lt fun over => ?_
      have fa := full over
      rcases branch with same | ⟨-, entered⟩
      · rw [tail.1, same, fa.1] at fast
        cases fast
      · exact noEntry before after.congestion bu bm fa.2.1 entered (by rw [← tail.1]; exact recover)
  · -- the row after the advance is out of recovery; the SACK entry, if taken, moves `recover`
    have quiet : ∀ (before after : conn.Conn Bf Rn), before.send.una = ack →
        before.send.max = c.send.max → before.congestion.recovery = .None →
        before.congestion.recover = c.congestion.recover →
        TcpLayerTopDataGeneralGoAdvCong.CcKeep after c2 →
        (after = before ∨ TcpLayerTopDataGeneralGoReactCong.SackEntryCong
          (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
          (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst) before before.sacked after.congestion) →
        c2.congestion.recovery ≠ .Timeout ∧
        (c2.congestion.recovery = .Fast → c2.congestion.recover = c.congestion.recover →
          c.congestion.recovery = .Fast ∧ c2.send.una.val ≤ c.congestion.recover.val) := by
      intro before after bu bm bnone brec tail branch
      rcases branch with same | entered
      · rw [tail.1, same, bnone]
        exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      · refine ⟨(by rw [tail.1, entered.2.2.2.2.1]; intro h; cases h), fun _ recover => ?_⟩
        exact (noEntry before after.congestion bu bm brec entered
          (by rw [← tail.1]; exact recover)).elim
    by_cases echo : c.agreed.ecn = .On ∧ (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = true
    · obtain ⟨ce, before, after, frame, -, -, bcong, -, bu, bm, -, -, tail, branch, -⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_ece (runsLaw laws) henv.sacked
          unaLimit henv.cong nsr ntw henv.next_lim henv.send_shift hack lifted advA hle cf
          echo.1 echo.2
      exact quiet before after bu bm (by rw [bcong]) (by rw [bcong]; exact frame.2.1) tail
        (branch.imp id fun e => e.2)
    · have noEcho : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = false := by
        cases enabled : c.agreed.ecn
        · exact Or.inl rfl
        · cases ece : (TcpProtoSpec.Flags.ofNat sg.flags.val).ece
          · exact Or.inr rfl
          · exact (echo ⟨enabled, ece⟩).elim
      obtain ⟨bytes, cg, before, after, step, bcong, -, -, bu, bm, -, -, tail, branch, -⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_cc (runsLaw laws) henv.sacked
          unaLimit henv.cong.1 nsr ntw henv.next_lim henv.send_shift hack lifted advA hle cf
          noEcho henv.cold
      have cgNone : cg.recovery = .None ∧ cg.recover = c.congestion.recover := by
        rcases step with h | ⟨-, sh⟩
        · obtain ⟨c', h', -, rc, -, -, -, rv⟩ :=
            TcpLayerTopCloseArriveCcSpec.open_ack_total_spec c.congestion bytes c.send.una c.send.max
          rw [h] at h'
          obtain rfl := TcpLayerArrive.ok_inj h'
          exact ⟨rv, rc⟩
        · have hv := congrArg congestion.Congestion.recovery sh.1
          have hr := congrArg congestion.Congestion.recover sh.1
          exact ⟨hv, hr⟩
      exact quiet before after bu bm (by rw [bcong]; exact cgNone.1) (by rw [bcong]; exact cgNone.2)
        tail (branch.imp id fun e => e.2)

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- An ACK of new data that keeps `recover` (so no SACK entry) is in fast recovery afterwards
only on a partial ACK inside it (`ack_adv_recovery`). -/
theorem ack_fast_partial (adv : c.send.una.val < c2.send.una.val)
    (recover : c2.congestion.recover = c.congestion.recover)
    (fast : c2.congestion.recovery = .Fast) :
    c.congestion.recovery = .Fast ∧ c2.send.una.val ≤ c.congestion.recover.val :=
  (ack_adv_recovery hR hRows hslot hst hcs hm hrec henv hack adv).2 fast recover

omit hrel hR hNB hDue hcs hrun hout x hx es hlog hes in
/-- **Limited Transmit's octets across an ACK that neither advances nor enters fast
recovery.** On the ACK path only `clear_limited_transmit` writes `limited_sent`: on
`duplicate`'s fast retransmit (`DuplicateAckEntry`, excluded by `noDup`) and on the SACK loss
entry (which moves the row from no recovery to fast recovery, excluded by `recovery`). So the
ACK keeps it: past SND.UNA = ISS by `same_ack_quiet_cong`'s `ColdFrame`; at SND.UNA = ISS
(FIN-WAIT-1 or CLOSING, where no duplicate is counted) by `fw1_iss_dup_cong`. Witness:
`matched_ack_witness.rs` `ack_limited_nonadv` (rebuild/claude-ack-stage-facts 20e45414ca). -/
theorem ack_limited_nonadv {ack : U64} (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (lo : c.send.una.val - c.send.max_window.val ≤ ack.val) (nadv : ack.val ≤ c.send.una.val)
    (noDup : ¬ TcpLayerTopCloseArriveAckSyncSpec.DuplicateAckEntry c sg ack)
    (recovery : c2.congestion.recovery = c.congestion.recovery) :
    c.send_cold.limited_sent.val ≤ c2.send_cold.limited_sent.val := by
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  by_cases acked : c.send.iss.val < c.send.una.val
  · obtain ⟨cg, hframe, -, -, -, hcold⟩ :=
      TcpLayerTopDataGeneralGoSameAckCong.same_ack_quiet_cong
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) henv.sacked unaLimit
        henv.cong henv.cold (Nat.le_trans henv.iss_lo henv.iss_le_una)
        (Nat.le_of_lt henv.max_lim) henv.state hack lifted nadv recovery
    have quiet : ¬ (ack = c.send.una ∧ sg.text = 0#usize ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val ∧
        c.has_rx_ack_window = true ∧ c.last_rx_ack_window = sg.window ∧
        TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una) := by
      rintro ⟨ha, ht, hf, hl, hh, hw, hg⟩
      exact noDup (dupEntry_of_guard hframe ha acked ht hf hl hh hw hg)
    have kept := (hcold quiet).2.2.2.2.2.2
    exact Nat.le_of_eq (congrArg UScalar.val kept).symm
  · have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by
      have := henv.iss_le_una
      omega)
    have closeRow : c.state = .FinWait1 ∨ c.state = .Closing := by
      rcases (hRows.syn_una_iss_sync at_ c hslot hst.four).2 same with e | e | e | e
      · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
      · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
      · exact Or.inl e
      · exact Or.inr e
    have max2 : c.send.max.val ≤ c.send.iss.val + 2 := by
      rcases closeRow with e | e
      · exact TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hm e same
      · exact TcpLayerTopHandshakeSynRecvGoCong.iss_max_le_of_no_text hRows hslot hst.four
          (hrec.2.1.closing_no_text e same) same
    obtain ⟨-, -, -, -, kept, -⟩ := TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_dup_cong (runsLaw laws)
      hack closeRow same henv.sacked henv.cong henv.max_lim henv.una_le_max max2 lifted lo nadv
    exact Nat.le_of_eq (congrArg UScalar.val kept).symm

omit hrel hR hNB hDue hcs hrun hout x hx es hlog hes in
/-- A non-advancing ACK at SND.UNA = ISS keeps the recovery state: the row is
FIN-WAIT-1 or CLOSING without text (`syn_una_iss_sync`, `closing_no_text`), SND.MAX <=
ISS + 2, and `accept_ack` alone runs (`fw1_iss_dup_cong`). -/
theorem iss_recovery_kept (notAdv : c2.send.una = c.send.una)
    (same : c.send.una = c.send.iss) :
    c2.congestion.recovery = c.congestion.recovery := by
  obtain ⟨ack, lifted, lo, -, -, -, -, una, -, -⟩ :=
    ack_stage henv hack
  have nadv : ack.val ≤ c.send.una.val := by
    refine Nat.le_of_not_lt fun adv => ?_
    rw [una, ite_eq_left adv] at notAdv
    rw [notAdv] at adv
    exact Nat.lt_irrefl _ adv
  -- at SND.UNA = ISS the row is FIN-WAIT-1 or CLOSING with no text queued
  have closeRow : c.state = .FinWait1 ∨ c.state = .Closing := by
    rcases (hRows.syn_una_iss_sync at_ c hslot hst.four).2 same with e | e | e | e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · exact Or.inl e
    · exact Or.inr e
  have max2 : c.send.max.val ≤ c.send.iss.val + 2 := by
    rcases closeRow with e | e
    · exact TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hm e same
    · exact TcpLayerTopHandshakeSynRecvGoCong.iss_max_le_of_no_text hRows hslot hst.four
        (hrec.2.1.closing_no_text e same) same
  -- `accept_ack` alone runs there and keeps the recovery state (`fw1_iss_dup_cong`)
  obtain ⟨-, kept, -, -⟩ := TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_dup_cong (runsLaw laws) hack
    closeRow same henv.sacked henv.cong henv.max_lim henv.una_le_max max2 lifted lo nadv
  exact kept

omit hrel hR hNB hDue hcs hrun hout x hx es hlog hes in
/-- A SACK entry on a non-advancing ACK has the SYN acknowledged: at SND.UNA = ISS
the recovery state is kept (`iss_recovery_kept`). -/
theorem nonadv_sack_synAcked (notAdv : c2.send.una = c.send.una)
    (idle : c.congestion.recovery = .None) (fast : c2.congestion.recovery = .Fast) :
    c.send.iss.val < c.send.una.val := by
  refine Nat.lt_of_le_of_ne henv.iss_le_una fun e => ?_
  have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq e.symm
  rw [iss_recovery_kept hRows hslot hst hm hrec henv hack
     notAdv same, idle] at fast
  cases fast

omit hrel hR hNB hDue hcs hrun hout x hx es hlog hes in
/-- `RowReads.iss_guard`'s two facts across a non-advancing ACK at SND.UNA = ISS: the row is
FIN-WAIT-1 or CLOSING (`syn_una_iss_sync`) and `accept_ack` alone runs; `handle_ece` cuts only
past its guard, recording the data end as the marker, and sets no hold there since a window of
one SMSS has the guard (`fw1_iss_dup_cong`). -/
theorem ack_issGuardCore (notAdv : c2.send.una = c.send.una)
    (same : c.send.una = c.send.iss) :
    c2.ecn.timer_hold = false ∧
      (c2.congestion.cwnd.val ≤ c2.congestion.mss.val →
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c2.ecn.reduced_until.val) := by
  obtain ⟨ack, lifted, lo, -, -, -, -, una, -, -⟩ :=
    ack_stage henv hack
  have nadv : ack.val ≤ c.send.una.val := by
    refine Nat.le_of_not_lt fun adv => ?_
    rw [una, ite_eq_left adv] at notAdv
    rw [notAdv] at adv
    exact Nat.lt_irrefl _ adv
  have closeRow : c.state = .FinWait1 ∨ c.state = .Closing := by
    rcases (hRows.syn_una_iss_sync at_ c hslot hst.four).2 same with e | e | e | e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · exact Or.inl e
    · exact Or.inr e
  have max2 : c.send.max.val ≤ c.send.iss.val + 2 := by
    rcases closeRow with e | e
    · exact TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hm e same
    · exact TcpLayerTopHandshakeSynRecvGoCong.iss_max_le_of_no_text hRows hslot hst.four
        (hrec.2.1.closing_no_text e same) same
  obtain ⟨-, -, -, -, -, guard, -⟩ := TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_dup_cong
    (runsLaw laws) hack closeRow same henv.sacked henv.cong henv.max_lim henv.una_le_max max2
    lifted lo nadv
  have old := hrec.2.1.iss_guard (by
    rcases closeRow with e | e
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))) same
  exact guard old.1 old.2.1

omit hrel hNB hDue hrun in
/-- **The ACK stage's arm** (proved from `ack_fast_partial`, `fast_established`,
`ack_limited_nonadv`, `nonadv_sack_synAcked`; the duplicate entry by
`duplicate_entry_iff_log`). The four outcomes of `accept_ack` (arrive.rs:1440) on an
open row, with the spec facts each arm lemma takes:

* (A) `advance_una_inner` (SND.UNA < SEG.ACK <= SND.MAX), no SACK entry after it:
  `recover` kept (`open_ack`, NewReno partial ACK, `finish_fast_recovery`), the
  stall restarts at the arrival; no episode opens (not Fast after it, once
  established), or a partial ACK inside an open episode.
* (D) no advance and no recovery entry (first / second duplicate, window update,
  old ACK): SND.UNA, `recover` kept; the stall restarts only under a zero window;
  Limited Transmit kept or grown (`duplicate`).
* (AE) advance, then `enter_sack_recovery` (arrive.rs:1479, guard
  `sub0(una, 1) < old.recover` fails, so `recover` < new SND.UNA): `recover` =
  SND.MAX - 1.
* (E) no advance, then the third duplicate (`duplicate`, `Resend::First`) or
  `enter_sack_recovery`: `recover` = SND.MAX - 1. -/
theorem ack_cases (hcong : c'.congestion = c2.congestion)
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    (acksNew inc.agreed (proj (entries inc.log)) x = true ∧
      c.send.una.val < c2.send.una.val ∧ c2.send.una.val ≤ c.send.max.val ∧
      c2.congestion.recover = c.congestion.recover ∧
      (c2.send.una.val < c2.send.max.val → c2.retrans.retry_since.val = x.t) ∧
      (c2.send.una.val < c2.send.max.val → c2.retrans.retransmissions.val = 0) ∧
      ((established inc'.agreed inc'.proto = true → c2.congestion.recovery ≠ .Fast) ∨
        (established inc.agreed inc.proto = true ∧
          (lossEpisode inc.agreed (entries inc.log)).1.isSome = true ∧
          c2.send.una.val ≤ c.congestion.recover.val))) ∨
    (acksNew inc.agreed (proj (entries inc.log)) x = false ∧
      entersFastRecovery inc.agreed (entries inc.log) x = false ∧
      c2.send.una = c.send.una ∧ c2.congestion.recover = c.congestion.recover ∧
      c2.congestion.recovery = c.congestion.recovery ∧
      ((x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = true →
        c2.retrans.retry_since.val = x.t ∧ c2.retrans.retransmissions.val = 0) ∧
      ((x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = false →
        c2.retrans.retry_since = c.retrans.retry_since ∧
          c2.retrans.retransmissions = c.retrans.retransmissions) ∧
      (established inc'.agreed inc'.proto = true →
        established inc.agreed inc.proto = true ∨ limitedSent inc.agreed (entries inc.log) = 0) ∧
      (c.send_cold.limited_sent.val ≤ c2.send_cold.limited_sent.val ∨
        3 ≤ dupAcks inc'.agreed (entries inc'.log) ∨
        (lossEpisode inc'.agreed (entries inc'.log)).1.isSome = true) ∧
      ((established inc'.agreed inc'.proto = true → c2.congestion.recovery ≠ .Fast) ∨ (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)) ∨
    (acksNew inc.agreed (proj (entries inc.log)) x = true ∧
      c.send.una.val < c2.send.una.val ∧ c2.send.una.val ≤ c.send.max.val ∧
      c2.congestion.recover.val + 1 = c.send.max.val ∧
      (c2.send.una.val < c2.send.max.val → c2.retrans.retry_since.val = x.t) ∧
      (c2.send.una.val < c2.send.max.val → c2.retrans.retransmissions.val = 0) ∧
      ((lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none ∧
        (∃ t y, Entry.lossDetected t y ∈ es) ∧ c.congestion.recover.val < c2.send.una.val)) ∨
    (acksNew inc.agreed (proj (entries inc.log)) x = false ∧
      (entersFastRecovery inc.agreed (entries inc.log) x = true ∨
        ((lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none ∧
          (∃ t y, Entry.lossDetected t y ∈ es) ∧
          c.congestion.recover.val < c.send.una.val)) ∧
      c2.send.una = c.send.una ∧ c2.congestion.recover.val + 1 = c.send.max.val ∧
      ((x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = true →
        c2.retrans.retry_since.val = x.t ∧ c2.retrans.retransmissions.val = 0) ∧
      ((x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = false →
        c2.retrans.retry_since = c.retrans.retry_since ∧
          c2.retrans.retransmissions = c.retrans.retransmissions)) := by
  have decoded : SegRel sg x.seg := by rw [hx]; exact segment
  have noSyn : x.seg.header.flags.syn = false := by rw [hx]; exact notSyn
  have isAck : x.seg.header.flags.ack = true := by rw [hx]; exact ackFlag
  have processed : x.d.action = .process := by rw [hx]; rfl
  have time : x.t = c.now.val := by rw [hx]; rfl
  obtain ⟨_, _, _, _, _, sent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨logUna, _, _, _, max, _, ack, lifted, una, lo, high, newLog, sameWire, stall, row, cong,
    stage⟩ :=
    TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (bufLaw laws) (runsLaw laws)
      henv hm sent decoded processed isAck hack
  have shift (acked : c.send.iss.val < c.send.una.val) :
      sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val :=
    TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR henv.state
      (by rw [hcs]; simp) hm acked henv.una_le_max
  obtain ⟨advancing, nonadvancing⟩ := TcpLayerTopDataGeneralGoAckSndRow.ackStall_matches_log
    (bufLaw laws) (runsLaw laws) henv hm sent shift decoded noSyn isAck processed
    time m hack newLog una max high stall
  have recoveryCases :
      (acksNew inc.agreed inc.proto x = true ∧
        c2.congestion.recover = c.congestion.recover ∧
        ((established inc'.agreed inc'.proto = true → c2.congestion.recovery ≠ .Fast) ∨
          (established inc.agreed inc.proto = true ∧
            (lossEpisode inc.agreed (entries inc.log)).1.isSome = true ∧
            c2.send.una.val ≤ c.congestion.recover.val))) ∨
      (acksNew inc.agreed inc.proto x = false ∧
        entersFastRecovery inc.agreed (entries inc.log) x = false ∧
        c2.congestion.recover = c.congestion.recover ∧
        c2.congestion.recovery = c.congestion.recovery ∧
        (established inc'.agreed inc'.proto = true →
          established inc.agreed inc.proto = true ∨ limitedSent inc.agreed (entries inc.log) = 0) ∧
        (c.send_cold.limited_sent.val ≤ c2.send_cold.limited_sent.val ∨
          3 ≤ dupAcks inc'.agreed (entries inc'.log) ∨
          (lossEpisode inc'.agreed (entries inc'.log)).1.isSome = true) ∧
        ((established inc'.agreed inc'.proto = true → c2.congestion.recovery ≠ .Fast) ∨
          (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)) ∨
      (acksNew inc.agreed inc.proto x = true ∧
        c2.congestion.recover.val + 1 = c.send.max.val ∧
        (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none ∧
        (∃ t y, Entry.lossDetected t y ∈ es) ∧ c.congestion.recover.val < c2.send.una.val) ∨
      (acksNew inc.agreed inc.proto x = false ∧
        (entersFastRecovery inc.agreed (entries inc.log) x = true ∨
          ((lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none ∧
            (∃ t y, Entry.lossDetected t y ∈ es) ∧ c.congestion.recover.val < c.send.una.val)) ∧
        c2.congestion.recover.val + 1 = c.send.max.val) := by
    by_cases duplicate : TcpLayerTopCloseArriveAckSyncSpec.DuplicateAckEntry c sg ack
    · have source := duplicate.1
      simp only [TcpLayerTopCloseArriveAckSyncSpec.duplicateAckTest, Bool.and_eq_true,
        decide_eq_true_eq] at source
      have same : ack = c.send.una := source.1.1.1.1
      have quiet : ¬ c.send.una.val < ack.val := by rw [same]; exact Nat.lt_irrefl _
      have positive : 0 < c.send.una.val := by
        have cycle := henv.iss_lo
        have ordered := henv.iss_le_una
        have limit : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
        omega
      have actual := TcpLayerTopDataGeneralGoReactCong.duplicate_entry_iff_log
        (bufLaw laws) (runsLaw laws) henv hm hst.four hrec.1 sent decoded
        processed isAck noSyn sameWire
      rcases TcpLayerTopCloseArriveAckSyncSpec.AckSackStage.nonadvancing_recovery
        _ _ _ _ stage quiet positive with ⟨_, _, point⟩ | ⟨none, _⟩
      · exact Or.inr (Or.inr (Or.inr ⟨newLog.trans (decide_eq_false quiet),
          Or.inl (actual.mp duplicate), by rw [cong]; exact point⟩))
      · exact (none duplicate).elim
    · have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
      have hagreed := go_agreed henv hout
      have actual := TcpLayerTopDataGeneralGoReactCong.duplicate_entry_iff_log
        (bufLaw laws) (runsLaw laws) henv hm hst.four hrec.1 sent decoded
        processed isAck noSyn sameWire
      have noEntry : entersFastRecovery inc.agreed (entries inc.log) x = false := by
        cases h : entersFastRecovery inc.agreed (entries inc.log) x
        · rfl
        · exact absurd (actual.mpr h) duplicate
      have estEq : established inc'.agreed inc'.proto =
          (established inc.agreed inc.proto || acksNew inc.agreed inc.proto x) := by
        show established inc'.agreed (proj (entries inc'.log)) = _
        rw [hagreed, hlog, show entries inc.log ++ Entry.received x m :: es =
            (entries inc.log ++ [Entry.received x m]) ++ es by simp,
          established_append_reaction _ _ _ react, TcpLayerTopDataRfc.proj_append]
        exact TcpLayerTopDataGeneralGoAckSndRow.established_after_processed_ack henv hm hst.four
          sent noSyn isAck processed
      obtain ⟨l', nm', hm'⟩ := go_matched hout
      have four' := go_four hout
      obtain ⟨net, records⟩ := congestionRecords_of_hostReads (inc := inc) hR hm.in_names (by rw [hcs]; simp)
      by_cases adv : c.send.una.val < ack.val
      · have newAck : acksNew inc.agreed inc.proto x = true := newLog.trans (decide_eq_true adv)
        have estAfter : established inc'.agreed inc'.proto = true := by
          rw [estEq, newAck, Bool.or_true]
        have una2 : c2.send.una = ack := by simpa only [adv, ↓reduceIte] using una
        obtain ⟨prepared, acked, selected, _, _, _, advance, _, _, outcome, ackedUna, ackedMax,
          congestion, _⟩ := stage
        obtain ⟨_, ackedRecover, _⟩ := advance adv
        have ackedUna' : acked.send.una = ack := by simpa only [adv, ↓reduceIte] using ackedUna
        rcases outcome with same | ⟨_, _, _, _, guard, _, fast, _, _, _, boundary, -⟩
        · have recover : c2.congestion.recover = c.congestion.recover := by
            rw [cong, congestion, same]
            exact ackedRecover
          refine Or.inl ⟨newAck, recover, ?_⟩
          by_cases f : c2.congestion.recovery = .Fast
          · obtain ⟨cf, le⟩ := ack_fast_partial hR hRows hslot hst hcs hm hrec henv hack (by rw [una2]; exact adv) recover f
            have est := fast_established hRows hslot hst hm hrec henv cf
            obtain ⟨_, _, _, _, _, fastIff, inRec, _⟩ := hm.cong_sync hst.four est
            exact Or.inr ⟨est, (fastIff.mp cf).elim inRec id, le⟩
          · exact Or.inl (fun _ => f)
        · have c2fast : c2.congestion.recovery = .Fast := by
            rw [cong, congestion]
            exact fast
          have covered : c.congestion.recover.val + 1 ≤ ack.val := by
            rw [ackedRecover, ackedUna'] at guard
            omega
          have received :
              (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none := by
            by_cases est : established inc.agreed inc.proto = true
            · exact TcpLayerTopDataGeneralGoAdvCongCc.lossEpisode_none_after_ack_cover henv hm
                hst.four est newAck (by rw [logUna, una2]) covered high
            · exact TcpLayerTopDataGeneralGoAdvCongCc.lossEpisode_fst_snoc_received_none _ _ _ _
                (TcpLayerTopDataGeneralGoReactInputs.lossEpisode_none_before_establishment records
                  (Bool.eq_false_iff.mpr est) hm.no_pending_obl)
          refine Or.inr (Or.inr (Or.inl ⟨newAck, ?_, received, ?_, ?_⟩))
          · rw [cong, congestion, boundary, ackedMax]
          · exact lossDetected_of_fast_after_receive hm' four' estAfter
              (by rw [hcong]; exact c2fast) hagreed hlog received
          · rw [una2]
            omega
      · have oldAck : acksNew inc.agreed inc.proto x = false := newLog.trans (decide_eq_false adv)
        have positive : 0 < c.send.una.val := by
          have cycle := henv.iss_lo
          have ordered := henv.iss_le_una
          have limit : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
          omega
        have una2 : c2.send.una = c.send.una := by simpa only [adv, ↓reduceIte] using una
        rcases TcpLayerTopCloseArriveAckSyncSpec.AckSackStage.nonadvancing_recovery
            _ _ _ _ stage adv positive with
          ⟨dup, _⟩ | ⟨_, ⟨recoverKept, recoveryKept⟩ | ⟨_, idle, recLt, _, fast, point⟩⟩
        · exact absurd dup duplicate
        · have recover : c2.congestion.recover = c.congestion.recover := by
            rw [cong]
            exact recoverKept
          have recovery : c2.congestion.recovery = c.congestion.recovery := by
            rw [cong]
            exact recoveryKept
          refine Or.inr (Or.inl ⟨oldAck, noEntry, recover, recovery, ?_,
            Or.inl (ack_limited_nonadv hRows hslot hst hm hrec henv hack lifted lo (Nat.le_of_not_lt adv) duplicate recovery), ?_⟩)
          · intro e'
            left
            rw [estEq, oldAck, Bool.or_false] at e'
            exact e'
          · by_cases e' : established inc'.agreed inc'.proto = true
            · by_cases f : c2.congestion.recovery = .Fast
              · have cf : c.congestion.recovery = .Fast := by
                  rw [← recovery]
                  exact f
                have est : established inc.agreed inc.proto = true := by
                  rw [estEq, oldAck, Bool.or_false] at e'
                  exact e'
                obtain ⟨_, _, _, _, _, fastIff, inRec, _⟩ := hm.cong_sync hst.four est
                exact Or.inr ((fastIff.mp cf).elim inRec id)
              · exact Or.inl (fun _ => f)
            · exact Or.inl (fun h => absurd h e')
        · have c2fast : c2.congestion.recovery = .Fast := by
            rw [cong]
            exact fast
          have synAcked := nonadv_sack_synAcked hRows hslot hst hm hrec henv hack una2 idle c2fast
          have est : established inc.agreed inc.proto = true := by
            have hs := (hm.snd_sync hst.four (Nat.lt_of_lt_of_le synAcked henv.una_le_max)).2.2.2.1
            unfold established
            rw [henv.peer_syn, hs, decide_eq_true synAcked]
            rfl
          have estAfter : established inc'.agreed inc'.proto = true := by
            rw [estEq, est, Bool.true_or]
          obtain ⟨received, lost⟩ := same_ack_sack_entry_log hm hst.four records hm' four' estAfter
            idle (by rw [hcong]; exact c2fast) oldAck hagreed hlog
          exact Or.inr (Or.inr (Or.inr ⟨oldAck, Or.inr ⟨received, lost, recLt⟩, by
            rw [cong]
            exact point⟩))
  rcases recoveryCases with ⟨newAck, recover, loss⟩ |
    ⟨oldAck, noEntry, recover, recovery, est, limited, loss⟩ | ⟨newAck, recover, loss⟩ |
    ⟨oldAck, entry, recover⟩
  · obtain ⟨adv, bound, since, count⟩ := advancing newAck
    exact Or.inl ⟨newAck, adv, bound, recover, since, count, loss⟩
  · obtain ⟨kept, zero, nonzero⟩ := nonadvancing oldAck
    exact Or.inr (Or.inl ⟨oldAck, noEntry, kept, recover, recovery, zero, nonzero, est, limited, loss⟩)
  · obtain ⟨adv, bound, since, count⟩ := advancing newAck
    exact Or.inr (Or.inr (Or.inl ⟨newAck, adv, bound, recover, since, count, loss⟩))
  · obtain ⟨kept, zero, nonzero⟩ := nonadvancing oldAck
    exact Or.inr (Or.inr (Or.inr ⟨oldAck, entry, kept, recover, zero, nonzero⟩))

/-! ### The receive tail -/

omit hrel hR hNB hDue hcs hout x hx es hlog hes in
/-- **The receive tail, by the row's state.** CLOSE-WAIT, CLOSING, LAST-ACK rows
have taken the peer's FIN (`recv_fin_state`, `closing_recv_fin`,
`lastAck_recv_fin`). ESTABLISHED, FIN-WAIT-1/2 rows have not (`est_recv_fin`,
`recv_fin_state`, `finWait2_recv_fin`); the ACK stage leaves one of them
(`ack_go_facts`) and the tail is `OpenTailOut` (`openTailOut`, with or without
the peer's FIN held beyond RCV.NXT). The segment is past the
first check (`goVerdict_of`). -/
theorem tail_out
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    ((c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) ∧ c.recv.fin = true) ∨
    ((c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2) ∧ c.recv.fin = false ∧
      TcpLayerTopOpenGoTail.OpenTailOut mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c c2 c' sg bytes ce arv.segment) := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  obtain ⟨-, -, -, -, -, -, -, -, h2st⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  by_cases hcl : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck
  · have hrfin : c.recv.fin = true := by
      rcases hcl with e | e | e
      · exact hrec.2.1.recv_fin_state.1 e
      · exact TcpLayerTopCloseArriveClosingHost.closing_recv_fin hm e
      · exact TcpLayerTopCloseArriveClosingGoStep.lastAck_recv_fin hm e
    exact Or.inl ⟨hcl, hrfin⟩
  · have hop : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 := by
      rcases henv.state with e | e | e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exact absurd (Or.inl e) hcl
      · exact absurd (Or.inr (Or.inl e)) hcl
      · exact absurd (Or.inr (Or.inr e)) hcl
    have hrfin : c.recv.fin = false := by
      rcases hop with e | e | e
      · exact hRows.est_recv_fin at_ c hslot e
      · exact hrec.2.1.recv_fin_state.2 e
      · exact TcpLayerTopDataGeneralGoTakesText.finWait2_recv_fin hm e
    have h2st' : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
      rcases h2st with e2 | ⟨-, e2⟩ | ⟨e1, -⟩
      · rw [e2]; exact hop
      · exact Or.inr (Or.inr e2)
      · exfalso; rcases hop with e | e | e <;> rw [e] at e1 <;> cases e1
    have hwf := hRows.slot_wf at_ c hslot
    have hle := (hwf.connected hst.four).next_le_edge
    have edgeLimit := (hwf.connected hst.four).edge_lt_limit
    have hroom := (hwf.connected hst.four).window_storage
    have hedge : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le edgeLimit (Nat.sub_le _ _)
    have hnot := TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hst.four)
    refine Or.inr ⟨h2st', hrfin, ?_⟩
    exact TcpLayerTopOpenGoTail.openTailOut (bufLaw laws) (runsLaw laws) henv hwf.recv_ring
      hwf.early_runs hroom hle hedge hnot hseg hflags.1 hflags.2.1 hflags.2.2 gv hrfin
      hbytes hack hrun h2st'

omit hrel hR hNB hDue hcs hout x hx es hlog hes in
/-- **The receive tail keeps what the records of `c2` read** (`tail_out`):
`close_tail_facts` on CLOSE-WAIT / CLOSING / LAST-ACK rows, `open_tail_facts`
on ESTABLISHED / FIN-WAIT rows. -/
theorem tail
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    TailKeep c2 c' ∧ c'.sacked = c2.sacked ∧ HasFourTuple c2.state ∧
      (∀ i : Inc Msg, RowRecovery c2 i → RowRecovery c' i) ∧
      HasFourTuple c'.state ∧ c'.state ≠ .SynSent ∧ c'.state ≠ .SynReceived ∧
      (c'.state ≠ .TimeWait →
        c'.timers.retransmit = c2.timers.retransmit ∧ c2.state ≠ .TimeWait) := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  rcases tail_out hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes with ⟨hcl, hrfin⟩ | ⟨h2st', -, out⟩
  · exact TcpLayerTopOpenGoTail.close_tail_facts (bufLaw laws) (runsLaw laws) henv hcl hrfin hseg
      hflags.1 hflags.2.1 hflags.2.2 gv hack hrun
  · exact TcpLayerTopOpenGoTail.open_tail_facts (bufLaw laws) (runsLaw laws) (bytes := bytes)
      (ce := ce) (s := arv.segment) henv hack h2st' out

omit hrel hR hNB hDue hcs hout x hx es hlog hes in
/-- The receive tail keeps the ECN reduction marker: both tails write the ECN state only as
`{ c2.ecn with ece_owed := _ }` (`close_tail_any`, `pre_text_shape_any`), and the text stage
and the final row keep it. -/
theorem tail_reduced
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    c'.ecn.reduced_until = c2.ecn.reduced_until := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  rcases tail_out hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes with
    ⟨hcl, hrfin⟩ | ⟨-, -, out⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hecn, -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) henv hcl
        hrfin hseg hflags.1 hflags.2.1 hflags.2.2 gv hack hrun
    rw [hecn]
  · obtain ⟨-, h2recv, -⟩ := TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
    obtain ⟨c3, c4, c5, c6, a1, a2, a3, a4, a5, -, step, a15⟩ := out
    have hlim2 : c2.recv.next.val < seq.LIMIT.val := by rw [h2recv]; exact henv.next_lim
    obtain ⟨-, -, e5, -⟩ := TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (isAcc := rxInWin c arv.segment) hlim2 a1 a2 a3 a4 a5
    have f6 := step.frame
    unfold TcpLayerTopCloseArriveTextSpec.TailFrame at f6
    have e6 : c6.ecn = c5.ecn := by rw [f6]
    have e' : c'.ecn = c6.ecn := by
      rcases a15 with ⟨-, _, -, e⟩ | ⟨-, e⟩ <;> rw [e]
    rw [e', e6, e5]

omit hrel hR hNB hDue hcs hout x hx es hlog hes in
/-- The receive tail keeps the resend owed: both tails leave `resend` as the ACK stage set it
(`close_tail_any`, `pre_text_shape_any`, `TailFrame`, the final row). -/
theorem tail_resend
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    c'.incarnation.resend = c2.incarnation.resend := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  rcases tail_out hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes with
    ⟨hcl, hrfin⟩ | ⟨-, -, out⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) henv hcl
        hrfin hseg hflags.1 hflags.2.1 hflags.2.2 gv hack hrun
    rw [hshape]
  · obtain ⟨-, h2recv, -⟩ := TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
    obtain ⟨c3, c4, c5, c6, a1, a2, a3, a4, a5, -, step, a15⟩ := out
    have hlim2 : c2.recv.next.val < seq.LIMIT.val := by rw [h2recv]; exact henv.next_lim
    have e5 := (TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (isAcc := rxInWin c arv.segment) hlim2 a1 a2 a3 a4 a5).1
    have f6 := step.frame
    unfold TcpLayerTopCloseArriveTextSpec.TailFrame at f6
    have r6 : c6.incarnation.resend = c5.incarnation.resend := by rw [f6]
    have r5 : c5.incarnation.resend = c2.incarnation.resend := by rw [e5]
    have r' : c'.incarnation.resend = c6.incarnation.resend := by
      rcases a15 with ⟨-, _, -, e⟩ | ⟨-, e⟩ <;> rw [e]
    rw [r', r6, r5]

omit hrel hR hNB hDue hcs hout x hx es hlog hes in
/-- **What the step keeps for the row reads** (`TcpLayerTopOpenGoReads.GoKeeps`):
the ACK stage (`ack_keeps`), then the tail (`close_tail_keeps`,
`open_tail_keeps`) by `tail_out`. -/
theorem go_keeps
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) (k : TailKeep c2 c') :
    TcpLayerTopOpenGoReads.GoKeeps c c' := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  refine TcpLayerTopOpenGoReads.goKeeps_of (bufLaw laws) (runsLaw laws) henv hack k ?_
  rcases tail_out hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes with ⟨hcl, hrfin⟩ | ⟨-, -, out⟩
  · exact TcpLayerTopOpenGoReads.close_tail_keeps (bufLaw laws) (runsLaw laws) henv hcl hrfin hseg
      hflags.1 hflags.2.1 hflags.2.2 gv hack hrun
  · exact TcpLayerTopOpenGoReads.open_tail_keeps (bufLaw laws) (runsLaw laws) henv hack out

/-! ### The ACK stage: the other `RowRecovery` fields of `c2` against `inc'` -/

omit hrel hNB hDue hrun in
/-- The waiting hand-off after the ACK stage, on a row with nothing outstanding. An ACK of
new data that leaves nothing outstanding had data in flight before, so no hand-off was
pending (`flight_no_handoff`, the hand-off kept by `arrive_ack_with_go_sender_kept`) and the
arrival moved the oldest outstanding position, clearing the deferred origin
(`deferredRtoOrigin_snoc_received_eq`). Otherwise the row was idle before: the origin is kept,
or restarted at the arrival by a processed ACK in the zero-window regime, where the native
stall clock restarts at the arrival and the timeout count clears (`ack_cases`); the reactions
keep the origin and the count. -/
theorem ack_handoff (k : TailKeep c2 c')
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    HasFourTuple c2.state → c2.send.una = c2.send.max →
    (c2.retrans.first_handoff = .Deferred →
      ∃ o, deferredRtoOrigin inc'.agreed (entries inc'.log) = some o ∧
        o.seq = UInt32.ofNat c2.send.una.val ∧ o.time = c2.retrans.retry_since.val ∧
        earliestRtoPosition inc'.agreed (entries inc'.log) = some (UInt32.ofNat c2.send.una.val) ∧
        c2.retrans.retransmissions.val =
          min (retransmissionTimeouts inc'.agreed (entries inc'.log) (UInt32.ofNat c2.send.una.val))
            U8.max) ∧
    (c2.retrans.first_handoff = .None → deferredRtoOrigin inc'.agreed (entries inc'.log) = none) := by
  intro _ idle2
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have hagreed := go_agreed henv hout
  have hlog' : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [hlog]; simp
  obtain ⟨_, _, _, _, _, sent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨hu', -, hnxt', -, smax⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨handoff, -, -, -, -⟩ :=
    TcpLayerArrive.arrive_ack_with_go_sender_kept _ _ _ _ c c2 sg sack sack_len hack
  have idleRx : earliestOutstanding inc.agreed (proj (entries inc.log) ++ [.received x]) = none := by
    apply earliestOutstanding_none_of_idle
    rw [hu', hnxt', idle2, smax]
  have outAfter : earliestOutstanding inc'.agreed (proj (entries inc'.log)) = none := by
    apply earliestOutstanding_none_of_idle
    rw [hagreed, hlog', sndState_append_reaction _ _ _ react,
      TcpLayerTopRowRecovery.proj_snoc_received, hu', hnxt', idle2, smax]
  have origin' : deferredRtoOrigin inc'.agreed (entries inc'.log) =
      deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) := by
    rw [hagreed, hlog', deferredRtoOrigin_append_reaction _ _ _ react]
  have hdisp : c.send.una.val < c2.send.una.val ∨
      (c2.send.una = c.send.una ∧
        ((x.seg.header.flags.ack && x.d.action == .process &&
          (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
            zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = true →
          c2.retrans.retry_since.val = x.t ∧ c2.retrans.retransmissions.val = 0) ∧
        ((x.seg.header.flags.ack && x.d.action == .process &&
          (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
            zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = false →
          c2.retrans.retry_since = c.retrans.retry_since ∧
            c2.retrans.retransmissions = c.retrans.retransmissions)) := by
    rcases ack_cases hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog
        hes k.cong segment notSyn ackFlag with
      ⟨-, adv, -⟩ | ⟨-, -, una2, -, -, zw, nz, -⟩ | ⟨-, adv, -⟩ | ⟨-, -, una2, -, zw, nz⟩
    · exact Or.inl adv
    · exact Or.inr ⟨una2, zw, nz⟩
    · exact Or.inl adv
    · exact Or.inr ⟨una2, zw, nz⟩
  rcases hdisp with adv | ⟨una2, zw, nz⟩
  · -- a full ACK: data was in flight, so no hand-off waited, and the origin clears
    have flight : c.send.una.val < c.send.max.val := by
      have e := congrArg UScalar.val idle2
      rw [smax] at e
      omega
    have none0 := (hrec.1.deferred_origin hst.four).flight_no_handoff flight
    obtain ⟨issS, unaS, maxS, _⟩ := hm.snd_sync hst.four (Nat.lt_of_le_of_lt henv.iss_le_una flight)
    have before : earliestOutstanding inc.agreed (proj (entries inc.log)) =
        some (UInt32.ofNat c.send.una.val) := by
      have different : UInt32.ofNat c.send.una.val ≠ UInt32.ofNat c.send.max.val :=
        TcpLayerTopRowRecoveryAck.ofNat_ne_of_lt flight (by have := henv.flight_le; omega)
      show earliestOutstanding inc.agreed inc.proto = _
      simp [earliestOutstanding, issS, unaS, maxS, different]
    refine ⟨fun h => ?_, fun _ => ?_⟩
    · rw [handoff, none0] at h; cases h
    · rw [origin', TcpLayerTopRowDeferredOriginRx.deferredRtoOrigin_snoc_received_eq]
      rw [TcpLayerTopRowRecovery.proj_snoc_received, idleRx, before]
      simp
  · -- nothing was outstanding: the origin is kept or restarted at the arrival
    have idle0 : c.send.una = c.send.max := by rw [← una2, idle2, smax]
    obtain ⟨old1, old2⟩ := hrec.1.handoff_sync hst.four idle0
    obtain ⟨issS, unaS, maxS, _⟩ := hm.snd_sync hst.four sent
    have before : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := by
      apply earliestOutstanding_none_of_idle
      show (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt
      rw [unaS, maxS, idle0]
    have rxOrigin : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) =
        (if (x.seg.header.flags.ack && x.d.action == .process &&
            (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
              zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) then
          (deferredRtoOrigin inc.agreed (entries inc.log)).map
            fun origin => { origin with time := x.t, probe := none }
        else deferredRtoOrigin inc.agreed (entries inc.log)) := by
      rw [TcpLayerTopRowDeferredOriginRx.deferredRtoOrigin_snoc_received_eq]
      rw [TcpLayerTopRowRecovery.proj_snoc_received, before]
      simp
    refine ⟨fun deferred => ?_, fun none2 => ?_⟩
    · rw [handoff] at deferred
      obtain ⟨o, ho, oseq, otime, -, oretrans⟩ := old1 deferred
      have unaEq : UInt32.ofNat c2.send.una.val = UInt32.ofNat c.send.una.val := by rw [una2]
      cases hz : (x.seg.header.flags.ack && x.d.action == .process &&
          (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
            zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x])))
      · obtain ⟨since, count⟩ := nz hz
        have origin2 : deferredRtoOrigin inc'.agreed (entries inc'.log) = some o := by
          rw [origin', rxOrigin, hz]
          simp only [Bool.false_eq_true, ↓reduceIte, ho]
        have pos : earliestRtoPosition inc'.agreed (entries inc'.log) =
            some (UInt32.ofNat c2.send.una.val) := by
          unfold earliestRtoPosition
          rw [outAfter, origin2, unaEq, ← oseq]
          rfl
        refine ⟨o, origin2, by rw [unaEq]; exact oseq, by rw [since]; exact otime, pos, ?_⟩
        have posRx : earliestRtoPosition inc.agreed (entries inc.log ++ [.received x m]) =
            some (UInt32.ofNat c2.send.una.val) := by
          rw [← pos, hagreed, hlog']
          exact (append_reaction_of_snoc (fun tr => earliestRtoPosition inc.agreed tr)
            (fun tr e r => earliestRtoPosition_snoc_reaction inc.agreed tr e r) _ es react).symm
        rw [count, hagreed, hlog', retransmissionTimeouts_append_reaction _ _ _ _ react
            posRx, retransmissionTimeouts_snoc_received, posRx]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [TcpLayerTopRowRecovery.proj_snoc_received, hz]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [unaEq]
        exact oretrans
      · obtain ⟨since, count⟩ := zw hz
        have origin2 : deferredRtoOrigin inc'.agreed (entries inc'.log) =
            some { o with time := x.t, probe := none } := by
          rw [origin', rxOrigin, hz]
          simp only [↓reduceIte, ho, Option.map_some]
        have pos : earliestRtoPosition inc'.agreed (entries inc'.log) =
            some (UInt32.ofNat c2.send.una.val) := by
          unfold earliestRtoPosition
          rw [outAfter, origin2, unaEq, ← oseq]
          rfl
        refine ⟨_, origin2, by rw [unaEq]; exact oseq, since.symm, pos, ?_⟩
        have posRx : earliestRtoPosition inc.agreed (entries inc.log ++ [.received x m]) =
            some (UInt32.ofNat c2.send.una.val) := by
          rw [← pos, hagreed, hlog']
          exact (append_reaction_of_snoc (fun tr => earliestRtoPosition inc.agreed tr)
            (fun tr e r => earliestRtoPosition_snoc_reaction inc.agreed tr e r) _ es react).symm
        rw [count, hagreed, hlog', retransmissionTimeouts_append_reaction _ _ _ _ react
            posRx, retransmissionTimeouts_snoc_received, posRx]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [TcpLayerTopRowRecovery.proj_snoc_received, hz]
        simp
    · rw [handoff] at none2
      rw [origin', rxOrigin, old2 none2]
      split <;> rfl

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
/-- Vacuous (`TcpLayerTopOpenGoFacts.ack_synResent`). -/
theorem ack_synResent : c2.state = .SynSent →
    1 < ((ourSyns inc'.proto).filter (·.isInitialSyn)).length →
    c2.congestion.recovery = .Timeout :=
  TcpLayerTopOpenGoFacts.ack_synResent henv hack

omit hrel hNB hDue hrun in
/-- Karn's clause after the ACK stage (`karnUnsampled_frame`, `ack_karn`): the marker
is the old one while active, SND.UNA does not go down, SND.MAX and the agreement are
kept, and the arrival and its reactions are no sends. -/
theorem ack_karnUnsampled (k : TailKeep c2 c')
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    KarnUnsampled c2 inc' := by
  have hagreed := go_agreed henv hout
  have nosend : ∀ e ∈ Entry.received x m :: es, ∀ z n, e ≠ .sent z n := by
    intro e he z n
    rcases List.mem_cons.mp he with rfl | he
    · intro h; cases h
    · rcases hes e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
        intro h <;> cases h
  obtain ⟨-, -, -, hag2, -, -, -, smax, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  have stamps : c2.agreed.stamps = c.agreed.stamps := by rw [hag2]
  obtain ⟨karnKeep, unaLe⟩ := ack_karn hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  have old := hrec.1.karn_unsampled
  by_cases act : c.karn.active = true
  · by_cases act2 : c2.karn.active = true
    · exact karnUnsampled_frame old (fun _ => hst.four) stamps (fun _ => karnKeep act2) unaLe
        (Nat.le_of_eq (by rw [smax])) hagreed hlog nosend
    · intro f off
      have off' : c'.agreed.stamps = .Off := by rw [k.agreed]; exact off
      have cleared : c'.karn.active = false := by rw [k.karn]; simpa using act2
      have cleared2 : c2.karn.active = false := by simpa using act2
      have offc : c.agreed.stamps = .Off := stamps.symm.trans off
      obtain ⟨_, _, _, _, _, synSent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
      obtain ⟨_, _, _, _, _, _, ack, lifted, una, lo, hi, -⟩ :=
        TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (x := x) (bufLaw laws) (runsLaw laws)
          henv hm synSent (by rw [hx]; exact segment) (by rw [hx]; rfl)
          (by rw [hx]; exact ackFlag) hack
      have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := henv.flight_le
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
      have unaLimit : c.send.una.val < seq.LIMIT.val :=
        Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
      have issLimit : c.send.iss.val < seq.LIMIT.val :=
        Nat.lt_of_le_of_lt henv.iss_le_una unaLimit
      by_cases adv : c.send.una.val < ack.val
      · -- an ACK of new data clears the marker only past the timed segment's end
        have kept : TcpLayerTopCloseArriveAckSyncSpec.AckKarnKept c c2 ack := by
          by_cases acked : c.send.iss.val < c.send.una.val
          · exact TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept _ _ _ _
              (bufLaw laws) (runsLaw laws) c sg sack sack_len ack henv.cold henv.send_buf
              henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
              (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
              henv.rtt_valid henv.rtt_bounded width c2 henv.state acked adv hi lifted hack
          · have edge : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by
              have := henv.iss_le_una
              omega)
            have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
            obtain ⟨pos, hpos, -⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq
              (by have := henv.next_lim; rw [limit] at this; omega))
            exact TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept_syn _ _ _ _
              (bufLaw laws) (runsLaw laws) c sg sack sack_len ack pos henv.send_buf
              henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
              (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
              henv.rtt_valid henv.rtt_bounded width c2 henv.state edge adv hi lifted hpos hack
        have cov : c.karn.seq.val ≤ ack.val := by
          by_contra hlt
          have still := kept offc act (by omega)
          rw [cleared2] at still
          cases still
        have una2 : c2.send.una = ack := by simpa only [adv, ↓reduceIte] using una
        have una' : c'.send.una = ack := by rw [k.send]; exact una2
        obtain ⟨e, he, hsettled⟩ := hout.karn_settle off' cleared act
          (by rw [una']; exact adv) (by rw [una']; exact cov) es (by rw [← hx]; exact hlog)
        refine karnUnsampled_of_settle (row' := c2) (inc := inc) (es := .received x m :: es) hlog
          nosend ⟨e, List.mem_cons_of_mem _ he, ?_⟩ f off
        rcases hsettled with ⟨t, r, rfl⟩ | ⟨t, y, rfl⟩
        · exact Or.inl ⟨t, r, rfl⟩
        · exact Or.inr (Or.inl ⟨t, y, rfl⟩)
      · -- an ACK of nothing new clears the marker only entering fast recovery
        obtain ⟨step, final, run, clr⟩ :=
          TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_nonadvancing_karn_cleared _ _ _ _
            (bufLaw laws) (runsLaw laws) c sg sack sack_len ack lifted ⟨lo, hi⟩ henv.state
            henv.cold henv.send_buf henv.sacked henv.iss_lo issLimit henv.iss_le_una
            henv.una_le_max (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift
            henv.cong henv.rtt_valid henv.rtt_bounded width adv
        rw [hack] at run
        obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
        obtain ⟨fast2, notFast, synAcked⟩ := clr cleared2 act
        have estOld : established inc.agreed inc.proto = true := by
          have hs := (hm.snd_sync hst.four (Nat.lt_of_lt_of_le synAcked henv.una_le_max)).2.2.2.1
          unfold established
          rw [henv.peer_syn, hs, decide_eq_true synAcked]
          rfl
        obtain ⟨_, _, _, _, _, fastSync, -, _⟩ := hm.cong_sync hst.four estOld
        have noEp0 : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
          cases h : (lossEpisode inc.agreed (entries inc.log)).1 with
          | none => rfl
          | some v => exact absurd (fastSync.mpr (Or.inr (by rw [h]; rfl))) notFast
        have noEp : (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none :=
          lossEpisode_none_append _ _ _ noEp0 (by
            intro e he t y h
            rw [List.mem_singleton] at he
            subst he
            cases h)
        have estNew : established inc'.agreed inc'.proto = true := by
          change established inc'.agreed (proj (entries inc'.log)) = true
          rw [hagreed, hlog, show entries inc.log ++ Entry.received x m :: es =
            (entries inc.log ++ [Entry.received x m]) ++ es by simp]
          apply TcpLayerTopDataGeneralGoAdvRtt.established_append_react _ _ _ hes
          rw [TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received]
          change established inc.agreed (inc.proto ++ [Event.received x]) = true
          have est0 := estOld
          have hps := (TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x
            (by rw [hx]; exact notSyn)).1
          unfold established at est0 ⊢
          rw [hps]
          simp only [Bool.and_eq_true] at est0 ⊢
          exact ⟨est0.1, TcpProtoSpec.SendStream.sndState_synAcked_append _ _ _ est0.2⟩
        obtain ⟨l', nm', hm'⟩ := go_matched hout
        obtain ⟨t, y, hmem⟩ := TcpLayerTopRowRecoveryAck.lossDetected_of_fast_after_receive hm'
          (go_four hout) estNew (by rw [k.cong]; exact fast2) hagreed hlog noEp
        exact karnUnsampled_of_settle (row' := c2) (inc := inc) (es := .received x m :: es) hlog
          nosend ⟨_, List.mem_cons_of_mem _ hmem, Or.inr (Or.inl ⟨t, y, rfl⟩)⟩ f off
  · exact karnUnsampled_of_old_idle old (fun _ => hst.four) stamps
      (fun _ _ => by simpa using act) hagreed hlog nosend

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec henv hack hrun x hx es hlog hes in
/-- The RTO estimate after the ACK stage: the processed row's (`ProcOut.rto_est`, the run's
own sample), which the receive tail keeps (`TailKeep.rtt`). -/
theorem ack_rtoEst (k : TailKeep c2 c') : RtoEst c2 inc' := by
  intro _
  rw [← k.rtt]
  exact hout.rto_est (go_four hout)

omit hrel hR hRows hNB hDue hslot hcs hm hrun hout hx in
/-- `TcpLayerTopOpenGoFacts.ack_lastSend`. -/
theorem ack_lastSend : LastSendLe c2 inc' :=
  TcpLayerTopOpenGoFacts.ack_lastSend hst hrec henv hack hlog hes

omit hNB hDue hrun in
/-- The deferred first-handoff record after the ACK stage. The hand-off is kept
(`arrive_ack_with_go_sender_kept`); a row the stage moves (FIN-WAIT-1 to FIN-WAIT-2, CLOSING to
TIME-WAIT, `ack_go_facts`) had our FIN acknowledged, so data was in flight (`close_fin_flight`)
and no hand-off waited. An idle row armed without the ECN hold: a full ACK without the hold
stops the timer; any other ACK keeps the deadline or holds it (`arrive_ack_with_hold_sack`), and
the hold is never lowered, so the old row's clause applies. The log's origins and sending states
across the arrival and the reactions: `syn_prefix_sync_snoc_received`,
`syn_prefix_sync_append_reaction`. The probe clock of a waiting idle hand-off: the origin is
restarted with no probe clock by a processed ACK in the zero-window regime, where the native
probe clock is off whenever the window is zero; otherwise it is kept, and outside the regime
before and after (`zeroWindowRegime_nonadvancing_go`) the old typed clause reads no probe clock
on either row; a probe clock at `seq.FAR` in the log is the time of a log entry
(`deferredRtoOrigin_probe_time`), so the clock is at `seq.FAR`, where every deadline the stage
arms is `seq.FAR` (`arrive_ack_with_retransmit_at_far`) and the probe clock is kept or cleared. -/
theorem ack_origin
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    HasFourTuple c2.state → DeferredOriginRowInv c2 inc' := by
  intro _
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have hagreed := go_agreed henv hout
  have hlog' : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [hlog]; simp
  have old := hrec.1.deferred_origin hst.four
  obtain ⟨_, _, _, _, _, sent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨_, _, _, _, _, _, ack, lifted, una, lo, hi, newLog, -⟩ :=
    TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (x := x) (bufLaw laws) (runsLaw laws)
      henv hm sent (by rw [hx]; exact segment) (by rw [hx]; rfl)
      (by rw [hx]; exact ackFlag) hack
  obtain ⟨-, -, -, -, -, -, iss2, smax, h2st⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := henv.flight_le
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have issLimit : c.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.iss_le_una unaLimit
  obtain ⟨mono, zprobe, stateCase, nonadvTimer, advTimer, probeKept, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_hold_sack _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len ack lifted ⟨lo, hi⟩ henv.state henv.cold
      henv.send_buf henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
      (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
      henv.rtt_valid henv.rtt_bounded width hack
  obtain ⟨handoff, -, -, -, -⟩ :=
    TcpLayerArrive.arrive_ack_with_go_sender_kept _ _ _ _ c c2 sg sack sack_len hack
  have hUU : c.send.una.val ≤ c2.send.una.val := by
    rw [una]; split <;> omega
  have hU'M : c2.send.una.val ≤ c.send.max.val := by
    have := henv.una_le_max
    rw [una]; split <;> omega
  have live : c.state ≠ .Closed ∧ c.state ≠ .Listen ∧ c.state ≠ .TimeWait := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;>
      exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
  -- a row the stage moved had our FIN acknowledged: data was in flight, no hand-off waited
  have moved : c2.state ≠ c.state → c.retrans.first_handoff = .None := by
    intro ne
    rcases stateCase with same | ⟨at', fin, above⟩
    · exact absurd same ne
    · by_cases flight : c.send.una.val < c.send.max.val
      · exact old.flight_no_handoff flight
      · exfalso
        have closing : c.state = .Closing ∨ c.state = .LastAck ∨ c.state = .FinWait1 := by
          rcases h2st with e | ⟨e, -⟩ | ⟨e, -⟩
          · exact absurd e ne
          · exact Or.inr (Or.inr e)
          · exact Or.inl e
        obtain ⟨b1, b2⟩ := TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs hm
          closing at' fin
        have := henv.una_le_max
        omega
  refine ⟨fun _ _ _ idle2 armed free => ?_, fun flight2 => ?_, fun nl => ?_, fun fw2 => ?_, ?_,
    fun _ idle2 def2 o ho => ?_, fun _ idle2 case2 => ?_⟩
  · -- unheld_deferred
    by_cases adv : c.send.una.val < ack.val
    · exfalso
      have u2 : c2.send.una = ack := by rw [una]; simp [adv]
      have full : ack = c.send.max := by rw [← u2, idle2, smax]
      exact armed (advTimer adv full free)
    · have u2 : c2.send.una = c.send.una := by rw [una]; simp [adv]
      have idle0 : c.send.una = c.send.max := by rw [← u2, idle2, smax]
      have keep : c2.timers.retransmit = c.timers.retransmit := by
        rcases nonadvTimer adv with kept | far | held
        · exact kept
        · exact absurd far armed
        · rw [free] at held; cases held
      have free0 : c.ecn.timer_hold = false := by
        cases h : c.ecn.timer_hold
        · rfl
        · rw [mono h] at free; cases free
      rw [handoff]
      exact old.unheld_deferred live.1 live.2.1 live.2.2 idle0 (by rw [← keep]; exact armed) free0
  · -- flight_no_handoff
    rw [handoff]
    apply old.flight_no_handoff
    have := congrArg UScalar.val smax
    omega
  · -- non_live_no_handoff
    rw [handoff]
    apply moved
    intro same
    rcases henv.state with e | e | e | e | e | e <;> rcases nl with n | n | n <;>
      rw [n, e] at same <;> cases same
  · -- fin_acked_no_handoff
    rw [handoff]
    by_cases same : c2.state = c.state
    · exact old.fin_acked_no_handoff (same.symm.trans fw2)
    · exact moved same
  · -- syn_prefix_sync
    rw [hagreed, hlog']
    exact syn_prefix_sync_append_reaction _ _ _ react
      (TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_received _ _ x m old.syn_prefix_sync)
  · -- idle_probe_sync
    have def0 : c.retrans.first_handoff = .Deferred := by rw [← handoff]; exact def2
    have idle0 : c.send.una = c.send.max := by
      by_contra ne
      have flight : c.send.una.val < c.send.max.val := by
        have := henv.una_le_max
        have : c.send.una.val ≠ c.send.max.val := fun h => ne (UScalar.eq_of_val_eq h)
        omega
      rw [old.flight_no_handoff flight] at def0
      cases def0
    have adv : ¬ c.send.una.val < ack.val := by
      intro a
      have u2 : c2.send.una = ack := by rw [una]; simp [a]
      have e1 := congrArg UScalar.val idle2
      have e2 := congrArg UScalar.val smax
      have e3 := congrArg UScalar.val idle0
      have e4 := congrArg UScalar.val u2
      omega
    have u2 : c2.send.una = c.send.una := by rw [una]; simp [adv]
    obtain ⟨-, unaS, maxS, -⟩ := hm.snd_sync hst.four sent
    have before : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := by
      apply earliestOutstanding_none_of_idle
      show (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt
      rw [unaS, maxS, idle0]
    have origin' : deferredRtoOrigin inc'.agreed (entries inc'.log) =
        deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) := by
      rw [hagreed, hlog', deferredRtoOrigin_append_reaction _ _ _ react]
    have rxOrigin : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) =
        (if (x.seg.header.flags.ack && x.d.action == .process &&
            (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
              zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) then
          (deferredRtoOrigin inc.agreed (entries inc.log)).map
            fun origin => { origin with time := x.t, probe := none }
        else deferredRtoOrigin inc.agreed (entries inc.log)) := by
      rw [TcpLayerTopRowDeferredOriginRx.deferredRtoOrigin_snoc_received_eq]
      rw [TcpLayerTopRowRecovery.proj_snoc_received, before]
      simp
    have processed : x.d.action = .process := by rw [hx]; rfl
    have ackX : x.seg.header.flags.ack = true := by rw [hx]; exact ackFlag
    have notSynX : x.seg.header.flags.syn = false := by rw [hx]; exact notSyn
    have zcond : (x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) =
        (zeroWindowRegime inc.agreed inc.proto ||
          zeroWindowRegime inc.agreed (inc.proto ++ [.received x])) := by
      rw [ackX, processed]
      rfl
    have shift (acked : c.send.iss.val < c.send.una.val) :
        sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val :=
      TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR henv.state
        (by rw [hcs]; simp) hm acked henv.una_le_max
    have regime := TcpLayerTopDataGeneralGoAckSndRow.zeroWindowRegime_nonadvancing_go
      (bufLaw laws) (runsLaw laws) henv hm sent shift (by rw [hx]; exact segment) notSynX ackX
      processed (newLog.trans (decide_eq_false adv)) m hack
    rw [origin', rxOrigin, zcond] at ho
    cases hz : (zeroWindowRegime inc.agreed inc.proto ||
        zeroWindowRegime inc.agreed (inc.proto ++ [.received x])) with
    | true =>
      -- restarted with no probe clock; the native probe clock is off on a zero window
      rw [hz] at ho
      simp only [↓reduceIte] at ho
      obtain ⟨o0, -, rfl⟩ := Option.map_eq_some_iff.mp ho
      left
      split_ifs with h1 h2
      · rfl
      · exact absurd (zprobe h1.2) h2
      · rfl
    | false =>
      -- kept, outside the zero-window regime before and after
      rw [hz] at ho
      simp only [Bool.false_eq_true, ↓reduceIte] at ho
      rw [hz] at regime
      have nz := of_decide_eq_false regime.symm
      have off0 : ¬ (c.send.una ≠ c.send.iss ∧ c.send.window = 0#u64) := by
        rintro ⟨ne, w0⟩
        apply nz
        refine ⟨?_, Or.inl w0⟩
        have : c.send.una.val ≠ c.send.iss.val := fun e => ne (UScalar.eq_of_val_eq e)
        have := henv.iss_le_una
        omega
      have off2 : ¬ (c2.send.una ≠ c2.send.iss ∧ c2.send.window = 0#u64) := by
        rintro ⟨ne, w0⟩
        apply nz
        refine ⟨?_, Or.inr w0⟩
        have : c.send.una.val ≠ c.send.iss.val := fun e =>
          ne (by rw [u2, iss2]; exact UScalar.eq_of_val_eq e)
        have := henv.iss_le_una
        omega
      rw [ite_eq_right off2]
      rcases old.idle_probe_sync hst.four idle0 def0 o ho with typed | ⟨farP, farS, farR⟩
      · rw [ite_eq_right off0] at typed
        exact Or.inl typed
      · -- a probe clock at `seq.FAR`: the clock is at `seq.FAR`
        right
        refine ⟨farP, ?_, ?_⟩
        · rcases probeKept adv with kept | far
          · rw [kept]; exact farS
          · exact far
        · have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
            intro ev hev te hte
            have h1 := hrel.clock_inv.host_time_le ev hev te hte
            have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
              rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
            rw [hx, hout.time]
            omega
          have htime : ∀ y ∈ entries inc.log, y.time ≤ x.t :=
            TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hm.in_names inc
              (by rw [hcs]; simp)
          obtain ⟨e, he, het⟩ := deferredRtoOrigin_probe_time inc.agreed (entries inc.log) o ho _ farP
          have hxt : x.t = c.now.val := by rw [hx]; rfl
          have le := htime e he
          have far : c.now = seq.FAR := by
            apply UScalar.eq_of_val_eq
            have nowLe := TcpLayerTopTimersTickRow.u64_val_le_far c.now
            rw [hxt, het] at le
            omega
          obtain ⟨-, atFar⟩ :=
            TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_retransmit_at_far _ _ _ _
              (bufLaw laws) (runsLaw laws) c sg sack sack_len ack lifted ⟨lo, hi⟩ henv.state
              henv.cold henv.send_buf henv.sacked henv.iss_lo issLimit henv.iss_le_una
              henv.una_le_max (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift
              henv.cong henv.rtt_valid henv.rtt_bounded width hack
          rcases atFar far with h | ⟨h, -⟩
          · exact h
          · rw [h]; exact farR
  · -- idle_probe_far: a processed ACK leaving a zero window clears the clock; at our SYN the
    -- ACK moved nothing and the old row's clock was off
    rcases case2 with ⟨w0, -⟩ | atIss
    · exact zprobe w0
    · have adv : ¬ c.send.una.val < ack.val := by
        intro a
        have u2 : c2.send.una = ack := by rw [una]; simp [a]
        have e1 := congrArg UScalar.val atIss
        have e2 := congrArg UScalar.val iss2
        have e4 := congrArg UScalar.val u2
        have := henv.iss_le_una
        omega
      have u2 : c2.send.una = c.send.una := by rw [una]; simp [adv]
      have idle0 : c.send.una = c.send.max := by rw [← u2, idle2, smax]
      rcases probeKept adv with kept | far
      · rw [kept]
        exact old.idle_probe_far hst.four idle0 (Or.inr (by rw [← u2, atIss, iss2]))
      · exact far

omit hRows hNB hDue hslot hrun x hx es hlog hes in
/-- At the last clock value, an active retry clock after the ACK stage keeps
the retransmission timer stopped. An ACK either picks the current clock or
keeps the clock of the outstanding segment or deferred handoff. -/
theorem ack_sinceFar
    (hfar : c.now = seq.FAR →
      (c.send.una.val < c.send.max.val ∨ c.retrans.first_handoff = .Deferred) →
      c.timers.retransmit = seq.FAR) :
    UnaSinceFar c2 := by
  intro _ hcase hsince
  obtain ⟨ack, lifted, lo, hi, -, -, -, una, smax, -⟩ :=
    ack_stage henv hack
  obtain ⟨handoff, -, -, -, -⟩ :=
    TcpLayerArrive.arrive_ack_with_go_sender_kept _ _ _ _ c c2 sg sack sack_len hack
  have active : c.send.una.val < c.send.max.val ∨ c.retrans.first_handoff = .Deferred := by
    rcases hcase with flight | deferred
    · left
      rw [una, smax] at flight
      split at flight <;> omega
    · right
      rw [← handoff]
      exact deferred
  have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := henv.flight_le
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have issLimit : c.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.iss_le_una unaLimit
  obtain ⟨since, atFar⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_retransmit_at_far _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len ack lifted ⟨lo, hi⟩ henv.state henv.cold
      henv.send_buf henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
      (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
      henv.rtt_valid henv.rtt_bounded width hack
  have nowLe := TcpLayerTopTimersTickRow.u64_val_le_far c.now
  have far : c.now = seq.FAR := by
    apply UScalar.eq_of_val_eq
    rcases since with kept | restarted
    · have retry := congrArg Prod.snd kept
      change c2.retrans.retry_since = c.retrans.retry_since at retry
      have logClock : ordinaryRtoStallSince inc.agreed (entries inc.log)
          (UInt32.ofNat c.send.una.val) = some c.retrans.retry_since.val := by
        rcases Nat.lt_or_eq_of_le henv.una_le_max with flight | noFlight
        · exact (hrec.1.retry hst.four flight).1
        · exact (hrec.1.retryDeferred hst.four (UScalar.eq_of_val_eq noFlight)
            (active.resolve_left (fun lt => Nat.ne_of_lt lt noFlight))).2.1
      have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
        intro ev hev te hte
        have h1 := hrel.clock_inv.host_time_le ev hev te hte
        have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
          rw [hrel.clock_inv.clock_eq]
          exact TcpLayerTopDataKept.latest_le_clock l now
        have hc : c.now.val = (tcpHostForm config.receive_bytes key).clock l now := hout.time
        rw [hc]
        exact h1.trans h2
      have htime := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hm.in_names inc
        (by rw [hcs]; simp)
      have sinceLe := TcpLayerTopTimersRtoRfc.ordinary_rto_time_le htime logClock
      rw [← retry, hsince] at sinceLe
      omega
    · have retry := congrArg Prod.snd restarted
      change c2.retrans.retry_since = c.now at retry
      rw [← retry, hsince]
  rcases atFar far with h | ⟨h, -⟩
  · exact h
  · rw [h]
    exact hfar far active

omit hrel hNB hDue hrun hes in
/-- The flight coverage after the ACK stage (`flightCover_of`): SND.UNA moves up
(`ack_karn`), ISS and SND.MAX are kept (`ack_go_facts`), and so are our FIN and, below
SND.MAX, the largest flight segment (`arrive_ack_with_go_sender_kept`); an ACK of
everything sent leaves nothing to cover (`flightCover_of_idle`). -/
theorem ack_flightCover
    (segment : SegRel sg arv.segment) (ackFlag : arv.segment.header.flags.ack = true) :
    FlightCover c2 inc' := by
  obtain ⟨_, _, _, _, _, synSent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨_, _, _, _, _, _, ack, lifted, una, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (x := x) (bufLaw laws) (runsLaw laws)
      henv hm synSent (by rw [hx]; exact segment) (by rw [hx]; rfl)
      (by rw [hx]; exact ackFlag) hack
  obtain ⟨-, mono⟩ := ack_karn hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨-, -, -, agreed, -, -, iss, smax, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  obtain ⟨-, -, fin, -, largest⟩ :=
    TcpLayerArrive.arrive_ack_with_go_sender_kept _ _ _ _ c c2 sg sack sack_len hack
  by_cases idle : c2.send.max.val ≤ c2.send.una.val
  · exact flightCover_of_idle idle
  · have below : ack.val < c.send.max.val := by
      rw [una, smax] at idle
      split at idle <;> omega
    exact flightCover_of hrec.1.flight_cover (fun _ => hst.four) iss mono
      (Nat.le_of_eq (by rw [smax])) (fun p hp => by rw [fin]; exact hp)
      (Nat.le_of_eq (by rw [largest ack lifted below])) (go_agreed henv hout) ⟨_, hlog⟩

omit hrel hNB hDue hrun in
/-- The timer-resent record after the ACK stage. The arrival drops the marks of what it
acknowledges and keeps the rest (`timerResentPosition_snoc_received`), the reactions keep
the marks; the native end, ISS and SND.MAX are kept (`arrive_ack_with_go_sender_kept`,
`ack_snd_after`), and every position still outstanding was outstanding before
(`outstanding_pos_of_row`). The timeout bit: an ACK of new data clears it and ends timeout
recovery (`ack_adv_recovery`). Otherwise the bit is kept by the arrival; a row in fast
recovery after it has a loss detection among the reactions whenever the old row was in
timeout recovery (`lossDetected_of_fast_after_receive`; at SND.UNA = ISS the recovery state is
kept, `iss_recovery_kept`), which clears the bit; a row not in fast recovery has no loss
detection (`noEp_of_cong`) and kept its recovery state (`nonadvancing_recovery`). -/
theorem ack_resent (k : TailKeep c2 c')
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    ResentSync c2 inc' := by
  intro _
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have hagreed := go_agreed henv hout
  obtain ⟨range, bound, unsent, bit, flight⟩ := hrec.1.resent_sync hst.four
  obtain ⟨-, -, -, iss, smax⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨-, tre, -, -, -⟩ :=
    TcpLayerArrive.arrive_ack_with_go_sender_kept _ _ _ _ c c2 sg sack sack_len hack
  obtain ⟨-, mono⟩ := ack_karn hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  have hlog' : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [hlog]; simp
  have mark : ∀ y, (timerResentPosition inc'.agreed (entries inc'.log) y).2 =
      ((timerResentPosition inc.agreed (entries inc.log) y).2 &&
        outstanding (sndState inc.agreed (proj (entries inc.log) ++ [.received x])) y) := by
    intro y
    rw [hagreed, hlog', timerResentPosition_mark_append_reaction _ _ _ _ react,
      TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_received]
  have snd : sndState inc'.agreed inc'.proto =
      sndState inc.agreed (proj (entries inc.log) ++ [.received x]) := by
    show sndState inc'.agreed (proj (entries inc'.log)) = _
    rw [hagreed, hlog', sndState_append_reaction _ _ _ react,
      TcpLayerTopRowRecovery.proj_snoc_received]
  have b1 : (timerResentPosition inc.agreed (entries inc.log ++ [.received x m]) 0).1 =
      ((timerResentPosition inc.agreed (entries inc.log) 0).1 &&
        !acksNew inc.agreed (proj (entries inc.log)) x) := by
    rw [TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_received]
  have bitAfter : (timerResentPosition inc'.agreed (entries inc'.log) 0).1 =
      (timerResentPosition inc.agreed ((entries inc.log ++ [.received x m]) ++ es) 0).1 := by
    rw [hagreed, hlog']
  refine ⟨fun pos start finish live => ?_, by rw [tre, smax]; exact bound,
    by rw [tre, smax, iss]; exact unsent, ?_⟩
  · rw [snd] at live
    have finish0 : pos < c.send.max.val := by rw [smax] at finish; exact finish
    have before := TcpLayerTopTimersTickRtoOk.outstanding_pos_of_row hm hst.four henv.iss_le_una
      henv.flight_le (mono.trans start) finish0
    rw [mark, live, Bool.and_true, tre]
    exact range pos (mono.trans start) finish0 before
  have hcase : (acksNew inc.agreed (proj (entries inc.log)) x = true ∧
        c.send.una.val < c2.send.una.val) ∨
      (acksNew inc.agreed (proj (entries inc.log)) x = false ∧ c2.send.una = c.send.una) := by
    rcases ack_cases hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog
        hes k.cong segment notSyn ackFlag with
      ⟨newAck, adv, -⟩ | ⟨oldAck, -, una2, -⟩ | ⟨newAck, adv, -⟩ | ⟨oldAck, -, una2, -⟩
    · exact Or.inl ⟨newAck, adv⟩
    · exact Or.inr ⟨oldAck, una2⟩
    · exact Or.inl ⟨newAck, adv⟩
    · exact Or.inr ⟨oldAck, una2⟩
  rcases hcase with ⟨newAck, adv⟩ | ⟨oldAck, una2⟩
  · -- an ACK of new data: no timeout bit, no timeout recovery
    have off : (timerResentPosition inc'.agreed (entries inc'.log) 0).1 = false := by
      rw [bitAfter]
      exact timerResentPosition_bit_append_reaction _ _ _ _ react (by rw [b1, newAck]; simp)
    have notT := (ack_adv_recovery hR hRows hslot hst hcs hm hrec henv hack adv).1
    exact ⟨⟨fun h => (by rw [off] at h; cases h), fun t => absurd t notT⟩, fun t => absurd t notT⟩
  · -- no new data: an entry (fast recovery) or the recovery state kept
    obtain ⟨ack, -, -, -, r, stage, -, una, -, cong, -⟩ :=
      ack_stage henv hack
    have nadv : ¬ c.send.una.val < ack.val := by
      intro a
      have e : c2.send.una = ack := by simpa only [a, ↓reduceIte] using una
      rw [una2] at e
      rw [← e] at a
      exact Nat.lt_irrefl _ a
    have positive : 0 < c.send.una.val := by
      have cycle := henv.iss_lo
      have ordered := henv.iss_le_una
      have limit : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
      omega
    have recCase : c2.congestion.recovery = .Fast ∨
        c2.congestion.recovery = c.congestion.recovery := by
      rcases TcpLayerTopCloseArriveAckSyncSpec.AckSackStage.nonadvancing_recovery _ _ _ _ stage nadv
          positive with ⟨_, f, _⟩ | ⟨_, ⟨_, kept⟩ | ⟨_, _, _, _, f, _⟩⟩
      · left; rw [cong]; exact f
      · right; rw [cong]; exact kept
      · left; rw [cong]; exact f
    by_cases f2 : c2.congestion.recovery = .Fast
    · have off : (timerResentPosition inc'.agreed (entries inc'.log) 0).1 = false := by
        cases hB : (timerResentPosition inc.agreed (entries inc.log) 0).1
        · rw [bitAfter]
          exact timerResentPosition_bit_append_reaction _ _ _ _ react (by rw [b1, hB]; rfl)
        · -- the old row was in timeout recovery: the entry logged a loss detection
          have cnf : c.congestion.recovery ≠ .Fast := by
            rw [bit.mp hB]; intro h; cases h
          have acked : c.send.iss.val < c.send.una.val := by
            refine Nat.lt_of_le_of_ne henv.iss_le_una fun e => ?_
            have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq e.symm
            rw [iss_recovery_kept hRows hslot hst hm hrec henv hack una2 same] at f2
            exact cnf f2
          have est : established inc.agreed inc.proto = true := by
            have hs := (hm.snd_sync hst.four (Nat.lt_of_lt_of_le acked henv.una_le_max)).2.2.2.1
            unfold established
            rw [henv.peer_syn, hs, decide_eq_true acked]
            rfl
          obtain ⟨_, _, _, _, _, sent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
          have noSyn' : x.seg.header.flags.syn = false := by rw [hx]; exact notSyn
          have isAck' : x.seg.header.flags.ack = true := by rw [hx]; exact ackFlag
          have processed' : x.d.action = .process := by rw [hx]; rfl
          have estEq : established inc'.agreed inc'.proto =
              (established inc.agreed inc.proto || acksNew inc.agreed inc.proto x) := by
            show established inc'.agreed (proj (entries inc'.log)) = _
            rw [hagreed, hlog', established_append_reaction _ _ _ react,
              TcpLayerTopDataRfc.proj_append]
            exact TcpLayerTopDataGeneralGoAckSndRow.established_after_processed_ack henv hm hst.four
              sent noSyn' isAck' processed'
          have estAfter : established inc'.agreed inc'.proto = true := by
            rw [estEq, est, Bool.true_or]
          obtain ⟨net, records⟩ :=
            congestionRecords_of_hostReads (inc := inc) hR hm.in_names (by rw [hcs]; simp)
          have ep0 := noEp_of_cong hm hst.four records (fun _ => cnf)
          have ep1 := TcpLayerTopDataGeneralGoAdvCongCc.lossEpisode_fst_snoc_received_none _ _ x m ep0
          obtain ⟨l', nm', hm'⟩ := go_matched hout
          have lost := lossDetected_of_fast_after_receive hm' (go_four hout) estAfter
            (by rw [k.cong]; exact f2) hagreed hlog ep1
          rw [bitAfter]
          exact timerResentPosition_bit_append_loss _ _ _ _ react lost
      exact ⟨⟨fun h => (by rw [off] at h; cases h), fun t => (by rw [f2] at t; cases t)⟩,
        fun t => (by rw [f2] at t; cases t)⟩
    · have kept : c2.congestion.recovery = c.congestion.recovery := recCase.resolve_left f2
      have noLoss : ∀ e ∈ es, ∀ t z, e ≠ .lossDetected t z := by
        intro e he t z heq
        obtain ⟨l', nm', hm'⟩ := go_matched hout
        obtain ⟨net, records⟩ := go_cong_records hout
        have none := noEp_of_cong hm' (go_four hout) records (fun _ => by rw [k.cong]; exact f2)
        have some := lossEpisode_isSome_of_lossDetected inc.agreed
          (entries inc.log ++ [.received x m]) es react ⟨t, z, by subst heq; exact he⟩
        rw [hagreed, hlog'] at none
        rw [none] at some
        cases some
      have same : (timerResentPosition inc'.agreed (entries inc'.log) 0).1 =
          (timerResentPosition inc.agreed (entries inc.log) 0).1 := by
        rw [bitAfter, timerResentPosition_bit_append_noLoss _ _ _ _ react noLoss, b1, oldAck,
          Bool.not_false, Bool.and_true]
      refine ⟨by rw [same, kept]; exact bit, fun t => ?_⟩
      rw [kept] at t
      rw [una2, smax]
      exact flight t

omit hrel hNB hDue in
/-- The scoreboard after the ACK stage against the history after the arrival
(`arrive_ack_with_hold_sack`). The ingest against the old SND.UNA records the
spec-valid blocks of the segment's SACK option exactly when SACK is agreed and a
block is read (`ingest_sack_blocks_hist`, the decoded blocks `hrep` / `hsackArg`,
`agreed_sack_sync`); the spec history gains the same blocks and keeps those ending
past the new SND.UNA (`sackedBlocks_snoc_ack`); the prune at the new SND.UNA keeps
every run starting above it and drops the rest, raising the dropped marker to the
end of one ending past it (`runs_prune_below_board`), or the board is empty (hot
path); so the clause carries
(`right_after_prune`, `above_after_prune`, `hist_after_prune`, `lt32_right_iff`).
The reactions keep the history (`sackedBlocks_append`). -/
theorem ack_sack {ds : fictionet_proto_tcp.segment.Summary}
    (hrep : TcpSegmentRfc.Rep ds arv.segment.options)
    (hsackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8)))
    (segment : SegRel sg arv.segment) (ackFlag : arv.segment.header.flags.ack = true)
    (first : TcpLayerTopRowSack.FirstOwed (runsLaw laws) c2 inc') :
    RowSackCong (runsLaw laws) c2 inc' := by
  have hsc := hrec.2.2.2
  have hft := hst.four
  have hagreed := go_agreed henv hout
  obtain ⟨ack, lifted, lo, hi, -, -, -, una, smax, -⟩ :=
    ack_stage henv hack
  have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := henv.flight_le
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have issLimit : c.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.iss_le_una unaLimit
  obtain ⟨-, -, -, -, -, -, row, sk1, rowSacked, rowUna, rowMax, read, nadvEq, advEq⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_hold_sack _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len ack lifted ⟨lo, hi⟩ henv.state henv.cold
      henv.send_buf henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
      (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
      henv.rtt_valid henv.rtt_bounded width hack
  -- SND.UNA before (`U`) and after (`U'`), SND.MAX (`M`)
  have hspan : c.send.max.val - c.send.una.val < 2147483648 := by
    have := henv.flight_le; omega
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hU : 4294967296 ≤ c.send.una.val := by
    have := henv.iss_lo; have := henv.iss_le_una; omega
  have hUU : c.send.una.val ≤ c2.send.una.val := by
    rw [una]; split <;> omega
  have hU'M : c2.send.una.val ≤ c.send.max.val := by
    have := henv.una_le_max
    rw [una]; split <;> omega
  -- the history after the arrival and its reactions
  obtain ⟨huna', -, -, -, -⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨hissSome, -, -, -, -, -⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  have hact : x.d.action = .process := by rw [hx]; rfl
  have hackX : x.seg.header.flags.ack = true := by rw [hx]; exact ackFlag
  have hlog' : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [hlog]; simp
  have noTimer : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t := by
    intro e he t heq
    rcases hes e he with ⟨t', r, rfl⟩ | ⟨t', n, rfl⟩ | ⟨t', cc, rfl⟩ | ⟨t', rfl⟩ | ⟨t', y, rfl⟩ <;>
      cases heq
  have noRx : ∀ e ∈ es, ∀ y m', e = .received y m' → y.d.action ≠ .process := by
    intro e he y m' heq
    rcases hes e he with ⟨t', r, rfl⟩ | ⟨t', n, rfl⟩ | ⟨t', cc, rfl⟩ | ⟨t', rfl⟩ | ⟨t', y', rfl⟩ <;>
      cases heq
  obtain ⟨added, hadded⟩ : ∃ l : List SackBlock, l = (if sackAgreed inc.proto then
      x.seg.sackValues.flatten.filter
        (TcpLayerTopRowSackNative.specValid c.send.una.val c.send.max.val) else []) := ⟨_, rfl⟩
  have hhist : sackedBlocksSinceRto inc'.agreed (entries inc'.log) =
      (sackedBlocksSinceRto inc.agreed (entries inc.log) ++ added).filter
        (fun b => lt32 (UInt32.ofNat c2.send.una.val) b.right) := by
    rw [hagreed, hlog', sackedBlocks_append _ _ _ noTimer noRx, hadded]
    exact TcpLayerTopRowSackNative.sackedBlocks_snoc_ack inc.agreed (entries inc.log) x m hact
      hackX henv.snd_una henv.snd_nxt huna'
  -- the blocks the ACK check reads are the segment's, and SACK is agreed exactly when on
  have hnss : c.state ≠ .SynSent := by
    rcases henv.state with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hntw : c.state ≠ .TimeWait := by
    rcases henv.state with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨hpeerOn, hourOn⟩ := hm.agreed_sack_sync hft hnss hntw
  have hsynsNe : ourSyns inc.proto ≠ [] := by
    intro hnil
    have hnone := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil
    have hsome : (sndState inc.agreed inc.proto).iss.isSome = true := hissSome
    rw [hnone] at hsome; cases hsome
  have hagreedOn : c.agreed.sack = conn.Sack.On → sackAgreed inc.proto = true := by
    intro on
    unfold sackAgreed
    simp only [Bool.and_eq_true]
    exact ⟨hourOn on hsynsNe, hpeerOn.mp on⟩
  have hagreedOff : c.agreed.sack ≠ conn.Sack.On → sackAgreed inc.proto = false := by
    intro off
    cases h : sackAgreed inc.proto
    · rfl
    · unfold sackAgreed at h
      simp only [Bool.and_eq_true] at h
      exact absurd (hpeerOn.mpr h.2) off
  have hvalues : x.seg.sackValues = x.seg.options.filterMap TcpSegmentRfc.sackOf := by
    unfold TcpProtoSpec.Segment.sackValues
    refine congrArg (List.filterMap · x.seg.options) (funext fun o => ?_)
    cases o <;> rfl
  have hz8 : (0#u8).val = 0 := rfl
  have hrepX : TcpSegmentRfc.Rep ds x.seg.options := by rw [hx]; exact hrep
  have hread : c.agreed.sack = conn.Sack.On →
      (sack.val.take sack_len.val).map TcpSegmentRfc.blk = x.seg.sackValues.flatten := by
    intro on
    rw [hvalues, ← hrepX.sack]
    rcases hsackArg with ⟨rfl, rfl⟩ | ⟨h0, hoff | hd0⟩
    · rfl
    · rw [hoff] at on; cases on
    · rw [h0, hd0, hz8]; rfl
  have hlen : sack_len.val ≤ 4 := by
    rcases hsackArg with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact hrepX.len
    · rw [hz8]; omega
  have addedEq : c.agreed.sack = conn.Sack.On →
      ((sack.val.take sack_len.val).map TcpSegmentRfc.blk).filter
        (TcpLayerTopRowSackNative.specValid c.send.una.val c.send.max.val) = added := by
    intro on
    rw [hadded]
    simp only [hagreedOn on, ↓reduceIte]
    rw [hread on]
  -- the clause on the old row, against the old history
  have hok : TcpLayerTopRowSackNative.HistOk c.send.una.val c.send.max.val c.sacked.dropped.val
      (TcpLayerSackInv.boardOf ((runsLaw laws).view c.sacked.rows) c.sacked.len)
      (sackedBlocksSinceRto inc.agreed (entries inc.log)) :=
    ⟨hsc.sack_right hft, hsc.sack_above hft, hsc.sack_hist hft, hsc.sack_crossed hft⟩
  -- the ingest: the scoreboard `sk1` against the old history and the added blocks
  have stage1 : TcpLayerSackInv.RunsInv (runsLaw laws) sk1 (c.send.una.val + 1) c.send.max.val ∧
      TcpLayerTopRowSackNative.HistOk c.send.una.val c.send.max.val sk1.dropped.val
        (TcpLayerSackInv.boardOf ((runsLaw laws).view sk1.rows) sk1.len)
        (sackedBlocksSinceRto inc.agreed (entries inc.log) ++ added) ∧
      (∀ p, TcpLayerTopDataRunsMem.inBoard
          (TcpLayerSackInv.boardOf ((runsLaw laws).view sk1.rows) sk1.len) p →
        TcpLayerTopDataRunsMem.inBoard
          (TcpLayerSackInv.boardOf ((runsLaw laws).view c.sacked.rows) c.sacked.len) p ∨
          ∃ blk ∈ added,
            c.send.una.val + TcpLayerTopRowSackMerge.seqOff c.send.una.val blk.left ≤ p ∧
              p < c.send.una.val + TcpLayerTopRowSackMerge.seqOff c.send.una.val blk.right) := by
    rcases read with ⟨rd, rfl⟩ | ⟨rd, inspect, learned, c1, hing, rfl⟩
    · -- no block read: SACK off (not agreed) or no block in the segment
      have nil : added = [] := by
        by_cases on : c.agreed.sack = conn.Sack.On
        · have hz : sack_len.val = 0 := by
            rw [on] at rd
            simp only [Bool.and_true, decide_eq_false_iff_not] at rd
            have h' : ¬ (0 < sack_len.val) := rd
            omega
          have hflat : x.seg.sackValues.flatten = [] := by
            rw [← hread on, hz]; rfl
          rw [hadded, hflat]
          split <;> rfl
        · rw [hadded, hagreedOff on]
          rfl
      rw [nil, List.append_nil]
      exact ⟨henv.sacked, hok, fun p hp => Or.inl hp⟩
    · have on : c.agreed.sack = conn.Sack.On := by
        cases hs : c.agreed.sack <;> first | rfl | (rw [hs] at rd; simp at rd)
      have hinvRow : TcpLayerSackInv.RunsInv (runsLaw laws) row.sacked (row.send.una.val + 1)
          row.send.max.val := by
        rw [rowSacked, rowUna, rowMax]; exact henv.sacked
      have hokRow : TcpLayerTopRowSackNative.HistOk row.send.una.val row.send.max.val
          row.sacked.dropped.val
          (TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len)
          (sackedBlocksSinceRto inc.agreed (entries inc.log)) := by
        rw [rowSacked, rowUna, rowMax]; exact hok
      obtain ⟨-, hinv1, hok1, hcov1, -⟩ :=
        TcpLayerTopRowSackNative.ingest_sack_blocks_hist _ _ (runsLaw laws) row c1 sack sack_len
          inspect hing hlen hinvRow (by rw [rowUna]; exact hU) (by rw [rowUna]; exact unaLimit)
          (by rw [rowUna, rowMax]; exact henv.una_le_max) (by rw [rowUna, rowMax]; exact hspan)
          hokRow
      rw [rowUna, rowMax] at hinv1 hok1 hcov1
      rw [rowSacked] at hcov1
      rw [addedEq on] at hok1 hcov1
      exact ⟨hinv1, hok1, hcov1⟩
  obtain ⟨hinv1, hok1, hcov1⟩ := stage1
  -- the scoreboard after the ACK stage against `sk1`: pruned at the new SND.UNA, empty,
  -- or `sk1` itself
  have stage2 : sk1.dropped.val ≤ c2.sacked.dropped.val ∧
      (∀ p, TcpLayerTopDataRunsMem.inBoard
          (TcpLayerSackInv.boardOf ((runsLaw laws).view c2.sacked.rows) c2.sacked.len) p →
        TcpLayerTopDataRunsMem.inBoard
          (TcpLayerSackInv.boardOf ((runsLaw laws).view sk1.rows) sk1.len) p) ∧
      (∀ q ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view sk1.rows) sk1.len,
        q ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c2.sacked.rows) c2.sacked.len ∨
          q.2 ≤ c2.send.una.val ∨ q.2 ≤ c2.sacked.dropped.val) ∧
      (∀ q ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c2.sacked.rows) c2.sacked.len,
        c2.send.una.val < q.1 →
          q ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view sk1.rows) sk1.len) ∧
      (∀ q ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c2.sacked.rows) c2.sacked.len,
        c2.send.una.val < q.1) := by
    by_cases adv : c.send.una.val < ack.val
    · have u2 : c2.send.una = ack := by rw [una]; simp [adv]
      rcases advEq adv with hpr | ⟨hsame, hlen0⟩
      · obtain ⟨hD, hsub, hkeep, hge⟩ :=
          TcpLayerTopRowSackNative.runs_prune_below_board (runsLaw laws) hinv1 hpr
        have hinv2 := (TcpLayerSackInv.runs_prune_below_inv_above (runsLaw laws) sk1 c2.sacked ack _ _
          hinv1 hpr).1
        rw [u2]
        exact ⟨hD, hsub, hge, hkeep,
          fun q hq => Nat.le_trans (Nat.le_max_right _ _) (hinv2.within q hq).1⟩
      · have hb1 : TcpLayerSackInv.boardOf ((runsLaw laws).view sk1.rows) sk1.len = [] := by
          simp [TcpLayerSackInv.boardOf, hlen0]
        rw [hsame, hb1]
        exact ⟨Nat.le_refl _, fun p hp => hp, fun q hq => (by cases hq), fun q hq => (by cases hq),
          fun q hq => (by cases hq)⟩
    · have u2 : c2.send.una = c.send.una := by rw [una]; simp [adv]
      rw [nadvEq adv, u2]
      exact ⟨Nat.le_refl _, fun p hp => hp, fun q hq => Or.inl hq, fun q hq _ => hq,
        fun q hq => (hinv1.within q hq).1⟩
  obtain ⟨hD2, hsub2, hfate2, hkeep2, hwithin2⟩ := stage2
  -- the history after the step: the old history and the added blocks ending past `U'`
  have hmem : ∀ blk, blk ∈ sackedBlocksSinceRto inc'.agreed (entries inc'.log) ↔
      blk ∈ sackedBlocksSinceRto inc.agreed (entries inc.log) ++ added ∧
        c2.send.una.val < c.send.una.val +
          TcpLayerTopRowSackMerge.seqOff c.send.una.val blk.right := by
    intro blk
    rw [hhist, List.mem_filter]
    constructor
    · rintro ⟨hb, hl⟩
      exact ⟨hb, (TcpLayerTopRowSackNative.lt32_right_iff hUU hU'M hspan blk.right
        (hok1.right blk hb)).mp hl⟩
    · rintro ⟨hb, hl⟩
      exact ⟨hb, (TcpLayerTopRowSackNative.lt32_right_iff hUU hU'M hspan blk.right
        (hok1.right blk hb)).mpr hl⟩
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, first⟩
  · -- every octet of the board: on `sk1`, so on the old board or in an added block
    intro q hq p l1 l2
    have hw := hwithin2 q hq
    obtain ⟨q1, hq1, k1, k2⟩ := hsub2 p ⟨q, hq, l1, l2⟩
    have hw1 := hinv1.within q1 hq1
    rcases hcov1 p ⟨q1, hq1, k1, k2⟩ with ⟨r0, hr0, m1, m2⟩ | ⟨blk, hb, b1, b2⟩
    · obtain ⟨blk, hb, e1, e2⟩ := hsc.sack_board hft r0 hr0 p m1 m2
      have hbH := List.mem_append_left added hb
      have hr := hok1.right blk hbH
      have hlt := TcpLayerTopRowSackNative.lt_off_of_lt32 (U := c.send.una.val)
        (M := c.send.max.val) blk.right (by omega) (by omega) hspan hr.2 e2
      exact ⟨blk, (hmem blk).mpr ⟨hbH, by omega⟩, e1, e2⟩
    · have hbH := List.mem_append_right (sackedBlocksSinceRto inc.agreed (entries inc.log)) hb
      have hr := hok1.right blk hbH
      exact ⟨blk, (hmem blk).mpr ⟨hbH, by omega⟩,
        TcpLayerTopRowSackNative.covered_of_off blk b1 b2 hspan hr.2⟩
  · intro blk hb
    rw [smax]
    exact TcpLayerTopRowSack.right_after_prune hUU hU'M (fun b hb' => (hmem b).mp hb')
      hok1.right blk hb
  · intro q hq hlt p l1 l2
    exact TcpLayerTopRowSack.above_after_prune hUU hkeep2 (fun b hb hl => (hmem b).mpr ⟨hb, hl⟩)
      hok1.above q hq hlt p l1 l2
  · intro blk hb h0 h1
    exact TcpLayerTopRowSack.hist_after_prune hUU hU'M hspan hinv1.apart hD2 hfate2
      (fun b hb' => (hmem b).mp hb') hok1.right hok1.hist blk hb h0 h1
  · exact TcpLayerTopRowSack.crossedSackCovered_after_prune hUU hinv1.apart hD2 hwithin2
      hfate2 (fun block h => (hmem block).mp h) hok1.crossed hok1.hist

/-! ### Whole-step reads and path -/

/-! ### `RowReads c' inc'`: one lemma per field the step can change

The fields that read only SYN-SENT / SYN-RECEIVED rows hold because the final
row is past SYN-RECEIVED (`tail`); `shift_off` from the agreement kept. Witness
for every field: rebuild/claude-scaffold-witnesses 035486b179, the
labelled groups `go_<field>` in `every_open_state_every_arrival`. -/

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec henv hack hrun hout hx hes in
/-- The log after the step: the arrival, then the burst's `cwndReduced`
reactions (`hlog`). -/
theorem go_proto : inc'.proto = inc.proto ++ [.received x] ++ proj es := by
  show proj (entries inc'.log) = proj (entries inc.log) ++ _ ++ _
  rw [hlog, TcpLayerTopDataRfc.proj_append, List.append_assoc]
  rfl

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec henv hack hrun hout hx in
/-- The arrival and its `cwndReduced` reactions send no segment: our SYNs in the log are kept. -/
theorem go_ourSyns : ourSyns inc'.proto = ourSyns inc.proto := by
  rw [go_proto x es hlog, TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _
    (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes)]
  unfold ourSyns
  rw [TcpLayerTopDataGeneralGoSameAckFields.txs_snoc_rx]

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hack hrun hx hes in
/-- The arrival and its reactions owe no new <SYN,ACK>: the peer's SYN is in the log
before them (`mem_append_synced`). -/
theorem go_owedSynAck : Reply.synAck ∈ owedReplies inc'.agreed inc'.proto →
    Reply.synAck ∈ owedReplies inc.agreed inc.proto := by
  intro hm'
  rw [go_agreed henv hout, go_proto x es hlog, List.append_assoc] at hm'
  exact TcpLayerTopRowSynUnacked.mem_append_synced _ _
    (TcpLayerTopHandshakeSynRecvEndNextResumed.peerSyn_isSome_of_synchronized _ _ henv.phase) hm'

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
/-- SND.UNA at ISS after the step was at ISS before it: the ACK stage moves SND.UNA up only
(`ack_keeps`) and keeps ISS (`ack_go_facts`), and the tail keeps the send sequence. -/
theorem go_unaIss (k : TailKeep c2 c') : c'.send.una = c'.send.iss → c.send.una = c.send.iss := by
  obtain ⟨-, -, -, -, -, -, hiss2, -, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  obtain ⟨-, -, -, -, -, -, hune, -⟩ :=
    TcpLayerTopOpenGoReads.ack_keeps (bufLaw laws) (runsLaw laws) henv hack
  intro hu
  rw [k.send, hiss2] at hu
  have h1 := henv.iss_le_una
  have h2 : c2.send.una.val = c.send.iss.val := congrArg UScalar.val hu
  apply UScalar.eq_of_val_eq
  omega

omit hrel hR hNB hDue hcs hout x hx es hlog hes in
/-- A SYN-unacknowledged state after the step (FIN-WAIT-1 or CLOSING) was FIN-WAIT-1 or CLOSING
before it: the receive tail keeps the state of a CLOSE-WAIT / CLOSING / LAST-ACK row
(`close_tail_any`) and leaves FIN-WAIT-1 only from FIN-WAIT-1 (`open_tail_synUnacked`), and the
ACK stage enters neither (`ack_go_facts`). -/
theorem go_synUnackedBefore
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    SynUnackedState c'.state → c.state = .FinWait1 ∨ c.state = .Closing := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  obtain ⟨-, -, -, -, -, -, -, -, h2st⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  intro hsu
  rcases tail_out hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes with
    ⟨hcl, hrfin⟩ | ⟨h2st', -, out⟩
  · obtain ⟨-, -, hs', -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) henv
        hcl hrfin hseg hflags.1 hflags.2.1 hflags.2.2 gv hack hrun
    rw [hs'] at hsu
    rcases h2st with e | ⟨e1, -⟩ | ⟨e1, -⟩
    · rw [e] at hsu
      rcases hsu with g | g | g
      · rcases hcl with f | f | f <;> rw [f] at g <;> cases g
      · exact Or.inl g
      · exact Or.inr g
    · exact Or.inl e1
    · exact Or.inr e1
  · have f2 := TcpLayerTopOpenGoReads.open_tail_synUnacked (bufLaw laws) (runsLaw laws) henv
      hack h2st' out hsu
    rcases h2st with e | ⟨e1, -⟩ | ⟨e1, -⟩
    · exact Or.inl (e.symm.trans f2)
    · exact Or.inl e1
    · exact Or.inr e1

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hack hrun hout x hx es hlog hes in
/-- The old row is not in TIME-WAIT (an open row). -/
theorem go_old_ntw : c.state ≠ .TimeWait := by
  rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> exact fun h => by cases h

omit hrel hR hNB hDue hcs hm henv hack hrun hout x hx es hlog hes in
/-- No keep-alive counted unanswered after the step (`reads_probes_zero`; with
the idle machinery off, keep-alives are off: the slot's idle clause). -/
theorem go_probesZero (gk : TcpLayerTopOpenGoReads.GoKeeps c c') : c'.probes_unanswered = 0#u8 :=
  TcpLayerTopOpenGoReads.reads_probes_zero gk hst.four hrec.2.1
    (fun hid => ((hRows.slot_wf at_ c hslot).idle_off_iff.mp hid).1)

omit hrel hR hNB hDue hcs hm henv hack hrun hout x hx es hlog hes in
/-- Keep-alive off: no probe unanswered (`go_probesZero`). -/
theorem go_kaOffProbes (gk : TcpLayerTopOpenGoReads.GoKeeps c c') :
    HasFourTuple c'.state → c'.keep_alive_ms = seq.FAR → c'.probes_unanswered = 0#u8 :=
  fun _ _ => go_probesZero hRows hslot hst hrec gk

omit hrel hR hNB hDue hcs hm henv hack hrun hout x hx es hlog hes in
/-- TIME-WAIT: no probe unanswered (`go_probesZero`). -/
theorem go_twProbesZero (gk : TcpLayerTopOpenGoReads.GoKeeps c c') :
    c'.state = .TimeWait → c'.probes_unanswered = 0#u8 :=
  fun _ => go_probesZero hRows hslot hst hrec gk

omit hrel hR hRows hNB hDue hslot hcs hm henv hack hrun hout x hx es hlog hes in
/-- ECN off: no ECN-Echo owed (`reads_ecnOffQuiet`: `tailEcn` sets it only with ECN on). -/
theorem go_ecnOffQuiet (gk : TcpLayerTopOpenGoReads.GoKeeps c c') :
    HasFourTuple c'.state → c'.agreed.ecn = conn.Ecn.Off → c'.ecn.ece_owed = false :=
  TcpLayerTopOpenGoReads.reads_ecnOffQuiet gk hst.four hrec.2.1

omit hrel hR hRows hNB hDue hslot hcs hm hrun hout in
/-- `ecn_may_mark`: the old row's (the agreement kept), and the log grows by the
arrival, which is no SYN, and `cwndReduced` reactions only (`cwndOnly_proj`),
which leave the sent segments and the peer's SYNs as they were. -/
theorem go_ecnMayMark (k : TailKeep c2 c') (hsyn : arv.segment.header.flags.syn = false) :
    HasFourTuple c'.state → c'.state ≠ .SynSent → EcnMayMarkReady c' →
    c'.agreed.ecn = conn.Ecn.On → TcpProtoSpec.ecnMayMark inc'.proto = true := by
  intro _ _ _ on
  obtain ⟨-, -, -, hag, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  have hns : c.state ≠ .SynSent := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> exact fun h => by cases h
  have hnr : c.state ≠ .SynReceived := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> exact fun h => by cases h
  have old : TcpProtoSpec.ecnMayMark inc.proto = true :=
    hrec.2.1.ecn_may_mark hst.four hns (ecnMayMarkReady_of_not_synRecv hnr)
      (by rw [← hag, ← k.agreed]; exact on)
  have hp := go_proto x es hlog
  have hxs : x.seg.header.flags.syn = false := by rw [hx]; exact hsyn
  have hcw := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
  rw [hp]
  unfold TcpProtoSpec.ecnMayMark
  rw [TcpLayerTopDataGeneralGoAckObs.txs_cwnd _ _ hcw,
    TcpLayerTopCloseArriveClosingGoRest.peerSyns_cwnd _ _ hcw,
    TcpLayerTopDataGeneralGoSameAckFields.txs_snoc_rx,
    TcpLayerTopDataGeneralGoSameAckFields.peerSyns_snoc_nonsyn _ _ hxs]
  unfold TcpProtoSpec.ecnMayMark at old
  exact old

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec henv hack hrun hout x hx es hlog hes in
/-- TIME-WAIT: no hand-off pending (`reads_twNoHandoff`, the final row's recovery record). -/
theorem go_twNoHandoff (hrc : RowRecovery c' inc') :
    c'.state = .TimeWait → c'.retrans.first_handoff = conn.FirstHandoff.None :=
  TcpLayerTopOpenGoReads.reads_twNoHandoff hrc

omit hrel hR hRows hNB hDue hslot hcs hm hack hrun hx hes in
/-- The challenge budget kept, the clock kept, the log appended (`reads_challengeSync`). -/
theorem go_challengeSync (gk : TcpLayerTopOpenGoReads.GoKeeps c c') :
    HasFourTuple c'.state → c'.challenge.window_ms.val ≤ c'.now.val ∧
    ∀ (rb : Usize) (key : Std.Array U8 32#usize), c'.challenge.count.val ≤
      TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) inc'.agreed
        (entries inc'.log) c'.challenge.window_ms.val :=
  TcpLayerTopOpenGoReads.reads_challengeSync gk hst.four hrec.2.1 (go_agreed henv hout) hlog

omit hrel hR hRows hNB hDue hslot hcs hm hack hrun hx in
/-- The probe mark kept, no segment sent by the step (`reads_probeSync`, `eff_received_cwnd`). -/
theorem go_probeSync (gk : TcpLayerTopOpenGoReads.GoKeeps c c') : HasFourTuple c'.state →
    (c'.retrans.probe_seen = true ↔
      ((withPrefix inc'.proto).any fun pe => match pe.2 with
        | .sent x => isEffProbe inc'.agreed pe.1 x.seg | _ => false) = true) ∧
    (c'.probe_answered = conn.Answered.Yes → c'.retrans.probe_seen = true) :=
  TcpLayerTopOpenGoReads.reads_probeSync gk hst.four hrec.2.1
    (by rw [go_agreed henv hout, go_proto x es hlog ]
        exact TcpLayerTopOpenGoReads.eff_received_cwnd
          (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes))

omit hrel hR hNB hDue hcs hout x hx es hlog hes in
/-- A FIN taken by the text stage owes its ACK (`open_tail_fin`,
`reads_finAckOwed_open`); a CLOSE-WAIT / CLOSING / LAST-ACK row keeps the old
row's (`reads_finAckOwed_close`), by `tail_out`. -/
theorem go_finAckOwed
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) : FinAckOwed c' := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  rcases tail_out hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes with ⟨hcl, hrfin⟩ | ⟨-, hrfin, out⟩
  · exact TcpLayerTopOpenGoReads.reads_finAckOwed_close (bufLaw laws) (runsLaw laws) henv hm hcl
      hrfin hseg hflags.1 hflags.2.1 hflags.2.2 gv hack hrun hrec.2.1.fin_ack_owed
  · exact TcpLayerTopOpenGoReads.reads_finAckOwed_open
      (TcpLayerTopOpenGoReads.open_tail_fin (bufLaw laws) (runsLaw laws) henv hack hrfin out)

omit hrel hR hRows hNB hDue hslot hcs hm hack hrun hout x hx es hlog hes in
/-- SND.UNA only rises past ISS, ISS and the probe mark kept (`reads_synUnseen`). -/
theorem go_synUnseen (gk : TcpLayerTopOpenGoReads.GoKeeps c c') :
    c'.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynUnackedUnseen c' :=
  TcpLayerTopOpenGoReads.reads_synUnseen gk hst.four
    (go_old_ntw henv  ) hrec.2.1 henv.iss_le_una

omit hrel hR hRows hNB hDue hslot hcs hm hack hrun hx hes in
/-- The old log's owed head, appended past the peer's SYN (`reads_synackHead`). -/
theorem go_synackHead :
    HasFourTuple c'.state → c'.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynAckOwedHead inc' :=
  TcpLayerTopOpenGoReads.reads_synackHead hst.four (go_old_ntw henv  ) hrec.2.1
    (go_agreed henv hout) (es := [.received x] ++ proj es)
    (by rw [go_proto x es hlog , List.append_assoc])
    (TcpLayerTopHandshakeSynRecvEndNextResumed.peerSyn_isSome_of_synchronized _ _ henv.phase)

omit hrel hR hNB hDue hcs hout x hx es hlog hes in
/-- CLOSING with SND.UNA = ISS: the old row was CLOSING (its `ClosingNoText`) or
FIN-WAIT-1 at SND.UNA = ISS (`syn_unacked_no_text`); the buffer is kept
(`reads_closingNoText`, `close_tail_buffer`, `open_tail_buffer`, by `tail_out`). -/
theorem go_closingNoText
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) (k : TailKeep c2 c') :
    ClosingNoText c' := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  obtain ⟨-, -, -, -, -, -, -, -, h2st⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  rcases tail_out hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes with ⟨hcl, hrfin⟩ | ⟨h2st', -, out⟩
  · obtain ⟨hbuf, hsend, hcs'⟩ := TcpLayerTopOpenGoReads.close_tail_buffer (bufLaw laws)
      (runsLaw laws) henv hcl hrfin hseg hflags.1 hflags.2.1 hflags.2.2 gv hack hrun
    exact TcpLayerTopOpenGoReads.reads_closingNoText (bufLaw laws) (runsLaw laws) henv hm hack
      hbuf hsend hcs' hrec.2.1.closing_no_text
  · obtain ⟨hbuf, hfw⟩ := TcpLayerTopOpenGoReads.open_tail_buffer (bufLaw laws) (runsLaw laws)
      henv hack h2st' out
    refine TcpLayerTopOpenGoReads.reads_closingNoText (bufLaw laws) (runsLaw laws) henv hm hack
      hbuf k.send (fun cl => Or.inl ?_) hrec.2.1.closing_no_text
    have e2 := hfw cl
    rcases h2st with e | ⟨-, e⟩ | ⟨-, e⟩
    · rw [← e]; exact e2
    · rw [e] at e2; cases e2
    · rw [e] at e2; cases e2

omit hrel hR hNB hDue hcs hx hes in
/-- SYN-unacknowledged FIN-WAIT-1 / CLOSING rows owe the <SYN,ACK> with an ACK
owed: such a row was FIN-WAIT-1 or CLOSING before the step with SND.UNA = ISS
(the ACK stage moves SND.UNA up only; `open_tail_synUnacked`, `close_tail_any`),
the arrival and its reactions owe no new <SYN,ACK> after the peer's SYN
(`mem_append_synced`), SND.MAX and ISS are kept (`ack_go_facts`, the tail keeps
`send`), and an owed ACK stays owed (`ack_ackOwed`, `open_tail_ackOwed`,
`close_tail_any`). -/
theorem go_synackAck
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) (k : TailKeep c2 c') :
    SynAckAckOwed c' inc' := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  obtain ⟨-, -, -, -, -, -, hiss2, hmax2, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  -- The owed ACK across the receive tail.
  have tailAck : c2.ack_owed = true → c'.ack_owed = true := by
    rcases tail_out hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes with ⟨hcl, hrfin⟩ | ⟨-, -, out⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, howed, -⟩ :=
        TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) henv
          hcl hrfin hseg hflags.1 hflags.2.1 hflags.2.2 gv hack hrun
      exact howed
    · exact TcpLayerTopOpenGoReads.open_tail_ackOwed (bufLaw laws) (runsLaw laws) henv hack out
  intro hsu hu hm'
  have hc := go_synUnackedBefore hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact
    hbytes hsu
  rcases hrec.2.1.synack_ack (hc.elim (fun e => Or.inr (Or.inl e)) (fun e => Or.inr (Or.inr e)))
      (go_unaIss henv hack k hu) (go_owedSynAck henv hout x es hlog hm') with h | h
  · exact Or.inl (by rw [k.send, hmax2, hiss2]; exact h)
  · exact Or.inr (tailAck
      ((TcpLayerTopOpenGoReads.ack_ackOwed (bufLaw laws) (runsLaw laws) henv hack hc).trans h))

omit hrel hR hRows hNB hDue hslot hst hcs hm hrun x hx es hlog hes in
/-- The retransmission timer armed with data outstanding: the ACK stage arms or
keeps it (`ack_rtoArmed`), the tail keeps it outside TIME-WAIT (`tail`); a
TIME-WAIT row has nothing outstanding (`tw_una_max` of the final row). -/
theorem go_rtoArmed (k : TailKeep c2 c') (four2 : HasFourTuple c2.state)
    (htmr : c'.state ≠ .TimeWait →
      c'.timers.retransmit = c2.timers.retransmit ∧ c2.state ≠ .TimeWait)
    (gk : TcpLayerTopOpenGoReads.GoKeeps c c') : RtoArmed c' := by
  intro _ hold lt
  by_cases tw : c'.state = .TimeWait
  · obtain ⟨l', nm', hm'⟩ := go_matched hout
    have hum := hm'.tw_una_max tw
    rw [hum] at lt
    exact absurd lt (Nat.lt_irrefl _)
  · obtain ⟨rt, h2tw⟩ := htmr tw
    have r2 := TcpLayerTopOpenGoReads.ack_rtoArmed (bufLaw laws) (runsLaw laws) henv hack h2tw
      hrec.2.1.rto_armed
    obtain ⟨-, -, hnow2, -⟩ := TcpLayerTopOpenGoReads.ack_keeps (bufLaw laws) (runsLaw laws) henv hack
    exact TcpLayerTopRowReads.rtoDisj_of_same rt (congrArg (·.rto) k.rtt)
      (Nat.le_of_eq (by rw [gk.now, hnow2]))
      (r2 four2 (by rw [← k.hold]; exact hold) (by rw [← k.send]; exact lt))

omit hrel hR hNB hDue hcs hout in
/-- A FIN-WAIT-1 row at SND.UNA = ISS after the step was one before it: the
receive tail leaves FIN-WAIT-1 only from FIN-WAIT-1 (`open_tail_synUnacked`;
`close_tail_any` keeps the state of a CLOSE-WAIT / CLOSING / LAST-ACK row) and
the ACK stage enters it from nothing else (`ack_go_facts`); SND.UNA only rises
past ISS (`ack_keeps`), so the ACK did not acknowledge our SYN and SND.NXT is
kept (`arrive_ack_with_sync_total_spec`). That ACK keeps SMSS, the recovery
flag and the previous loss window's end and does not raise cwnd
(`fw1_iss_dup_cong`, SND.MAX <= ISS + 2 by `fw1_iss_max_le`); the tail keeps
the congestion and cold send state and the agreement (`TailKeep`); the log
grows by the arrival, no SYN, and `cwndReduced` reactions, which add no SYN
sent or received (`synLost_snoc_received`, `ourSyns_cwnd`). -/
theorem go_fw1SynCong
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) (k : TailKeep c2 c') :
    Fw1SynCong c' inc' := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  obtain ⟨-, -, -, hag, -, -, hiss2, -, h2st⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  obtain ⟨-, -, -, -, -, -, hune, -⟩ :=
    TcpLayerTopOpenGoReads.ack_keeps (bufLaw laws) (runsLaw laws) henv hack
  intro hfw' hu'
  -- the row before the step: FIN-WAIT-1 or CLOSING at SND.UNA = ISS
  have hc2 : c2.state = .FinWait1 ∨ c2.state = .Closing := by
    rcases tail_out hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes with ⟨hcl, hrfin⟩ | ⟨h2st', -, out⟩
    · obtain ⟨-, -, hs', -⟩ :=
        TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) henv
          hcl hrfin hseg hflags.1 hflags.2.1 hflags.2.2 gv hack hrun
      rw [← hs']
      exact hfw'
    · exact Or.inl (TcpLayerTopOpenGoReads.open_tail_synUnacked (bufLaw laws) (runsLaw laws) henv
        hack h2st' out (Or.inr hfw'))
  have hcfw : c.state = .FinWait1 ∨ c.state = .Closing := by
    rcases h2st with e | ⟨-, e⟩ | ⟨-, e⟩
    · rw [← e]; exact hc2
    · rw [e] at hc2; rcases hc2 with h | h <;> cases h
    · rw [e] at hc2; rcases hc2 with h | h <;> cases h
  have hu2i : c2.send.una = c.send.iss := by
    have h := hu'
    rw [k.send, hiss2] at h
    exact h
  have hu0 : c.send.una = c.send.iss := by
    have h1 := henv.iss_le_una
    have h2 : c2.send.una.val = c.send.iss.val := congrArg UScalar.val hu2i
    apply UScalar.eq_of_val_eq
    omega
  have hu2 : c2.send.una = c.send.una := hu2i.trans hu0.symm
  -- the ACK: in range (the step goes on), not past SND.UNA
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := henv.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout', hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws)
      c sg sack sack_len henv.state henv.cold henv.send_buf henv.sacked henv.iss_lo
      (by have := henv.iss_le_una; have := henv.una_le_max; have := henv.max_lim; omega)
      henv.iss_le_una henv.una_le_max (le_of_lt henv.max_lim)
      (by have := henv.una_le_max; have := henv.max_lim; omega) henv.next_lim henv.send_shift
      henv.cong henv.rtt_valid henv.rtt_bounded hflight
  rw [hack] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  rw [← hs1] at hout'
  rw [← hs2] at hin
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hr
    have hoor : ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val := by
      omega
    exact absurd (hout' hoor).1 (by intro h; cases h)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hunaEq, -, hnextEq, -⟩ := hin hrange
  have hnadv : ¬ c.send.una.val < ack.val := by
    intro hlt
    simp only [hlt, ↓reduceIte] at hunaEq
    have h := congrArg UScalar.val (hunaEq.symm.trans hu2)
    omega
  have hnext2 : c2.send.next = c.send.next := by
    rw [hnextEq]
    simp only [hnadv, ↓reduceIte]
  -- the congestion state the ACK leaves
  have hmaxle : c.send.max.val ≤ c.send.iss.val + 2 := by
    rcases hcfw with e | e
    · exact TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hm e hu0
    · exact TcpLayerTopHandshakeSynRecvGoCong.iss_max_le_of_no_text hRows hslot hst.four
        (hrec.2.1.closing_no_text e hu0) hu0
  obtain ⟨cmss, crec, ccwnd, cprev, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_dup_cong (runsLaw laws) hack hcfw hu0 henv.sacked
      henv.cong henv.max_lim henv.una_le_max hmaxle hlift hrange.1 (Nat.le_of_not_lt hnadv)
  obtain ⟨h0, hl⟩ := hrec.2.1.fw1_syn_cong hcfw hu0
  have hcg : c'.congestion = c2.congestion := k.cong
  have hmss' : c'.congestion.mss = c.congestion.mss := by rw [hcg]; exact cmss
  have hsm' : c'.agreed.send_mss = c.agreed.send_mss := by rw [k.agreed, hag]
  -- the log: the arrival (no SYN) and `cwndReduced` reactions
  have hcw := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
  have hp := go_proto x es hlog
  have hxs : x.seg.header.flags.syn = false := by rw [hx]; exact hflags.2.1
  have hours := go_ourSyns x es hlog hes
  have hlost : synLost inc'.proto = synLost inc.proto := by
    rw [hp, synLost_congr (TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hcw)
      (TcpLayerTopDataGeneralGoAckObs.rxs_cwnd _ _ hcw)]
    exact synLost_snoc_received _ _ (by rw [hxs, Bool.and_false])
  have hnext' : c'.send.next = c.send.next := by rw [k.send]; exact hnext2
  have hiss' : c'.send.iss = c.send.iss := by rw [k.send]; exact hiss2
  refine ⟨⟨by rw [hmss', hsm']; exact h0.mss_eq, by rw [hcg, crec]; exact h0.not_fast,
    by rw [k.cold, cprev]; exact h0.prev_loss_zero, ?_⟩, fun l => ?_⟩
  · rw [hmss', hcg]
    exact Nat.le_trans ccwnd h0.iw_cap
  · rw [hlost, hours, hnext', hiss'] at l
    rw [hmss', hcg]
    exact Nat.le_trans ccwnd (hl l)

omit hrel hR hNB hDue hcs hout x hx es hlog hes in
/-- CLOSE-WAIT only by `arrive_fin` (sets `recv.fin`); FIN-WAIT-1 left on the
peer's FIN (`close_tail_recvFinState`, `open_tail_fin`, by `tail_out`). -/
theorem go_recvFinState
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) : RecvFinState c' := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  rcases tail_out hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes with ⟨hcl, hrfin⟩ | ⟨h2st', hrfin, out⟩
  · exact TcpLayerTopOpenGoReads.close_tail_recvFinState (bufLaw laws) (runsLaw laws) henv hcl
      hrfin hseg hflags.1 hflags.2.1 hflags.2.2 gv hack hrun
  · exact TcpLayerTopOpenGoReads.reads_recvFinState_open h2st'
      (TcpLayerTopOpenGoReads.open_tail_fin (bufLaw laws) (runsLaw laws) henv hack hrfin out)

omit hrel hR hRows hNB hDue hslot hcs hm hrun hout x hx es hlog hes in
/-- `shift_off`: the agreement is the old row's (`ack_go_facts`, `TailKeep`),
and the old row is past SYN-SENT. -/
theorem go_shiftOff (k : TailKeep c2 c') : ShiftOff c' := by
  obtain ⟨-, -, -, hag, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  have hns : c.state ≠ .SynSent := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> exact fun h => by cases h
  intro _ _ off
  have ha : c'.agreed = c.agreed := k.agreed.trans hag
  rw [ha] at off ⊢
  exact hrec.2.1.shift_off hst.four hns off

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- **Native; RowReads clause `fast_una_le` (candidate 33c5749f0d).** In fast
recovery after the ACK stage SND.UNA is at or below `recover`: a row already in fast recovery
keeps `recover` and leaves it on a full ACK (`advance_una_inner_fast`, `FullAck`; partial ACKs
stay at or below `recover`), a non-advancing ACK keeps SND.UNA and `recover`
(`hrec.2.1.fast_una_le`), and an entry (third duplicate or SACK loss) sets `recover` =
SND.MAX - 1 >= SND.UNA. Witness: rebuild/claude-fast-una-le 33c5749f0d
fast_recovery_keeps_snd_una_at_or_below_recover. -/
theorem ack_fastUnaLe (fast : c2.congestion.recovery = .Fast) :
    c2.send.una.val ≤ c2.congestion.recover.val := by
  obtain ⟨ack, -, -, -, r, stage, -, una, -, cong, -⟩ :=
    ack_stage henv hack
  by_cases adv : c.send.una.val < ack.val
  · have una2 : c2.send.una = ack := by rw [una, ite_eq_left adv]
    rcases TcpLayerTopCloseArriveAckSyncSpec.AckSackStage.advancing_recovery _ _ _ _ stage adv with
      kept | ⟨-, lt, -, bound⟩
    · have k2 : c2.congestion.recover = c.congestion.recover := by rw [cong]; exact kept
      rw [k2]
      exact (ack_fast_partial hR hRows hslot hst hcs hm hrec henv hack (by rw [una2]; exact adv) k2 fast).2
    · rw [una2, cong]
      omega
  · have una2 : c2.send.una = c.send.una := by rw [una, ite_eq_right adv]
    have positive : 0 < c.send.una.val := by
      have cycle := henv.iss_lo
      have ordered := henv.iss_le_una
      have limit : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
      omega
    rcases TcpLayerTopCloseArriveAckSyncSpec.AckSackStage.nonadvancing_recovery
        _ _ _ _ stage adv positive with
      ⟨dup, -, point⟩ | ⟨-, ⟨rk, rv⟩ | ⟨-, -, -, lt, -, point⟩⟩
    · have source := dup.1
      simp only [TcpLayerTopCloseArriveAckSyncSpec.duplicateAckTest, Bool.and_eq_true,
        decide_eq_true_eq] at source
      have flight : c.send.una.val < c.send.max.val := source.1.2
      rw [una2, cong]
      omega
    · have cf : c.congestion.recovery = .Fast := by rw [← rv, ← cong]; exact fast
      rw [una2, cong, rk]
      exact hrec.2.1.fast_una_le hst.four cf
    · rw [una2, cong]
      omega

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- `fast_una_le` of the final row: the tail keeps SND.UNA and the congestion state. -/
theorem go_fastUnaLe (k : TailKeep c2 c') : FastUnaLe c' := by
  intro _ fast
  have f2 : c2.congestion.recovery = .Fast := by rw [← k.cong]; exact fast
  rw [k.send, k.cong]
  exact ack_fastUnaLe hR hRows hslot hst hcs hm hrec henv hack f2

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- **Native; RowReads clause `fast_recover_lt_ru`.** With ECN on, in fast recovery after the
ACK stage `recover` is below `reduced_until`. An entry (third duplicate, `duplicate_ecn`; SACK
loss, `sackEntryEcn`) sets `recover` = SND.MAX - 1 and `reduced_until` = SND.MAX. A row
already in fast recovery keeps `recover` (`ack_fast_partial`; a non-entry duplicate keeps the
recovery state) and its ECN state: `handle_ece` does not cut, as SND.UNA <= `recover` <
`reduced_until` (`fast_una_le`, `fast_recover_lt_ru`) is its guard (`handle_ece_rfc`), and a
duplicate outside `DupFirstGuard` (which excludes fast recovery) keeps the ECN state. Witness:
falsify_rest.rs rwg_fast_recover_lt_reduced_until. -/
theorem ack_fastRecoverLtRu (on : c.agreed.ecn = .On) (fast : c2.congestion.recovery = .Fast) :
    c2.congestion.recover.val < c2.ecn.reduced_until.val := by
  obtain ⟨ack, -, -, -, r, stage, -, una, smax, cong, ecn2⟩ := ack_stage henv hack
  obtain ⟨prepared, acked, selected, frame, pu, pm, advance, dup, -, outcome, ackedUna, ackedMax,
    rcong, sameEntry, ⟨pre, preEcn, preUna, preMax, preFin, preRun⟩, advEcn, dupRun, ackedAg,
    recn, -⟩ := stage
  have ru2 : c2.ecn.reduced_until = selected.ecn.reduced_until := by rw [ecn2, recn]
  have cg2 : c2.congestion = selected.congestion := cong.trans rcong
  -- In fast recovery the ECN-Echo step keeps `reduced_until`: its guard holds.
  have prepRu (cf : c.congestion.recovery = .Fast) :
      prepared.ecn.reduced_until = c.ecn.reduced_until := by
    have hle := hrec.2.1.fast_una_le hst.four cf
    have hlt := hrec.2.1.fast_recover_lt_ru hst.four on cf
    have guard : pre.incarnation.send.una.val < pre.incarnation.ecn.reduced_until.val := by
      show pre.send.una.val < pre.ecn.reduced_until.val
      rw [preUna, preEcn]; omega
    split at preRun <;> split at preRun <;>
      first
      | (rw [← TcpLayerArrive.ok_inj preRun, preEcn])
      | (have same := (TcpLayerSackEcn.handle_ece_rfc _ _ _ _ pre prepared preRun).1 (Or.inl guard)
         rw [same, preEcn])
  -- A row in fast recovery before the ACK, with `recover` and the ECN state kept.
  have kept (cf : c.congestion.recovery = .Fast)
      (rk : c2.congestion.recover = c.congestion.recover)
      (ek : c2.ecn.reduced_until = prepared.ecn.reduced_until) :
      c2.congestion.recover.val < c2.ecn.reduced_until.val := by
    rw [rk, ek, prepRu cf]
    exact hrec.2.1.fast_recover_lt_ru hst.four on cf
  rcases outcome with same | ⟨-, -, -, -, -, -, -, -, -, -, point, secn⟩
  · subst same
    by_cases adv : c.send.una.val < ack.val
    · have una2 : c2.send.una = ack := by simp only [una, adv, ↓reduceIte]
      have k2 : c2.congestion.recover = c.congestion.recover := by
        rw [cg2]; exact (advance adv).2.1
      have cf := (ack_fast_partial hR hRows hslot hst hcs hm hrec henv hack
        (by rw [una2]; exact adv) k2 fast).1
      exact kept cf k2 (by rw [ru2, advEcn adv])
    · have hn := dupRun adv
      have prepFast (rr : selected.congestion.recovery = prepared.congestion.recovery) :
          c.congestion.recovery = .Fast := by
        rw [← frame.2.2.1, ← rr, ← cg2]; exact fast
      by_cases dt : TcpLayerTopCloseArriveAckSyncSpec.duplicateAckTest prepared sg ack = true
      · obtain ⟨ns, drun, _⟩ := hn.1 dt
        have hmss : prepared.congestion.mss.val ≤ 65535 := by rw [frame.1]; exact henv.cong.1
        obtain ⟨-, -, -, -, dag, nog, yesg⟩ :=
          TcpLayerTopDataGeneralGoSameAckFields.duplicate_ecn hmss drun
        by_cases entry : TcpLayerTopCloseArriveAckSyncSpec.DuplicateAckEntry prepared sg ack
        · obtain ⟨hw, hwin, g⟩ := entry.2
          have pon : prepared.agreed.ecn = .On := by rw [← dag, ackedAg]; exact on
          have hru := ((yesg hw hwin g).1 pon).2
          obtain ⟨dupOut, -⟩ := dup adv
          have rec' := (dupOut.2.2.2.1 dt entry.2).2.2.2.2.2.1
          have src := dt
          simp only [TcpLayerTopCloseArriveAckSyncSpec.duplicateAckTest, Bool.and_eq_true,
            decide_eq_true_eq] at src
          have flight : prepared.send.una.val < prepared.send.max.val := src.1.2
          rw [ru2, hru, cg2]
          omega
        · obtain ⟨rk, rr⟩ := (dup adv).2 entry
          have cf := prepFast rr
          have ng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard prepared.congestion
              prepared.send.una := fun g => g.1 (by rw [frame.2.2.1]; exact cf)
          exact kept cf (by rw [cg2, rk]; exact frame.2.1) (by rw [ru2, nog (fun _ _ => ng)])
      · have e := hn.2 dt
        have cf := prepFast (by rw [e])
        exact kept cf (by rw [cg2, e]; exact frame.2.1) (by rw [ru2, e])
  · have hon : acked.agreed.ecn = .On := by rw [ackedAg]; exact on
    rw [hon] at secn
    rw [ru2, secn, cg2]
    show selected.congestion.recover.val < acked.send.max.val
    omega

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- `fast_recover_lt_ru` of the final row: the tail keeps the agreement, the congestion
state and `reduced_until`. -/
theorem go_fastRecoverLtRu (k : TailKeep c2 c')
    (kru : c'.ecn.reduced_until = c2.ecn.reduced_until) : FastRecoverLtRu c' := by
  intro _ on fast
  obtain ⟨-, -, -, hag, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  have on0 : c.agreed.ecn = .On := by rw [← hag, ← k.agreed]; exact on
  have f2 : c2.congestion.recovery = .Fast := by rw [← k.cong]; exact fast
  rw [k.cong, kru]
  exact ack_fastRecoverLtRu hR hRows hslot hst hcs hm hrec henv hack on0 f2

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- **The ACK stage keeps cwnd and ssthresh within the largest window** (`RowReads.cwnd_le_largest`),
over every branch of `arrive_ack_with`. An ACK of new data: in fast recovery a full ACK sets cwnd to
ssthresh, which it does not raise (`FullAck`), and a partial one keeps ssthresh and grows cwnd at most
to the largest window, or to SMSS without SACK (`PartialAck`); outside it the ECN-Echo path only
lowers (`EceAckFrame`), and `open_ack` and CUBIC's new ACK cap their growth
(`open_ack_le_largest`, `cubic_new_ack_bounds`). A duplicate: the third one enters fast
recovery with ssthresh at most `lossThresholdFor` of the flight and cwnd at most three SMSS above
it (`AckDuplicateOutcome`); the others keep ssthresh and inflate cwnd only up to the largest window
(`DupQuiet`). The SACK loss entry after either sets ssthresh to at most `lossThresholdFor` of the
flight and cwnd to at most ssthresh (`SackEntryCong`). The flight is at most SND.MAX − SND.UNA ≤
1073741826 (`OpenEnv.flight_le`) and SMSS at most 65535 (`CongestionWf`), so every loss value stays
below 1073725440 (`lossThresholdFor_le`). -/
theorem ack_cwndLe
    (old : c.congestion.cwnd.val ≤ 1073725440 ∧ c.congestion.ssthresh.val ≤ 1073725440) :
    c2.congestion.cwnd.val ≤ 1073725440 ∧ c2.congestion.ssthresh.val ≤ 1073725440 := by
  have mss : c.congestion.mss.val ≤ 65535 := henv.cong.1
  have flight := henv.flight_le
  -- the SACK loss entry, after either kind of ACK
  have entryLe : ∀ (b : conn.Conn Bf Rn) (sk : assemble.Runs Rn) (n : congestion.Congestion),
      b.send.max.val - b.send.una.val ≤ c.send.max.val - c.send.una.val →
      b.congestion.mss = c.congestion.mss →
      TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
        (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst) b sk n →
      n.cwnd.val ≤ 1073725440 ∧ n.ssthresh.val ≤ 1073725440 := by
    intro b sk n fl bm e
    obtain ⟨-, -, -, -, -, -, -, ss, cw, -⟩ := e
    have bound := Nat.le_trans ss (lossThresholdFor_le _ _ _ (by omega) (by rw [bm]; exact mss))
    exact ⟨by omega, by omega⟩
  obtain ⟨ack, lifted, -, hle, r, stage, -, una, -, cong, -⟩ :=
    ack_stage henv hack
  have unaLimit : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have nsr : c.state ≠ .SynReceived := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  have ntw : c.state ≠ .TimeWait := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  by_cases advA : c.send.una.val < ack.val
  · by_cases cf : c.congestion.recovery = .Fast
    · have acked : c.send.iss.val < c.send.una.val := by
        refine Nat.lt_of_le_of_ne henv.iss_le_una fun e => ?_
        have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq e.symm
        rcases (hRows.syn_una_iss_sync at_ c hslot hst.four).2 same with e | e | e | e
        · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
        · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
        · exact (hrec.2.1.fw1_syn_cong (Or.inl e) same).1.not_fast cf
        · exact closing_iss_not_fast hrec e same cf
      have saved := TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs hm hst.four
        (fast_established hRows hslot hst hm hrec henv cf) cf
      have hsum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
        have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
        have := henv.max_lim
        omega
      obtain ⟨_, before, after, part, full, -, bu, bm, -, -, tail, branch, -⟩ :=
        TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_fast_cases (runsLaw laws) henv.sacked
          unaLimit henv.cong nsr ntw acked hack lifted advA hle cf henv.cold hsum
      have bmss : before.congestion.mss = c.congestion.mss := by
        by_cases over : c.congestion.recover.val < ack.val
        · exact (full over).2.2.1
        · exact (part (Nat.le_of_not_lt over)).2.2.1
      have ble : before.congestion.cwnd.val ≤ 1073725440 ∧
          before.congestion.ssthresh.val ≤ 1073725440 := by
        by_cases over : c.congestion.recover.val < ack.val
        · obtain ⟨-, -, -, -, -, cw, ss, -⟩ := full over
          have cw' := congrArg UScalar.val cw
          exact ⟨by omega, by omega⟩
        · obtain ⟨-, -, -, -, -, ss, -, -, -, -, cw⟩ := part (Nat.le_of_not_lt over)
          exact ⟨by omega, by omega⟩
      rw [tail.1]
      rcases branch with same | ⟨-, entered⟩
      · rw [same]; exact ble
      · exact entryLe before _ after.congestion (by rw [bu, bm]; omega) bmss entered
    · by_cases echo : c.agreed.ecn = .On ∧ (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = true
      · obtain ⟨ce, before, after, frame, -, -, bcong, -, bu, bm, -, -, tail, branch, -⟩ :=
          TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_ece (runsLaw laws) henv.sacked
            unaLimit henv.cong nsr ntw henv.next_lim henv.send_shift hack lifted advA hle cf
            echo.1 echo.2
        obtain ⟨fm, -, -, -, fcw, fss, -⟩ := frame
        have bmss : before.congestion.mss = c.congestion.mss := by rw [bcong]; exact fm
        have ble : before.congestion.cwnd.val ≤ 1073725440 ∧
            before.congestion.ssthresh.val ≤ 1073725440 := by
          rw [bcong]
          exact ⟨by show ce.cwnd.val ≤ _; omega, by show ce.ssthresh.val ≤ _; omega⟩
        rw [tail.1]
        rcases branch with same | ⟨-, entered⟩
        · rw [same]; exact ble
        · exact entryLe before _ after.congestion (by rw [bu, bm]; omega) bmss entered
      · have noEcho : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = false := by
          cases enabled : c.agreed.ecn
          · exact Or.inl rfl
          · cases ece : (TcpProtoSpec.Flags.ofNat sg.flags.val).ece
            · exact Or.inr rfl
            · exact (echo ⟨enabled, ece⟩).elim
        obtain ⟨bytes, cg, before, after, step, bcong, -, -, bu, bm, -, -, tail, branch, -, cubic, -⟩ :=
          TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_cc (runsLaw laws) henv.sacked
            unaLimit henv.cong.1 nsr ntw henv.next_lim henv.send_shift hack lifted advA hle cf
            noEcho henv.cold
        have cgLe : cg.cwnd.val ≤ 1073725440 ∧ cg.ssthresh = c.congestion.ssthresh ∧
            cg.mss = c.congestion.mss := by
          rcases step with h | ⟨alg, sh⟩
          · obtain ⟨c1, h1, m1, -, -, s1, -, -⟩ :=
              TcpLayerTopCloseArriveCcSpec.open_ack_total_spec c.congestion bytes c.send.una c.send.max
            rw [h] at h1
            obtain rfl := TcpLayerArrive.ok_inj h1
            exact ⟨open_ack_le_largest h old.1, s1, m1⟩
          · obtain ⟨-, _, _, _, _, run⟩ := cubic alg
            have e := congrArg congestion.Congestion.ssthresh sh.1
            exact ⟨(cubic_new_ack_bounds run cf old.1).2, e, sh.mss⟩
        have bmss : before.congestion.mss = c.congestion.mss := by rw [bcong]; exact cgLe.2.2
        have ble : before.congestion.cwnd.val ≤ 1073725440 ∧
            before.congestion.ssthresh.val ≤ 1073725440 := by
          rw [bcong, cgLe.2.1]
          exact ⟨cgLe.1, old.2⟩
        rw [tail.1]
        rcases branch with same | ⟨-, entered⟩
        · rw [same]; exact ble
        · exact entryLe before _ after.congestion (by rw [bu, bm]; omega) bmss entered
  · have nadv : ack.val ≤ c.send.una.val := Nat.le_of_not_lt advA
    by_cases entry : TcpLayerTopCloseArriveAckSyncSpec.DuplicateAckEntry c sg ack
    · -- the third duplicate: fast recovery entered, so the SACK check keeps the row
      obtain ⟨prepared, acked, selected, frame, pu, pm, -, dup, -, outcome, -, -, rcong, same, -⟩ :=
        stage
      obtain ⟨dupOut, -⟩ := dup advA
      obtain ⟨source, guard⟩ := same.mpr entry
      obtain ⟨-, -, -, fresh, -⟩ := dupOut
      obtain ⟨-, -, -, -, fast, -, -, ss, cw, -⟩ := fresh source guard
      have sel : selected = acked := by
        rcases outcome with s | ⟨-, -, -, idle, -⟩
        · exact s
        · rw [fast] at idle; cases idle
      have pmss : prepared.congestion.mss.val ≤ 65535 := by rw [frame.1]; exact mss
      have bound := Nat.le_trans ss (lossThresholdFor_le _ _ _ (by rw [pu, pm]; omega) pmss)
      rw [cong, rcong, sel]
      exact ⟨by omega, by omega⟩
    · obtain ⟨cg, c3, frame, -, dupq, nodup, branch, -⟩ :=
        TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) henv.sacked unaLimit
          henv.cong henv.cold (Nat.le_trans henv.iss_lo henv.iss_le_una)
          (Nat.le_of_lt henv.max_lim) henv.state hack lifted nadv
      have c3Le : c3.cwnd.val ≤ 1073725440 ∧ c3.ssthresh.val ≤ 1073725440 ∧
          c3.mss = c.congestion.mss := by
        have fr := frame
        obtain ⟨fm, -, -, -, fcw, fss, -⟩ := fr
        by_cases D : ack = c.send.una ∧ c.send.iss.val < c.send.una.val ∧
            (sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
              c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
              c.last_rx_ack_window = sg.window)
        · obtain ⟨heq, -, -, -, cap⟩ := dupq D.1 D.2.1 D.2.2 (fun g => entry
            (dupEntry_of_guard frame D.1 D.2.1 D.2.2.1 D.2.2.2.1 D.2.2.2.2.1 D.2.2.2.2.2.1
              D.2.2.2.2.2.2 g))
          have hs := congrArg (fun z : congestion.Congestion => z.ssthresh.val) heq
          have hm := congrArg congestion.Congestion.mss heq
          dsimp only at hs hm
          exact ⟨by omega, by omega, hm.trans fm⟩
        · obtain ⟨heq, cw⟩ := nodup (fun ha ac tests => D ⟨ha, ac, tests⟩)
          have hs := congrArg (fun z : congestion.Congestion => z.ssthresh.val) heq
          have hm := congrArg congestion.Congestion.mss heq
          dsimp only at hs hm
          exact ⟨by omega, by omega, hm.trans fm⟩
      rcases branch with ⟨same, -⟩ | ⟨r3, -, pre, entered, -⟩
      · rw [same]; exact ⟨c3Le.1, c3Le.2.1⟩
      · exact entryLe r3 _ c2.congestion (Nat.le_of_eq (by rw [pre.1, pre.2.1]))
          (by rw [pre.2.2.2.1]; exact c3Le.2.2) entered

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- `cwnd_le_largest` of the final row: the tail keeps the congestion state (`TailKeep`). -/
theorem go_cwndLe (k : TailKeep c2 c') : CwndLeLargest c' := by
  intro _
  rw [k.cong]
  exact ack_cwndLe hR hRows hslot hst hcs hm hrec henv hack (hrec.2.1.cwnd_le_largest hst.four)

omit hrel hR hRows hNB hDue hslot hcs hm hrun hout x hx es hlog hes in
/-- An advancing ACK outside fast recovery keeps both congestion floors. -/
theorem ack_advance_open_floor {ack : U64}
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (adv : c.send.una.val < ack.val) (within : ack.val ≤ c.send.max.val)
    (openPhase : c.congestion.recovery ≠ .Fast) :
    c2.congestion.mss.val ≤ c2.congestion.ssthresh.val ∧
      c2.congestion.mss.val ≤ c2.congestion.cwnd.val := by
  have unaLimit : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have nsr : c.state ≠ .SynReceived := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  have ntw : c.state ≠ .TimeWait := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  obtain ⟨oldThreshold, oldWindow, -⟩ := hrec.2.1.cwnd_floor hst.four
  have oldWindow := oldWindow (Or.inl openPhase)
  have maxWindow := (hrec.2.1.cwnd_le_largest hst.four).1
  have finish (before after : conn.Conn Bf Rn) (ece : Bool)
      (kept : c2.congestion = after.congestion)
      (outcome : after = before ∨
        (arrive.Conn.enter_sack_recovery mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst before ece true = ok after ∧
          TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
            (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst) before before.sacked after.congestion))
      (mss : before.congestion.mss = c.congestion.mss)
      (threshold : before.congestion.mss.val ≤ before.congestion.ssthresh.val)
      (window : before.congestion.mss.val ≤ before.congestion.cwnd.val) :
      c2.congestion.mss.val ≤ c2.congestion.ssthresh.val ∧
        c2.congestion.mss.val ≤ c2.congestion.cwnd.val := by
    rw [kept]
    rcases outcome with same | ⟨entered, _⟩
    · rw [same]; exact ⟨threshold, window⟩
    · have mssLimit : before.congestion.mss.val ≤ 65535 := by rw [mss]; exact henv.cong.1
      obtain ⟨threshold, windowAfter⟩ :=
        TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_floor mssLimit entered threshold
      exact ⟨threshold, windowAfter window⟩
  by_cases echo : c.agreed.ecn = .On ∧ (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = true
  · obtain ⟨_, before, after, frame, -, -, beforeCong, -, -, -, -, -, tail, outcome, _, _, _, floor⟩ :=
      TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_ece (runsLaw laws) henv.sacked
        unaLimit henv.cong nsr ntw henv.next_lim henv.send_shift hack lifted adv within openPhase
        echo.1 echo.2
    obtain ⟨window, threshold⟩ := floor oldWindow oldThreshold
    exact finish before after true tail.1 outcome (by rw [beforeCong]; exact frame.1)
      (by rw [beforeCong]; exact threshold) (by rw [beforeCong]; exact window)
  have noEcho : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = false := by
    cases enabled : c.agreed.ecn
    · exact Or.inl rfl
    · cases ece : (TcpProtoSpec.Flags.ofNat sg.flags.val).ece
      · exact Or.inr rfl
      · exact (echo ⟨enabled, ece⟩).elim
  obtain ⟨_, cg, before, after, step, beforeCong, -, -, -, -, -, -, tail, outcome, -, cubic, -⟩ :=
    TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_cc (runsLaw laws) henv.sacked
      unaLimit henv.cong.1 nsr ntw henv.next_lim henv.send_shift hack lifted adv within openPhase
      noEcho henv.cold
  have grow : c.congestion.cwnd.val ≤ cg.cwnd.val ∧
      cg.ssthresh = c.congestion.ssthresh ∧ cg.mss = c.congestion.mss := by
    rcases step with reno | ⟨algorithm, shape⟩
    · obtain ⟨window, threshold, mss, -⟩ := TcpLayerTopCongFloor.open_ack_floor reno maxWindow
      exact ⟨window, threshold, mss⟩
    · obtain ⟨-, _, _, _, _, run⟩ := cubic algorithm
      have threshold := congrArg congestion.Congestion.ssthresh shape.1
      exact ⟨(cubic_new_ack_bounds run openPhase maxWindow).1, threshold, shape.mss⟩
  have threshold : before.congestion.mss.val ≤ before.congestion.ssthresh.val := by
    rw [beforeCong, grow.2.1, grow.2.2]
    exact oldThreshold
  have window : before.congestion.mss.val ≤ before.congestion.cwnd.val := by
    rw [beforeCong, grow.2.2]
    exact oldWindow.trans grow.1
  exact finish before after false tail.1 outcome (by rw [beforeCong]; exact grow.2.2) threshold window

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- An advancing ACK in fast recovery keeps the threshold floor and restores the window floor
on a full ACK that leaves recovery. -/
theorem ack_advance_fast_floor {ack : U64}
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (adv : c.send.una.val < ack.val) (within : ack.val ≤ c.send.max.val)
    (fast : c.congestion.recovery = .Fast) :
    c2.congestion.mss.val ≤ c2.congestion.ssthresh.val ∧
      (c2.congestion.recovery ≠ .Fast → c2.congestion.mss.val ≤ c2.congestion.cwnd.val) := by
  have unaLimit : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have nsr : c.state ≠ .SynReceived := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  have ntw : c.state ≠ .TimeWait := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  have acked : c.send.iss.val < c.send.una.val := by
    refine Nat.lt_of_le_of_ne henv.iss_le_una fun e => ?_
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq e.symm
    rcases (hRows.syn_una_iss_sync at_ c hslot hst.four).2 same with e | e | e | e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · exact (hrec.2.1.fw1_syn_cong (Or.inl e) same).1.not_fast fast
    · exact closing_iss_not_fast hrec e same fast
  have saved := TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs hm hst.four
    (fast_established hRows hslot hst hm hrec henv fast) fast
  have sum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
    have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
    have := henv.max_lim
    omega
  obtain ⟨_, before, after, part, full, -, -, -, -, -, tail, outcome, _, _, floor⟩ :=
    TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_fast_cases (runsLaw laws) henv.sacked
      unaLimit henv.cong nsr ntw acked hack lifted adv within fast henv.cold sum
  have oldThreshold := (hrec.2.1.cwnd_floor hst.four).1
  have threshold := floor (fun on => Nat.lt_of_le_of_lt (hrec.2.1.fast_una_le hst.four fast)
    (hrec.2.1.fast_recover_lt_ru hst.four on fast)) oldThreshold
  rw [tail.1]
  rcases outcome with same | ⟨entered, entry⟩
  · rw [same]
    refine ⟨threshold, fun openPhase => ?_⟩
    have past : c.congestion.recover.val < ack.val :=
      Nat.lt_of_not_ge (fun still => openPhase (part still).1)
    rw [(full past).2.2.2.2.2.1]
    exact threshold
  · have mss : before.congestion.mss = c.congestion.mss := by
      by_cases past : c.congestion.recover.val < ack.val
      · exact (full past).2.2.1
      · exact (part (Nat.le_of_not_lt past)).2.2.1
    have mssLimit : before.congestion.mss.val ≤ 65535 := by rw [mss]; exact henv.cong.1
    exact ⟨(TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_floor mssLimit entered threshold).1,
      fun openPhase => (openPhase entry.2.2.2.2.1).elim⟩

omit hrel hR hRows hNB hDue hslot hcs hm henv hrun hout x hx es hlog hes in
/-- An open-state arrival keeps the probe marker while SND.UNA can advance. -/
theorem go_probe_order (k : TailKeep c2 c') (gk : TcpLayerTopOpenGoReads.GoKeeps c c') :
    c'.retrans.probe_at = seq.FAR ∨
      c'.send.iss.val < c'.send.una.val ∧ c'.retrans.probe_at.val ≤ c'.send.una.val := by
  have probe : c'.retrans.probe_at = c.retrans.probe_at := by
    rw [k.retrans]
    exact TcpLayerArrive.arrive_ack_with_go_probe_at _ _ _ _ c c2 sg sack sack_len hack
  exact probeOrd_of_una_up (hrec.2.1.cwnd_floor hst.four).2.2 gk.iss probe gk.una_le

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- The ACK and receive tail preserve the MSS floors and the order of the probe marker. -/
theorem go_cwndFloor (k : TailKeep c2 c') (gk : TcpLayerTopOpenGoReads.GoKeeps c c') :
    CwndFloor c' := by
  intro _
  obtain ⟨oldThreshold, oldWindow, oldProbe⟩ := hrec.2.1.cwnd_floor hst.four
  have probe : c'.retrans.probe_at = c.retrans.probe_at := by
    rw [k.retrans]
    exact TcpLayerArrive.arrive_ack_with_go_probe_at _ _ _ _ c c2 sg sack sack_len hack
  obtain ⟨ack, lifted, -, within, _, _, _, una, _, _⟩ := ack_stage henv hack
  have finalUna : c'.send.una = c2.send.una := congrArg conn.Sending.una k.send
  suffices bounds : c'.congestion.mss.val ≤ c'.congestion.ssthresh.val ∧
      (c'.congestion.recovery ≠ .Fast ∨ c'.retrans.probe_at = c'.send.una →
        c'.congestion.mss.val ≤ c'.congestion.cwnd.val) from
    ⟨bounds.1, bounds.2, go_probe_order hst hrec hack k gk⟩
  rw [k.cong]
  by_cases advances : c.send.una.val < ack.val
  · by_cases fast : c.congestion.recovery = .Fast
    · obtain ⟨threshold, window⟩ := ack_advance_fast_floor hR hRows hslot hst hcs hm hrec henv hack
        lifted advances within fast
      refine ⟨threshold, fun condition => ?_⟩
      rcases condition with openPhase | sameProbe
      · exact window openPhase
      · rw [probe, finalUna, una, ite_eq_left advances] at sameProbe
        rcases oldProbe with unset | ⟨_, earlier⟩
        · have limit : ack.val < seq.LIMIT.val := Nat.lt_of_le_of_lt within henv.max_lim
          have far : seq.LIMIT.val ≤ seq.FAR.val := by unfold seq.LIMIT seq.FAR; decide
          rw [unset] at sameProbe
          have values := congrArg UScalar.val sameProbe
          omega
        · rw [sameProbe] at earlier
          exact (Nat.not_lt_of_ge earlier advances).elim
    · obtain ⟨threshold, window⟩ := ack_advance_open_floor hst hrec henv hack lifted advances within fast
      exact ⟨threshold, fun _ => window⟩
  · have unaKept : c'.send.una = c.send.una := by rw [finalUna, una, ite_eq_right advances]
    have unaLimit : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, fastKept, floors⟩ :=
      TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) henv.sacked unaLimit
        henv.cong henv.cold (Nat.le_trans henv.iss_lo henv.iss_le_una)
        (Nat.le_of_lt henv.max_lim) henv.state hack lifted (Nat.le_of_not_lt advances)
    obtain ⟨threshold, window⟩ := floors
      (fun fast on => Nat.lt_of_le_of_lt (hrec.2.1.fast_una_le hst.four fast)
        (hrec.2.1.fast_recover_lt_ru hst.four on fast)) oldThreshold
      (fun outside => oldWindow (Or.inl outside))
    refine ⟨threshold, fun condition => window ?_⟩
    rcases condition with outside | sameProbe
    · exact oldWindow (Or.inl (fun fast => outside (fastKept fast)))
    · rw [probe, unaKept] at sameProbe
      exact oldWindow (Or.inr sameProbe)

omit hrel hR hRows hNB hDue hslot hcs hm hrun hout x hx es hlog hes in
/-- `RowReads.fin_past_iss` of the final row: the ACK stage keeps our FIN (`ack_fin`) and SND.MAX
(`ack_stage`), the step keeps ISS (`GoKeeps.iss`) and the tail the send state (`TailKeep`). -/
theorem go_finPastIss (k : TailKeep c2 c') (gk : TcpLayerTopOpenGoReads.GoKeeps c c') :
    FinPastIss c' := by
  obtain ⟨-, -, -, -, -, -, -, -, smax, -⟩ := ack_stage henv hack
  exact TcpLayerTopRowReads.finPastIss_of_same hrec.2.1.fin_past_iss (fun _ => hst.four)
    (by rw [k.send]; exact ack_fin henv hack) gk.iss (by rw [k.send]; exact smax)

omit hrel hR hNB hDue hcs hrun hout x hx es hlog hes in
/-- `RowReads.iss_guard` of the final row. At SND.UNA = ISS after the step the ACK did not
advance (ISS <= SND.UNA, `ack_stage`), so the row was FIN-WAIT-1 or CLOSING at SND.UNA = ISS
and the ACK stage keeps the guard (`ack_issGuardCore`); the data end is kept (FIN `ack_fin`,
SND.MAX `ack_stage`) and the tail keeps the hold, the congestion state (`TailKeep`) and the
marker (`hred`, `tail_reduced`). -/
theorem go_issGuard (k : TailKeep c2 c') (gk : TcpLayerTopOpenGoReads.GoKeeps c c')
    (hred : c'.ecn.reduced_until = c2.ecn.reduced_until) : IssGuard c' := by
  intro _ hu
  obtain ⟨ack, -, -, -, -, -, -, una, smax, -⟩ := ack_stage henv hack
  have e1 : c'.send.una = c2.send.una := by rw [k.send]
  have hu2 : c2.send.una = c.send.iss := e1.symm.trans (hu.trans gk.iss)
  have hiu := henv.iss_le_una
  have notAdv : c2.send.una = c.send.una := by
    by_cases a : c.send.una.val < ack.val
    · exfalso
      simp only [a, ↓reduceIte] at una
      have h := congrArg UScalar.val (una.symm.trans hu2)
      omega
    · simp only [a, ↓reduceIte] at una
      exact una
  have same : c.send.una = c.send.iss := notAdv.symm.trans hu2
  obtain ⟨h0, g⟩ := ack_issGuardCore hRows hslot hst hm hrec henv hack notAdv same
  have hde : TcpLayerTier1.eceDataEnd c'.send = TcpLayerTier1.eceDataEnd c.send := by
    unfold TcpLayerTier1.eceDataEnd
    rw [k.send, ack_fin henv hack, smax]
  -- FIN-WAIT-1 or CLOSING before the SYN is acknowledged has sent its FIN past ISS
  -- (`fin_in_closing`, `syn_unacked_fin_sent`, `fin_past_iss`), so SND.MAX ≠ ISS
  have closeRow : c.state = .FinWait1 ∨ c.state = .Closing := by
    rcases (hRows.syn_una_iss_sync at_ c hslot hst.four).2 same with e | e | e | e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · exact Or.inl e
    · exact Or.inr e
  have hmax_ne : c.send.max.val ≠ c.send.iss.val := by
    have hnn := hm.fin_in_closing (by
      rcases closeRow with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr (Or.inl e)))
    have hnq := hm.syn_unacked_fin_sent hst.four same closeRow
    cases hf : c.send.fin with
    | None => exact absurd hf hnn
    | Queued => exact absurd hf hnq
    | Sent at0 =>
      have := hrec.2.1.fin_past_iss hst.four at0 hf
      omega
  have hmaxc : c'.send.max = c.send.max := by rw [k.send]; exact smax
  refine ⟨by rw [k.hold]; exact h0, fun cw => ?_, fun hmx _ => ?_⟩
  · rw [hde, hred]
    exact g (by rw [← k.cong]; exact cw)
  · have h1 := congrArg UScalar.val hmx
    rw [hmaxc, gk.iss] at h1
    exact absurd h1 hmax_ne

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
/-- SND.NXT across the ACK stage (`arrive_ack_with_sync_total_spec`): it never goes down, and it
goes up only to an advancing ACK, which moves SND.UNA with it. -/
theorem ack_next :
    c.send.next.val ≤ c2.send.next.val ∧
      (c2.send.next.val ≤ c.send.next.val ∨ c2.send.next.val ≤ c2.send.una.val) := by
  have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := henv.flight_le
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have issLimit : c.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.iss_le_una unaLimit
  obtain ⟨ack, lifted, lo, hi, -, -, -, una, -, -⟩ := ack_stage henv hack
  obtain ⟨ack', step', c2', hstep', lifted', -, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len henv.state henv.cold henv.send_buf
      henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
      (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
      henv.rtt_valid henv.rtt_bounded width
  have e1 : ack' = ack := TcpLayerArrive.ok_inj (lifted'.symm.trans lifted)
  subst e1
  rw [hack] at hstep'
  obtain ⟨-, e2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst e2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hnext, -⟩ := hin ⟨lo, hi⟩
  rw [hnext, una]
  split_ifs with h1 h2 <;> simp only [UScalar.lt_equiv] at * <;> omega

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- **Timeout recovery after the ACK stage** (`ack_adv_recovery`,
`arrive_ack_with_nonadvancing_resend_spec`): an ACK of new data ends it, so the ACK did not
advance; then SND.UNA, SND.NXT, SND.MAX, the resend owed and `timer_resent_end` are kept and the
row was in timeout recovery before (`duplicate` and the SACK entry move them only into or in
fast recovery). -/
theorem ack_timeout_cursor (hto : c2.congestion.recovery = .Timeout) :
    c.congestion.recovery = .Timeout ∧ c2.incarnation.resend = c.incarnation.resend ∧
      c2.send.una = c.send.una ∧ c2.send.next = c.send.next ∧ c2.send.max = c.send.max ∧
      c2.send_cold.timer_resent_end = c.send_cold.timer_resent_end := by
  have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := henv.flight_le
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have issLimit : c.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.iss_le_una unaLimit
  have notAdv2 : ¬ c.send.una.val < c2.send.una.val := fun adv =>
    (ack_adv_recovery (hR := hR) (hRows := hRows) (hslot := hslot) (hst := hst) (hcs := hcs)
      (hm := hm) (hrec := hrec) (henv := henv) (hack := hack) adv).1 hto
  obtain ⟨ack, lifted, lo, hi, -, -, -, una, smax, -⟩ := ack_stage henv hack
  have notAdv : ¬ c.send.una.val < ack.val := by
    intro a
    apply notAdv2
    rw [una, ite_eq_left a]
    exact a
  have una2 : c2.send.una = c.send.una := by rw [una, ite_eq_right notAdv]
  obtain ⟨ack', step', c2', hstep', lifted', -, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len henv.state henv.cold henv.send_buf
      henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
      (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
      henv.rtt_valid henv.rtt_bounded width
  have e1 : ack' = ack := TcpLayerArrive.ok_inj (lifted'.symm.trans lifted)
  subst e1
  rw [hack] at hstep'
  obtain ⟨-, e2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst e2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hnext, -⟩ := hin ⟨lo, hi⟩
  rw [ite_eq_right notAdv] at hnext
  obtain ⟨step, c3, run, frame⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_nonadvancing_resend_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len ack' lifted ⟨lo, hi⟩ henv.state henv.cold
      henv.send_buf henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
      (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
      henv.rtt_valid henv.rtt_bounded width notAdv
  rw [hack] at run
  obtain ⟨-, e3⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
  subst e3
  obtain ⟨r1, r2, r3⟩ := frame (by rw [hto]; intro h; cases h)
  exact ⟨r3.symm.trans hto, r1, una2, hnext, smax, r2⟩

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- `RowReads.timer_resend_cursor` of the final row: timeout recovery after the tail is
timeout recovery after the ACK stage (`TailKeep`), which kept the old row's cursor fields
(`ack_timeout_cursor`), and the tail keeps them and the resend owed (`tail_resend`). -/
theorem go_resendCursor (k : TailKeep c2 c')
    (hres : c'.incarnation.resend = c2.incarnation.resend) : TcpLayerTopRowReads.TimeoutResendCursor c' := by
  intro _ t
  have t2 : c2.congestion.recovery = .Timeout := by rw [← k.cong]; exact t
  obtain ⟨tc, rs, una, nxt, smax, tre⟩ := ack_timeout_cursor hR hRows hslot hst hcs hm hrec
    henv hack t2
  obtain ⟨noRes, cur⟩ := hrec.2.1.timer_resend_cursor hst.four tc
  refine ⟨by rw [hres, rs]; exact noRes, fun lt => ?_⟩
  have s' : c'.send = c2.send := k.send
  have cold' : c'.send_cold = c2.send_cold := k.cold
  change c'.send.next.val < c'.send.max.val at lt
  change c'.send.next.val ≤ max c'.send.una.val c'.send_cold.timer_resent_end.val
  rw [s'] at lt
  rw [nxt, smax] at lt
  rw [s', cold', nxt, una, tre]
  exact cur lt

omit hrel hR hNB hDue hcs hx in
/-- `first_syn_ack` of the final row: the ACK stage (`arrive_ack_with_go_first_syn_ack`) and the
tail (`TailKeep`) keep it and the send sequence's ISS and SND.MAX; a SYN-unacknowledged final row
was FIN-WAIT-1 or CLOSING at SND.UNA = ISS before the step (`go_synUnackedBefore`,
`go_unaIss`), and the arrival and its reactions owe no new <SYN,ACK> and send no SYN. -/
theorem go_firstSynAck
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (st' : HasFourTuple c'.state ∧ c'.state ≠ .SynSent ∧ c'.state ≠ .SynReceived)
    (k : TailKeep c2 c') : FirstSynAckOwed c' inc' := by
  obtain ⟨-, -, -, -, -, -, hiss2, hmax2, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  have fsa : c'.send_cold.first_syn_ack = c.send_cold.first_syn_ack := by
    rw [k.cold]
    exact TcpLayerArrive.arrive_ack_with_go_first_syn_ack _ _ _ _ c c2 sg sack sack_len hack
  have before : SynUnackedState c'.state → SynUnackedState c.state := fun hsu =>
    (go_synUnackedBefore hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes
      hsu).elim (fun e => Or.inr (Or.inl e)) (fun e => Or.inr (Or.inr e))
  intro _
  obtain ⟨owedOld, goneOld⟩ := hrec.2.1.first_syn_ack hst.four
  refine ⟨fun hsu hu hlt hm' => ?_, fun ho => ⟨st'.2.1, fun hsu hu => ?_⟩⟩
  · rw [fsa]
    exact owedOld (before hsu) (go_unaIss henv hack k hu)
      (by rw [k.send, hiss2, hmax2] at hlt; exact hlt) (go_owedSynAck henv hout x es hlog hm')
  · rw [go_ourSyns x es hlog hes]
    exact (goneOld (fsa.symm.trans ho)).2 (before hsu) (go_unaIss henv hack k hu)

omit hrel hR hNB hDue hcs hout x hx es hlog hes in
/-- `closing_tw_early` of the final row: a CLOSING or TIME-WAIT row held no runs before the step;
the ACK stage keeps the runs (`arrive_ack_with_go_receive_storage`) and enters TIME-WAIT only from
CLOSING (`ack_go_facts`); the tail of a CLOSE-WAIT / CLOSING / LAST-ACK row keeps them
(`close_tail_any`), and the tail of an ESTABLISHED / FIN-WAIT row reaches CLOSING or TIME-WAIT
only by taking the peer's FIN, which empties them (`OpenTextStep.cleared`). -/
theorem go_closingTwEarly
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    ClosingTwEarly c' := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  obtain ⟨-, h2recv, -, -, -, -, -, -, h2st⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  have early2 : c2.early = c.early :=
    (TcpLayerArrive.arrive_ack_with_go_receive_storage _ _ _ _ c c2 sg sack sack_len hack).2
  have old2 : c2.state = .Closing ∨ c2.state = .TimeWait → c2.early.len = 0#usize := by
    intro h
    rw [early2]
    apply hrec.2.1.closing_tw_early
    rcases h2st with e | ⟨-, e⟩ | ⟨e, -⟩
    · rw [← e]; exact h
    · rcases h with h | h <;> rw [e] at h <;> cases h
    · exact Or.inl e
  intro hct
  rcases tail_out hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes with
    ⟨hcl, hrfin⟩ | ⟨h2st', -, out⟩
  · obtain ⟨-, -, hs', -, -, -, -, -, -, -, -, -, -, -, -, -, -, hc', -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) henv
        hcl hrfin hseg hflags.1 hflags.2.1 hflags.2.2 gv hack hrun
    have e' : c'.early = c2.early := by rw [hc']
    rw [e']
    exact old2 (by rw [← hs']; exact hct)
  · obtain ⟨c3, c4, c5, c6, a1, a2, a3, a4, a5, -, step, a15⟩ := out
    have e6 : c'.early = c6.early ∧ c'.state = c6.state := by
      rcases a15 with ⟨-, _, -, e⟩ | ⟨-, e⟩ <;> rw [e] <;> exact ⟨rfl, rfl⟩
    have hlim2 : c2.recv.next.val < seq.LIMIT.val := by rw [h2recv]; exact henv.next_lim
    have g := TcpLayerTopCloseArriveClosingGoStep.pre_text_keep _ _ _ _ hlim2 a1 a2 a3 a4 a5
    have left : c6.state ≠ c5.state := by
      rw [g.state, ← e6.2]
      intro same
      rw [same] at hct
      rcases h2st' with e | e | e <;> rw [e] at hct <;> rcases hct with h | h <;> cases h
    rw [e6.1]
    exact step.cleared left

omit hrel hNB hDue hrun in
/-- **`RowReads` of the final row** against the new log, field by field. -/
theorem go_rowReads
    (st' : HasFourTuple c'.state ∧ c'.state ≠ .SynSent ∧ c'.state ≠ .SynReceived)
    (k : TailKeep c2 c') (hsyn : arv.segment.header.flags.syn = false)
    (gk : TcpLayerTopOpenGoReads.GoKeeps c c') (hrc : RowRecovery c' inc')
    (hrfs : RecvFinState c') (hfa : FinAckOwed c') (hra : RtoArmed c') (hcnt : ClosingNoText c')
    (hsa : SynAckAckOwed c' inc') (hfc : Fw1SynCong c' inc')
    (hred : c'.ecn.reduced_until = c2.ecn.reduced_until)
    (hres : c'.incarnation.resend = c2.incarnation.resend) (hfsa : FirstSynAckOwed c' inc')
    (hcte : ClosingTwEarly c') :
    RowReads c' inc' := by
  have hsts : c'.state ∈
      [.Established, .FinWait1, .FinWait2, .CloseWait, .Closing, .LastAck, .TimeWait] := by
    obtain ⟨four, nss, nsr⟩ := st'
    revert four nss nsr
    cases c'.state <;> simp [HasFourTuple]
  refine TcpLayerTopRowReads.RowReads.of_states
    [.Established, .FinWait1, .FinWait2, .CloseWait, .Closing, .LastAck, .TimeWait] hsts ?_
  states_rest
  case timer_resend_cursor => exact go_resendCursor hR hRows hslot hst hcs hm hrec henv hack k hres
  case ka_off_probes => exact go_kaOffProbes hRows hslot hst hrec gk
  case tw_probes_zero => exact go_twProbesZero hRows hslot hst hrec gk
  case ecn_off_quiet => exact go_ecnOffQuiet hst hrec gk
  case ecn_may_mark => exact go_ecnMayMark hst hrec henv hack x hx es hlog hes k hsyn
  case fast_una_le => exact go_fastUnaLe hR hRows hslot hst hcs hm hrec henv hack k
  case cwnd_le_largest => exact go_cwndLe hR hRows hslot hst hcs hm hrec henv hack k
  case cwnd_floor => exact go_cwndFloor hR hRows hslot hst hcs hm hrec henv hack k gk
  case fast_recover_lt_ru => exact go_fastRecoverLtRu hR hRows hslot hst hcs hm hrec henv hack k hred
  case tw_no_handoff => exact go_twNoHandoff hrc
  case challenge_sync => exact go_challengeSync hst hrec henv hout x es hlog gk
  case probe_sync => exact go_probeSync hst hrec henv hout x es hlog hes gk
  case fin_ack_owed => exact hfa
  case syn_unseen => exact go_synUnseen hst hrec henv gk
  case synack_head => exact go_synackHead hst hrec henv hout x es hlog
  case shift_off => exact go_shiftOff hst hrec henv hack k
  case closing_no_text => exact hcnt
  case synack_ack => exact hsa
  case rto_armed => exact hra
  case fw1_syn_cong => exact hfc
  case recv_fin_state => exact hrfs
  case mss_pos =>
    intro _
    rw [k.cong, TcpLayerTopOpenGoReads.ack_mss (bufLaw laws) (runsLaw laws) henv hack]
    exact hrec.2.1.mss_pos hst.four
  case fin_past_iss => exact go_finPastIss hst hrec henv hack k gk
  case iss_guard => exact go_issGuard hRows hslot hst hm hrec henv hack k gk hred
  case first_syn_ack => exact hfsa
  case closing_tw_early => exact hcte

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
/-- The ACK stage keeps SMSS (`TcpLayerTopOpenGoReads.ack_mss`: `open_ack`,
`duplicate`, `enter_sack_recovery`, `handle_ece` write cwnd / ssthresh /
recover, not `mss`). -/
theorem ack_mss : c2.congestion.mss = c.congestion.mss :=
  TcpLayerTopOpenGoReads.ack_mss (bufLaw laws) (runsLaw laws) henv hack

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
/-- The step keeps the learned path MSS, SMSS and the timestamp agreement: the
ACK stage (`ack_go_facts`, `ack_mss`), then the tail (`TailKeep`). -/
theorem go_path_keep (k : TailKeep c2 c') : c'.send_cold.path_mss = c.send_cold.path_mss ∧
    c'.congestion.mss = c.congestion.mss ∧ c'.agreed.stamps = c.agreed.stamps := by
  obtain ⟨-, -, -, hag, -, hpath, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  exact ⟨by rw [k.cold, hpath], by rw [k.cong, ack_mss henv hack  ],
    by rw [k.agreed, hag]⟩

/-! ### The composition -/

omit hrel hNB hDue hrun in
/-- The four ACK-arm clauses of `c2` against `inc'`. -/
theorem ack_syncs (hcong : c'.congestion = c2.congestion)
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    (HasFourTuple c2.state → c2.send.iss.val < c2.send.max.val →
      (∀ e, newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some e →
        e = UInt32.ofNat (c2.congestion.recover.val + 1) ∧
        c2.send.una.val ≤ c2.congestion.recover.val + 1 ∧
        (c2.congestion.recover.val + 1 ≤ c2.send.max.val ∨
          (c2.send.una.val = c2.send.max.val ∧ c2.congestion.recover.val = c2.send.una.val ∧
            c2.congestion.recovery ≠ .Fast))) ∧
      (newRenoRecoveryEnd inc'.agreed (entries inc'.log) = none →
        c2.congestion.recover.val + 1 < c2.send.una.val)) ∧
    (HasFourTuple c2.state → established inc'.agreed inc'.proto = true →
      (lossEpisode inc'.agreed (entries inc'.log)).1 = none →
      dupAcks inc'.agreed (entries inc'.log) < 3 →
      limitedSent inc'.agreed (entries inc'.log) ≤ c2.send_cold.limited_sent.val) ∧
    (HasFourTuple c2.state → c2.send.una.val < c2.send.max.val →
      earliestRtoPosition inc'.agreed (entries inc'.log) = some (UInt32.ofNat c2.send.una.val) ∧
      ordinaryRtoStallSince inc'.agreed (entries inc'.log) (UInt32.ofNat c2.send.una.val) =
        some c2.retrans.retry_since.val ∧
      c2.retrans.retransmissions.val =
        min (retransmissionTimeouts inc'.agreed (entries inc'.log)
          (UInt32.ofNat c2.send.una.val)) U8.max) ∧
    (HasFourTuple c2.state → c2.send.iss.val < c2.send.max.val →
      ∀ rp, rtoRecoveryPoint inc'.agreed (entries inc'.log) = some rp →
        rp = UInt32.ofNat (c2.congestion.recover.val + 1) ∧
        c2.send.una.val ≤ c2.congestion.recover.val ∧
        c2.congestion.recover.val + 1 ≤ c2.send.max.val) := by
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have four' : HasFourTuple c2.state → HasFourTuple c.state := fun _ => hst.four
  have hagreed := go_agreed henv hout
  obtain ⟨hiss, hu, hnxt, una_le0, hflight, hsyn⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨hu', hiss', hnxt', iss, smax⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  have noEp : (established inc'.agreed inc'.proto = true → c2.congestion.recovery ≠ .Fast) → (lossEpisode inc'.agreed (entries inc'.log)).1 = none := by
    intro nf
    obtain ⟨l', nm', hm'⟩ := go_matched hout
    obtain ⟨net, records⟩ := go_cong_records hout
    exact noEp_of_cong hm' (go_four hout) records (fun he => by rw [hcong]; exact nf he)
  rcases ack_cases hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes
      hcong segment notSyn ackFlag with
    ⟨hack1, adv, una_le, recover, since, count, lossCase⟩ |
    ⟨hack0, noEnter, una, recover, recovery, zw, same, est, limited, lossCase⟩ |
    ⟨hack1, adv, una_le, recover, since, count, entry⟩ |
    ⟨hack0, entry, una, recover, zw, same⟩
  · -- (A)
    have loss : (∃ t y, Entry.lossDetected t y ∈ es) →
        newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some (UInt32.ofNat c.send.max.val) →
        c2.congestion.recover.val + 1 = c.send.max.val := by
      rcases lossCase with nf | ⟨hest, hep, hpart⟩
      · exact loss_of_noEp (noEp nf) hagreed hlog react
      · exact loss_of_open hrec.1 hst.four hsyn hflight recover (Or.inl hack1)
          (hopen_of_partial hm hst.four hest hep hu' (Nat.le_of_lt adv) hpart hflight)
          hagreed hlog react
    exact adv_syncs hrec.1 four' hiss hu hu' hnxt hiss' hnxt' hack1 adv una_le hflight iss smax
      recover since count loss hagreed hlog react
  · -- (D)
    have loss : (∃ t y, Entry.lossDetected t y ∈ es) →
        newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some (UInt32.ofNat c.send.max.val) →
        c2.congestion.recover.val + 1 = c.send.max.val := by
      rcases lossCase with nf | hep
      · exact loss_of_noEp (noEp nf) hagreed hlog react
      · refine loss_of_open hrec.1 hst.four hsyn hflight recover (Or.inr noEnter) ?_
          hagreed hlog react
        rw [lossEpisode_fst_snoc_received_old inc.agreed (entries inc.log) x m hack0]
        exact hep
    exact dup_syncs hrec.1 four' hiss hu hu' hnxt hiss' hnxt' noEnter una una_le0 hflight iss
      smax recover recovery zw same est limited loss hagreed hlog react
  · -- (AE)
    exact adv_enter_syncs hrec.1 four' hiss hu hu' hnxt hiss' hnxt' hack1 adv una_le hflight iss
      smax recover since count entry hagreed hlog react
  · -- (E)
    exact enter_syncs hrec.1 four' hiss hu hu' hnxt hiss' hnxt' hack0 entry una una_le0 hflight
      iss smax recover zw same hagreed hlog react

omit hrel hNB hDue hrun in
/-- `RowRecovery.dup_idle` of `c2` against `inc'`: an ACK of new data restarts the spec's count;
any other ACK keeps SND.UNA and SND.MAX (`DupIdle.received`). -/
theorem ack_dupIdle (hcong : c'.congestion = c2.congestion)
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    TcpLayerTopRowRecovery.DupIdle c2 inc' := by
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have four' : HasFourTuple c2.state → HasFourTuple c.state := fun _ => hst.four
  have hagreed := go_agreed henv hout
  obtain ⟨_, hu, hnxt, _, _, _⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨_, _, _, _, smax⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  refine TcpLayerTopRowRecovery.DupIdle.received hrec.1.dup_idle four' hu hnxt (fun hno => ?_)
    hagreed hlog react
  rcases ack_cases hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes
      hcong segment notSyn ackFlag with
    ⟨hack1, _⟩ | ⟨_, _, una, _⟩ | ⟨hack1, _⟩ | ⟨_, _, una, _⟩
  · rw [hack1] at hno; cases hno
  · exact ⟨una, smax⟩
  · rw [hack1] at hno; cases hno
  · exact ⟨una, smax⟩

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
/-- The ACK stage with its `after_ack` run (`arrive_ack_with_sack_stage_spec`). -/
theorem ack_stage_after : ∃ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack ∧
    ack.val ≤ c.send.max.val ∧
    ∃ r, TcpLayerTopCloseArriveAckSyncSpec.AckSackStage mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (runsLaw laws) c r sg ack sack sack_len ∧
      arrive.Conn.after_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst r = ok (.Go, c2) ∧
      c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) := by
  obtain ⟨ack, lifted, lo, hi, -⟩ := ack_stage henv hack
  have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := henv.flight_le
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have issLimit : c.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.iss_le_una unaLimit
  obtain ⟨step', c', r, run, after, stage, -, -, una, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sack_stage_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len ack lifted ⟨lo, hi⟩ henv.state henv.cold
      henv.send_buf henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
      (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
      henv.rtt_valid henv.rtt_bounded width
  rw [hack] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
  exact ⟨ack, lifted, hi, r, stage, after, una⟩

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- A new recovery episode at the ACK site leaves the first retransmission owed. -/
theorem ack_round_entry_first (fast : c2.congestion.recovery = .Fast)
    (past : c.congestion.recover.val < c2.send.una.val) : c2.incarnation.resend = .First := by
  obtain ⟨ack, _, _, r, stage, after, una2⟩ := ack_stage_after henv hack
  obtain ⟨_, resend, _, _, congestion, _, _⟩ :=
    TcpLayerTopAckStageGate.after_ack_go_gate _ _ _ _ r c2 after
  apply resend.trans
  apply TcpLayerTopRoundArrive.ack_stage_entry_first stage (congestion ▸ fast)
  · rwa [← una2]
  · intro advancing kept
    have acked : c2.send.una = ack := by simp only [una2, advancing, ↓reduceIte]
    have moved : c.send.una.val < c2.send.una.val := by rw [acked]; exact advancing
    have bound := (ack_fast_partial hR hRows hslot hst hcs hm hrec henv hack moved
      (by rw [congestion]; exact kept) fast).2
    rwa [acked] at bound
  · exact hrec.2.1.fast_una_le hst.four

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- An advancing ACK that stays in the current episode carries the round through the ACK site. -/
theorem ack_round_advancing (moves : c.send.una.val < c2.send.una.val)
    (kept : c2.congestion.recover = c.congestion.recover) (fast : c2.congestion.recovery = .Fast)
    (sackBound : sack_len.val ≤ 4) :
    c2.send_cold.ep_seg_budget = c.send_cold.ep_seg_budget ∧
    TcpLayerTopAckStageGate.RoundTiming c c2 ∧
    (c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨
      (c2.send_cold.ep_seg_sent = 0#u64 ∧
        (TcpLayerTopRoundArrive.BlockCovers c sack sack_len ∨
          (c.send_cold.ep_round_until.val < seq.FAR.val ∧
            c.send_cold.ep_round_until.val ≤ c.now.val) ∨
          c.send_cold.ep_last_seq.val < c2.send.una.val))) ∧
    (c.congestion.repair = .Partial →
      c2.send_cold.ep_partial = .Seen ∧ c2.incarnation.resend ≠ .Lost) := by
  obtain ⟨ack, _, _, r, stage, after, una2⟩ := ack_stage_after henv hack
  obtain ⟨_, resend, cold, _, congestion, _, _⟩ :=
    TcpLayerTopAckStageGate.after_ack_go_gate _ _ _ _ r c2 after
  obtain ⟨oldFast, within⟩ := ack_fast_partial hR hRows hslot hst hcs hm hrec henv hack moves kept fast
  have advancing : c.send.una.val < ack.val := by
    by_contra nonadvancing
    simp only [una2, nonadvancing, ↓reduceIte] at moves
    exact (Nat.lt_irrefl _ moves)
  have acked : c2.send.una = ack := by simp only [una2, advancing, ↓reduceIte]
  have lower : 4294967296 ≤ c.send.una.val := by
    have cycle : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
    rw [← cycle]
    exact Nat.le_trans henv.iss_lo henv.iss_le_una
  have upper : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have span : c.send.max.val - c.send.una.val < 2147483648 := by have := henv.flight_le; omega
  obtain ⟨budget, timing, count, partialPhase⟩ := TcpLayerTopRoundArrive.advancing_ack_round_reason stage
    advancing (by rw [← acked]; exact within) oldFast (congestion ▸ fast) sackBound lower upper
    henv.una_le_max span
  refine ⟨by rw [cold]; exact budget, ⟨by rw [cold]; exact timing.last,
    by rw [cold]; exact timing.until_⟩, ?_, ?_⟩
  · rw [cold, acked]; exact count
  · rw [cold, resend]; exact partialPhase

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- The native ACK site supplies the recovery-round fields for continuing and new episodes. -/
theorem ack_round_stage (sackBound : sack_len.val ≤ 4) :
    TcpLayerTopRoundArrive.StageRound c c2 sack sack_len := by
  refine ⟨?_, ack_round_entry_first hR hRows hslot hst hcs hm hrec henv hack⟩
  intro oldFast fast recover
  by_cases moved : c.send.una.val < c2.send.una.val
  · obtain ⟨budget, timing, count, phase⟩ :=
      ack_round_advancing hR hRows hslot hst hcs hm hrec henv hack moved recover fast sackBound
    refine ⟨budget, fun _ => ⟨timing.until_, timing.last, count⟩, fun repair _ => ⟨fun _ => phase repair, ?_⟩⟩
    intro same
    rw [same] at moved
    exact (Nat.lt_irrefl _ moved).elim
  · obtain ⟨ack, _, _, r, stage, after, una2⟩ := ack_stage_after henv hack
    obtain ⟨_, resend, cold, _, _, _, _⟩ := TcpLayerTopAckStageGate.after_ack_go_gate _ _ _ _ r c2 after
    have notAdvancing : ¬ c.send.una.val < ack.val := by
      intro advancing
      have acked : c2.send.una = ack := by simp only [una2, advancing, ↓reduceIte]
      exact moved (by rw [acked]; exact advancing)
    have lower : 4294967296 ≤ c.send.una.val := by
      have cycle : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
      rw [← cycle]
      exact Nat.le_trans henv.iss_lo henv.iss_le_una
    have upper : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
    have span : c.send.max.val - c.send.una.val < 2147483648 := by have := henv.flight_le; omega
    have notSynSent : c.state ≠ .SynSent := by
      rcases henv.state with state | state | state | state | state | state <;>
        rw [state] <;> intro impossible <;> cases impossible
    have noSack (repair : c.congestion.repair = .Partial) : c.agreed.sack ≠ .On := by
      intro on
      have mode := (hrec.1.fast_gate hst.four).2.1 notSynSent on
      rw [repair] at mode
      cases mode
    obtain ⟨budget, timing, count, phase⟩ := TcpLayerTopRoundArrive.same_ack_round_reason stage oldFast
      notAdvancing henv.cong.1 sackBound lower upper henv.una_le_max span noSack
    refine ⟨by rw [cold]; exact budget, fun _ => ⟨by rw [cold]; exact timing.until_,
      by rw [cold]; exact timing.last, ?_⟩, fun repair noLost => ⟨fun adv => (moved adv).elim, ?_⟩⟩
    · rw [cold]
      rcases count with same | ⟨zero, covered | ⟨_, expired⟩⟩
      · exact Or.inl same
      · exact Or.inr ⟨zero, Or.inl covered⟩
      · exact Or.inr ⟨zero, Or.inr (Or.inl expired)⟩
    · intro _
      obtain ⟨countKept, mark, resendKept⟩ := phase repair
      rw [cold, resend, resendKept]
      exact ⟨countKept, mark, Iff.rfl, noLost⟩

omit hrel hNB hDue hrun in
/-- The processed ACK and its reactions preserve the open recovery rounds. -/
theorem ack_spec_round {ds : fictionet_proto_tcp.segment.Summary}
    (old : TcpLayerTopRowRecovery.SpecRound c inc)
    (tailCongestion : c'.congestion = c2.congestion)
    (rep : TcpSegmentRfc.Rep ds arv.segment.options)
    (sackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = .Off ∨ ds.sack_len = 0#u8)))
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (isAck : arv.segment.header.flags.ack = true) : TcpLayerTopRowRecovery.SpecRound c2 inc' := by
  have process : x.d.action = .process := by rw [hx]; rfl
  have time : x.t = c.now.val := by rw [hx]; rfl
  have ackFlag : x.seg.header.flags.ack = true := by rw [hx]; exact isAck
  have synFlag : x.seg.header.flags.syn = false := by rw [hx]; exact notSyn
  have decoded : SegRel sg x.seg := by rw [hx]; exact segment
  obtain ⟨iss, una, nxt, _, flight, sentSyn⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨postUna, _, _, _, _⟩ := ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment isAck
  obtain ⟨-, unaLe⟩ := ack_karn hR hRows hslot hst hcs hm henv hack x hx segment isAck
  obtain ⟨liftedAck, liftRun, lowAck, highAck, r, stage, _, nativeUna, _, cong, _⟩ := ack_stage henv hack
  have unaMax : c2.send.una.val ≤ c.send.max.val := by
    rw [nativeUna]
    split <;> first | exact highAck | exact henv.una_le_max
  have span : c.send.max.val - c.send.una.val < 2147483648 := by omega
  have roundArms : TcpLayerTopRoundArrive.AckArms c c2 inc inc' x m := by
    rcases ack_cases hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes
      tailCongestion segment notSyn isAck with
      ⟨_, advanced, upper, recover, _, _, still⟩ | ⟨_, _, same, recover, phase, _, _, _, _, still⟩ |
      ⟨_, _, _, _, _, _, none, _, past⟩ | ⟨oldAck, entered, same, _⟩
    · exact Or.inl ⟨advanced, upper, recover, still.elim Or.inl (fun ⟨est, ep, _⟩ => Or.inr ⟨est, ep⟩)⟩
    · exact Or.inr (Or.inl ⟨same, recover, phase, still⟩)
    · exact Or.inr (Or.inr ⟨none, past⟩)
    · right; right
      rcases entered with duplicate | ⟨none, _, past⟩
      · have oldNone : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
          unfold entersFastRecovery at duplicate
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at duplicate
          exact duplicate.1.2
        rw [TcpLayerTopRowRecovery.lossEpisode_fst_snoc_received_old _ _ x m oldAck]
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sameWire, _⟩ :=
          TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (bufLaw laws) (runsLaw laws)
            henv hm sentSyn decoded process ackFlag hack
        have entry := (TcpLayerTopDataGeneralGoReactCong.duplicate_entry_iff_log
          (bufLaw laws) (runsLaw laws) henv hm hst.four hrec.1 sentSyn decoded process ackFlag
          synFlag sameWire).mpr duplicate
        have past := entry.2.2.2.2.2
        refine ⟨oldNone, ?_⟩
        rw [same]
        exact Nat.lt_of_lt_of_le past (Nat.sub_le _ _)
      · exact ⟨none, by rw [same]; exact past⟩
  have notSynSent : c.state ≠ .SynSent := by
    rcases henv.state with state | state | state | state | state | state <;>
      rw [state] <;> intro impossible <;> cases impossible
  have notTimeWait : c.state ≠ .TimeWait := by
    rcases henv.state with state | state | state | state | state | state <;>
      rw [state] <;> intro impossible <;> cases impossible
  obtain ⟨peerOn, ourOn⟩ := hm.agreed_sack_sync hst.four notSynSent notTimeWait
  have syns : ourSyns inc.proto ≠ [] := by
    intro empty
    have absent := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto empty
    change (sndState inc.agreed (proj (entries inc.log))).iss = none at absent
    rw [absent] at iss
    cases iss
  have repX : TcpSegmentRfc.Rep ds x.seg.options := by rw [hx]; exact rep
  have sackBound : sack_len.val ≤ 4 := by
    rcases sackArg with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact repX.len
    · decide
  have blocks (on : c.agreed.sack = .On) :
      (sack.val.take sack_len.val).map TcpSegmentRfc.blk = x.seg.sackValues.flatten := by
    have values : x.seg.sackValues = x.seg.options.filterMap TcpSegmentRfc.sackOf := by
      unfold TcpProtoSpec.Segment.sackValues
      refine congrArg (List.filterMap · x.seg.options) (funext fun o => ?_)
      cases o <;> rfl
    rw [values, ← repX.sack]
    rcases sackArg with ⟨rfl, rfl⟩ | ⟨zero, off | zeroDecoded⟩
    · rfl
    · rw [off] at on; cases on
    · rw [zero, zeroDecoded]; rfl
  have ackLe : le32 x.seg.header.ack (UInt32.ofNat c.send.max.val) = true := by
    have cycle : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
    have lower : 4294967296 ≤ c.send.una.val := by
      rw [← cycle]; exact Nat.le_trans henv.iss_lo henv.iss_le_una
    have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
    have fit : c.send.una.val < 2 ^ 62 := by
      rw [← limit]; exact Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
    obtain ⟨native, run, value⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack fit)
    have same : native = liftedAck := TcpLayerArrive.ok_inj (run.symm.trans liftRun)
    rw [same] at value
    have wire : x.seg.header.ack = UInt32.ofNat liftedAck.val := by
      have width : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
      have wireValue : (UInt32.ofNat sg.ack.val).toNat = sg.ack.val := by
        rw [UInt32.toNat_ofNat', show (2 : Nat) ^ 32 = 4294967296 by decide, Nat.mod_eq_of_lt width]
      have converted := TcpLayerTopDataProcPos.ofNat32_lifted_eq c.send.una.val (UInt32.ofNat sg.ack.val) lower
      rw [wireValue] at converted
      rw [value, decoded.ack]
      exact converted.symm
    have windowBound := ((hRows.slot_wf at_ c hslot).connected hst.four).max_window_limit
    rw [wire]
    exact TcpLayerTopDataProcPos.le32_ofNat_true highAck (by omega)
  have logFacts : TcpLayerTopRoundArrive.AckLog c c2 inc x sack sack_len :=
    ⟨process, ackFlag, time, iss, una, nxt, postUna, unaLe, unaMax, span,
      fun on => (Bool.and_eq_true _ _).mpr ⟨ourOn on syns, peerOn.mp on⟩, ackLe, blocks⟩
  have repair : c2.congestion.repair = c.congestion.repair := by
    rw [cong]
    unfold TcpLayerTopCloseArriveAckSyncSpec.AckSackStage at stage
    dsimp only at stage
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, mode⟩ := stage
    exact mode.1
  refine TcpLayerTopRoundArrive.specRound_ack old (go_agreed henv hout) hlog
    (fun e member => burst_entries_no_sent (x := x) (m := m) hes e (List.mem_cons_of_mem _ member))
    hst.four roundArms (ack_round_stage hR hRows hslot hst hcs hm hrec henv hack sackBound) logFacts
    repair (fast_established hRows hslot hst hm hrec henv) ?_ ?_
  · intro establishedBefore episode
    exact ((hm.cong_sync hst.four establishedBefore).2.2.2.2.2.1).mpr (Or.inr episode)
  · intro establishedBefore episode positive
    obtain ⟨active, some⟩ := Option.isSome_iff_exists.mp episode
    exact ((hm.cong_sync hst.four establishedBefore).2.2.2.2.2.2.2.1 active some).2.2.2.2.2.1 positive

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
theorem ack_nonadvancing_initial_window (same : c2.send.una = c.send.una)
    (notFast : c2.congestion.recovery ≠ .Fast) :
    TcpLayerTopAckStageGate.iwBit c2 = TcpLayerTopAckStageGate.iwBit c ∧
      c2.send_cold.iw_sent = c.send_cold.iw_sent := by
  obtain ⟨ack, _, _, r, stage, after, una⟩ := ack_stage_after henv hack
  obtain ⟨_, _, cold, mask, cong, _, _⟩ :=
    TcpLayerTopAckStageGate.after_ack_go_gate _ _ _ _ r c2 after
  have step : ¬ c.send.una.val < ack.val := by
    intro advancing
    rw [una, ite_eq_left advancing] at same
    rw [same] at advancing
    exact (Nat.lt_irrefl _ advancing).elim
  obtain ⟨bit, sent⟩ := stage.nonadvancing_initial_window _ _ _ _
    henv.cong.1 step (by rw [← cong]; exact notFast)
  exact ⟨by change c2.cold_mask.val &&& conn.COLD_IW.val = _; rw [mask]; exact bit,
    by rw [cold]; exact sent⟩

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
theorem ack_nonadvancing_credit (same : c2.send.una = c.send.una)
    (notFast : c2.congestion.recovery ≠ .Fast) (active : c2.send_cold.limited_credit ≠ 0#u8) :
    ∃ ack, seq.lift_seq c.send.una sg.ack = ok ack ∧
      ((¬ TcpLayerTopCloseArriveAckSyncSpec.CountedDuplicate c sg ack ∧
          c2.send_cold.limited_credit = c.send_cold.limited_credit) ∨
        (TcpLayerTopCloseArriveAckSyncSpec.CountedDuplicate c sg ack ∧
          c2.congestion.duplicate_acks.val < 3 ∧
          (c.agreed.sack = .Off ∨ TcpLayerTopCloseArriveAckSyncSpec.SackLearned
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            c sack sack_len))) := by
  obtain ⟨ack, lifted, _, r, stage, after, una⟩ := ack_stage_after henv hack
  obtain ⟨_, _, cold, _, cong, _, _⟩ := TcpLayerTopAckStageGate.after_ack_go_gate _ _ _ _ r c2 after
  have step : ¬ c.send.una.val < ack.val := by
    intro advancing
    rw [una, ite_eq_left advancing] at same
    rw [same] at advancing
    exact (Nat.lt_irrefl _ advancing).elim
  refine ⟨ack, lifted, ?_⟩
  rw [cold, cong]
  exact stage.nonadvancing_credit _ _ _ _ henv.cong.1 step
    (by rw [← cong]; exact notFast) (by rw [← cold]; exact active)

omit hrel hNB hDue hrun in
/-- **`RowRecovery.fast_gate` of the row after the ACK stage** (`AckSackStage.gate`): the row
clauses carry across the stage; a partial-ACK flag after it is the old one on an ACK of nothing
new, or this ACK of new data at or below `recover`, which keeps the episode open
(`hopen_of_partial`) and is the `SeenAck` itself. -/
theorem ack_fastGate (segment : SegRel sg arv.segment)
    (ackFlag : arv.segment.header.flags.ack = true) :
    TcpLayerTopRowRecovery.FastGate c2 inc' ∧
    (c.send.una.val < c2.send.una.val → c2.send_cold.limited_credit = 0#u8) ∧
    (c.send.una.val < c2.send.una.val → c2.send.una.val = c.send.iss.val + 1 →
      c2.congestion.recovery ≠ .Fast →
      TcpLayerTopAckStageGate.iwBit c2 = conn.COLD_IW.val) := by
  have react : ∀ e ∈ es, TcpLayerTopRowRecovery.Reaction e :=
    fun e he => TcpLayerTopRowRecovery.reaction_of_react (hes e he)
  have hagreed := go_agreed henv hout
  obtain ⟨ack, lifted, hi, r, stage, after, una2⟩ := ack_stage_after henv hack
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := TcpLayerTopAckStageGate.after_ack_go_gate _ _ _ _ r c2 after
  obtain ⟨-, -, -, agreed2, -, -, -, max2, states⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  have four : HasFourTuple c.state := hst.four
  have notSynSent : c.state ≠ .SynSent := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  obtain ⟨oldN, oldS, oldL, oldF⟩ := hrec.1.fast_gate four
  have oldRow : TcpLayerTopAckStageFastGate.GateRow c := ⟨oldN, oldL, fun f => by
    obtain ⟨f1, f2, f3, f4, f5, -⟩ := oldF f
    exact ⟨f1, f2, f3, f4, f5⟩⟩
  have unaPos : 0 < c.send.una.val := by
    have := henv.iss_lo; have := henv.iss_le_una
    have : 0 < seq.CYCLE.val := by unfold seq.CYCLE; decide
    omega
  have rowMax : r.send.max = c.send.max := by rw [← max2, a1]
  have advFast : c.send.una.val < ack.val → r.congestion.recovery = .Fast →
      r.congestion.recover = c.congestion.recover →
      c.congestion.recovery = .Fast ∧ ack.val ≤ c.congestion.recover.val := by
    intro adv fast recover
    have una2' : c2.send.una = ack := by simp only [una2, adv, ↓reduceIte]
    have adv2 : c.send.una.val < c2.send.una.val := by rw [una2']; exact adv
    obtain ⟨f, le⟩ := ack_fast_partial hR hRows hslot hst hcs hm hrec henv hack adv2
      (by rw [a5]; exact recover) (by rw [a5]; exact fast)
    exact ⟨f, by rw [← una2']; exact le⟩
  obtain ⟨⟨gN, gL, gF⟩, gSeen, gCredit, gInitial⟩ :=
    TcpLayerTopAckStageFastGate.AckSackStage.gate _ _ _ _ stage oldRow unaPos henv.una_le_max hi
      henv.cong.1 rowMax advFast
  have advances (adv : c.send.una.val < c2.send.una.val) : c.send.una.val < ack.val := by
    by_contra hn
    rw [una2, ite_eq_right hn] at adv
    exact (Nat.lt_irrefl _ adv).elim
  suffices result : TcpLayerTopRowRecovery.FastGate c2 inc' by
    refine ⟨result, fun adv => ?_, fun adv initial notFast => ?_⟩
    · rw [a3]; exact gCredit (advances adv)
    · have step := advances adv
      rw [una2, ite_eq_left step] at initial
      have notFast' : r.congestion.recovery ≠ .Fast := by rw [← a5]; exact notFast
      change c2.cold_mask.val &&& conn.COLD_IW.val = conn.COLD_IW.val
      rw [a4]
      exact gInitial step initial notFast'
  -- the repair mode is kept by the stage (`AckSackStage`'s last clause)
  have repair2 : c2.congestion.repair = c.congestion.repair := by
    unfold TcpLayerTopCloseArriveAckSyncSpec.AckSackStage at stage
    dsimp only at stage
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      rep, _, _, _, _⟩ := stage
    rw [a5]; exact rep
  intro _
  refine ⟨fun ne => ?_, fun _ sackOn => ?_, fun hc => ?_, fun fast => ?_⟩
  · rw [a1] at ne ⊢; rw [a5]; exact gN ne
  · rw [repair2]
    exact oldS notSynSent (by rw [← agreed2]; exact sackOn)
  · have e : (c2.cold_mask.val &&& conn.COLD_LIMITED.val) =
        (r.cold_mask.val &&& conn.COLD_LIMITED.val) := by rw [a4]
    rw [e]
    exact gL (by rw [← a3]; exact hc)
  · rw [a5] at fast
    obtain ⟨f1, f2, f3, f4, f5⟩ := gF fast
    refine ⟨by rw [a1]; exact f1, by rw [a3]; exact f2, by rw [a3]; exact f3,
      fun l => by rw [a3]; exact f4 (by rw [← a2]; exact l),
      fun l => by rw [a3, a5]; exact f5 (by rw [← a2]; exact l), fun seen _ => ?_⟩
    obtain ⟨bFast, origin⟩ := gSeen fast (by rw [← a3]; exact seen)
    have hest := fast_established hRows hslot hst hm hrec henv bFast
    obtain ⟨_, _, _, _, _, fastEq, recovery, -⟩ := hm.cong_sync four hest
    have hep : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
      rcases fastEq.mp bFast with recovering | episode
      · exact recovery recovering
      · exact episode
    obtain ⟨_, _, _, _, _, _, ack', lifted', _, _, _, acksEq, -⟩ :=
      TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (x := x) (bufLaw laws) (runsLaw laws)
        henv hm (ack_snd_before hR hRows hslot hst hcs hm henv).2.2.2.2.2
        (by rw [hx]; exact segment) (by rw [hx]; rfl) (by rw [hx]; exact ackFlag) hack
    have eqa : ack' = ack := TcpLayerArrive.ok_inj (lifted'.symm.trans lifted)
    rw [eqa] at acksEq
    rw [hagreed, hlog]
    rcases origin with ⟨oldSeen, nadv⟩ | ⟨adv, notOver⟩
    · have old := (oldF bFast).2.2.2.2.2 oldSeen hest
      have noNew : acksNew inc.agreed (proj (entries inc.log)) x = false := by
        change acksNew inc.agreed inc.proto x = false
        rw [acksEq]; exact decide_eq_false nadv
      have h1 : (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1.isSome = true := by
        rw [TcpLayerTopRowRecovery.lossEpisode_fst_snoc_received_old _ _ x m noNew]; exact hep
      exact TcpLayerTopRowRecoveryAckGate.SeenAck.received_open old react hep h1
    · have newAck : acksNew inc.agreed (proj (entries inc.log)) x = true := by
        change acksNew inc.agreed inc.proto x = true
        rw [acksEq]; exact decide_eq_true adv
      obtain ⟨hu', -⟩ := ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
      have una2' : c2.send.una = ack := by simp only [una2, adv, ↓reduceIte]
      have h1 := TcpLayerTopRowRecoveryAck.hopen_of_partial (row' := c2) (m := m) hm four hest hep
        hu' (by rw [una2']; exact Nat.le_of_lt adv) (by rw [una2']; exact notOver) henv.flight_le
      exact TcpLayerTopRowRecoveryAckGate.SeenAck.of_ack _ _ _ x m react newAck hep h1

omit hrel hNB hDue hrun in
/-- `RowRecovery.go_back` of `c2` against `inc'`: the arrival and its reactions add no timeout,
SND.UNA does not go down, and SND.NXT moves up only together with SND.UNA (`ack_next`). -/
theorem ack_goBack (segment : SegRel sg arv.segment)
    (ackFlag : arv.segment.header.flags.ack = true) :
    TcpLayerTopRowRecovery.GoBackCover c2 inc' := by
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have hagreed := go_agreed henv hout
  obtain ⟨_, _, _, _, smax⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨-, unaLe⟩ := ack_karn hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨nextGe, nextCases⟩ := ack_next henv hack
  refine hrec.1.go_back.of_step_quiet (fun _ hlt hgt => ⟨hst.four, ?_, unaLe, ?_⟩) hagreed
    (.received x m :: es) hlog (fun e he t => ?_)
  · have hm2 : c2.send.max.val = c.send.max.val := congrArg UScalar.val smax
    omega
  · rcases nextCases with h | h
    · exact h
    · omega
  · rcases List.mem_cons.mp he with rfl | he
    · intro h; cases h
    · exact (react e he).not_timer t

omit hrel hNB hDue hrun in
/-- `RowRecovery.go_back_pending` of `c2` against `inc'`: no send is added, the range from
SND.NXT to SND.MAX does not grow and SND.UNA does not go down. -/
theorem ack_goBackPending (segment : SegRel sg arv.segment)
    (ackFlag : arv.segment.header.flags.ack = true) :
    TcpLayerTopRowRecovery.GoBackPending c2 inc' := by
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have hagreed := go_agreed henv hout
  obtain ⟨_, _, _, iss, smax⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨-, unaLe⟩ := ack_karn hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨nextGe, -⟩ := ack_next henv hack
  refine hrec.1.go_back_pending.of_step
    (fun _ _ => ⟨hst.four, nextGe, Nat.le_of_eq (by rw [smax]), iss, unaLe⟩) hagreed
    (.received x m :: es) hlog (fun e he z n => ?_) (fun hs => ?_)
  · rcases List.mem_cons.mp he with rfl | he
    · intro h; cases h
    · intro h
      rcases react e he with q | ⟨t, y, rfl⟩
      · exact q.not_sent z n h
      · cases h
  · have hlog' : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
      rw [hlog]; simp
    change (ourSyns (proj (entries inc'.log))).any (·.isSynAck) = false
    rw [hlog', TcpLayerTopRowRecovery.append_reaction_of_snoc (fun tr => ourSyns (proj tr))
      TcpLayerTopRowRecovery.ourSyns_snoc_reaction _ _ react,
      TcpLayerTopRowRecovery.proj_snoc_received, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx]
    exact hs

omit hrel hNB hDue hrun in
/-- `RowRecovery.rxt_high` of `c2` against `inc'`. The ACK stage adds no send; HighRxt is kept
(`AckSackStage.retx`), and SND.UNA does not go down, SND.MAX and our FIN are kept; or the stage
started a new loss episode (`recover` moved, HighRxt = SND.UNA) or the row was outside fast
recovery: then no episode is open before the reactions (`ack_cases`, `cong_sync`), so nothing is
resent in the episode after them. -/
theorem ack_rxtHigh (hcong : c'.congestion = c2.congestion)
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    TcpLayerTopRowRecovery.RxtHigh c2 inc' := by
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have hagreed := go_agreed henv hout
  have nosent : ∀ e ∈ Entry.received x m :: es, ∀ s n, e ≠ .sent s n := by
    intro e he z n h
    rcases List.mem_cons.mp he with rfl | he
    · cases h
    · rcases react e he with q | ⟨t, y, rfl⟩
      · exact q.not_sent z n h
      · cases h
  obtain ⟨ack, lifted, hi, r, stage, after, una2⟩ := ack_stage_after henv hack
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := TcpLayerTopAckStageGate.after_ack_go_gate _ _ _ _ r c2 after
  have unaPos : 0 < c.send.una.val := by
    have := henv.iss_lo; have := henv.iss_le_una
    have : 0 < seq.CYCLE.val := by unfold seq.CYCLE; decide
    omega
  obtain ⟨rxtCases, -⟩ := TcpLayerTopAckStageRetx.AckSackStage.retx _ _ _ _ stage henv.cong.1 unaPos
  obtain ⟨-, unaLe⟩ := ack_karn hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨_, _, _, _, smax⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  have fin2 := ack_fin henv hack
  have four := hst.four
  -- no position is resent in the episode after the reactions when none was open before them
  have closedOld : (lossEpisode inc.agreed (entries inc.log)).1 = none →
      TcpLayerTopRowRecovery.RxtHigh c2 inc' := fun none => by
    apply TcpLayerTopRowRecovery.RxtHigh.of_noEp'
    intro z
    rw [hagreed, hlog]
    exact TcpLayerTopRowRecovery.episodeRetransmitted_false_of_closed none (by simp) nosent
  have closedRx : (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none →
      (∃ t y, Entry.lossDetected t y ∈ es) → TcpLayerTopRowRecovery.RxtHigh c2 inc' :=
    fun none ⟨t, y, hy⟩ => by
      apply TcpLayerTopRowRecovery.RxtHigh.of_noEp'
      intro z
      rw [hagreed, hlog, show entries inc.log ++ Entry.received x m :: es =
        (entries inc.log ++ [Entry.received x m]) ++ es by simp]
      exact TcpLayerTopRowRecovery.episodeRetransmitted_false_of_closed none
        (List.ne_nil_of_mem hy) (fun e he => nosent e (List.mem_cons_of_mem _ he))
  rcases rxtCases with kept | notFast | moved
  · -- HighRxt kept: the old clause, read through the log frame
    have rxt2 : c2.send_cold.rxt = c.send_cold.rxt := by rw [a3]; exact kept
    intro hf hep z lo hi' hz
    rw [hagreed, hlog] at hz
    rw [hagreed, hlog] at hep
    obtain ⟨hz0, hne⟩ := TcpLayerTopRowRecovery.episodeRetransmitted_append_nosent nosent hz
    have hep0 := hne (by simp)
    have lo0 : c.send.una.val ≤ z := Nat.le_trans unaLe lo
    have hi0 : z < c.send.max.val := by rw [← smax]; exact hi'
    rcases hrec.1.rxt_high four hep0 z lo0 hi0 hz0 with l | ⟨p, hp, pz, e⟩
    · exact Or.inl (by rw [rxt2]; exact l)
    · refine Or.inr ⟨p, by rw [fin2]; exact hp, pz, ?_⟩
      rcases e with e | e
      · left; omega
      · right; rw [rxt2]; exact e
  · -- outside fast recovery before: no episode open (`cong_sync`; before establishment none)
    apply closedOld
    by_cases est : established inc.agreed inc.proto = true
    · obtain ⟨_, _, _, _, _, fastIff, _, _⟩ := hm.cong_sync four est
      cases h : (lossEpisode inc.agreed (entries inc.log)).1 with
      | none => rfl
      | some ep => exact absurd (fastIff.mpr (Or.inr (by rw [h]; rfl))) notFast
    · obtain ⟨net, records⟩ := congestionRecords_of_hostReads (inc := inc) hR hm.in_names
        (by rw [hcs]; simp)
      exact TcpLayerTopDataGeneralGoReactInputs.lossEpisode_none_before_establishment records
        (Bool.eq_false_iff.mpr est) hm.no_pending_obl
  · -- `recover` moved: the stage entered a new episode (`ack_cases` (AE), (E))
    have moved2 : c2.congestion.recover ≠ c.congestion.recover := by rw [a5]; exact moved
    rcases ack_cases hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes
        hcong segment notSyn ackFlag with
      ⟨-, -, -, recover, -⟩ | ⟨-, -, -, recover, -⟩ | ⟨-, -, -, -, -, -, none, loss, -⟩ |
      ⟨-, entry, -⟩
    · exact absurd recover moved2
    · exact absurd recover moved2
    · exact closedRx none loss
    · rcases entry with enters | ⟨none, loss, -⟩
      · apply closedOld
        unfold entersFastRecovery at enters
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at enters
        exact enters.1.2
      · exact closedRx none loss

omit hrel hNB hDue hrun hout es hlog hes in
/-- `RowRecovery.lost_owed` of `c2`: a `Lost` resend stays owed only in fast recovery across the
ACK stage (`AckSackStage.retx`); before it SND.UNA < SND.MAX, as after it. -/
theorem ack_lostFast (segment : SegRel sg arv.segment)
    (ackFlag : arv.segment.header.flags.ack = true) :
    TcpLayerTopRowRecovery.LostFast c2 := by
  obtain ⟨ack, lifted, hi, r, stage, after, una2⟩ := ack_stage_after henv hack
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := TcpLayerTopAckStageGate.after_ack_go_gate _ _ _ _ r c2 after
  have unaPos : 0 < c.send.una.val := by
    have := henv.iss_lo; have := henv.iss_le_una
    have : 0 < seq.CYCLE.val := by unfold seq.CYCLE; decide
    omega
  obtain ⟨-, lostImp⟩ := TcpLayerTopAckStageRetx.AckSackStage.retx _ _ _ _ stage henv.cong.1 unaPos
  obtain ⟨-, unaLe⟩ := ack_karn hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨_, _, _, _, smax⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  intro _ lt l
  have lt0 : c.send.una.val < c.send.max.val := by
    have : c2.send.max.val = c.send.max.val := congrArg UScalar.val smax
    omega
  have old : TcpLayerTopAckStageRetx.LostP c := hrec.1.lost_owed hst.four lt0
  have l' : r.incarnation.resend = .Lost := by rw [← a2]; exact l
  rw [a5]
  exact lostImp old l'

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec henv hack hrun hout x hx es hlog hes in
private theorem split_first_loss (burst : List (Entry Msg))
    (lost : ∃ t y, Entry.lossDetected t y ∈ burst) :
    ∃ before t y after, burst = before ++ Entry.lossDetected t y :: after ∧
      ∀ e ∈ before, ∀ t y, e ≠ .lossDetected t y := by
  classical
  induction burst with
  | nil => simp at lost
  | cons head tail ih =>
    by_cases isLoss : ∃ t y, head = .lossDetected t y
    · obtain ⟨t, y, rfl⟩ := isLoss
      exact ⟨[], t, y, tail, rfl, by simp⟩
    · obtain ⟨t, y, member⟩ := lost
      have later : .lossDetected t y ∈ tail := by
        rcases List.mem_cons.mp member with same | later
        · exact False.elim (isLoss ⟨t, y, same.symm⟩)
        · exact later
      obtain ⟨before, t, y, after, eq, clean⟩ := ih ⟨t, y, later⟩
      refine ⟨head :: before, t, y, after, by simp [eq], ?_⟩
      intro e member t y
      rcases List.mem_cons.mp member with rfl | member
      · exact fun eq => isLoss ⟨t, y, eq⟩
      · exact clean e member t y

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec henv hack hrun hout x hx es hlog hes in
private theorem entry_evidence {a : Agreed} {tr burst : List (Entry Msg)}
    {rx : Rx} {more : RecvMore}
    (reactions : ∀ e ∈ burst, ReactEntry e)
    (closed : (lossEpisode a (tr ++ [.received rx more])).1 = none)
    (lost : ∃ t y, Entry.lossDetected t y ∈ burst)
    (namesUna : ∀ t y, Entry.lossDetected t y ∈ burst →
      y = (sndState a (proj (tr ++ .received rx more :: burst))).una)
    (valid : LossDetectedOk a (tr ++ .received rx more :: burst)) :
    3 ≤ dupAcks a (tr ++ .received rx more :: burst) ∨
      EntryLost a (tr ++ .received rx more :: burst) := by
  obtain ⟨before, t, y, after, rfl, clean⟩ := split_first_loss burst lost
  let base := tr ++ [.received rx more]
  let preLoss := base ++ before
  let complete := tr ++ .received rx more :: (before ++ .lossDetected t y :: after)
  have traceEq : complete = preLoss ++ .lossDetected t y :: after := by
    simp [complete, preLoss, base, List.append_assoc]
  have allReactions : ∀ e ∈ before ++ .lossDetected t y :: after, Reaction e :=
    fun e member => reaction_of_react (reactions e member)
  have beforeReactions : ∀ e ∈ before, Reaction e :=
    fun e member => allReactions e (List.mem_append_left _ member)
  have beforeQuiet : ∀ e ∈ before, Quiet e := by
    intro e member
    rcases beforeReactions e member with quiet | ⟨s, z, eq⟩
    · exact quiet
    · exact False.elim (clean e member s z eq)
  have prefixClosed : (lossEpisode a preLoss).1 = none := by
    rw [show preLoss = base ++ before from rfl,
      append_quiet_of_snoc (lossEpisode a) (lossEpisode_snoc_quiet a) base before beforeQuiet]
    exact closed
  have atLoss : complete[preLoss.length]? = some (.lossDetected t y) := by
    rw [traceEq, List.getElem?_append_right (Nat.le_refl _)]
    simp
  have takePrefix : complete.take preLoss.length = preLoss := by simp [traceEq]
  have sndSame : sndState a (proj preLoss) = sndState a (proj complete) := by
    rw [traceEq]
    exact (sndState_append_reaction a preLoss _ (fun e member =>
      allReactions e (List.mem_append_right _ member))).symm
  have lossOk := valid _ (TcpLayerTopCloseCall.mem_prefixes_of_getElem? atLoss)
  rw [takePrefix] at lossOk
  change _ ∧ ((_ ∧ ((_ ∧ _) ∨ _)) ∨ (_ ∧ fastRetransmitLoss a preLoss t y = true) ∨
    ((lossEpisode a preLoss).1.isSome = true ∧ _)) ∧ _ at lossOk
  have dupSame : dupAcks a complete = dupAcks a preLoss := by
    rw [traceEq, append_reaction_of_snoc (dupAcks a) (dupAcks_snoc_reaction a)]
    intro e member
    exact allReactions e (List.mem_append_right _ member)
  change 3 ≤ dupAcks a complete ∨ EntryLost a complete
  rcases lossOk.2.1 with ⟨_, hdup | hlost⟩ | ⟨_, hfast⟩ | ⟨hopen, -⟩
  · left; rw [dupSame]; exact hdup.1
  · right
    refine ⟨preLoss.length, t, y, (List.getElem?_eq_some_iff.mp atLoss).1, atLoss, ?_, ?_, ?_, ?_⟩
    · simp [takePrefix, prefixClosed]
    · intro j hj hbound
      have split : complete = (preLoss ++ [.lossDetected t y]) ++ after := by
        simpa [List.append_assoc] using traceEq
      have opened := lossEpisode_isSome_of_lossDetected a preLoss [.lossDetected t y]
        (by intro e he; rw [List.mem_singleton] at he; subst e; exact Or.inr ⟨t, y, rfl⟩)
        ⟨t, y, by simp⟩
      rw [split] at hbound ⊢
      let start := preLoss ++ [Entry.lossDetected t y]
      by_cases atStart : j = start.length
      · subst j
        change (lossEpisode a ((start ++ after).take start.length)).1.isSome = true
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact opened
      · have pastStart : start.length < j := by
          simp only [start, List.length_append, List.length_singleton] at atStart ⊢
          omega
        exact TcpLayerTopRowSackFirst.open_append_reaction
          (fun e he => allReactions e (List.mem_append_right _ (List.mem_cons_of_mem _ he)))
          opened j pastStart hbound
    · rw [takePrefix, ← namesUna t y (by simp)]
      exact hlost
    · rw [takePrefix, sndSame]
  · left
    have beforeIsReaction : ∀ e ∈ before, e.isReaction = true := by
      intro e he
      rcases reactions e (List.mem_append_left _ he) with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
        ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨s, z, eq⟩ <;> first | rfl |
          exact False.elim (clean e he s z eq)
    have prefixRx : preLoss = tr ++ .received rx more :: before := by simp [preLoss, base]
    unfold fastRetransmitLoss at hfast
    rw [prefixRx, TcpLayerTopDataProcTail.lastTrigger_append_head_react _ _ _ rfl beforeIsReaction] at hfast
    dsimp only at hfast
    rw [TcpLayerTopDataProcTail.take_append_head_react] at hfast
    simp only [Bool.and_eq_true] at hfast
    have entered := hfast.1.1
    unfold entersFastRecovery at entered
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at entered
    rw [dupSame, show preLoss = base ++ before from rfl,
      append_reaction_of_snoc (dupAcks a) (dupAcks_snoc_reaction a) base before beforeReactions,
      show base = tr ++ [.received rx more] from rfl, TcpLayerTopDataProcSnd.dupAcks_snoc_rx]
    have old : acksNew a (proj tr) rx = false := by
      exact TcpProtoSpec.acksNew_false_of_duplicate entered.1.1.1
    rw [old, entered.1.1.1, entered.1.1.2]
    decide
  · simp [prefixClosed] at hopen

omit hrel hNB hDue hrun in
/-- `RowSackCong.first_owed` of `c2` against `inc'` (`AckSackStage.first`). A first resend owed
after the ACK stage: the stage entered fast recovery (HighRxt = SND.UNA; the episode was closed
before, so nothing is resent in it; three duplicate ACKs, or the loss detection that opens the
episode); or a partial ACK in fast recovery (the receipt is the ACK the partial-ACK case names,
and the reactions send nothing); or the resend was owed before and the ACK kept the recovery
state (the old rule, read through the receipt and its reactions). -/
theorem ack_firstOwed (k : TailKeep c2 c')
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    TcpLayerTopRowSack.FirstOwed (runsLaw laws) c2 inc' := by
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have hagreed := go_agreed henv hout
  have nosent : ∀ e ∈ Entry.received x m :: es, ∀ s n, e ≠ .sent s n := by
    intro e he z n h
    rcases List.mem_cons.mp he with rfl | he
    · cases h
    · rcases react e he with q | ⟨t, y, rfl⟩
      · exact q.not_sent z n h
      · cases h
  obtain ⟨ack, lifted, hi, r, stage, after, una2⟩ := ack_stage_after henv hack
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := TcpLayerTopAckStageGate.after_ack_go_gate _ _ _ _ r c2 after
  have unaPos : 0 < c.send.una.val := by
    have := henv.iss_lo; have := henv.iss_le_una
    have : 0 < seq.CYCLE.val := by unfold seq.CYCLE; decide
    omega
  obtain ⟨unaLog, -, -, -, smax⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨nextGe, nextCases⟩ := ack_next henv hack
  obtain ⟨_, unaBefore, _, _, _, sent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  have four := hst.four
  obtain ⟨l', nm', hm'⟩ := go_matched hout
  have four' := go_four hout
  have isAck : x.seg.header.flags.ack = true := by rw [hx]; exact ackFlag
  have noSyn : x.seg.header.flags.syn = false := by rw [hx]; exact notSyn
  have processed : x.d.action = .process := by rw [hx]; rfl
  have hlog' : entries inc'.log = (entries inc.log ++ [Entry.received x m]) ++ es := by
    rw [hlog]; simp
  have hmaxv : c2.send.max.val = c.send.max.val := congrArg UScalar.val smax
  have estEq : established inc'.agreed inc'.proto =
      (established inc.agreed inc.proto || acksNew inc.agreed inc.proto x) := by
    show established inc'.agreed (proj (entries inc'.log)) = _
    rw [hagreed, hlog, show entries inc.log ++ Entry.received x m :: es =
        (entries inc.log ++ [Entry.received x m]) ++ es by simp,
      established_append_reaction _ _ _ react, TcpLayerTopDataRfc.proj_append]
    exact TcpLayerTopDataGeneralGoAckSndRow.established_after_processed_ack henv hm hst.four
      sent noSyn isAck processed
  -- SND.UNA of the log after the receipt and after the reactions
  have unaAfter : (sndState inc.agreed (proj (entries inc.log ++ Entry.received x m :: es))).una =
      UInt32.ofNat c2.send.una.val := by
    rw [show entries inc.log ++ Entry.received x m :: es =
        (entries inc.log ++ [Entry.received x m]) ++ es by simp,
      sndState_append_reaction _ _ _ react, TcpLayerTopRowRecovery.proj_snoc_received]
    exact unaLog
  -- in fast recovery after the step the episode is open (`cong_sync` of the final row)
  have openAfter : c2.congestion.recovery = .Fast → established inc'.agreed inc'.proto = true →
      (lossEpisode inc'.agreed (entries inc'.log)).1.isSome = true := fun f e => by
    obtain ⟨_, _, _, _, _, fastIff, inRec, _⟩ := hm'.cong_sync four' e
    exact (fastIff.mp (by rw [k.cong]; exact f)).elim inRec id
  -- a row in fast recovery has its SYN acknowledged
  have fastAcked : c.congestion.recovery = .Fast → c.send.iss.val < c.send.una.val := fun fast => by
    by_contra acked
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by
      have := henv.iss_le_una
      omega)
    rcases (hRows.syn_una_iss_sync at_ c hslot hst.four).2 same with e | e | e | e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · exact (hrec.2.1.fw1_syn_cong (Or.inl e) same).1.not_fast fast
    · exact closing_iss_not_fast hrec e same fast
  have estOf : c.send.iss.val < c.send.una.val → established inc.agreed inc.proto = true :=
    fun acked => by
      have hs := (hm.snd_sync hst.four (Nat.lt_of_lt_of_le acked henv.una_le_max)).2.2.2.1
      unfold established
      rw [henv.peer_syn, hs, decide_eq_true acked]
      rfl
  have hcases := ack_cases hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes
    k.cong segment notSyn ackFlag
  have c2rxt : c2.send_cold.rxt = r.send_cold.rxt := by rw [a3]
  have una2v : c2.send.una.val = (if c.send.una.val < ack.val then ack.val else c.send.una.val) := by
    rw [una2]; split <;> rfl
  intro four2 hf hmax
  have rfirst : r.incarnation.resend = .First := by rw [← a2]; exact hf
  have validLoss : LossDetectedOk inc.agreed (entries inc.log ++ .received x m :: es) := by
    have named : slotRecordId at_ c ∈ names
        (toHostLog (l ++ procEv (slotRecordId at_ c) inc.pair
          (openRx c c.now.val bts arv .process ceHon q samp) m :: rest)) := by
      rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
      right
      simp [toHostLog, procEv, names]
    have records := hout.reads.1 _ named
    rw [Function.update_self] at records
    obtain ⟨_, _, _, trace⟩ := records.2.2.2.2.2.2.2.2 inc' (by simp)
    rw [← hagreed, ← hlog]
    rcases trace with ⟨_, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, hLoss, _, _, _, _, _, _⟩
    exact hLoss
  have lossNamesUna : ∀ t y, Entry.lossDetected t y ∈ es →
      y = (sndState inc.agreed (proj (entries inc.log ++ .received x m :: es))).una := by
    intro t y hy
    rw [unaAfter, ← k.send]
    exact hout.loss_una es (by simpa only [hx] using hlog) t y hy
  rcases TcpLayerTopAckStageFirst.AckSackStage.first _ _ _ _ stage henv.cong.1 unaPos rfirst with
    ⟨rFast, rRxt, advRec, nadvNotFast⟩ | ⟨rRxt, rRecover, sub⟩
  · -- the stage entered fast recovery
    have c2Fast : c2.congestion.recovery = .Fast := by rw [a5]; exact rFast
    have rxtUna : c2.send_cold.rxt.val ≤ c2.send.una.val := by
      rw [c2rxt, rRxt, una2]
    have entered : (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none →
        (∃ t y, Entry.lossDetected t y ∈ es) → established inc'.agreed inc'.proto = true →
        (c2.congestion.recovery = .Fast ∧
          (lossEpisode inc'.agreed (entries inc'.log)).1.isSome = true ∧
          c2.send_cold.rxt.val ≤ c2.send.una.val ∧
          ((episodeRetransmitted inc'.agreed (entries inc'.log)
                (UInt32.ofNat c2.send.una.val) = false ∧
              (3 ≤ dupAcks inc'.agreed (entries inc'.log) ∨
                TcpLayerTopRowSack.EntryLost inc'.agreed (entries inc'.log))) ∨
            TcpLayerTopRowSack.PartialSince inc'.agreed (entries inc'.log))) :=
      fun noneRx lossIn est' => by
        obtain ⟨t, y, hy⟩ := lossIn
        refine ⟨c2Fast, openAfter c2Fast est', rxtUna, Or.inl ⟨?_, ?_⟩⟩
        · rw [hagreed, hlog']
          exact TcpLayerTopRowRecovery.episodeRetransmitted_false_of_closed noneRx
            (List.ne_nil_of_mem hy) (fun e he => nosent e (List.mem_cons_of_mem _ he))
        · rw [hagreed, hlog]
          exact entry_evidence hes noneRx ⟨t, y, hy⟩ lossNamesUna validLoss
    rcases hcases with ⟨newAck, adv, -, recover, -, -, loss⟩ |
      ⟨oldAck, noEntry, sameUna, recover, recovery, -⟩ |
      ⟨newAck, adv, -, -, -, -, noneRx, lossIn, -⟩ | ⟨oldAck, entry, sameUna, -⟩
    · exfalso
      have advA : c.send.una.val < ack.val := by
        by_contra h
        rw [una2v] at adv
        simp only [h, ↓reduceIte] at adv
        omega
      have lt := advRec advA
      have newAck' : acksNew inc.agreed inc.proto x = true := newAck
      have est' : established inc'.agreed inc'.proto = true := by
        rw [estEq, newAck', Bool.or_true]
      rcases loss with nf | ⟨-, -, le⟩
      · exact nf est' c2Fast
      · rw [una2v] at le
        simp only [advA, ↓reduceIte] at le
        omega
    · exfalso
      have nadv : ¬ c.send.una.val < ack.val := by
        intro h
        have e1 : c2.send.una.val = ack.val := by rw [una2v]; simp only [h, ↓reduceIte]
        have e2 := congrArg UScalar.val sameUna
        omega
      exact nadvNotFast nadv (by rw [← recovery]; exact c2Fast)
    · have newAck' : acksNew inc.agreed inc.proto x = true := newAck
      exact Or.inl (entered noneRx lossIn (by rw [estEq, newAck', Bool.or_true]))
    · have acked : c.send.iss.val < c.send.una.val := by
        by_contra notAcked
        have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by
          have := henv.iss_le_una
          omega)
        have kept := iss_recovery_kept hRows hslot hst hm hrec henv hack sameUna same
        exact notAcked (fastAcked (by rw [← kept]; exact c2Fast))
      have est' : established inc'.agreed inc'.proto = true := by
        rw [estEq, estOf acked, Bool.true_or]
      rcases entry with enters | ⟨noneRx, lossIn, -⟩
      · -- the third duplicate ACK
        unfold entersFastRecovery at enters
        simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at enters
        refine Or.inl ⟨c2Fast, openAfter c2Fast est', rxtUna, Or.inl ⟨?_, Or.inl ?_⟩⟩
        · rw [hagreed, hlog]
          exact TcpLayerTopRowRecovery.episodeRetransmitted_false_of_closed enters.1.2 (by simp)
            nosent
        · rw [hagreed, hlog', TcpLayerTopRowRecovery.append_reaction_of_snoc (dupAcks inc.agreed)
            (fun tr e re => TcpLayerTopRowRecovery.dupAcks_snoc_reaction _ tr e re) _ _ react,
            TcpLayerTopDataProcSnd.dupAcks_snoc_rx, oldAck, enters.1.1.1, enters.1.1.2]
          simp
      · exact Or.inl (entered noneRx lossIn est')
  · -- `HighRxt` and `recover` kept
    have c2recover : c2.congestion.recover = c.congestion.recover := by rw [a5]; exact rRecover
    have c2rxtK : c2.send_cold.rxt = c.send_cold.rxt := c2rxt.trans rRxt
    rcases sub with ⟨nadv, cFirst, rRecov⟩ | ⟨advA, sub⟩
    · -- no advance: the resend owed before, the recovery state kept
      have sameUna : c2.send.una = c.send.una := by rw [una2]; simp only [nadv, ↓reduceIte]
      have c2rec : c2.congestion.recovery = c.congestion.recovery := by rw [a5]; exact rRecov
      have oldAck : acksNew inc.agreed (proj (entries inc.log)) x = false := by
        rcases hcases with ⟨_, adv, _⟩ | ⟨o, _⟩ | ⟨_, adv, _⟩ | ⟨o, _⟩
        · exact absurd adv (by rw [sameUna]; exact Nat.lt_irrefl _)
        · exact o
        · exact absurd adv (by rw [sameUna]; exact Nat.lt_irrefl _)
        · exact o
      have hmax0 : c.send.una.val < c.send.max.val := by rw [← hmaxv, ← sameUna]; exact hmax
      have hsnd : (sndState inc.agreed (proj (entries inc.log ++ Entry.received x m :: es))).una =
          (sndState inc.agreed (proj (entries inc.log))).una := by
        rw [unaAfter, sameUna, unaBefore]
      rcases hrec.2.2.2.first_owed four cFirst hmax0 with ⟨cf, hep, hrxt, hev⟩ | ⟨cnf, hnxt⟩
      · have hepRx : (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1.isSome = true := by
          rw [TcpLayerTopRowRecovery.lossEpisode_fst_snoc_received_old _ _ _ _ oldAck]; exact hep
        have openNew := TcpLayerTopRowSackFirst.open_append_rx_reaction (a := inc.agreed)
          (tr := entries inc.log) (x := x) (m := m) react hepRx
        refine Or.inl ⟨by rw [c2rec]; exact cf, ?_, by rw [c2rxtK, sameUna]; exact hrxt, ?_⟩
        · rw [hagreed, hlog]
          have h := openNew (entries inc.log ++ Entry.received x m :: es).length (by simp)
            (Nat.le_refl _)
          rwa [List.take_length] at h
        · rw [hagreed, hlog, sameUna]
          rcases hev with ⟨hfresh, hd | he⟩ | hp
          · refine Or.inl ⟨?_, Or.inl ?_⟩
            · cases h : episodeRetransmitted inc.agreed
                  (entries inc.log ++ Entry.received x m :: es) (UInt32.ofNat c.send.una.val) with
              | false => rfl
              | true =>
                have h0 := (TcpLayerTopRowRecovery.episodeRetransmitted_append_nosent nosent h).1
                rw [hfresh] at h0
                cases h0
            · rw [show entries inc.log ++ Entry.received x m :: es =
                  (entries inc.log ++ [Entry.received x m]) ++ es by simp,
                TcpLayerTopRowRecovery.append_reaction_of_snoc (dupAcks inc.agreed)
                  (fun tr e re => TcpLayerTopRowRecovery.dupAcks_snoc_reaction _ tr e re) _ _ react,
                TcpLayerTopDataProcSnd.dupAcks_snoc_rx, oldAck]
              simp only [Bool.false_eq_true, ↓reduceIte]
              split <;> omega
          · refine Or.inl ⟨?_, Or.inr (TcpLayerTopRowSackFirst.entryLost_append hsnd openNew he)⟩
            cases h : episodeRetransmitted inc.agreed
                (entries inc.log ++ Entry.received x m :: es) (UInt32.ofNat c.send.una.val) with
            | false => rfl
            | true =>
              have h0 := (TcpLayerTopRowRecovery.episodeRetransmitted_append_nosent nosent h).1
              rw [hfresh] at h0
              cases h0
          · refine Or.inr (TcpLayerTopRowSackFirst.partialSince_append hsnd
              (fun i s n hi hg => ?_) hp)
            rw [List.getElem?_append_right hi] at hg
            exact absurd rfl (nosent _ (List.mem_of_getElem? hg) s n)
      · refine Or.inr ⟨by rw [c2rec]; exact cnf, ?_⟩
        rcases nextCases with h | h
        · rw [sameUna]; exact Nat.le_trans h hnxt
        · exact h
    · -- an ACK of new data
      have una2eq : c2.send.una = ack := by rw [una2]; simp only [advA, ↓reduceIte]
      have advU : c.send.una.val < c2.send.una.val := by rw [una2eq]; exact advA
      have recoverv : c2.congestion.recover.val = c.congestion.recover.val := by rw [c2recover]
      have case1 : acksNew inc.agreed (proj (entries inc.log)) x = true ∧
          ((established inc'.agreed inc'.proto = true → c2.congestion.recovery ≠ .Fast) ∨
            (established inc.agreed inc.proto = true ∧
              (lossEpisode inc.agreed (entries inc.log)).1.isSome = true ∧
              c2.send.una.val ≤ c.congestion.recover.val)) := by
        rcases hcases with ⟨newAck, -, -, -, -, -, loss⟩ | ⟨-, -, sameUna, -⟩ |
          ⟨-, -, -, recEnd, -, -, -, -, recLt⟩ | ⟨-, -, sameUna, -⟩
        · exact ⟨newAck, loss⟩
        · exfalso
          have e2 := congrArg UScalar.val sameUna
          omega
        · exfalso
          omega
        · exfalso
          have e2 := congrArg UScalar.val sameUna
          omega
      obtain ⟨newAck, loss⟩ := case1
      have newAck' : acksNew inc.agreed inc.proto x = true := newAck
      have est' : established inc'.agreed inc'.proto = true := by
        rw [estEq, newAck', Bool.or_true]
      have hmax0 : c.send.una.val < c.send.max.val := by omega
      rcases sub with ⟨rF, ev⟩ | ⟨cnf, cFirst⟩
      · -- a partial ACK in fast recovery
        have c2Fast : c2.congestion.recovery = .Fast := by rw [a5]; exact rF
        obtain ⟨est, hepOld, -⟩ := loss.resolve_left (fun nf => nf est' c2Fast)
        obtain ⟨cf, -⟩ := ack_fast_partial hR hRows hslot hst hcs hm hrec henv hack advU
          c2recover c2Fast
        have rxtUna : c2.send_cold.rxt.val ≤ c2.send.una.val := by
          rcases ev with cFirst | le
          · rcases hrec.2.2.2.first_owed four cFirst hmax0 with
              ⟨_, _, hrxt, _⟩ | ⟨cnf, _⟩
            · rw [c2rxtK]; omega
            · exact absurd cf cnf
          · rw [c2rxt, una2eq]; exact le
        refine Or.inl ⟨c2Fast, openAfter c2Fast est', rxtUna, Or.inr ?_⟩
        rw [hagreed, hlog]
        refine ⟨(entries inc.log).length, x, m, by simp, by simp,
          by rw [List.take_left' rfl]; exact hepOld, by rw [List.take_left' rfl]; exact newAck, ?_,
          fun i s n hji _ hg => ?_⟩
        · rw [unaAfter, show (entries inc.log ++ Entry.received x m :: es).take
              ((entries inc.log).length + 1) = entries inc.log ++ [Entry.received x m] by
            rw [show entries inc.log ++ Entry.received x m :: es =
              (entries inc.log ++ [Entry.received x m]) ++ es by simp]
            exact List.take_left' (by simp), TcpLayerTopRowRecovery.proj_snoc_received]
          exact unaLog
        · rw [List.getElem?_append_right (Nat.le_of_lt hji)] at hg
          exact fun y => absurd rfl (nosent _ (List.mem_of_getElem? hg) s n)
      · -- the resend owed before, outside fast recovery
        have c2nf : c2.congestion.recovery ≠ .Fast := fun f =>
          cnf (ack_fast_partial hR hRows hslot hst hcs hm hrec henv hack advU c2recover f).1
        refine Or.inr ⟨c2nf, ?_⟩
        rcases hrec.2.2.2.first_owed four cFirst hmax0 with ⟨cf, _⟩ | ⟨_, hnxt⟩
        · exact absurd cf cnf
        · rcases nextCases with h | h
          · omega
          · exact h

omit hrel hNB hDue hrec hack hrun in
/-- The processed ACK can establish the connection by advancing SND.UNA. -/
theorem ack_established (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    established inc'.agreed inc'.proto =
      (established inc.agreed inc.proto || acksNew inc.agreed inc.proto x) := by
  have reactions : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have agreed := go_agreed henv hout
  have logAfter : entries inc'.log = (entries inc.log ++ [Entry.received x m]) ++ es := by
    rw [hlog]; simp
  have noSyn : x.seg.header.flags.syn = false := by rw [hx]; exact notSyn
  have isAck : x.seg.header.flags.ack = true := by rw [hx]; exact ackFlag
  have processed : x.d.action = .process := by rw [hx]; rfl
  have sent := (ack_snd_before hR hRows hslot hst hcs hm henv).2.2.2.2.2
  change established inc'.agreed (proj (entries inc'.log)) = _
  rw [agreed, logAfter, established_append_reaction _ _ _ reactions, TcpLayerTopDataRfc.proj_append]
  exact TcpLayerTopDataGeneralGoAckSndRow.established_after_processed_ack henv hm hst.four
    sent noSyn isAck processed

omit hrel hNB hDue hrec hrun in
/-- The arrival adds no initial-window sends. With no new data acknowledged since
establishment, its ACK advances only when it first establishes the connection. -/
theorem ack_initial_history (segment : SegRel sg arv.segment)
    (notSyn : arv.segment.header.flags.syn = false) (ackFlag : arv.segment.header.flags.ack = true) :
    (established inc'.agreed inc'.proto = true → firstDataAcked inc'.agreed inc'.proto = false →
      (established inc.agreed inc.proto = true ↔ c2.send.una = c.send.una)) ∧
    TcpLayerTopRowIwCount.iwSends inc'.agreed (entries inc'.log) =
      TcpLayerTopRowIwCount.iwSends inc.agreed (entries inc.log) ∧ synLost inc'.proto = synLost inc.proto := by
  have reactions : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have agreed := go_agreed henv hout
  have logAfter : entries inc'.log = (entries inc.log ++ [Entry.received x m]) ++ es := by
    rw [hlog]; simp
  have noSyn : x.seg.header.flags.syn = false := by rw [hx]; exact notSyn
  have isAck : x.seg.header.flags.ack = true := by rw [hx]; exact ackFlag
  have processed : x.d.action = .process := by rw [hx]; rfl
  have sends : TcpLayerTopRowIwCount.iwSends inc'.agreed (entries inc'.log) =
      TcpLayerTopRowIwCount.iwSends inc.agreed (entries inc.log) := by
    rw [agreed, hlog, TcpLayerTopRowIwCount.iwSends_append_not_sent _ _ _
      (burst_entries_no_sent hes)]
  have lost : synLost inc'.proto = synLost inc.proto := by
    change synLost (proj (entries inc'.log)) = synLost inc.proto
    rw [logAfter, TcpLayerTopRowRecovery.append_of_snoc TcpLayerTopRowRecovery.Silent
      (fun tr => synLost (proj tr)) TcpLayerTopRowRecovery.synLost_snoc_silent]
    · rw [TcpLayerTopRowRecovery.proj_snoc_received]
      exact TcpLayerTopHandshakeSynRecvGoReact.synLost_snoc_nonsyn inc.proto x noSyn
    · intro e he
      rcases reactions e he with silent | ⟨_, _, rfl⟩
      · exact silent.silent
      · exact Or.inl rfl
  refine ⟨?_, sends, lost⟩
  intro live data
  have sent := (ack_snd_before hR hRows hslot hst hcs hm henv).2.2.2.2.2
  have estEq := ack_established hR hRows hslot hst hcs hm henv hout x hx es hlog hes notSyn ackFlag
  obtain ⟨ack, lifted, _, _, _, _, _, una, _, _⟩ := ack_stage henv hack
  obtain ⟨_, _, _, _, _, _, ack', lifted', _, _, _, acksEq, _⟩ :=
    TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (x := x) (bufLaw laws) (runsLaw laws)
      henv hm sent (by rw [hx]; exact segment) processed isAck hack
  rw [TcpLayerArrive.ok_inj (lifted'.symm.trans lifted)] at acksEq
  change acksNew inc.agreed inc.proto x = _ at acksEq
  by_cases adv : c.send.una.val < ack.val
  · rw [una, ite_eq_left adv]
    refine ⟨fun old => ?_, fun same => ?_⟩
    · change firstDataAcked inc'.agreed (proj (entries inc'.log)) = false at data
      rw [agreed, logAfter] at data
      have head := TcpLayerTopRowRecovery.firstDataAcked_append_false _ es _ data
      rw [TcpLayerTopRowRecovery.proj_snoc_received] at head
      change firstDataAcked inc.agreed (inc.proto ++ [.received x]) = false at head
      have newAck : acksNew inc.agreed inc.proto x = true := by rw [acksEq]; exact decide_eq_true adv
      rw [TcpLayerTopRowIwCount.firstDataAcked_snoc_ack _ _ _ old newAck] at head
      cases head
    · rw [same] at adv
      exact (Nat.lt_irrefl _ adv).elim
  · have noNew : acksNew inc.agreed inc.proto x = false := by rw [acksEq]; exact decide_eq_false adv
    rw [estEq, noNew, Bool.or_false] at live
    rw [una, ite_eq_right adv]
    exact ⟨fun _ => rfl, fun _ => live⟩

omit hrel hNB hDue hrun in
theorem ack_iw_count_nonadvancing (k : TailKeep c2 c')
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) (same : c2.send.una = c.send.una) :
    TcpLayerTopRowIwCount.IwCount c2 inc' := by
  intro _ _ establishedAfter noData noRecovery queued
  obtain ⟨history, sends, lost⟩ := ack_initial_history hR hRows hslot hst hcs hm henv hack hout
    x hx es hlog hes segment notSyn ackFlag
  have establishedBefore := (history establishedAfter noData).mpr same
  have agreed := go_agreed henv hout
  have noDataBefore : firstDataAcked inc.agreed inc.proto = false := by
    change firstDataAcked inc'.agreed (proj (entries inc'.log)) = false at noData
    rw [agreed, hlog] at noData
    exact firstDataAcked_append_false _ _ _ noData
  have noRecoveryBefore : recoveryEntered inc.agreed (entries inc.log) = false := by
    rw [agreed, hlog] at noRecovery
    exact recoveryEntered_false_of_append _ _ _ noRecovery
  obtain ⟨_, _, matched⟩ := go_matched hout
  have notFast : c2.congestion.recovery ≠ .Fast := by
    intro fast
    obtain ⟨_, _, _, _, _, fastIff, inRecovery, _⟩ := matched.cong_sync (go_four hout) establishedAfter
    have episode := (fastIff.mp (by rw [k.cong]; exact fast)).elim inRecovery id
    have entered := TcpLayerTopRowIwCount.recoveryEntered_of_episode _ _ establishedAfter episode
    rw [entered] at noRecovery
    cases noRecovery
  obtain ⟨ack, lifted, _, _, _, _, _, una, max, _⟩ := ack_stage henv hack
  obtain ⟨_, _, _, _, _, _, iss, _, _⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  have buf := TcpLayerTopOpenGoReads.ack_buffer_kept (bufLaw laws) (runsLaw laws) henv hack same
  have queuedBefore : c.send.fin = .None ∨ c.send.max.val < textStart c + c.send_buffer.len.val := by
    unfold textStart at queued ⊢
    rwa [ack_fin henv hack, max, same, iss, buf] at queued
  have notTimeWait : c.state ≠ .TimeWait := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  obtain ⟨bit, first, count, oldLost⟩ := hrec.1.iw_count hst.four notTimeWait establishedBefore
    noDataBefore noRecoveryBefore queuedBefore
  obtain ⟨keepBit, keepCount⟩ := ack_nonadvancing_initial_window henv hack same notFast
  refine ⟨?_, by rw [same, iss]; exact first, by rw [sends, keepCount]; exact count, ?_⟩
  · change TcpLayerTopAckStageGate.iwBit c2 ≠ 0
    rw [keepBit]
    exact bit
  intro synLostAfter
  obtain ⟨oldWindow, oldPhase⟩ := oldLost (lost ▸ synLostAfter)
  have leAck : ack.val ≤ c.send.una.val := by
    by_contra! advancing
    rw [una, ite_eq_left advancing] at same
    rw [same] at advancing
    omega
  obtain ⟨cg, next, frame, _, duplicate, other, outcome, _, _, _, _, firstDup, _, _, fastKept, _⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion (runsLaw laws) henv.sacked
      (Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim) henv.cong henv.cold
      (Nat.le_trans henv.iss_lo henv.iss_le_una) (Nat.le_of_lt henv.max_lim) henv.state hack lifted leAck
  have afterCong : c2.congestion = next := by
    rcases outcome with ⟨sameCong, _⟩ | ⟨_, _, _, sack, _⟩
    · exact sameCong
    · exact (notFast sack.2.2.2.2.1).elim
  have bounds : next.cwnd.val ≤ cg.cwnd.val ∧ next.recovery = cg.recovery ∧ next.mss = cg.mss := by
    by_cases trigger : ack = c.send.una ∧ (sg.text = 0#usize ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val ∧
        c.has_rx_ack_window = true ∧ c.last_rx_ack_window = sg.window)
    · have acked : c.send.iss.val < c.send.una.val := by omega
      have noFirst : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una := by
        intro first
        apply notFast
        rw [afterCong]
        exact firstDup trigger.1 acked trigger.2 first
      have quiet := duplicate trigger.1 acked trigger.2 noFirst
      exact ⟨Nat.le_of_eq (congrArg UScalar.val (quiet.2.2.2.1
        (fun fast => notFast (fastKept (frame.2.2.1.symm.trans fast))))),
        by have eq := congrArg congestion.Congestion.recovery quiet.1; exact eq,
        by have eq := congrArg congestion.Congestion.mss quiet.1; exact eq⟩
    · have quiet := other (fun e _ t => trigger ⟨e, t⟩)
      exact ⟨quiet.2, by have eq := congrArg congestion.Congestion.recovery quiet.1; exact eq,
        by have eq := congrArg congestion.Congestion.mss quiet.1; exact eq⟩
  rw [afterCong, bounds.2.2, frame.1, bounds.2.1, frame.2.2.1]
  exact ⟨Nat.le_trans bounds.1 (Nat.le_trans frame.2.2.2.2.1 oldWindow), oldPhase⟩

omit hrel hNB hDue hrun in
theorem ack_iw_count (k : TailKeep c2 c')
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) : TcpLayerTopRowIwCount.IwCount c2 inc' := by
  by_cases same : c2.send.una = c.send.una
  · exact ack_iw_count_nonadvancing hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k
      segment notSyn ackFlag same
  intro four ntw establishedAfter noData _ queued
  have history := (ack_initial_history hR hRows hslot hst hcs hm henv hack hout
    x hx es hlog hes segment notSyn ackFlag).1 establishedAfter noData
  have beforeSyn : c.send.una = c.send.iss := by
    apply UScalar.eq_of_val_eq
    have le := henv.iss_le_una
    by_contra different
    have acked : c.send.iss.val < c.send.una.val := by omega
    have sent := (hm.snd_sync hst.four (Nat.lt_of_lt_of_le acked henv.una_le_max)).2.2.2.1
    have live : established inc.agreed inc.proto = true := by
      unfold established
      rw [henv.peer_syn, sent, decide_eq_true acked]
      rfl
    exact same (history.mp live)
  have closeRow : c.state = .FinWait1 ∨ c.state = .Closing := by
    rcases (hRows.syn_una_iss_sync at_ c hslot hst.four).2 beforeSyn with e | e | e | e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · exact Or.inl e
    · exact Or.inr e
  have fin : c.send.fin ≠ .None := hm.fin_in_closing (by
    rcases closeRow with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl e)))
  have length : c.send_buffer.len = 0#usize := by
    rcases closeRow with e | e
    · exact hm.syn_unacked_no_text hst.four beforeSyn e
    · exact hrec.2.1.closing_no_text e beforeSyn
  have lengthAfter := (TcpLayerTopOpenGoReads.ack_buffer_frame (bufLaw laws) (runsLaw laws) henv hack).1
  rw [length] at lengthAfter
  obtain ⟨_, _, _, _, _, _, iss, max, _⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  obtain ⟨ack, _, _, within, _, _, _, una, _, _⟩ := ack_stage henv hack
  have upper : c2.send.una.val ≤ c.send.max.val := by
    rw [una]
    split
    · exact within
    · exact henv.una_le_max
  have synSent : c.send.iss.val < c.send.max.val := by
    by_contra! le
    apply same
    apply UScalar.eq_of_val_eq
    have old := congrArg UScalar.val beforeSyn
    have bound := henv.una_le_max
    have after : c.send.una.val ≤ c2.send.una.val := by
      rw [una]
      split
      · omega
      · exact Nat.le_refl _
    omega
  exfalso
  rcases queued with none | unsent
  · exact fin ((ack_fin henv hack).symm.trans none)
  · unfold textStart at unsent
    rw [iss, max] at unsent
    have empty : c2.send_buffer.len.val = 0 := Nat.le_zero.mp lengthAfter
    omega

omit hrel hNB hDue hrun in
theorem ack_lt_credit (k : TailKeep c2 c')
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true)
    {decoded : fictionet_proto_tcp.segment.Summary}
    (options : TcpSegmentRfc.Rep decoded arv.segment.options)
    (sackArg : (sack = decoded.sack ∧ sack_len = decoded.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = .Off ∨ decoded.sack_len = 0#u8))) :
    TcpLayerTopRowIwCount.LtCredit c2 inc' := by
  intro four _ live active
  have gate := ack_fastGate hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes segment ackFlag
  have notFast : c2.congestion.recovery ≠ .Fast :=
    fun fast => active (((gate.1 four).2.2.2 fast).2.1)
  obtain ⟨_, _, _, _, _, _, ack, lifted, una, _, _, nativeNew, wire, _⟩ :=
    TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (x := x) (bufLaw laws) (runsLaw laws)
      henv hm (ack_snd_before hR hRows hslot hst hcs hm henv).2.2.2.2.2
      (by rw [hx]; exact segment) (by rw [hx]; rfl) (by rw [hx]; exact ackFlag) hack
  have quiet : ¬ c.send.una.val < ack.val := by
    intro moves
    apply active
    apply gate.2.1
    rw [una, ite_eq_left moves]
    exact moves
  have same : c2.send.una = c.send.una := by rw [una, ite_eq_right quiet]
  have noNew : acksNew inc.agreed inc.proto x = false := nativeNew.trans (decide_eq_false quiet)
  have liveBefore := ack_established hR hRows hslot hst hcs hm henv hout x hx es hlog hes notSyn ackFlag
  rw [noNew, Bool.or_false, live] at liveBefore
  have beforeLive := liveBefore.symm
  have synAcked : (sndState inc.agreed inc.proto).synAcked = true :=
    (Bool.and_eq_true_iff.mp beforeLive).2
  have sent := (ack_snd_before hR hRows hslot hst hcs hm henv).2.2.2.2.2
  rw [(hm.snd_sync hst.four sent).2.2.2.1, decide_eq_true_eq] at synAcked
  have processed : x.d.action = .process := by rw [hx]; rfl
  have isAck : x.seg.header.flags.ack = true := by rw [hx]; exact ackFlag
  have noSyn : x.seg.header.flags.syn = false := by rw [hx]; exact notSyn
  have seg : SegRel sg x.seg := by rw [hx]; exact segment
  have counted : TcpLayerTopCloseArriveAckSyncSpec.CountedDuplicate c sg ack ↔
      isDuplicateAck inc.agreed inc.proto x = true := by
    by_cases eq : ack = c.send.una
    · have cases := TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff
        (bufLaw laws) (runsLaw laws) henv hm hst.four seg synAcked processed isAck noSyn (wire.mpr eq)
      constructor
      · rintro ⟨test, seen, window⟩
        simp only [TcpLayerTopCloseArriveAckSyncSpec.duplicateAckTest, Bool.and_eq_true,
          decide_eq_true_eq] at test
        obtain ⟨⟨⟨⟨_, empty⟩, fin⟩, flight⟩, _⟩ := test
        exact cases.mpr ⟨empty, Bool.eq_false_iff.mpr fin, flight, seen, window⟩
      · intro duplicate
        obtain ⟨empty, fin, flight, seen, window⟩ := cases.mp duplicate
        refine ⟨?_, seen, window⟩
        simp only [TcpLayerTopCloseArriveAckSyncSpec.duplicateAckTest, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨⟨⟨⟨eq, empty⟩, Bool.eq_false_iff.mp fin⟩, flight⟩, synAcked⟩
    · constructor
      · intro test
        have source := test.1
        simp only [TcpLayerTopCloseArriveAckSyncSpec.duplicateAckTest, Bool.and_eq_true,
          decide_eq_true_eq] at source
        exact (eq source.1.1.1.1).elim
      · intro test
        unfold isDuplicateAck at test
        simp only [Bool.and_eq_true, beq_iff_eq] at test
        have equal := test.1.2
        rw [henv.snd_una] at equal
        exact (eq (wire.mp equal)).elim
  have agreed := go_agreed henv hout
  have logAfter : entries inc'.log = (entries inc.log ++ [Entry.received x m]) ++ es := by
    rw [hlog]; simp
  have reacts : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have sackAgreedSame : sackAgreed inc'.proto = sackAgreed inc.proto := by
    change sackAgreed (proj (entries inc'.log)) = _
    rw [logAfter, append_reaction_of_snoc (fun tr => sackAgreed (proj tr)) (fun tr e reaction => ?_) _ _ reacts,
      proj_snoc_received]
    · unfold sackAgreed
      rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received,
        TcpLayerTopDataGeneralGoSameAckFields.peerSyn_snoc_nonsyn _ _ noSyn]
      rfl
    · rcases reaction with silent | ⟨_, _, rfl⟩
      · unfold sackAgreed peerSyn
        rw [ourSyns_snoc_silent tr e silent.silent, rxs_snoc_silent tr e silent.silent]
      · rw [TcpLayerTopDataRfc.proj_snoc_none _ _ rfl]
  have newSack : newSackInfo inc'.agreed (entries inc'.log) =
      (if isDuplicateAck inc.agreed inc.proto x then
        x.seg.sackValues.flatten.any (fun b => !(sackedBlocksSinceRto inc.agreed (entries inc.log)).any
          (fun prior => SackBlock.within b prior))
      else newSackInfo inc.agreed (entries inc.log)) := by
    rw [agreed, logAfter, append_reaction_of_snoc (newSackInfo inc.agreed) (fun tr e reaction => ?_) _ _ reacts,
      TcpLayerTopRowIwCount.newSackInfo_snoc_received]
    · rfl
    · apply newSackInfo_snoc_not_received
      intro y more eq
      rcases reaction with silent | ⟨_, _, rfl⟩
      · exact silent.silent.not_received y more eq
      · cases eq
  have dupCount : dupAcks inc'.agreed (entries inc'.log) =
      (if isDuplicateAck inc.agreed inc.proto x then dupAcks inc.agreed (entries inc.log) + 1
        else dupAcks inc.agreed (entries inc.log)) := by
    have stagnant : acksNew inc.agreed (proj (entries inc.log)) x = false := noNew
    rw [agreed, logAfter, append_reaction_of_snoc _ (dupAcks_snoc_reaction inc.agreed) _ _ reacts,
      TcpLayerTopDataProcSnd.dupAcks_snoc_rx, stagnant]
    rfl
  obtain ⟨_, _, matched⟩ := go_matched hout
  obtain ⟨_, _, _, _, boundSync, fastSync, _, _⟩ := matched.cong_sync (go_four hout) live
  have outFast : inRecovery inc'.agreed (entries inc'.log) = false := by
    cases rec : inRecovery inc'.agreed (entries inc'.log)
    · rfl
    · exact (notFast (by rw [← k.cong]; exact fastSync.mpr (Or.inl rec))).elim
  obtain ⟨checked, checkedLift, credit⟩ := ack_nonadvancing_credit henv hack same notFast active
  rw [TcpLayerArrive.ok_inj (checkedLift.symm.trans lifted)] at credit
  have notTimeWait : c.state ≠ .TimeWait := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro eq <;> cases eq
  rcases credit with ⟨notCounted, kept⟩ | ⟨yes, small, learns⟩
  · have noDup := Bool.eq_false_iff.mpr (fun dup => notCounted (counted.mpr dup))
    have old := hrec.1.lt_credit hst.four notTimeWait beforeLive (by rw [← kept]; exact active)
    unfold limitedTransmitAllowed at old ⊢
    change (_ && !inRecovery inc'.agreed (entries inc'.log) &&
      (!sackAgreed inc'.proto || newSackInfo inc'.agreed (entries inc'.log))) = true
    rw [dupCount, newSack, noDup, outFast, sackAgreedSame]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
    simp only [Bool.and_eq_true] at old ⊢
    exact ⟨old.1.1, old.2⟩
  · have duplicate := counted.mp yes
    have sync := boundSync (by rw [k.cong]; exact small)
    simp only [k.cong, dupCount, duplicate, ↓reduceIte] at sync
    have countRange : 1 ≤ dupAcks inc'.agreed (entries inc'.log) ∧
        dupAcks inc'.agreed (entries inc'.log) ≤ 2 := by
      simp only [dupCount, duplicate, ↓reduceIte]
      omega
    have notSynSent : c.state ≠ .SynSent := by
      rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro eq <;> cases eq
    have negotiation := (hm.agreed_sack_sync hst.four notSynSent notTimeWait).1
    unfold limitedTransmitAllowed
    change (_ && !inRecovery inc'.agreed (entries inc'.log) &&
      (!sackAgreed inc'.proto || newSackInfo inc'.agreed (entries inc'.log))) = true
    rw [decide_eq_true countRange, outFast, sackAgreedSame]
    simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true]
    by_cases off : c.agreed.sack = .Off
    · left
      have unagreed : sackAgreed inc.proto = false := by
        cases enabled : sackAgreed inc.proto
        · rfl
        · have peer := (Bool.and_eq_true_iff.mp enabled).2
          have impossible := negotiation.mpr peer
          rw [off] at impossible
          cases impossible
      rw [unagreed]
      rfl
    · right
      have on : c.agreed.sack = .On := by
        cases setting : c.agreed.sack
        · exact (off setting).elim
        · rfl
      obtain ⟨inspect, seed, ingested, seedSack, seedUna, seedMax, ingest⟩ := learns.resolve_left off
      have span : c.send.max.val - c.send.una.val < 2147483648 := by have := henv.flight_le; omega
      have cycle : 4294967296 ≤ c.send.una.val := by
        have value : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
        rw [← value]
        exact Nat.le_trans henv.iss_lo henv.iss_le_una
      have optX : TcpSegmentRfc.Rep decoded x.seg.options := by rw [hx]; exact options
      have fromWire : (sack.val.take sack_len.val).map TcpSegmentRfc.blk = x.seg.sackValues.flatten := by
        have values : x.seg.sackValues = x.seg.options.filterMap TcpSegmentRfc.sackOf := by
          unfold TcpProtoSpec.Segment.sackValues
          refine congrArg (List.filterMap · x.seg.options) (funext fun o => ?_)
          cases o <;> rfl
        rw [values, ← optX.sack]
        rcases sackArg with ⟨rfl, rfl⟩ | ⟨zero, disabled | empty⟩
        · rfl
        · rw [disabled] at on
          cases on
        · rw [zero, empty]
          rfl
      have length : sack_len.val ≤ 4 := by
        rcases sackArg with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact options.len
        · decide
      have hsc := hrec.2.2.2
      let history := sackedBlocksSinceRto inc.agreed (entries inc.log)
      have boardHistory : TcpLayerTopRowSackNative.HistOk c.send.una.val c.send.max.val
          c.sacked.dropped.val (TcpLayerSackInv.boardOf ((runsLaw laws).view c.sacked.rows) c.sacked.len)
          history := ⟨hsc.sack_right hst.four, hsc.sack_above hst.four, hsc.sack_hist hst.four,
            hsc.sack_crossed hst.four⟩
      have seedHistory : TcpLayerTopRowSackNative.HistOk seed.send.una.val seed.send.max.val
          seed.sacked.dropped.val (TcpLayerSackInv.boardOf ((runsLaw laws).view seed.sacked.rows) seed.sacked.len)
          history := by rw [seedSack, seedUna, seedMax]; exact boardHistory
      obtain ⟨_, _, _, _, witness⟩ := TcpLayerTopRowSackNative.ingest_sack_blocks_hist _ _ (runsLaw laws)
        seed ingested sack sack_len inspect ingest length (by rw [seedSack, seedUna, seedMax]; exact henv.sacked)
        (by rw [seedUna]; exact cycle)
        (by rw [seedUna]; exact Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim)
        (by rw [seedUna, seedMax]; exact henv.una_le_max)
        (by rw [seedUna, seedMax]; exact span) seedHistory
      have hole := witness rfl
      rw [seedSack, seedUna, seedMax, fromWire] at hole
      obtain ⟨block, inOption, p, marker, start, stop, absent⟩ := hole
      obtain ⟨member, valid⟩ := List.mem_filter.mp inOption
      have newBlock := TcpLayerTopRowSackNative.sack_hole_is_new span boardHistory valid start stop marker absent
      simp only [newSack, duplicate, ↓reduceIte, List.any_eq_true]
      exact ⟨block, member, by rw [newBlock]; rfl⟩

omit hrel hNB hDue hrun in
/-- **R1 after the ACK stage.** An ACK that moves SND.UNA starts a fresh stall (`of_advance`):
nothing is counted at the new SND.UNA, and a partial ACK clears the R1 mark (`AckStall`). An
ACK that keeps SND.UNA either is processed in the zero-window regime, which ends the stall:
the count restarts and the mark clears; or it keeps the stall running (`sameR1Stall_snoc_win`),
the mark only stays, and the guard is kept, or a duplicate-ACK entry into fast recovery is
excluded by its `recover` guard. A native probe answer comes only once our SYN is
acknowledged (`syn_probe_unanswered`), so with SND.UNA = ISS the old log has no answered probes. -/
theorem ack_r1 (k : TailKeep c2 c')
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    R1Row c2 inc' := by
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have hagreed := go_agreed henv hout
  have decoded : SegRel sg x.seg := by rw [hx]; exact segment
  have noSyn : x.seg.header.flags.syn = false := by rw [hx]; exact notSyn
  have isAck : x.seg.header.flags.ack = true := by rw [hx]; exact ackFlag
  have processed : x.d.action = .process := by rw [hx]; rfl
  have four : HasFourTuple c.state := hst.four
  have old := hrec.1.r1
  -- a probe is answered only once our SYN is acknowledged (`syn_probe_unanswered`)
  have paIss (pa : c.probe_answered = .Yes) : c.send.iss.val < c.send.una.val := by
    have := henv.iss_le_una
    by_contra h
    rw [hm.syn_probe_unanswered four (UScalar.eq_of_val_eq (by omega))] at pa
    cases pa
  obtain ⟨_, _, _, _, span, sent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨hu1, _, _, iss2, smax, -, ack, -, una, -, high, newLog, sameWire, stall, -⟩ :=
    TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (bufLaw laws) (runsLaw laws)
      henv hm sent decoded processed isAck hack
  obtain ⟨handoff, -, -, -, -⟩ :=
    TcpLayerArrive.arrive_ack_with_go_sender_kept _ _ _ _ c c2 sg sack sack_len hack
  obtain ⟨settings2, next2⟩ :=
    TcpLayerTopOpenGoTail.ack_go_settings_next (bufLaw laws) (runsLaw laws) henv hack
  obtain ⟨hissS, huS, hnxtS, hsynS, -⟩ := hm.snd_sync four sent
  have hiss0 : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hissS]; rfl
  have notTw : c.state ≠ .TimeWait := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  have split : entries inc.log ++ Entry.received x m :: es =
      (entries inc.log ++ [Entry.received x m]) ++ es := by simp
  have noTimer : ∀ e ∈ (Entry.received x m :: es), ∀ t, e ≠ .timerExpired t := by
    intro e he t
    rcases List.mem_cons.mp he with rfl | he'
    · intro h; cases h
    · rcases hes e he' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
        intro h <;> cases h
  have noSend : ∀ e ∈ (Entry.received x m :: es), ∀ s n, e ≠ .sent s n := by
    intro e he s n
    rcases List.mem_cons.mp he with rfl | he'
    · intro h; cases h
    · rcases hes e he' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
        intro h <;> cases h
  have sndAfter : sndState inc.agreed (proj (entries inc.log ++ Entry.received x m :: es)) =
      sndState inc.agreed (inc.proto ++ [.received x]) := by
    rw [split, sndState_append_reaction _ _ _ react, TcpLayerTopRowRecovery.proj_snoc_received]
    rfl
  by_cases adv : c.send.una.val < ack.val
  · -- SND.UNA moves: a fresh stall
    have u2 : c2.send.una = ack := by rw [una]; simp [adv]
    have u2v : c2.send.una.val = ack.val := congrArg UScalar.val u2
    have smaxv : c2.send.max.val = c.send.max.val := congrArg UScalar.val smax
    have flight : c.send.una.val < c.send.max.val := Nat.lt_of_lt_of_le adv high
    have none0 : c.retrans.first_handoff = .None :=
      (hrec.1.deferred_origin four).flight_no_handoff flight
    have partialOf (run : c2.send.una.val < c2.send.max.val ∨
        c2.retrans.first_handoff = .Deferred) : ack.val < c.send.max.val := by
      rcases run with fl | d
      · omega
      · rw [handoff, none0] at d; cases d
    refine R1Row.of_advance hagreed hlog noTimer ?_ ?_
      (fun _ run => (stall.1 adv (partialOf run)).2.2)
      (fun _ run _ _ _ => by rw [(stall.1 adv (partialOf run)).2.1]; rfl)
    · have different : UInt32.ofNat c.send.una.val ≠ UInt32.ofNat c.send.max.val :=
        TcpLayerTopRowRecoveryAck.ofNat_ne_of_lt flight (by omega)
      have before : earliestOutstanding inc.agreed (proj (entries inc.log)) =
          some (UInt32.ofNat c.send.una.val) := by
        show earliestOutstanding inc.agreed inc.proto = _
        simp [earliestOutstanding, hissS, huS, hnxtS, different]
      intro h
      unfold earliestRtoPosition at h
      rw [before] at h
      have h' : UInt32.ofNat c.send.una.val = r1Pos c2 := Option.some.inj h
      exact TcpLayerTopRowRecoveryAck.ofNat_ne_of_lt (show c.send.una.val < c2.send.una.val by omega)
        (by omega) h'
    · rw [sndAfter, hu1]
      change (sndState inc.agreed inc.proto).una ≠ _
      rw [huS]
      exact TcpLayerTopRowRecoveryAck.ofNat_ne_of_lt (by omega) (by omega)
  · -- SND.UNA stays
    have u2 : c2.send.una = c.send.una := by rw [una]; simp [adv]
    have notNew : acksNew inc.agreed inc.proto x = false := by
      rw [newLog]; exact decide_eq_false adv
    have shift (acked : c.send.iss.val < c.send.una.val) :
        sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val :=
      TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR henv.state
        (by rw [hcs]; simp) hm acked henv.una_le_max
    have regime := TcpLayerTopDataGeneralGoAckSndRow.zeroWindowRegime_nonadvancing_go
      (bufLaw laws) (runsLaw laws) henv hm sent shift decoded noSyn isAck processed notNew m hack
    have stalls := stall.2 adv
    dsimp only at stalls
    obtain ⟨probeOn, probeOff⟩ := stalls
    have peer : (peerSyn inc.proto).isSome = true → (peerSyn inc'.proto).isSome = true := by
      intro h
      change (peerSyn (proj (entries inc'.log))).isSome = true
      rw [hlog, split, append_reaction_of_snoc (fun tr => peerSyn (proj tr))
        (fun tr e r => peerSyn_snoc_reaction tr e r) _ _ react,
        TcpLayerTopRowRecovery.proj_snoc_received,
        TcpLayerTopCloseArriveTwRfc.peerSyn_snoc_tw (Or.inl (by
          simpa [Segment.isSyn] using noSyn))]
      exact h
    have syns : ourSyns inc'.proto = ourSyns inc.proto := by
      change ourSyns (proj (entries inc'.log)) = _
      rw [hlog, split, append_reaction_of_snoc (fun tr => ourSyns (proj tr))
        (fun tr e r => ourSyns_snoc_reaction tr e r) _ _ react,
        TcpLayerTopRowRecovery.proj_snoc_received, TcpLayerTopDataRfcRx.ourSyns_snoc_received]
      rfl
    have iu (h : c2.send.una ≠ c2.send.iss) : c.send.iss.val < c.send.una.val := by
      rw [u2, iss2] at h
      have := henv.iss_le_una
      have : c.send.una.val ≠ c.send.iss.val := fun e => h (UScalar.eq_of_val_eq e)
      omega
    have clock' : R1Clock c2 := by
      intro _ _ acked zero _
      rw [(probeOn ⟨iu acked, Or.inr zero⟩).2.1]; rfl
    by_cases probe : c.send.iss.val < c.send.una.val ∧
        (c.send.window = 0#u64 ∨ c2.send.window = 0#u64)
    · -- the zero-window regime: the stall ends
      have r1off := (probeOn probe).2.2
      have zwT : (zeroWindowRegime inc.agreed inc.proto ||
          zeroWindowRegime inc.agreed (inc.proto ++ [.received x])) = true := by
        rw [regime]; exact decide_eq_true probe
      have cnt0 : ∀ y, retransmissionTimeouts inc'.agreed (entries inc'.log) y = 0 := by
        intro y
        have le := retransmissionTimeouts_append_le inc.agreed
          (entries inc.log ++ [.received x m]) es y
          (fun e he => noTimer e (List.mem_cons_of_mem _ he))
        have z : retransmissionTimeouts inc.agreed (entries inc.log ++ [.received x m]) y = 0 := by
          rw [retransmissionTimeouts_snoc_received, TcpLayerTopRowRecovery.proj_snoc_received]
          have z1 : (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
              zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [Event.received x])) = true :=
            zwT
          simp [z1, isAck, processed]
        rw [hagreed, hlog, split]
        omega
      refine R1Row.of_received old (fun _ => four) iss2 u2 smax (next2 u2) handoff hagreed hlog
        noTimer noSend (fun pos => absurd pos (by rw [cnt0]; exact Nat.lt_irrefl 0))
        (fun c3 => absurd c3 (by rw [cnt0]; decide)) peer syns
        (Or.inr ⟨fun k₀ hk₀ st => ?_, fun _ => r1off⟩)
        (fun _ a _ => by rw [r1off] at a; cases a) clock'
      have hl : (entries inc.log).length < (entries inc.log ++ Entry.received x m :: es).length := by
        simp
      have get : (entries inc.log ++ Entry.received x m :: es)[(entries inc.log).length]? =
          some (.received x m) := by simp
      have t0 : (entries inc.log ++ Entry.received x m :: es).take (entries inc.log).length =
          entries inc.log := by simp
      have t1 : (entries inc.log ++ Entry.received x m :: es).take
          ((entries inc.log).length + 1) = entries inc.log ++ [.received x m] := by
        rw [split]; exact List.take_left' (by simp)
      have w : zeroWindowRegime inc.agreed (proj (entries inc.log)) = false ∧
          zeroWindowRegime inc.agreed (proj (entries inc.log ++ [.received x m])) = false := by
        rcases st with ⟨_, _, win⟩ | ⟨_, _, win⟩
        · have := win _ x m (Nat.le_of_lt hk₀) hl get isAck processed
          rwa [t0, t1] at this
        · have := win _ x m (Nat.le_of_lt hk₀) hl get isAck processed
          rwa [t0, t1] at this
      rw [TcpLayerTopRowRecovery.proj_snoc_received] at w
      change zeroWindowRegime inc.agreed inc.proto = false ∧
        zeroWindowRegime inc.agreed (inc.proto ++ [.received x]) = false at w
      rw [w.1, w.2] at zwT
      cases zwT
    · -- outside the regime: the stall runs on
      have zwF : (zeroWindowRegime inc.agreed inc.proto ||
          zeroWindowRegime inc.agreed (inc.proto ++ [.received x])) = false := by
        rw [regime]; exact decide_eq_false probe
      obtain ⟨zw0, zw1⟩ := Bool.or_eq_false_iff.mp zwF
      obtain ⟨_, _, advKept⟩ := probeOff probe
      have sndRx : sndState inc.agreed (inc.proto ++ [.received x]) =
          { sndState inc.agreed inc.proto with
            synAcked := (sndState inc.agreed (inc.proto ++ [.received x])).synAcked
            wnd := (sndState inc.agreed (inc.proto ++ [.received x])).wnd
            effWnd := (sndState inc.agreed (inc.proto ++ [.received x])).effWnd
            maxWnd := (sndState inc.agreed (inc.proto ++ [.received x])).maxWnd } := by
        have compare := (TcpLayerTopCloseArriveOpenFinRfc.acksNew_iff_process_ack _ _ _
          processed isAck hiss0).symm.trans notNew
        rw [TcpLayerTopCloseArriveOpenFinRfc.sndState_snoc_received_process_ack _ _ _
          processed isAck hiss0]
        dsimp only
        simp only [compare, Bool.false_eq_true, ↓reduceIte]
      have outEq : ∀ y, outstanding (sndState inc.agreed (inc.proto ++ [.received x])) y =
          outstanding (sndState inc.agreed inc.proto) y := by
        intro y; rw [sndRx]; rfl
      have eoEq : earliestOutstanding inc.agreed (inc.proto ++ [.received x]) =
          earliestOutstanding inc.agreed inc.proto := by
        unfold earliestOutstanding; rw [sndRx]
      have unaEq : (sndState inc.agreed (inc.proto ++ [.received x])).una =
          (sndState inc.agreed inc.proto).una := by rw [sndRx]
      have origin : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) =
          deferredRtoOrigin inc.agreed (entries inc.log) := by
        rw [TcpLayerTopRowDeferredOriginRx.deferredRtoOrigin_snoc_received_eq]
        simp only [TcpLayerTopRowRecovery.proj_snoc_received]
        have e1 : earliestOutstanding inc.agreed (proj (entries inc.log) ++ [Event.received x]) =
            earliestOutstanding inc.agreed (proj (entries inc.log)) := eoEq
        have z1 : (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
            zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [Event.received x])) = false :=
          zwF
        simp [e1, z1]
      have ext : ∀ k, sameR1Stall inc.agreed (entries inc.log) (r1Pos c) k
          (entries inc.log).length →
          sameR1Stall inc.agreed (entries inc.log ++ Entry.received x m :: es) (r1Pos c) k
            (entries inc.log ++ Entry.received x m :: es).length := by
        intro kk st
        have one := sameR1Stall_snoc_win (e := Entry.received x m)
          (fun _ => by rw [TcpLayerTopRowRecovery.proj_snoc_received]; exact unaEq)
          (fun o => by
            rw [TcpLayerTopRowRecovery.proj_snoc_received]; exact (outEq _).trans o)
          (fun _ _ _ _ _ => by
            rw [TcpLayerTopRowRecovery.proj_snoc_received]
            exact ⟨zw0, zw1⟩)
          (fun pos => by
            have pos' : earliestRtoPosition inc.agreed (entries inc.log ++ [.received x m]) =
                earliestRtoPosition inc.agreed (entries inc.log) := by
              unfold earliestRtoPosition
              rw [TcpLayerTopRowRecovery.proj_snoc_received, origin]
              exact congrArg (fun o => Option.or o _) eoEq
            refine ⟨pos'.trans pos, ?_⟩
            unfold ordinaryRtoStallSince
            rw [origin]
            cases hd : (deferredRtoOrigin inc.agreed (entries inc.log)).filter
                (fun o => o.seq == r1Pos c) with
            | some o => simp
            | none =>
              simp only [Option.map_none, Option.none_or]
              have eo : earliestOutstanding inc.agreed (proj (entries inc.log)) =
                  some (r1Pos c) := by
                unfold earliestRtoPosition at pos
                cases he : earliestOutstanding inc.agreed (proj (entries inc.log)) with
                | some v => rw [he] at pos; exact pos
                | none =>
                  rw [he] at pos
                  simp only [Option.none_or, Option.map_eq_some_iff] at pos
                  obtain ⟨o, ho, hs⟩ := pos
                  rw [ho] at hd
                  simp [Option.filter, hs] at hd
              have outY := TcpLayerTopTimersUserTimeout.outstanding_of_earliestOutstanding eo
              rw [TcpLayerTopCloseArriveOpenFinRfc.stalledSince_snoc_received]
              have o1 : outstanding (sndState inc.agreed (proj (entries inc.log) ++
                  [Event.received x])) (r1Pos c) = true := (outEq _).trans outY
              have u1 : (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una =
                  (sndState inc.agreed (proj (entries inc.log))).una := unaEq
              have z1 : (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
                  zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [Event.received x])) =
                    false := zwF
              simp [o1, u1, z1])
          st
        rw [split]
        exact sameR1Stall_append_calm (Calm.of_reaction react) one
      refine R1Row.of_received old (fun _ => four) iss2 u2 smax (next2 u2) handoff hagreed hlog
        noTimer noSend ?_ ?_ peer syns (Or.inl ext)
        (fun _ a on => ⟨advKept a, by rw [← settings2]; exact on⟩) clock'
      · -- the guard: no entry into fast recovery under it
        intro _ g
        rcases ack_cases hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k.cong
            segment notSyn ackFlag with
          ⟨hn, -⟩ | ⟨-, -, una2, rec2, recov2, -⟩ | ⟨hn, -⟩ | ⟨-, entry, -, -, -⟩
        · exact absurd hn (by change ¬ acksNew inc.agreed inc.proto x = true; rw [notNew]; decide)
        · rw [una2, rec2, recov2]; exact g
        · exact absurd hn (by change ¬ acksNew inc.agreed inc.proto x = true; rw [notNew]; decide)
        · exfalso
          rcases entry with ent | ⟨-, -, lt⟩
          · have dup := (TcpLayerTopDataGeneralGoReactCong.duplicate_entry_iff_log
              (bufLaw laws) (runsLaw laws) henv hm four hrec.1 sent decoded processed isAck noSyn
              sameWire).mpr ent
            have gd := dup.2.2.2.2.2
            change c.congestion.recover.val < c.send.una.val - 1 at gd
            have := g.1
            omega
          · have := g.1
            omega
      · -- no answered probes before: outside the regime the window is open, and before our
        -- SYN is acknowledged no probe was answered
        intro _ _
        cases hp : probesAnswered inc.agreed inc.proto
        · rfl
        · exfalso
          obtain ⟨w0, pa⟩ := ((hm.alive_sync four).2.2.1 notTw).mpr hp
          exact probe ⟨paIss pa, Or.inl w0⟩

omit hNB hDue hrun in
/-- `RowRecovery` of the row after the ACK stage against the new log. -/
theorem ack_recovery (k : TailKeep c2 c')
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true)
    (rounds : TcpLayerTopRowRecovery.SpecRound c2 inc')
    (hfar : c.now = seq.FAR →
      (c.send.una.val < c.send.max.val ∨ c.retrans.first_handoff = .Deferred) →
      c.timers.retransmit = seq.FAR)
    {decoded : fictionet_proto_tcp.segment.Summary}
    (options : TcpSegmentRfc.Rep decoded arv.segment.options)
    (sackArg : (sack = decoded.sack ∧ sack_len = decoded.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = .Off ∨ decoded.sack_len = 0#u8))) :
    RowRecovery c2 inc' := by
  obtain ⟨n, lim, orig, rto⟩ :=
    ack_syncs hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes
      k.cong segment notSyn ackFlag
  exact ⟨n, lim, orig, rto, ack_handoff hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k segment notSyn ackFlag, ack_synResent henv hack  , ack_karnUnsampled hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k segment notSyn ackFlag,
    ack_rtoEst hout k, ack_lastSend hst hrec henv hack x es hlog hes, ack_origin hrel hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes segment notSyn ackFlag, ack_sinceFar hrel hR hst hcs hm hrec henv hack hout hfar,
    ack_flightCover hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog segment ackFlag, ack_resent hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k segment notSyn ackFlag,
    ack_dupIdle hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k.cong segment notSyn
      ackFlag, (ack_fastGate hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes segment
      ackFlag).1,
    ack_goBack hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes segment ackFlag,
    ack_goBackPending hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes segment ackFlag,
    ack_rxtHigh hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k.cong segment notSyn
      ackFlag,
    ack_lostFast hR hRows hslot hst hcs hm hrec henv hack x hx segment ackFlag, rounds,
    ack_r1 hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k segment notSyn ackFlag,
    ack_iw_count hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k segment notSyn ackFlag,
    ack_lt_credit hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k segment notSyn ackFlag
      options sackArg⟩

omit hNB hDue in
/-- **The row records of the processed open row** against the new log. -/
theorem go_records
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hfar : c.now = seq.FAR →
      (c.send.una.val < c.send.max.val ∨ c.retrans.first_handoff = .Deferred) →
      c.timers.retransmit = seq.FAR)
    {ds : fictionet_proto_tcp.segment.Summary}
    (hrepD : TcpSegmentRfc.Rep ds arv.segment.options)
    (hsackD : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8))) :
    RowRecords (runsLaw laws) c' inc' := by
  obtain ⟨k, hsacked, four2, rec, f', ss', sr', htmr⟩ := tail hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes
  have st' : HasFourTuple c'.state ∧ c'.state ≠ .SynSent ∧ c'.state ≠ .SynReceived := ⟨f', ss', sr'⟩
  have hrc : RowRecovery c' inc' := rec inc' (ack_recovery hrel hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes
      k hseg hflags.2.1 hflags.2.2
      (ack_spec_round hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes
        hrec.1.spec_round k.cong hrepD hsackD hseg hflags.2.1 hflags.2.2) hfar hrepD hsackD)
  have gk := go_keeps hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes k
  have hrfs := go_recvFinState hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes
  have hfa := go_finAckOwed hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes
  have hra := go_rtoArmed hrec henv hack hout k four2 htmr gk
  have hcnt := go_closingNoText hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes k
  have hsa := go_synackAck hRows hslot hst hm hrec henv hack hrun hout x es hlog hseg hflags hverd hact hbytes k
  have hfc := go_fw1SynCong hRows hslot hst hm hrec henv hack hrun x hx es hlog hes hseg hflags hverd hact hbytes k
  have hred := tail_reduced hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes
  have hres := tail_resend hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes
  have hfsa := go_firstSynAck hRows hslot hst hm hrec henv hack hrun hout x es hlog hes hseg hflags
    hverd hact hbytes st' k
  have hcte := go_closingTwEarly hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact
    hbytes
  refine ⟨hrc, go_rowReads hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes st' k
    hflags.2.1 gk hrc hrfs hfa hra hcnt hsa hfc hred hres hfsa hcte, ?_, ?_⟩
  · obtain ⟨pm, cm, ag⟩ := go_path_keep henv hack k
    exact hrec.2.2.1.of_append
      (fun _ _ => ⟨hst.four, fun e => by
        rcases hst with ho | e2 | e2
        · rw [e] at ho; exact ho
        · rw [e] at e2; cases e2
        · rw [e] at e2; cases e2⟩)
      (by rw [hout.ends]) pm cm ag hlog (burst_no_path (x := x) (m := m) hes)
  · have hs2 := ack_sack hR hRows hslot hst hcs hm hrec henv hack hrun hout x hx es hlog hes
      hrepD hsackD hseg hflags.2.2
      (ack_firstOwed hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k hseg
        hflags.2.1 hflags.2.2)
    exact hs2.of_same_hist (fun _ => four2) (by rw [hsacked]) (fun _ => rfl)
      (by rw [k.send]) (Nat.le_of_eq (by rw [k.send])) (by rw [hsacked])
      (hs2.first_owed.frame (es := []) (fun _ => four2)
        (fun hf => by
          change c'.incarnation.resend = .First at hf
          change c2.incarnation.resend = .First
          rw [← hres]; exact hf)
        (by rw [k.cong]) (by rw [k.send]) (fun hm => by rw [k.send] at hm; exact hm)
        (fun _ => by rw [k.send]) (by rw [k.cold]) hsacked (by rw [k.cong]) rfl
        (List.append_nil _).symm (fun _ hm => nomatch hm) (by rw [List.append_nil]))

omit hrel hNB hDue in
/-- The processed open row preserves the recovery rounds through the ACK and receive tail. -/
theorem go_spec_round
    (old : TcpLayerTopRowRecovery.SpecRound c inc)
    (segment : SegRel sg arv.segment)
    (flags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (verdict : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (action : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (bytesFit : sg.at.val + sg.text.val ≤ bytes.length)
    {ds : fictionet_proto_tcp.segment.Summary}
    (rep : TcpSegmentRfc.Rep ds arv.segment.options)
    (sackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = .Off ∨ ds.sack_len = 0#u8))) :
    TcpLayerTopRowRecovery.SpecRound c' inc' := by
  obtain ⟨kept, _, four, _⟩ :=
    tail hRows hslot hst hm hrec henv hack hrun segment flags verdict action bytesFit
  have resend := tail_resend hRows hslot hst hm hrec henv hack hrun segment flags verdict action bytesFit
  have afterAck := ack_spec_round hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes
    old kept.cong rep sackArg segment flags.2.1 flags.2.2
  exact TcpLayerTopRowRecovery.specRound_append_kept (es := []) afterAck (fun _ => four)
    (by rw [kept.cong]) (by rw [kept.cong]) (by rw [kept.send])
    (by unfold TcpLayerTopRowRecovery.RoundColdKept; rw [kept.cold]; simp) resend
    rfl (List.append_nil _).symm id id (fun _ impossible => nomatch impossible)

end Go

/-- **`OpenGoRowRecords`**, composed from the lemmas above. -/
theorem openGoRowRecords : OpenGoRowRecords := by
  unfold OpenGoRowRecords
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hrel hR hRows hNB hDue hslot hst hcs hm hrec hfar henv hack hrun hseg hflags hverd hact hbytes
    hrepD hsackD hout
  obtain ⟨es, hlog, hes⟩ := hout.burst
  exact go_records hrel hR hRows hslot hst hcs hm hrec henv hack hrun hout _ rfl es hlog hes
    hseg hflags hverd hact hbytes hfar hrepD hsackD

end TcpLayerTopOpenGoRowRecords
